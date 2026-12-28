"""Paper 10. Enclose normalized risk with a finite radial game.
Use Python 3.12 with NumPy and SciPy. The solver only proposes strategies.
"""

from fractions import Fraction as F
from math import isqrt, floor, ceil
import argparse

D = 10**16


def root_up(x):
    return isqrt(x.numerator * D * D // x.denominator) + 1


def angle(c):
    # Return integer bounds on acos(c) in units 1/D via 2 asin(sqrt((1-c)/2)).
    if c >= 1:
        return 0, 0
    assert 0 <= c < 1
    u = (1 - c) / 2
    xu = root_up(u)
    lo, L = xu - 1, xu - 1
    hi, H = xu, xu
    for j in range(1, 54):
        num = u.numerator * (2 * j - 1) ** 2
        den = u.denominator * 2 * j * (2 * j + 1)
        lo = lo * num // den
        hi = (hi * num + den - 1) // den
        L += lo
        H += hi
    # Ratios below 1/2 imply sum of the omitted terms <= last included term.
    return 2 * L, 2 * (H + hi)


pi0, pi1 = (2 * t for t in angle(F(0)))


def solve(n, m, e, k):
    import numpy as np
    from scipy.optimize import linprog

    if not (1 <= m <= n - 2 and 0 < e < 1 / F(2 * m + 1) and k >= 1):
        raise ValueError(
            "Require 1 <= m <= n-2, 0 < epsilon < 1/(2m+1), positive grid count"
        )
    a, b, N = (m + 1) * e, 1 + e, n * (n - 1) // 2
    s0 = 1 + a
    x = 2 * a / b
    ds = (2 - s0) / k
    grid = [s0 + i * ds for i in range(k + 1)]
    # Track the jump just to the right of each last covered radius.
    cuts = {x, F(1)}
    for s in grid:
        for t in ((s - s0) / (1 - e), (s + s0 - 2) / b):
            if x < t < 1:
                cuts.add(t)
    tests = []
    lo = []
    hi = []
    for t in sorted(cuts):
        R = s0 - b * t
        for right in (False, True):
            if (t == x and not right) or (t == 1 and right):
                continue
            tests.append((t, right))
            row = []
            for s in grid:
                if s < 2 - R or (right and s == 2 - R) or s >= 2 * t + R:
                    row.append((0, 0))
                else:
                    row.append(angle((4 * t * t + s * s - R * R) / (4 * t * s)))
            lo.append([u for u, v in row])
            hi.append([v for u, v in row])
    M = np.asarray(lo, dtype=float) / pi1
    result = linprog(
        [0.0] * (k + 1) + [-1.0],
        A_ub=np.column_stack((-M, np.ones(len(lo)))),
        b_ub=np.zeros(len(lo)),
        A_eq=[[1.0] * (k + 1) + [0.0]],
        b_eq=[1.0],
        method="highs",
    )
    if not result.success:
        raise RuntimeError(result.message)

    # Recheck both proposals with integer arithmetic.
    def decode(z):
        v = [max(0, int(round(float(t) * 10**12))) for t in z]
        if sum(v) == 0:
            raise ValueError("empty proposal")
        return v

    primal = decode(result.x[:-1])
    dual = decode(-result.ineqlin.marginals)
    low = min(
        F(sum(a * b for a, b in zip(primal, row)), pi1 * sum(primal)) for row in lo
    )
    high = max(
        F(sum(a * b for a, b in zip(dual, col)), pi0 * sum(dual)) for col in zip(*hi)
    )
    if not 0 < low <= high:
        raise RuntimeError("Refine the grid until the lower bound is positive")
    upper = min(
        high + F(root_up(2 * ds / x), pi0), F(angle(1 - (m * e) ** 2 / 2)[1], 2 * pi0)
    )

    # Further upper bound. Against the same radius mixture, enclose
    # the success of *every* weight in each of 8k intervals.
    def best(t, right, l, h):
        R = s0 - b * t
        if h < 2 - R or (right and h == 2 - R) or l >= 2 * t + R:
            return 0
        l = max(l, 2 - R)
        C = 4 * t * t - R * R
        if C <= l * l:
            c = (l + C / l) / (4 * t)
        elif C >= h * h:
            c = (h + C / h) / (4 * t)
        else:
            c = F(isqrt(C.numerator * D * D // C.denominator), D) / (2 * t)
        return angle(c)[1]

    active = [(v, t, r) for v, (t, r) in zip(dual, tests) if v > 0]
    cap = 0
    for j in range(8 * k):
        l = s0 + j * ds / 8
        h = l + ds / 8
        val = sum(v * best(t, r, l, h) for v, t, r in active)
        cap = max(cap, val)
    upper = min(upper, F(cap, pi0 * sum(dual)))
    assert low <= upper

    def show(a, b):
        return "[%d, %d] / 10^10" % (floor(a * 10**10), ceil(b * 10**10))

    print("grid game", show(low, high))
    print("full game", show(low, upper))
    print("normalized risk", show(1 / (N + upper), 1 / (N + low)))
    return low, upper


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions")
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--n", type=int, default=3)
    p.add_argument("--m", type=int, default=1)
    p.add_argument("--epsilon", type=F, default=F(1, 10))
    p.add_argument("--intervals", type=int, default=80)
    a = p.parse_args()
    solve(a.n, a.m, a.epsilon, a.intervals)
