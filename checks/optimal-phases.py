"""Exact rational tests of the phase criterion and optimal two-by-two blocks.

The finite grids test the rotation law for atomic measures. Endpoint and
interior decisions are checked in Q(i sqrt(h)) without floating-point SVD.
"""
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def laws():
    total = passed = 0
    # A grid atom starts a closed arc of a/L turns. Between adjacent
    # endpoints the covered mass is constant. At an endpoint both arcs count.
    for L, a, levels in [(7, 1, 3), (14, 2, 2), (15, 2, 2)]:
        for w in product(range(levels), repeat=L):
            M = sum(w)
            if not M:
                continue
            invariant = all(w[j] == w[j-a] for j in range(L))
            open_mass = [sum(w[j-i] for i in range(a)) for j in range(L)]
            closed_mass = [open_mass[j]+w[j-a] for j in range(L)]
            ok = L*min(open_mass + closed_mass) >= a*M
            assert ok == invariant
            if ok:
                assert all(L*m == a*M for m in open_mass)
                assert max(closed_mass) > min(open_mass)
            total += 1
            passed += ok
    assert passed == 6
    return total


def blocks():
    decisions = boundary = rejected = 0
    regimes = set()
    for m, E, s in [(1, F(7, 20), F(17, 10)), (2, F(9, 20), F(67, 40)),
                    (1, F(16, 17), F(30, 17)), (10, F(10, 13), F(24, 13))]:
        cap = 1+E+E/m
        assert 0 < E < 1 and 2*E+E/m > 1
        assert s <= cap and s*s+E*E <= 4
        assert s == cap or s*s+E*E == 4
        regimes.add((s == cap, s*s+E*E == 4))
        C = (4+s*s-E*E)/(4*s)
        h = 1-C*C
        rho = s/2
        assert 0 < h < 1

        def unit(p):
            # x+i sqrt(h) y on the unit circle.
            v = h*p*p
            return (1-v)/(1+v), 2*p/(1+v)

        # The allowed twist ends when t/rho reaches the arc endpoints.
        end = 1/(1+C)
        assert unit(end) == (C, 1)
        directions = [unit(j*end/2) for j in range(-4, 5)] + [(-1, 0)]
        for x, y in directions:
            a, b = rho*x, rho*y
            assert a*a+h*b*b == rho*rho  # det B = 0
            d = (1-a)**2+h*b*b
            assert (4*d <= E*E) == (x >= C)
            if x < C:
                rejected += 1
                continue
            boundary += (4*d == E*E)
            for u, v in directions:
                for r in (F(0), F(1, 3), F(99, 100), F(1)):
                    # For residual R, ||R||_*^2 = ||R||_F^2 + 2|det R|.
                    off = (r*u-rho)**2 + h*(r*v)**2
                    loss2 = 2*(d+off)+2*abs(d-off)
                    assert loss2 == 4*max(d, off)
                    lim2 = (E+(1+E/m)*(1-r))**2
                    assert (loss2 <= lim2) == (4*off <= lim2)
                    if r == 1:
                        assert (loss2 <= E*E) == (u >= C)
                        if u == C:
                            # Both diagonal entries of the dual product
                            # equal E/2. Check positivity by its determinant.
                            assert 4*off == E*E and off-d >= 0
                    decisions += 1

        # Perturb off-diagonals to rho+w, rho-conj(w). A real determinant
        # and a real lower diagonal of the endpoint dual force w=0.
        for a, b in product(range(-3, 4), repeat=2):
            real_det = (s*b == 0)
            hermitian_diagonal = all((C-rho)*b == sign*a for sign in (-1, 1))
            assert (real_det and hermitian_diagonal) == (a == b == 0)
    assert len(regimes) == 3 and boundary == 8 and rejected > 0
    return decisions


print("Phase laws on finite grids", laws(), "block decisions", blocks())
