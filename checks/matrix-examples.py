"""Small, deterministic checks for the column and entry query examples.

Run with Python 3.11+ and the standard library in an empty writable directory.
No input files or network access. All threshold and risk comparisons are exact.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from math import comb

def require(ok, context):
    if not ok:
        raise ArithmeticError(context)

def partitions(vertices):
    # Unique generation. Remove the last vertex from its block to go back.
    if not vertices:
        yield ()
        return
    last = vertices[-1]
    for p in partitions(vertices[:-1]):
        yield p + ((last,),)
        for j, block in enumerate(p):
            yield p[:j] + (block + (last,),) + p[j+1:]

def choices(vertices, k):
    """Raw column choices and every subset of eligible unordered pairs."""
    for C in combinations(vertices, k):
        edges = tuple(combinations(sorted(set(vertices)-set(C)), 2))
        yield C, tuple(tuple(frozenset(E) for E in combinations(edges, e))
                       for e in range(len(edges)+1))

def block_masks(d, parts, cols):
    # One positive Gram direction per block. Nonzero entries are *read*
    # using their endpoints, independently of any balanced-row count.
    edges = frozenset(e for part in parts for e in combinations(part, 2))
    evals = sorted((sum(d[i] for i in part) for part in parts), reverse=True)
    hit = set().union(*edges)
    by_choice = []
    for C, queries in cols:
        if hit.intersection(C):
            continue
        success = tuple(sum(E.isdisjoint(edges) for E in group) for group in queries)
        by_choice.append((C, success))
    return evals, by_choice

def direct(raw, d, r, k, ell, eps):
    """Maximize failure counts over all positive-coordinate set partitions."""
    N = comb(len(d)-k, 2)
    mx = [0]*(N+1)
    for spectrum, responses in raw:
        top = sum(spectrum[:r])
        threshold = (eps.denominator+eps.numerator)*top - eps.numerator*sum(d)
        failures = [0]*(N+1)
        for C, matches in responses:
            if eps.denominator * sum(d[i] for i in C[:ell]) < threshold:
                for e,v in enumerate(matches):
                    failures[e] += v
        mx = list(map(max, mx, failures))
    return mx

def balanced(d, r, k, ell, eps):
    """Evaluate the expression in Theorem 12 directly in integer units."""
    n = len(d)
    N = comb(n-k,2)
    rows = [(0,0)] + [(b,t) for b in range(1,n-r+1) if d[r+b-1]>0
                     for t in range(1,min(b,r,n-b)+1)]
    best = [0]*(N+1)
    for b,t in rows:
        h = sum((j+t-1)//t for j in range(1,b+1))
        limit = (1+eps)*sum(d[:r+b]) - eps*sum(d)
        M = sum(sum(d[j] for j in C[:ell]) < limit
                for C in combinations(range(b+t,n), k))
        if h <= N:
            for e in range(N+1):
                best[e] = max(best[e], M * comb(N-h,e))
    return best

def zero_cost(d, r, ell, eps, counts):
    n = len(d)
    total = comb(n,2)
    best = None
    preds = []
    for k in range(ell,n+1):
        q = n-k
        N = comb(q,2)
        for e,v in enumerate(counts[k]):
            if v == 0:
                cost = total - N + e
                if best is None or cost < best:
                    best = cost
        if counts[k][0]==0 and not preds:
            preds.append(total-N)
            if k>ell and q>0 and counts[k-1][1]==0:
                preds.append(total-comb(q+1,2)+1)
        fmin = (eps*sum(d)+sum(d[q:q+ell]))/(1+eps)
        b0 = next((b for b in range(1,n-r+1) if sum(d[:r+b])>fmin),None)
        for e,v in enumerate(counts[k]):
            zero = fmin >= sum(d[:r])
            if zero and b0 is not None and b0<q:
                t = min(b0,r,q-b0)
                h = sum((j+t-1)//t for j in range(1,b0+1))
                zero = N-e < h
            require(zero==(v==0),(d,r,ell,k,e,eps,'zero criterion'))
    possible = (1+eps)*sum(d[:r]) <= eps*sum(d)+sum(d[:ell])
    require(possible == (best is not None),'reference feasibility')
    require(best == min(preds, default=None),(d,r,ell,eps,'least cost'))

def examples():
    # Example 9. The four dangerous supports split the six pairs.
    V = tuple(range(4))
    d = (2,1,1,1)
    supports = [frozenset(e for part in parts for e in combinations(part,2))
                for parts in partitions(V)
                if max(sum(d[i] for i in block) for block in parts)>2]
    minimal = {H for H in supports if not any(J<H for J in supports)}
    require(len(minimal)==4 and sorted(map(len,minimal))==[1,1,1,3],'supports')
    require(frozenset(combinations(V[1:],2)) in minimal,'triangle')
    require(Counter(e for H in minimal for e in H)==Counter(combinations(V,2)),'partition')
    for H in minimal:
        touched = set().union(*H)
        primal = sum((2,1,1,1)[i] for i in V if i not in touched)
        require(primal == 2,'column miss times five')
        require(0 in touched or (1,2) in H,'column plus pair')
    # Put dual mass 1/5 on each top pair and 2/5 on the remaining triangle.
    for i in V:
        require(sum((2 if len(H)==3 else 1) for H in minimal
                    if all(i not in pair for pair in H))==2,'dual')
    # One probe can hit only its support. One edge from each suffices.
    print('Example 9    column 2/5    entry 3/4    column plus entry 0')
    d = (4,3,2,1)
    w = (d[3]+F(3,2)*sum(d))/(F(5,2)*sum(d))
    require(w==F(16,25),'least threshold')
    cols = list(choices(V,1))
    raw = [block_masks(d,p,cols) for p in partitions(V)]
    num = direct(raw,d,1,1,1,F(3,2))[1]
    risk = F(num,len(cols)*3)
    require(risk==F(1,3),'unequal example')
    print('Section 4    minimum threshold',w,'   risk',risk)
    require(balanced((1,1,1),1,1,1,F(1,2))[0]==1,'three coordinates')
    print('Example 1    detector 1/3')

def sweep():
    nchecks = ncosts = 0
    for n in range(2,6):
        V = tuple(range(n))
        for d in [(1,)*n, tuple(range(n,0,-1)), tuple(range(n-1,-1,-1))]:
            vertices = tuple(i for i in V if d[i])
            raw = {}
            for k in range(n+1):
                cols = list(choices(V,k))
                raw[k]=[block_masks(d,p,cols) for p in partitions(vertices)]
            for eps in [F(0),F(1,4),F(1,2),F(1),F(3,2),F(3)]:
                for r in range(1,n+1):
                    for ell in range(n+1):
                        witness = {}
                        for k in range(ell,n+1):
                            direct_count = direct(raw[k],d,r,k,ell,eps)
                            require(direct_count==balanced(d,r,k,ell,eps),
                                    (d,r,k,ell,eps,'witness count'))
                            nchecks += len(direct_count)
                            witness[k] = direct_count
                        zero_cost(d,r,ell,eps,witness)
                        ncosts += 1
    print('Exact risk comparisons',nchecks,'   cost comparisons',ncosts)

if __name__=='__main__':
    examples()
    sweep()
    print('PASS')
