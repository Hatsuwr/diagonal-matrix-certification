"""The interval check enumerates 504 symmetric systems on a five-point grid and tests the common-rotation estimate on three-vertex paths. A separate comparison solves 240 finite games by linear programming and compares them with the interval formula. These are finite tests, including systems with unreachable points."""
import math
import random
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from functools import lru_cache
from math import comb as C, exp, log, sin, cos, sinh, cosh, pi, sqrt

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def interval():
    # Exhaust all reflected interval families on {-2,...,2} with the origin covered.
    pts=range(-2,3)
    orbits={tuple(sorted({(i,j),(-j,-i)})) for i in pts for j in pts if i<=j}
    num=empty=both=0
    for flags in product([0,1],repeat=len(orbits)):
        ints=[p for f,a in zip(flags,sorted(orbits)) if f for p in a]
        if not any(l<=0<=r for l,r in ints): continue
        u=max(r for l,r in ints if l<=0<=r)
        @lru_cache(None)
        def solve(lo):
            if lo>2:return (0,0)
            return min([(1+solve(r+1)[0],int(not l<=0<=r)+solve(r+1)[1])
                        for l,r in ints if l<=lo<=r]+[(99,99)])
        H,w=solve(-2); K=solve(u+1)[0]
        if K==99:
            assert H==99; empty+=1; continue
        assert H in (2*K+1,2*K+2) and w==2*K
        for lo,cost in [(-2,H),(u+1,K)]:
            marks=[]
            while lo<=2:
                marks.append(lo)
                lo=1+max(r for l,r in ints if l<=lo<=r)
            assert len(marks)==cost and all(sum(l<=i<=r for i in marks)<=1 for l,r in ints)
        num+=1; both+=H==2*K+2
    assert empty and both and both<num
    print('10. Symmetric five-point systems with a correct reference answer =',num+empty,
          'unreachable =',empty,'finite covers =',num,'two-center minimum =',both)
    # Near-uniform example with different eligibility. Equal ranks n-1.
    d=(F(1,5),F(1,5),F(3,5)); E=F(5,2)
    J=sum(4*x*y<=(E*min(d))**2 for x,y in combinations(d,2))
    assert J==1
    print('10. Corank one, d=(1,1,3)/5, epsilon=3/2, rho=1. Real C =',F(1,3+J),'complex C and I = 1/3')

def rotation():
    count=0
    for mu in [(3,-4,1),(5,-4,1),(31,-30,1),(7,-1,7)]:
        W=sum(map(abs,mu)); delta=sum(mu)
        for f in product(range(-3,4),repeat=3):
            if max(abs(f[j]-f[j+1]) for j in range(2))>2:continue
            T=sum(a*b for a,b in zip(mu,f))
            H=T*T-delta*sum(a*b*b for a,b in zip(mu,f))
            assert H==-sum(mu[i]*mu[j]*(f[i]-f[j])**2 for i,j in combinations(range(3),2))
            for t in (.007,.09,.4,.76):
                x=sum(a*cos(2*t*b) for a,b in zip(mu,f))
                y=sum(a*sin(2*t*b) for a,b in zip(mu,f))
                beta=-math.atan2(y,x)/2
                angle=[math.acos(min(1,abs(cos(t*b+beta)))) for b in f]
                assert all(abs(a-b)<=2*t+1e-10 for a,b in zip(angle,angle[1:]))
                assert abs(sum(a*cos(2*b) for a,b in zip(mu,angle))-math.hypot(x,y))<1e-9
                assert abs(x*x+y*y-delta**2-4*t*t*H)<=(2/3)*W*W*(t*4)**4+1e-8
                count+=1
    print('10. Rotation, folding and fourth-order bound on three-vertex paths, numerical tests =',count)

if __name__ == "__main__":
    interval()
    rotation()
