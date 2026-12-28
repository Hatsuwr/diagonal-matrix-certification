"""The rank-two check makes 2,156 exact comparisons between rational planar overlaps and the cone test. It also tests the transport estimate on weighted paths and the construction on 51 paths with attached leaves. The path checks use floating point."""
from math import sin, cos, pi
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Enable Python assertions")

def cone():
    cases=0
    # First coordinates p of rational unit rays and their flipped partners
    for i,j in product(range(14),repeat=2):
        def ray(t):
            t=F(t,13)
            return (1-t*t)/(1+t*t),2*t/(1+t*t)
        a,b=ray(i);c,d=ray(j)
        p,q=a*a,d*d
        overlap=abs(a*d-b*c)
        assert (a*c+b*d)**2+overlap**2==1
        assert (a*c)**2==p*(1-q) and (b*d)**2==(1-p)*q
        for h in range(11):
            eta=F(h,10)
            assert (overlap<=eta)==((a*c+b*d)**2>=1-eta*eta)
            cases+=1
    # Balanced weighted paths. An optimizing potential has slope set by the cut imbalance.
    for weights in [[1,3,4,2],[4,1,3,5,1,2],[2,2,1,1,3,3]]:
        mass=[(-1)**i*x for i,x in enumerate(weights)]
        assert sum(mass)==0
        D=len(mass)-1;W=sum(weights)
        g=[0];T=0
        for i in range(D):
            v=sum(mass[:i+1]);T+=abs(v)
            g.append(g[-1]-(v>0)+(v<0))
        assert sum(a*b for a,b in zip(g,mass))==T
        g=[x-(max(g)+min(g))/2 for x in g]
        for t in [0,.001,.1,.25]:
            z=sum(w*cos(pi/4-t*v)**2 for w,v in zip(mass,g))
            assert -1e-13<=t*T-z<=W*(t*D)**3/12+1e-13
    for h in range(1,102,2):
        phi=[(h-j)*pi/(2*h) for j in range(h+1)]
        assert all(abs(sin(a-b))<=sin(pi/(2*h))+1e-13 for a,b in zip(phi,phi[1:]))
        assert abs(sin(phi[0]))+cos(phi[-1])>2-1e-13
    print(cases,'exact cone comparisons, 12 path-potential checks and 51 odd paths')

if __name__ == "__main__":
    cone()
