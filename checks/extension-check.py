"""Finite examples for the bounds in the paper. Run with Python 3, NumPy and assertions enabled.
These examples do not establish a global optimum.
"""
from fractions import Fraction as F
from math import sqrt, sinh, cosh, asin, acos, pi
import numpy as np

assert __debug__
rng=np.random.default_rng(261226)
def real():
    tests=0
    splits=0
    for m in range(1,12):
        for i in range(1,42):
            eps=F(i,42*(2*m+1))
            a=eps*(m+1)
            L=lambda t:1-a+(1+eps)*t
            U=lambda t:1+a+(1-eps)*t
            ts=[F(0)]
            while ts[-1]<1:
                ts.append((2*a+(1-eps)*ts[-1])/(1+eps))
            K=len(ts)-2
            assert 1<=K and ts[K]<1<=ts[K+1]
            vs=[x+(1-ts[K]) for x in ts[1:-1]]
            assert ts[1]<vs[0] and vs[-1]==1 and L(vs[0])>U(0)
            assert all(L(y)-U(x)==2*eps*(1-ts[K])>0 for x,y in zip(vs,vs[1:]))
            for lo,hi in zip(ts,ts[1:]):
                assert U(lo)==L(hi)
                s=U(lo)
                for t in (lo,min(hi,1)):
                    assert m+1-t+abs(1+t-s)<=(1+eps)*(m+1-t)
                splits+=1
            for r in (1,2,10):
                N=(r+m+1)*(r+m)//2
                labels=2*K*N+1
                assert labels-2*K>=2 and F(labels-1,N*labels)==F(2*K,labels)
                tests+=1
    print("10 real  Exact rational interval checks on",splits,"segments and",tests,"risk comparisons.")

def complex_game():
    calls=0
    for m in range(1,14):
        lo=1/(2*m+1)
        # s0^2 + E^2 = 4 at clipping end.
        hi=3/((m+1)+sqrt((m+1)**2+3*((m+1)**2+m*m)))
        for eps in np.linspace(lo,hi,39):
            E=m*eps
            b=1+eps
            s0=b+E
            s1=sqrt(4-E*E)
            c=4-b*b
            d=max(0,s1*s1-s0*s0)
            h=d/c
            assert 2-E-2e-14<=s0<=s1+2e-14 and 0<=h<1
            t=np.r_[np.linspace(1.e-6,1,300),np.clip(h*np.array([.999,1,1.001]),1.e-8,1)]
            R=s0-b*t
            def arc(s):
                assert np.min(R)>=2-s-2e-14
                return np.arccos(np.clip((4*t*t+s*s-R*R)/(4*s*t),-1,1))/pi
            g0=arc(s0)
            g1=arc(s1)
            alpha=acos(min(1,(4+s0*s0-E*E)/(4*s0)))/pi
            beta=asin(E/2)/pi
            assert alpha<=beta+1e-12
            assert np.all(g0>=alpha-5e-8)
            assert np.all(g0[t<=h]>=2*beta-5e-8)
            assert np.all(g1[t>=h]>=beta-5e-8)
            for r in (1,3,12):
                N=(r+m+1)*(r+m)//2
                v=(1-alpha)/(N+beta-alpha)
                risk=(1-(1-v)*g0-v*g1)/N
                assert max(risk)<=v+5e-8 and abs(risk[299]-v)<5e-8
                calls+=len(t)
    print("10 complex  Clipped-branch mixture checked at",calls,"parameter/amplitude combinations.")

if __name__=='__main__':
    real()
    complex_game()
    # Example with n=3, m=1. At the clipping threshold alpha=0.
    assert F(2,7)<F(1,3)
    v=1/(3+asin(1/6)/pi)
    assert abs(v-0.32751445)<5e-9
    print("10  Both examples below the correct-reference risk of 1/3 checked.")
