"""Numerical stress tests of the sufficient bound plus the exact diagonal example."""
import numpy as np
from fractions import Fraction as R
if not __debug__:
    raise RuntimeError("Enable assertions")
c1,c2,W=R(2,5),R(1,5),R(2,5)
T=1-max(c1,W)
assert W+(c1+c2-c1)==T and W+(1-c1)>T
print("Example: true supported error = target =",T,"while the global normalization would give",W+(1-c1))
rng=np.random.default_rng(26091213)
checks=0
for field in (0,1):
    for n in range(2,9):
        idx=np.arange(n)
        for z in range(36):
            b=rng.integers(1,n+1)
            Y=rng.normal(size=(n,b))+1j*field*rng.normal(size=(n,b))
            A=Y@Y.T.conj()
            A/=np.trace(A).real
            d=int(rng.integers(2,n+1))
            G=(abs(idx[:,None]-idx[None,:])<d)&~np.eye(n,dtype=bool)
            E=A*G
            U=abs(E)*(1+float(rng.random())/4)
            for v in (np.ones(n),np.exp(rng.normal(size=n))):
                load=U@v/v
                enlarged=A-E+np.diag(load)
                assert np.min(np.linalg.eigvalsh(enlarged-A))>-1e-10
                assert np.max(abs(enlarged[G]))==0
                diag=np.diag(enlarged).real
                weights=[0.]*(n+1)
                mask=(1<<d)-1
                for chosen in range(1<<n):
                    k=max(((chosen>>i)&mask).bit_count() for i in range(n-d+1))
                    weights[k]=max(weights[k],sum(diag[i] for i in range(n) if chosen>>i&1))
                bound=np.minimum(1.,np.maximum.accumulate(weights)[1:])
                actual=np.cumsum(np.linalg.eigvalsh(A)[::-1])
                assert np.all(actual<=bound+1e-10)
                checks+=n
print('Real and complex top-sum comparisons against uncapped chain optima:',checks)
for n in range(2,13):
    for j in range(81):
        t=j/80
        A=(1-t)*np.eye(n)/n+t*np.ones((n,n))/n
        assert abs(np.linalg.eigvalsh(A)[-1]-(1+(n-1)*t)/n)<1e-12
print('Complete-graph equality examples:',11*81)

# Exact failure of replacing the enlarged uncapped problem with a rank-two one.
# The source has rays e1,e2,e2,e1. A zero path in the plane alternates two lines.
for j in range(1,129):
    nu=R(1,6+j)
    w=(R(1,2)-nu,nu,nu,R(1,2)-nu)
    load=(0,nu,nu,0)
    actual=max(w[0]+w[3],w[1]+w[2])
    enlarged=[a+b for a,b in zip(w,load)]
    sides=[sum(enlarged[q::2]) for q in (0,1)]
    assert actual==1-2*nu and sides[0]==sides[1]==R(1,2)+nu<actual
    assert enlarged[0]+enlarged[3]==actual
# Independent four-vertex control using rays at multiples of pi/3.
w=[R(a,100) for a in (49,1,1,49)]
z=[R(a,200) for a in (7,8,8,7)]
assert [R(1,4)*w[i]*w[i+1] for i in range(3)]==[R(a,200)**2 for a in (7,1,7)]
assert w[0]+w[3]+(w[1]+w[2])/4==R(197,200)
assert (w[1]+w[2])*R(3,4)==R(3,200)
assert all(sum(a+b for a,b in zip(w[j::2],z[j::2]))==R(23,40) for j in (0,1))
print("Exact failures of rank-capped loading: 128 rational parameters and one planar control.")
