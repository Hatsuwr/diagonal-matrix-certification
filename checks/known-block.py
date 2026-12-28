"""Integer weights, exact comparison of chain and block allocations."""
from itertools import combinations,product
from fractions import Fraction as F
assert __debug__
w=(3,1,1,3)
V=set(range(4))
def independent(s):return all(i+1 not in s for i in s)
def chain_opt(k):
    return max(sum(w[i] for i in V if lab[i]) for lab in product(range(k+1),repeat=4)
               if all(not lab[i] or lab[i]!=lab[i+1] for i in range(3)))
def flow_opt(k):
    # Path enumeration in the split network. Each vertex arc carries <=1.
    paths=[set(s) for r in range(5) for s in combinations(V,r) if independent(s)]
    return max(sum(w[j] for p in fam for j in p) for fam in product(paths,repeat=k)
               if len(set().union(*fam))==sum(map(len,fam)))
g=[flow_opt(k) for k in range(5)]
assert g==[chain_opt(k) for k in range(5)]==[0,6,8,8,8]
# All proper colorings of the path supply admissible orthogonal Gram data.
def spectra():
    for lab in product(range(4),repeat=4):
        if any(lab[i]==lab[i+1] for i in range(3)):continue
        yield [sum(w[i] for i in V if lab[i]==c) for c in range(4)]
count=0
for C in [(9,2),(2,2),(5,0),(0,0)]:
    total=sum(C)+sum(w)
    for r in range(1,7):
        split=max(sum(C[:j])+g[r-j] for j in range(3) if 0<=r-j<=4)
        direct=max(sum(sorted(list(C)+a,reverse=True)[:r]) for a in spectra())
        assert split==direct
        for ell in range(r,7):
            error=sum(w)+sum(C[ell:])
            for eps in (0,F(1,2),1,2):
                predicted=error<=(1+eps)*(total-split)
                assert predicted==all(error<=(1+eps)*sum(sorted(list(C)+a,reverse=True)[r:]) for a in spectra())
                count+=1
print('Top sums on the path:',*g)
print('Supported-output comparisons on finite Gram witnesses:',count)
