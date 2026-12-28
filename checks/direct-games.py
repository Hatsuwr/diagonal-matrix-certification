"""Optional independent finite game comparison. Requires SciPy."""
from fractions import Fraction as F
from random import Random
from scipy.optimize import linprog
from scipy import __version__
if not __debug__:raise RuntimeError("Enable assertions.")
rng=Random(123)
def gen(g):
    flavor=rng.randrange(6)
    A={(0,0)}
    if flavor==0:A.update([(0,g),(-g,0)])
    for _ in range(rng.randrange(1,4*g)):
        l=rng.randint(-g,g)
        r=rng.randint(l,min(l+rng.randint(1,g+1),g))
        A.update([(l,r),(-r,-l)])
    if flavor<5:
        for x in range(-g,g+1):A.add((x,x))
    return sorted(A)

def calc(fams,g,issuance):
    # Unit probability on actions, one worst-loss variable. All signed test points, shared zero.
    B=[(j,x,y) for j,a in enumerate(fams) for x,y in a if issuance or x<=0<=y]
    fail=[[int(not x<=0<=y) for j,x,y in B]+[-1]]
    for i in range(len(fams)):
        for t in range(-g,g+1):
            if t:fail.append([int(j==i and not x<=t<=y) for j,x,y in B]+[-1])
    ans=linprog([0]*len(B)+[1],A_ub=fail,b_ub=[0]*len(fail),
        A_eq=[[1]*len(B)+[0]],b_eq=[1],method='highs')
    assert ans.success
    return ans.fun

def reduced(fams,g,issuance):
    offers=[]
    for A in fams:
        def cover(l):
            n=0
            while l<=g:
                r=max([y for x,y in A if x<=l<=y],default=None)
                if r is None:return None
                l=r+1;n+=1
            return n
        H=cover(-g)
        if H is None:continue
        if H==1:return F(0)
        u=max(y for x,y in A if x<=0<=y)
        K=cover(u+1)
        offers.append((2*K,F(1,H-1)))
    other=F(len(fams))
    budget=F(int(issuance))
    for price,limit in sorted(offers):
        mass=min(limit,budget/price) if price else limit
        other+=mass
        budget-=mass*price
    return 1/other
count=0
for n in (2,3,4,5):
    for j in range(30):
        g=rng.randint(2,6)
        FAM=[gen(g) for _ in range(n*(n-1)//2)]
        for flag in (True,False):
            a=calc(FAM,g,flag);b=reduced(FAM,g,flag)
            assert abs(a-float(b))<1e-9
            count+=1
print("SciPy", __version__,"direct finite signed interval games =",count)
print("Each optimum agrees with the cover formula within 1e-9 on the test grid.")
