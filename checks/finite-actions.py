"""Compares arc weights on finite grids by linear programming and checks the support budgets 14, 15 and 39 by rational arithmetic."""
from itertools import combinations
from fractions import Fraction as F
from math import pi, asin
from scipy.optimize import linprog
import numpy as np

if not __debug__: raise RuntimeError("Enable assertions")
rng=np.random.default_rng(261227)

def p10():
    total=swings=0
    def farey(a,m):return max(F(int(q*a),q) for q in range(1,m+1))
    # Full LP in the arc weights on each support. For a discrete set of starts
    # coverage needs testing only immediately before each new start.
    for n in [5,7,8,9]:
        for numer in [1,2,3]:
            a=F(numer,n)
            for k in range(1,n+1):
                best=0
                for I in combinations(range(n),k):
                    if 0 not in I:continue # rotation
                    M=np.array([[0<((j-i)%n)<=numer for i in I]for j in I],float)
                    z=linprog([0.]*k+[-1.],A_ub=np.c_[-M,np.ones(k)],b_ub=np.zeros(k),
                              A_eq=[[1.]*k+[0.]],b_eq=[1.],method='highs')
                    assert z.success
                    best=max(best,-z.fun)
                    total+=1
                assert abs(best-float(farey(a,k)))<1e-9
                swings+=1
    # A second comparison for a genuinely small arc within Paper 10's range.
    for n in [14,19,25]:
        a=F(2,n)
        for k in range(1,n+1):
            for _ in range(5):
                I=sorted(rng.choice(n,k,replace=False))
                M=np.array([[0<((j-i)%n)<=2 for i in I]for j in I],float)
                z=linprog([0.]*k+[-1.], A_ub=np.c_[-M,np.ones(k)],b_ub=np.zeros(k),
                          A_eq=[[1.]*k+[0.]],b_eq=[1.],method='highs')
                assert z.success and -z.fun<=float(farey(a,k))+1e-9
                total+=1
    g=asin(.25)/pi
    rates=[F(0)]+[1/(1-farey(g,q)) for q in range(1,40)]
    def risk(b):return 1/max(rates[i]+rates[j]+rates[b-i-j] for i in range(b+1)for j in range(b-i+1))
    assert all(risk(b)==F(1,3) for b in range(3,15))
    assert risk(15)==F(12,37) and risk(39)==F(4,13)
    print('10  arc-weight LPs',total,'complete grid optima',swings,'risks at 14,15,39',risk(14),risk(15),risk(39),flush=True)

if __name__=='__main__':
    p10()
