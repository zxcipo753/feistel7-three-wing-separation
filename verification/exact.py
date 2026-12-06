"""Compute graph interpolation masses independently of the full-function C++ census."""
from fractions import Fraction as F
from itertools import product, permutations
from collections import Counter
from pathlib import Path
import os
import csv
import json

HERE=Path(__file__).resolve().parent
OUT=Path(os.environ.get("FEISTEL_RESULTS", HERE.parent / "results"))


def probability(N, edges):
    addresses=sorted({a for l,a,c,d in edges})
    mass=F(0)
    for f in product(range(N),repeat=len(addresses)):
        left=dict(zip(addresses,f))
        mid,right={},{}
        for l,a,c,d in edges:
            b=l^left[a]
            if mid.setdefault(b,a^c)!=a^c or right.setdefault(c,b^d)!=b^d: break
        else:
            mass+=F(1,N**(len(left)+len(mid)+len(right)))
    return mass


def values(N):
    M=N*N
    accept=F(M+2*N-2,(N+1)*(M-2))
    rare=F(N,M-1)
    typical=F(N**3,(M-1)*(M-2))
    support=F(N**3-2,(M-1)*(M-2))
    tv=1-(F(1,N)*min(1,rare)+F(N-1,N)*min(1,typical))
    two=F(1,N)-F(1,M-1)
    other=F(2*N-1,N*N)-F(N,M-1)
    good=F(N-1,N)**3*F(N-2,N)**4
    return accept,support,tv,two,other,typical,good


def check():
    with (OUT/"fiber-census.csv").open() as h:
        base={(int(r["N"]),r["profile"],int(r["u"]),int(r["v"]),int(r["x"])):int(r["tables"])
              for r in csv.DictReader(h)}
    result={}
    for N in (2,4):
        M=N*N; population=N**(3*N)
        total=[F(0),F(0),F(0)]; overlap=F(0); ideal_sum=F(0); algebra=F(0)
        common=F(0); tv2=[F(0),F(0)]; leaves=0
        perm_leaf=Counter()
        if N==2:
            for perm in permutations(range(M)):
                u,v=perm[0],perm[N]
                perm_leaf[u,v,perm.index(u^1)]+=1
        for u in range(M):
            c,d=divmod(u,N)
            for v in range(M):
                if u==v: continue
                c1,d1=divmod(v,N)
                edges=[(0,0,c,d),(1,0,c1,d1)]
                for j,name in enumerate(("same","different")):
                    left,near=(1,0) if j==0 else (0,1)
                    real=probability(N,[(0,0,c,d),(left,near,c1,d1)])
                    assert real*population==base.get((N,name,u,v,-1),0)
                    total[j]+=real
                    tv2[j]+=max(F(0),real-F(1,M*(M-1)))
                duplicate=v==u^1
                for x in ([N] if duplicate else [k for k in range(M) if k not in (0,N)]):
                    l2,a2=divmod(x,N)
                    real=probability(N,edges+[(l2,a2,c,d^1)])
                    ideal=F(1,M*(M-1)*(1 if duplicate else M-2))
                    assert real*population==base.get((N,"three",u,v,x),0)
                    if N==2: assert ideal==F(perm_leaf[u,v,x],24)
                    total[2]+=real; ideal_sum+=ideal; overlap+=min(real,ideal)
                    if a2==c^c1: algebra+=ideal
                    if real:
                        assert ideal/real==(F(N,M-1) if duplicate else F(N**3,(M-1)*(M-2)))
                        if not duplicate: common+=real
                    leaves+=1
        accept,support,tv,two,other,ratio,good=values(N)
        assert total==[1,1,1] and ideal_sum==1 and overlap==1-tv and algebra==accept
        assert tv2==[two,other] and common==F(N-1,N)
        result[N]={"function_triples":population,"positive_and_zero_real_leaves_checked":leaves,
                   "three_tv":str(tv),"two_same":str(two),"two_different":str(other)}
        if N==2: result[N]["complete_ideal_permutations"]=sum(perm_leaf.values())
    (OUT/"finite.json").write_text(json.dumps(result,indent=2)+"\n")
    with (OUT/"exact.csv").open("w",newline="") as h:
        writer=csv.writer(h,lineterminator="\n")
        writer.writerow(["bits","uniform_equation_accept","uniform_real_support","full_three_tv","optimal_two_tv",
                         "other_two_tv","typical_ideal_real_ratio","real_distinct_exterior_mass"])
        for n in (1,2,4,6,8,10,12,14,16): writer.writerow([n,*map(str,values(2**n))])


if __name__=="__main__": check()
