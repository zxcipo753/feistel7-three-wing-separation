"""Reconstruct the archived public checks and compare two exact extension counts."""
from fractions import Fraction as F
from math import comb, prod
from pathlib import Path
import os
from collections import defaultdict
import csv
import json

HERE=Path(__file__).resolve().parent
OUT=Path(os.environ.get("FEISTEL_RESULTS", HERE.parent / "results"))
PREVIOUS=HERE/"fixtures"

def read_csv(path):
    with path.open() as handle:
        return list(csv.DictReader(handle))

def read_trace(stem):
    rows=[]
    for line in (OUT/(stem+".tsv")).read_text().splitlines():
        fields=line.split("\t")
        rows.append((int(fields[0]),fields[1],fields[2:]))
    return rows

def public(trace):
    tables=[{} for _ in range(8)]
    receipts={}
    for _,kind,fields in trace:
        if kind=="answer":
            i,x,y=map(int,fields[:3])
            assert tables[i].setdefault(x,y)==y
        if kind=="P":
            inv,l,s,u,z=map(int,fields)
            A,B=((u,z),(l,s)) if inv else ((l,s),(u,z))
            assert receipts.setdefault(A,B)==B
    return tables,receipts

def merge(trial):
    trace=read_trace("merge-"+str(trial))
    T,P=public(trace)
    delta=T[4][0]^T[4][1]
    assert delta
    good=[]
    for a,b in [(0,0),(delta,0),(0,1),(delta,1)]:
        path=[0]*9
        path[3:5]=[a,b]
        for i in (3,2,1): path[i-1]=path[i+1]^T[i][path[i]]
        for i in (4,5,6,7): path[i+1]=path[i-1]^T[i][path[i]]
        good.append(P[tuple(path[:2])]==tuple(path[7:]))
    group=[(call,args) for call,kind,args in trace if kind=="group" and args[3]=="-1"]
    assert len(group)==1
    call,args=group[0]
    assert args[0]=="5" and args[2:7]==["2","-1","0","0","0"] and args[-1]=="0"
    plan=[[int(k) for k in a] for t,kind,a in trace if t==call and kind=="planned"]
    assert len(plan)==2 and plan[0][7]==plan[1][7] and plan[0][5:7]!=plan[1][5:7]
    u=plan[0][7]
    # Check the actual far-wire requirements against the single-row attempts.
    assert [row[3] for row in plan] == [0, 1]
    reply = next(int(v[2]) for t, k, v in trace if t == call and k == "answer")
    required = [row[3] ^ reply ^ row[8] for row in plan]
    observed = [int(v[10]) for t, k, v in trace if t == call and k == "single" and v[3] == "1"]
    assert observed == required and T[7][u] == required[0]
    assert (plan[0][3]^plan[0][8])!=(plan[1][3]^plan[1][8])
    assert min(t for t,k,_ in trace if k=="P")>call
    assert any(t==call and kind=="write" and a[0:2]==["7",str(u)] and a[3]=="0" for t,kind,a in trace)
    conflicts=[a[-1] for t,k,a in trace if t==call and k=="single" and a[-1]]
    assert conflicts==["F7/internal_private","F2/direct"]
    return dict(trial=trial,call=call,F5=plan[0][1],near=u,far=[p[8] for p in plan],
                bad_rows=[i+1 for i,g in enumerate(good) if not g])

def occupied():
    trace=read_trace("occupied-3209309")
    T,P=public(trace)
    (l,s),(u,z)=next(iter(P.items()))
    near_l=l^T[1][s]; a=s^T[2][near_l]; d=z^T[7][u]
    b=near_l^T[3][a]; c_right=u^T[6][d]; c_left=a^T[4][b]
    assert (near_l,a,d,b,c_left,c_right)==(29,737,261,374,165,62)
    assert any(t==16 and k=="completion" and v[-1]=="0" for t,k,v in trace)
    for call,i,keys in [(14,6,(653,261,489)),(16,4,(374,1018,558))]:
        assert {int(v[1]) for t,k,v in trace if t<13 and k=="answer" and int(v[0])==i}==set(keys)
        assert next(v for t,k,v in trace if t==call and k=="answer")[3:5]==["flat","1024"]
    public_calls = [(t, k) for t, k, _ in trace if k in ("P", "answer")]
    assert public_calls == [(0, "P")] + [(t, "answer") for t in range(1, 20)]
    assert any(t == 18 and k == "group" and v[3:5] == ["-1", "1"] for t, k, v in trace)
    return dict(trial=3209309,first_empty_call=16,left_requires=c_left,right_requires=c_right,
                fixture_two_preset_hits_bound=str(F(9,1024**2)))

def archive():
    prev_merge=read_csv(PREVIOUS/"merges.csv")
    prev_front=read_csv(PREVIOUS/"fronts.csv")
    indices=[]
    for row in read_csv(OUT/"archive.csv"):
        if row["family"]=="merge":
            old=next(r for r in prev_merge if r["bits"]=="12" and r["order"]==row["order"] and r["policy"]=="private_after_source")
            total=int(old["distinct_shifts"])
            counts=[total,total-int(old["three_match"]),total-int(old["four_match"])]
        else:
            old=next(r for r in prev_front if r["bits"]=="10" and r["family"]=="occupied" and
                     r["construction_direction"]==row["order"] and r["policy"]=="private_after_source")
            total=int(old["trials"]);counts=[total,total-int(old["first_check"]),total-int(old["joint_check"])]
        assert list(map(int,[row["eligible"],row["first_failed"],row["joint_failed"]]))==counts
    for row in read_csv(OUT/"cases.csv"):
        if row["family"]=="merge":
            item=merge(int(row["trial"]));indices.append(item)
            assert bool(int(row["first_failed"]))==any(i<=3 for i in item["bad_rows"])
    assert [x["bad_rows"] for x in indices]==[[3],[4],[4]]
    revised=read_csv(OUT/"before-inner-cases.csv")
    assert {int(row["trial"]) for row in revised}=={x["trial"] for x in indices}
    return {"merges":indices,"prepopulated":occupied()}

def falling(a,k): return prod(max(0,a-j) for j in range(k))

def hypergeom(n):
    m=n*n-3;t=3*(n-1);k=6
    return sum((F(comb(t,h)*comb(m-t,t-h),comb(m,t))*
                F(comb(t-h,k),comb(t,k))**2 for h in range(max(0,2*t-m),t+1)),F(0))

def extensions():
    with (OUT/"repair-bounds.csv").open("w",newline="") as h:
        wr=csv.writer(h,lineterminator="\n")
        wr.writerow(["bits","real_regular","clean_given_regular","canonical_ratio","tv_upper","simple_upper"])
        for n in (2,3,4,6,8,10,12,14,16):
            N=2**n;M=N*N;m=M-3
            gamma=F(N-1,N)**3*F(N-2,N)**4
            C=F(falling(N*(N-3),6)**2,falling(m,12))
            eta=F(1,N**(2*n+32))
            r=C*(1-eta)*F(N**7,(N-1)*falling(M,3))
            tv=1-gamma*min(1,r)
            simple=min(1,F(11,N)+F(36*(N-2),M-3)+eta)
            assert 0<=tv<=simple<=1
            if n<=6: assert C==hypergeom(N)
            wr.writerow([n,*[format(float(v),".12g") for v in (gamma,C,r,tv,simple)]])

def regressions():
    original=read_csv(PREVIOUS/"grid-cases.csv")
    baseline={(r["bits"],r["first"],r["mode"],r["trial"]):int(r["private_after_source"])
              for r in original if int(r["private_after_source"])}
    masks=read_csv(OUT/"regression-cases.csv")
    assert baseline=={(r["bits"],r["first"],r["mode"],r["trial"]):int(r["old"]) for r in masks if int(r["old"])}
    by_bits=defaultdict(lambda:[0]*6)
    for row in read_csv(OUT/"regression.csv"):
        keys=["old_bad","new_bad","cleared","newly_bad","old_paths","new_paths"]
        actual=[int(row[k]) for k in keys]
        obs=[0]*6
        for r in masks:
            if not all(r[k]==row[k] for k in ["bits","first","mode"]): continue
            old,new=int(r["old"]),int(r["new"])
            for i,k in enumerate([bool(old),bool(new),old and not new,not old and bool(new),bin(old).count("1"),bin(new).count("1")]):
                obs[i]+=int(k)
        assert obs==actual
        by_bits[row["bits"]]=[a+b for a,b in zip(by_bits[row["bits"]],actual)]
    return dict(by_bits)

if __name__=="__main__":
    extensions()
    findings=archive()
    findings["grid_old_new_cleared_introduced_oldpaths_newpaths"]=regressions()
    (OUT/"audit.json").write_text(json.dumps(findings,indent=2)+"\n")
