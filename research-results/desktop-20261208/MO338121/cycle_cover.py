"""Minimum-weight undirected simple 2-factors through a sparse binary edge model."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.optimize import Bounds, LinearConstraint, milp
from scipy.sparse import coo_matrix


def solve(n,edges,relax=False):
    if type(n) is not int or n<1:
        raise ValueError("n must be a positive integer")
    seen=set()
    pairs=[]
    costs=[]
    for i,j,weight in edges:
        if type(i) is not int or type(j) is not int or not 0<=i<n or not 0<=j<n or i==j:
            raise ValueError("expected two different vertices between 0 and n-1")
        pair=tuple(sorted((i,j)))
        if pair in seen:raise ValueError("duplicate undirected edge")
        if not np.isfinite(weight):raise ValueError("nonfinite weight")
        seen.add(pair)
        pairs.append(pair)
        costs.append(weight)
    m=len(pairs)
    if not m:return {"feasible":False}
    ix=[v for pair in pairs for v in pair]
    jx=np.repeat(np.arange(m),2)
    mat=coo_matrix((np.ones(2*m),(ix,jx)),shape=(n,m)).tocsc()
    res=milp(np.asarray(costs,dtype=float),integrality=0 if relax else np.ones(m,dtype=int),
             constraints=LinearConstraint(mat,2.,2.),bounds=Bounds(0.,1.),
             options={"mip_rel_gap":0})
    if res.status==2:return {"feasible":False}
    if res.status!=0:raise RuntimeError(res.message)
    if relax:return {"feasible":True,"relaxation":True,"objective":float(res.fun),"edges":res.x.tolist()}
    selected=np.rint(res.x).astype(int)
    if not np.allclose(res.x,selected,atol=1e-6) or not np.all(mat@selected==2):
        raise ArithmeticError("solver output fails binary or degree verification")
    adj=[[] for _ in range(n)]
    for (i,j),take in zip(pairs,selected):
        if take:adj[i].append(j);adj[j].append(i)
    seen=set()
    cycles=[]
    for v in range(n):
        if v in seen:continue
        prev=-1
        cur=v
        cycle=[]
        while cur not in seen:
            cycle.append(cur)
            seen.add(cur)
            a,b=adj[cur]
            prev,cur=cur,a if a!=prev else b
        assert cur==v and len(cycle)>=3
        cycles.append(cycle)
    return {"feasible":True,"cycles":cycles,"objective":sum(w for w,b in zip(costs,selected) if b)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("graph",type=Path)
    parser.add_argument("--relax",action="store_true")
    args=parser.parse_args()
    data=json.loads(args.graph.read_text(encoding='utf8'))
    print(json.dumps(solve(data['n'],data['edges'],args.relax),indent=2))
