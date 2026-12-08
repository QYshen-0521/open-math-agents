"""Largest adjacent gap among the smallest positive eigenvalues of a sparse symmetric matrix."""
import argparse
import json
from pathlib import Path

import sympy as s


def sparse_rows(data):
    n = data["n"]
    if type(n) is not int or n < 1:
        raise ValueError("n must be a positive dimension")
    rows = [{} for _ in range(n)]
    for i, j, value in data["entries"]:
        if type(i) is not int or type(j) is not int or not (0 <= i < n and 0 <= j < n):
            raise ValueError("entry index is outside the matrix")
        q = s.Rational(str(value))
        rows[i][j] = rows[i].get(j, s.S.Zero) + q
    rows = [{j:q for j,q in row.items() if q} for row in rows]
    if any(rows[j].get(i, 0) != q for i,row in enumerate(rows) for j,q in row.items()):
        raise ValueError("supply both triangles of a symmetric matrix")
    return rows


def characteristic_from_traces(rows):
    n = len(rows)
    moments = [s.S.Zero] * (n+1)
    for i in range(n):
        vec = [s.S.Zero] * n
        vec[i] = s.S.One
        for k in range(1,n+1):
            vec = [sum((q*vec[j] for j,q in row.items()),s.S.Zero) for row in rows]
            moments[k] += vec[i]
    coeff = [s.S.One]
    for k in range(1,n+1):
        coeff.append(-sum(coeff[k-j]*moments[j] for j in range(1,k+1))/k)
    return s.Poly.from_list(coeff, s.Symbol("x"), domain=s.QQ)


def largest_exact_gap(poly, cap):
    roots = poly.real_roots(radicals=False)
    if len(roots) != poly.degree():
        raise ValueError("symmetric spectrum expected")
    first = next((i for i,x in enumerate(roots) if x>0), len(roots))
    positive = roots[first:first+cap]
    out = {"eigenvalues": [str(x) for x in positive], "index": None, "gap": None}
    if len(positive)<2:
        return out
    cache = {}

    def bounds(digits):
        if digits not in cache:
            intervals = poly.intervals(eps=s.Rational(1, 10**digits))
            cache[digits] = [pair for pair,m in intervals for _ in range(m)][first:first+cap]
        return cache[digits]

    def better(i,j):
        digits = 5
        checked_tie = False
        while True:
            v = bounds(digits)
            low = v[i+1][0]-v[i][1]-v[j+1][1]+v[j][0]
            high = v[i+1][1]-v[i][0]-v[j+1][0]+v[j][1]
            if low>0: return True
            if high<=0: return False
            if not checked_tie:
                diff = positive[i+1]-positive[i]-positive[j+1]+positive[j]
                t = s.Dummy("t")
                if s.minimal_polynomial(diff,t).subs(t,0)==0: return False
                checked_tie = True
            digits *= 2
    best = 0
    for i in range(1,len(positive)-1):
        if better(i,best): best=i
    return {**out,"index":best+1,"gap":str(positive[best+1]-positive[best])}


def numerical_psd(rows, cap, nullity, tolerance):
    import numpy as np
    from scipy.sparse import csr_matrix
    from scipy.sparse.linalg import eigsh

    n = len(rows)
    if nullity is None or not (0<=nullity<n):
        raise ValueError("supply the known nullity of a positive semidefinite input")
    if not (0<tolerance<1):
        raise ValueError("tolerance must lie strictly between 0 and 1")
    wanted=min(cap,n-nullity)
    k=nullity+wanted
    if k>=n:
        raise ValueError("the sparse numerical method requires nullity + cap < n; use exact for the complete spectrum")
    triplets=[(i,j,float(q)) for i,row in enumerate(rows) for j,q in row.items()]
    ix=[i for i,j,q in triplets]
    jx=[j for i,j,q in triplets]
    values=[q for i,j,q in triplets]
    A=csr_matrix((values,(ix,jx)),shape=(n,n),dtype=float)
    eig,vec=eigsh(A,k=k,which="SA",tol=tolerance)
    order=np.argsort(eig)
    eig,vec=eig[order],vec[:,order]
    residuals=np.linalg.norm(A@vec-vec*eig,axis=0)
    positive=eig[nullity:]
    gaps=np.diff(positive)
    best=int(np.argmax(gaps)) if gaps.size else None
    return {"approximate":True,"eigenvalues":positive.tolist(),"index":None if best is None else best+1,
            "gap":None if best is None else float(gaps[best]),"residual_norms":residuals.tolist()}


def inertia(rows, shift):
    work={i:dict(row) for i,row in enumerate(rows)}
    for i,row in work.items():
        value=row.get(i,s.S.Zero)-shift
        if value: row[i]=value
        else: row.pop(i,None)
    negative=zero=positive=0
    while work:
        # Every zero row already exhibits a null direction of this Schur complement.
        isolated=[i for i,row in work.items() if not row]
        for i in isolated:del work[i]
        zero+=len(isolated)
        if not work:break
        diagonals=[i for i,row in work.items() if i in row]
        if diagonals:
            p=min(diagonals,key=lambda i:len(work[i]))
            a=work[p][p]
            positive+=int(bool(a>0))
            negative+=int(bool(a<0))
            pivots=[p]
            neighbors=sorted(work[p].keys()-{p})
            def update(i,j):
                return work[p][i]*work[p][j]/a
        else:
            p=min(work,key=lambda i:len(work[i]))
            q=min(work[p],key=lambda i:len(work[i]))
            a=work[p][q]
            positive+=1
            negative+=1
            pivots=[p,q]
            neighbors=sorted((work[p].keys()|work[q].keys())-{p,q})
            def update(i,j):
                return (work[p].get(i,0)*work[q].get(j,0)+work[q].get(i,0)*work[p].get(j,0))/a
        for k,i in enumerate(neighbors):
            for j in neighbors[k:]:
                correction=update(i,j)
                if not correction:continue
                value=work[i].get(j,0)-correction
                if value:work[i][j]=work[j][i]=value
                else:
                    work[i].pop(j,None)
                    work[j].pop(i,None)
        for i in neighbors:
            for p in pivots:work[i].pop(p,None)
        for p in pivots:del work[p]
    return negative,zero,positive


def slice_positive(rows,cap,radius):
    if radius<=0:raise ValueError("radius must be positive")
    negative,zero,positive=inertia(rows,s.S.Zero)
    upper=1+max(sum(abs(v) for v in row.values()) for row in rows)
    cache={}
    intervals=[]
    for rank in range(negative+zero+1,negative+zero+min(positive,cap)+1):
        lo,hi=s.S.Zero,s.Rational(upper)
        while hi-lo>2*radius:
            mid=(lo+hi)/2
            if mid not in cache:cache[mid]=inertia(rows,mid)
            below,equal,_=cache[mid]
            if below<rank<=below+equal:
                lo=hi=mid
                break
            if below+equal>=rank:hi=mid
            else:lo=mid
        intervals.append((lo,hi))
    gap_bounds=[(max(s.S.Zero,b[0]-a[1]),b[1]-a[0]) for a,b in zip(intervals,intervals[1:])]
    out={"eigenvalue_intervals":[[str(l),str(u)] for l,u in intervals],"nullity":zero,
         "index":None,"possible_maximizers":[],"unique_maximizer_certified":False}
    if not gap_bounds:return out
    best_lower=max(lo for lo,hi in gap_bounds)
    candidates=[i+1 for i,(lo,hi) in enumerate(gap_bounds) if hi>=best_lower]
    centers=[(l+u)/2 for l,u in intervals]
    midpoint_gaps=[b-a for a,b in zip(centers,centers[1:])]
    best=max(range(len(midpoint_gaps)),key=midpoint_gaps.__getitem__)
    return {**out,"index":best+1,"possible_maximizers":candidates,
            "unique_maximizer_certified":len(candidates)==1,
            "selected_gap_interval":[str(x) for x in gap_bounds[best]],
            "worst_case_gap_loss":str(4*radius)}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("matrix",type=Path,help="JSON with dimension n and zero-based [row,column,value] entries")
    parser.add_argument("--cap",type=int,required=True,help="number of smallest positive eigenvalues to examine")
    parser.add_argument("--method",choices=["exact","slice","numerical-psd"],default="exact")
    parser.add_argument("--radius",default="1/1000000",help="certified error in each ordered eigenvalue in slice mode")
    parser.add_argument("--nullity",type=int,help="known exact multiplicity of zero, for numerical-psd")
    parser.add_argument("--tolerance",type=float,default=1e-10)
    args=parser.parse_args()
    if args.cap<0: parser.error("cap must be nonnegative")
    rows=sparse_rows(json.loads(args.matrix.read_text(encoding="utf8"),parse_float=str))
    if args.method=="exact":
        out=largest_exact_gap(characteristic_from_traces(rows),args.cap)
    elif args.method=="slice":
        out=slice_positive(rows,args.cap,s.Rational(args.radius))
    elif not args.cap:
        out={"approximate":True,"eigenvalues":[],"index":None,"gap":None,"residual_norms":[]}
    else:
        out=numerical_psd(rows,args.cap,args.nullity,args.tolerance)
    print(json.dumps(out,ensure_ascii=False,indent=2))


if __name__=="__main__":
    main()
