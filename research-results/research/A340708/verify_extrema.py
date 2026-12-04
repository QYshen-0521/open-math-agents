"""Recover both extremizers from graph6 and check the exact voltages and every edge."""
from fractions import Fraction
from pathlib import Path
import csv
import sys

from crosscheck import graph6
from summarize import read_partitions

HERE = Path(__file__).resolve().parent


def check_network(n, edges, s, t):
    # Solve the Kirchhoff equations by ordinary rational row operations.
    # Row t is replaced by the grounding equation u(t)=0.
    a = [[Fraction(0) for _ in range(n+1)] for _ in range(n)]
    neighbors = [[] for _ in range(n)]
    for i,(x,y) in enumerate(edges):
        for v,w in ((x,y),(y,x)):
            neighbors[v].append((w,i))
            a[v][v] += 1
            a[v][w] -= 1
    a[s][n]=Fraction(1)
    a[t]=[Fraction(int(i==t)) for i in range(n+1)]
    for i in range(n):
        p=next(k for k in range(i,n) if a[k][i])
        a[i],a[p]=a[p],a[i]
        pivot=a[i][i]
        a[i]=[v/pivot for v in a[i]]
        for k in range(n):
            if i==k: continue
            factor=a[k][i]
            a[k]=[x-factor*y for x,y in zip(a[k],a[i])]
    u=[row[n] for row in a]
    for v in range(n):
        current=sum(u[v]-u[w] for w,_ in neighbors[v])
        assert current == int(v==s)-int(v==t)
    used=set()
    def walk(v,visited,path):
        if v==t:
            used.update(path)
        elif len(used)<len(edges):
            for w,i in neighbors[v]:
                if w not in visited:
                    walk(w,visited|{w},path+[i])
    walk(s,{s},[])
    assert len(used)==len(edges)
    return u[s]-u[t]


def witness(record, numerator):
    value,word,s,arg=record
    n,edges=graph6(word)
    if numerator:
        incident=[i for i,pair in enumerate(edges) if s in pair]
        moved={e for j,e in enumerate(incident) if arg & 1<<j}
        edges=[tuple(n if e in moved and x==s else x for x in pair) for e,pair in enumerate(edges)]
        n,t=n+1,n
    else:
        t=arg
    voltage=check_network(n,edges,s,t)
    assert (voltage.numerator if numerator else voltage.denominator)==value
    return [word,s,arg,t,voltage.numerator,voltage.denominator]


if __name__=="__main__":
    paths=[HERE/p for p in sys.argv[1:]]
    groups=read_partitions(paths)
    out=csv.writer(sys.stdout,lineterminator="\n")
    out.writerow(["edges","extremum","graph6","source","target_or_split","target","numerator","denominator"])
    for m,rows in sorted(groups.items()):
        if m<19: continue
        for col,kind in ((3,"denominator"),(4,"numerator")):
            rec=max((r[col] for r in rows),key=lambda t:t[0])
            out.writerow([m,kind,*witness(rec,kind=="numerator")])
