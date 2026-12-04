"""Recompute all high graphs with an independent determinant and edge-subset enumeration."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import gcd
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent


def get_graphs(n):
    lo, hi = (3*n+1)//2, min(20,n*(n-1)//2)
    proc = subprocess.Popen([HERE/"nauty2_9_3/geng","-q","-c","-l","-d3",str(n),f"{lo}:{hi}"],
                            stdout=subprocess.PIPE)
    try:
        rows = subprocess.check_output([HERE/"crosscheck"],stdin=proc.stdout).decode().splitlines()
    finally:
        proc.stdout.close()
    assert proc.wait() == 0
    return rows


def graph6(w):
    n = ord(w[0])-63
    bits = "".join(f"{ord(c)-63:06b}" for c in w[1:])
    pairs = ((x,y) for y in range(n) for x in range(y))
    return n, [edge for edge,bit in zip(pairs,bits) if bit=="1"]


def components(n, chosen):
    roots = list(range(n))
    def find(x):
        while x != roots[x]:
            x = roots[x]
        return x
    for a,b in chosen:
        a,b = find(a),find(b)
        if a == b:
            return None
        roots[a] = b
    return [find(i) for i in range(n)]


def cross_high(row):
    _,m,expected,w = row.split()
    n,g = graph6(w)
    assert len(g)==int(m)
    trees = sum(components(n,t) is not None for t in combinations(g,n-1))
    assert trees==int(expected)
    counts = Counter()
    for t in combinations(g,n-2):
        c = components(n,t)
        if c is not None:
            # Every such forest has precisely two components. Count the separating cuts.
            mask = sum(1<<i for i,v in enumerate(c) if v==c[0])
            counts[mask] += 1
    denominators = {}
    for i,j in combinations(range(n),2):
        forests = sum(v for cut,v in counts.items() if ((cut>>i)^(cut>>j))&1)
        denominators[i,j] = trees//gcd(trees,forests)
    (u,v),best = max(denominators.items(),key=lambda t:t[1])
    if best in (22233,39918):
        # The site's network definition requires every resistor on a simple s-t path.
        incident = [[] for _ in range(n)]
        for edge,(a,b) in enumerate(g):
            incident[a].append((b,edge))
            incident[b].append((a,edge))
        covered = set()
        def paths(at,visited,used):
            if at == v:
                covered.update(used)
                return
            for other,edge in incident[at]:
                if other not in visited:
                    paths(other,visited|{other},used+(edge,))
        paths(u,{u},())
        assert len(covered) == len(g)
    return int(m),w,trees,best,u,v


if __name__ == "__main__":
    counts, maxima, high = Counter(),Counter(),[]
    with ThreadPoolExecutor(5) as pool:
        for rows in pool.map(get_graphs,range(4,14)):
            for r in rows:
                if r.startswith("H "):
                    high.append(r)
                else:
                    _,m,t,c = r.split()
                    m,t,c = map(int,(m,t,c))
                    maxima[m] = max(maxima[m],t)
                    counts[m] += c
    print("m,count,max_trees", flush=True)
    for m in sorted(counts): print(m,counts[m],maxima[m],sep=",")
    print("edges,graph6,trees,max_denominator,terminal_a,terminal_b",flush=True)
    for value in high:
        print(*cross_high(value),sep=",",flush=True)
