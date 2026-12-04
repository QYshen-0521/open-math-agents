from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import gcd

V = range(7)
pairs = list(combinations(V, 2))
patterns = set()
for P in combinations_with_replacement(pairs, 3):
    def columns(Q):
        return tuple(sorted(sum(1 << i for i in range(3) if v in Q[i])
                            for v in V))
    patterns.add(min(columns(Q) for Q in permutations(P)))

def complete(deg, i=0, edges=()):
    if i == 7:
        yield edges
        return
    js = [j for j in range(i+1, 7) if deg[j]]
    for ns in combinations(js, deg[i]):
        d = deg.copy()
        for j in ns:
            d[j] -= 1
        if all(d[j] <= 5-i for j in range(i+1, 7)):
            yield from complete(d, i+1, edges + tuple((i,j) for j in ns))

def det(M):
    a = [r[:] for r in M]
    n = len(a)
    sign = last = 1
    for k in range(n-1):
        p = next((p for p in range(k,n) if a[p][k]), None)
        if p is None:
            return 0
        if p != k:
            a[k], a[p] = a[p], a[k]
            sign = -sign
        q = a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j] = (q*a[i][j] - a[i][k]*a[k][j]) // last
        last = q
    return sign*a[-1][-1]

counts, peak, exceptions = Counter(), Counter(), Counter()
for C in sorted(patterns):
    c = [m.bit_count() for m in C]
    forced = 1 + sum(k*(k-1)//2 for k in c)
    if forced > 4:
        continue
    P = [tuple(v for v in V if C[v] & (1<<i)) for i in range(3)]
    for E in complete([4-k for k in c]):
        h = set(E)
        t = forced + sum(p in h for p in P)
        if t > 4:
            continue
        t += sum((a,b) in h and (a,d) in h and (b,d) in h
                 for a,b,d in combinations(V,3))
        if t > 4:
            continue
        # Seven outside vertices are 0..6; ground triangle vertex 9.
        L = [[4*int(i == j) for j in range(9)] for i in range(9)]
        for a,b in (*E, (7,8), *((v,7+i) for i in range(2) for v in P[i])):
            L[a][b] = L[b][a] = -1
        T = det(L)
        counts[t] += 1
        peak[t] = max(peak[t], T)
        if T > 39918:
            g = T
            for i in range(9):
                for j in range(i+1):
                    g = gcd(g, det([r[:j]+r[j+1:] for k,r in enumerate(L)
                                    if k != i]))
                    if g == 1:
                        break
                if g == 1:
                    break
            exceptions[t,C,T,T//g] += 1

print("triangles, completions (not isomorphism classes), peak T")
for t in sorted(counts):
    print(t, counts[t], peak[t])
print("above cutoff: (triangles, incidence columns, T, inverse denominator), count")
for key,n in sorted(exceptions.items()):
    print(key,n)
print("violations of stronger cutoff:", sum(n for k,n in exceptions.items()
                                            if k[-1] > 39918))
