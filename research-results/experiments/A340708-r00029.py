from itertools import combinations, permutations, product
from math import comb, gcd
from collections import Counter

def parts(n):
    pairs = list(combinations(range(n), 2))
    pos = {p:i for i,p in enumerate(pairs)}
    perms = list(permutations(range(n)))
    seen, out = set(), []
    for mask in range(1 << len(pairs)):
        if mask in seen:
            continue
        es = [p for i,p in enumerate(pairs) if mask >> i & 1]
        orbit, aut = set(), []
        for p in perms:
            z = sum(1 << pos[tuple(sorted((p[i],p[j])))] for i,j in es)
            orbit.add(z)
            if z == mask:
                aut.append(p)
        seen.update(orbit)
        out.append((es,aut,len(orbit)))
    return out

def fillings(deg, cap, rows=()):
    if not deg:
        if not any(cap):
            yield rows
        return
    for js in combinations([j for j,c in enumerate(cap) if c],deg[0]):
        nxt = tuple(c-(j in js) for j,c in enumerate(cap))
        if max(nxt) <= len(deg)-1:
            yield from fillings(deg[1:],nxt,rows+(sum(1<<j for j in js),))

def minor(L, removed):
    ids = [i for i in range(10) if i not in removed]
    a = [[L[i][j] for j in ids] for i in ids]
    prev = 1
    # Principal Laplacian submatrices are PSD: a zero
    # elimination pivot implies singularity, no row swap needed.
    for k in range(len(a)-1):
        pivot = a[k][k]
        if not pivot:
            return 0
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                a[i][j] = (pivot*a[i][j]-a[i][k]*a[k][j])//prev
        prev = pivot
    return a[-1][-1]

cut = {19:22233,20:39918}
tail = {m:Counter() for m in cut}
total = Counter()
peak = Counter()
ij = list(combinations(range(10),2))

def record(m,T,ds,mass):
    best = max(ds)
    peak[m] = max(peak[m],best)
    if T >= cut[m]:
        tail[m][T,best] += mass

def inspect(edges,mass):
    L = [[0]*10 for _ in range(10)]
    for i,j in edges:
        L[i][i] += 1
        L[j][j] += 1
        L[i][j] -= 1
        L[j][i] -= 1
    T = minor(L,{9})
    if not T:
        return
    total[20] += mass
    total[19] += 20*mass  # connected even-degree graphs have no bridge
    F = [[0]*10 for _ in range(10)]
    for i,j in ij:
        F[i][j] = F[j][i] = minor(L,{i,j})
    record(20,T,[T//gcd(T,F[i][j]) for i,j in ij],mass)
    for x,y in edges:
        U = T-F[x][y]
        assert U > 0
        ds = []
        for i,j in ij:
            h = F[i][y]+F[j][x]-F[i][x]-F[j][y]
            assert h%2 == 0
            v,r = divmod(U*F[i][j]+(h//2)**2,T)
            assert not r
            ds.append(U//gcd(U,v))
        record(19,U,ds,mass)

# Root 9, neighbours 0..3, non-neighbours 4..8.
Bs = parts(5)
for A,ga,wa in parts(4):
    da = tuple(3-sum(i in e for e in A) for i in range(4))
    for B,gb,wb in Bs:
        db = tuple(4-sum(i in e for e in B) for i in range(5))
        if sum(da) != sum(db):
            continue
        maps = [[sum(1<<p[j] for j in range(5) if z>>j&1)
                 for z in range(32)] for p in gb]
        seen = set()
        for rows in fillings(da,db):
            if rows in seen:
                continue
            orbit = {tuple(mp[rows[i]] for i in p) for mp,p in product(maps,ga)}
            seen.update(orbit)
            edges = ([(9,i) for i in range(4)] + A +
                     [(4+i,4+j) for i,j in B] +
                     [(i,4+j) for i,z in enumerate(rows)
                      for j in range(5) if z>>j&1])
            inspect(edges,comb(9,4)*wa*wb*len(orbit))

for m in (19,20):
    print(m,"connected labelled graphs",total[m],"peak denominator",peak[m])
    print("(tree count, largest reduced denominator): labelled multiplicity",
          sorted(tail[m].items()))
