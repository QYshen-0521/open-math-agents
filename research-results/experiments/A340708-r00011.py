from itertools import combinations
from math import exp, gcd
from random import Random
from time import monotonic

rng = Random(340708)

def det(a):
    a = [r[:] for r in a]
    sign = prev = 1
    for i in range(len(a)-1):
        if not a[i][i]:
            j = next((j for j in range(i+1,len(a)) if a[j][i]), None)
            if j is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign = -sign
        p = a[i][i]
        for j in range(i+1,len(a)):
            b = a[j][i]
            for k in range(i+1,len(a)):
                a[j][k] = (a[j][k]*p - b*a[i][k])//prev
        prev = p
    return sign*a[-1][-1]

def lap(v,E):
    L = [[0]*v for _ in range(v)]
    for i,j in E:
        L[i][i] += 1
        L[j][j] += 1
        L[i][j] -= 1
        L[j][i] -= 1
    return L

def minor(L, deleted):
    return [[x for j,x in enumerate(row) if j not in deleted]
            for i,row in enumerate(L) if i not in deleted]

def paths(v,E,s,t):
    adj = [[] for _ in range(v)]
    for k,(i,j) in enumerate(E):
        adj[i].append((j,k))
        adj[j].append((i,k))
    pool = []
    def walk(w,p):
        if w[-1] == t:
            pool.append((set(p),w))
            return
        for j,k in adj[w[-1]]:
            if j not in w:
                walk(w+[j],p+[k])
    walk([s],[])
    left = set(range(len(E)))
    cover = []
    while left:
        if not pool:
            return None
        used,w = max(pool,key=lambda q:len(q[0]&left))
        if not used&left:
            return None
        cover.append(w)
        left -= used
    return cover

def certificate(v,E,D,lower):
    L = lap(v,E)
    # The two-deletion principal minor is the Cramer numerator at s.
    for s,t in combinations(range(v),2):
        N = det(minor(L,{s,t}))
        d = D//gcd(N,D)
        if d <= lower:
            continue
        cover = paths(v,E,s,t)
        if cover is None:
            continue
        V = [i for i in range(v) if i != t]
        A = minor(L,{t})
        z = [0]*v
        for k,j in enumerate(V):
            B = [r[:] for r in A]
            for h,i in enumerate(V):
                B[h][k] = int(i==s)
            z[j] = det(B)
        assert z[s]==N
        assert all(sum(a*b for a,b in zip(row,z)) ==
                   D*((i==s)-(i==t)) for i,row in enumerate(L))
        yield d,dict(edges=E,s=s,t=t,D=D,z=z,paths=cover)
        lower = d

def search(m,target,seconds):
    end = monotonic()+seconds
    best = record = 0
    witness = None
    restarts = 0
    trials = 0
    while monotonic()<end and best<target:
        v = (10,11,12,11,10,12)[restarts%6]
        restarts += 1
        U = list(combinations(range(v),2))
        E = set(rng.sample(U,m))
        D = det(minor(lap(v,E),{v-1}))
        for it in range(1300):
            if monotonic()>=end:
                break
            a = rng.choice(sorted(E))
            if rng.random()<0.65:
                x = rng.choice(a)
                y = rng.randrange(v)
                if x==y:
                    continue
                b = tuple(sorted((x,y)))
            else:
                b = rng.choice(U)
            if b in E:
                continue
            F = (E-{a})|{b}
            H = det(minor(lap(v,F),{v-1}))
            trials += 1
            if H>best and (H>=record or H%target==0):
                record = max(record,H)
                for best,witness in certificate(v,sorted(F),H,best):
                    if best>=target:
                        break
                if best>=target:
                    break
            temp = 30+1000*(1-it/1300)**2
            if H>=D or rng.random()<exp((H-D)/temp):
                E,D = F,H
    print("m, trials, highest tree count, certified denominator:",
          m,trials,record,best,flush=True)
    print(witness,flush=True)

search(19,22233,24)
search(20,39918,24)
