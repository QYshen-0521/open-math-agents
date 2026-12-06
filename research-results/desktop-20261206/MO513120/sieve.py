"""Enumerate wild losses in the prime-divisor game.

Philip Weiss (MO 513120) gives the odd winner test.
Use the nonsmooth ancestor observation in @masmt555's PR #112752.
This is a numerical search, not a formal proof.
"""
import heapq, sys, math
from functools import lru_cache
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'pylib'))
from sympy import factorint, isprime

def enumerate_losses(top, verify=False):
    wild = set()
    odd_win = {}
    q,added=[],set()
    def offer(x):
        if x<=top and x not in added:
            added.add(x)
            heapq.heappush(q,x)
    def regular(x):
        return x&(x-1)==0 or isprime(x//2) or (x%4==0 and isprime(x//4))
    a=2
    while a<=top:
        b=a
        while b<=top:
            c=b
            while c<=top:
                offer(c)
                c*=5
            b*=3
        a*=2

    @lru_cache(maxsize=80000)
    def loss(x):
        if x<2:return True
        if x%2:
            if isprime(x) or x in odd_win:return False
            for s in (3,5):
                if x%s==0 and isprime(p:=x//s) and loss(x-p):return False
            return True
        if x&(x-1)==0:return not loss(x-2)
        if isprime(x//2):return not loss(x-2)
        if x%4==0 and isprime(x//4):return not(loss(x-2) or loss(x-x//4))
        return x in wild

    while q:
        x=heapq.heappop(q)
        if regular(x):continue
        fs=tuple(int(i) for i in factorint(x) if i>2)
        if len(fs)>=3 and all(any(29*x<=35*w and (w==(p-1)*s or 58*x<=63*w)
              and nf<=2 for w,s,nf in odd_win.get(x-p,[])) for p in fs if p>=7):
            print("R2.H2 counterexample",x,fs,{p:odd_win.get(x-p) for p in fs},flush=True)
        if any(loss(x-i) for i in fs) or loss(x-2):continue
        wild.add(x)
        if len(fs)>=3:print("ROOT counterexample",x,fs,flush=True)
        for s in fs:
            y=x+s
            odd_win.setdefault(y,[]).append((x,s,len(fs)))
            for p in factorint(y):offer(y+int(p))
    if verify:
        direct=[True,True]
        for i in range(2,min(50000,top)+1):
            direct.append(not any(direct[i-p] for p in factorint(i)))
            assert direct[i] == loss(i), i
        if top>=2**29:assert sum(x<=2**29 for x in wild)==114
    print(top,'candidates',len(added),'wild',len(wild),flush=True)
    return wild
if __name__=='__main__':
    limit=int(sys.argv[1])
    for x in sorted(enumerate_losses(limit,True)):
        print(x,factorint(x))
