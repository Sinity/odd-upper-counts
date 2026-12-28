"""Exact permutation, composition and partition checks."""
if not __debug__: raise RuntimeError("Enable assertions")
from collections import Counter
from itertools import permutations, accumulate
from math import factorial, prod

def desc(w):
    return sum(1<<j for j in range(len(w)-1) if w[j]>w[j+1])

def asc(n,s):
    cuts=[0]+[j+1 for j in range(n-1) if s>>j&1]+[n]
    return tuple(sorted((b-a for a,b in zip(cuts,cuts[1:])),reverse=True))

def pre(p):
    return tuple(accumulate(p))

def trans(p):
    return tuple(sum(i>=j for i in p) for j in range(1,p[0]+1))

def le(a,b):
    return all(x<=y for x,y in zip(a,b)) and len(a)>=len(b)

def one(n,S,T):
    # S at least as large as T. Check the actual witness shape too.
    if S.bit_count()<T.bit_count():
        S,T=T,S
    alpha=asc(n,T)
    delta=asc(n,((1<<(n-1))-1)^S)
    a,b=len(alpha),len(delta)
    c=pre(trans(delta))
    if not le(pre(alpha),c):
        return False
    h=[0]+[min(n-a+i,c[i-1] if i<=len(c) else n) for i in range(1,a+1)]
    shape=tuple(y-x for x,y in zip(h,h[1:]))
    assert shape==tuple(sorted(shape,reverse=True)) and min(shape)>=1
    assert shape[0]==b and h[-1]==n and le(pre(alpha),pre(shape)) and le(pre(delta),pre(trans(shape)))
    return True

def parts(n,k):
    if n==0:
        yield ()
    for i in range(1,min(n,k)+1):
        for p in parts(n-i,i):
            yield (i,)+p

def weight(p):
    return factorial(len(p))//prod(factorial(i) for i in Counter(p).values())

def check(n,expected):
    ps=[(len(p),pre(p),pre(trans(p)),weight(p)) for p in parts(n,n)]
    assert sum(w for _,_,_,w in ps)==1<<(n-1)
    bad=0
    for i,(r,a,b,u) in enumerate(ps):
        for j in range(i+1):
            q,c,d,v=ps[j]
            if r+q>n:
                continue
            if not le(a,d):
                assert not le(c,b)
                bad+=u*v*(1 if i==j else 2)
    total=4**(n-1)
    got=total-2*bad
    assert got==expected,(n,got,expected)
    print(n,got,'normalized deficit',8*bad/(n*3**n),'predicted main',(8*n+4)/(9*n))
    if n<=8:
        direct=set()
        for w in permutations(range(n)):
            inv=[0]*n
            for j,x in enumerate(w):
                inv[x]=j
            direct.add((desc(w),desc(inv)))
        assert len(direct)==got
        h=1<<(n-1)
        for s in range(h):
            for t in range(h):
                assert one(n,s,t)==((s,t) in direct)
        # One-direction cut-run starts, each q taken with true composition multiplicity.
        starts=sum(sum(x>len(y) for x in asc(n,s)) for s in range(h)
                   for y in (asc(n,t) for t in range(h)))
        assert 36*starts==(2*n+1)*3**n-9

for n,v in enumerate((1,2,6,22,94,426,1938,8724,38724,169438,731390,3119052,13162228),1):
    check(n,v)
check(20,260283514168)
check(24,68863018625798)

