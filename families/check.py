"""Small exact checks for the top-down Boolean family sampler."""
if not __debug__: raise RuntimeError("Enable assertions")
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import comb

def pred(a,b):
    return a!=b and a&b==a

def upper(bits,domain):
    return {i for i in domain if sum(pred(i,j) for j in bits)%2==0}

def subsets(domain):
    for j in range(len(domain)+1):
        for s in combinations(domain,j):
            yield set(s)

def dp(n):
    cnt=Counter()
    for w in permutations(range(n)):
        cnt[sum(1<<j for j in range(n-1) if w[j]>w[j+1])]+=1
    return sum(x%2 for x in cnt.values())

rho=[None]
for k in range(1,5):
    q=(1<<k)-1
    p=set(range(1,q))
    mult=0
    sig=0
    for u in subsets(p):
        a=upper(u,p)
        if u<=a:
            weight=1<<(len(p)-len(a))
            mult+=weight
            sig+=weight*(-1)**len(u)
    assert mult==1<<len(p)
    rho.append(Fraction(1+Fraction(sig,mult),2))
    if k<=3:
        for n in range(1,9):
            if n.bit_count()==k:
                assert dp(n)==rho[k]*2**(n-1)
    assert rho[k]==[None,1,Fraction(1,2),Fraction(1,2),Fraction(29,64)][k]
    domain=set(range(q))  # strict subsets including empty
    valid={}
    for u in subsets(domain):
        a=upper(u,domain)
        if u<=a:
            valid[frozenset(u)]=1<<(q-len(a))
    got=Counter()
    avals=Counter()
    choices=0
    size=0
    for coins in subsets(domain):
        family=set()
        for v in range(q-1,-1,-1):
            # cover recursion on complements, evaluated with the raw coin bits
            if (1+sum(pred(v,x) for x in family))%2:
                choices+=1
                avals[v]+=1
                if v in coins:
                    family.add(v)
        size+=len(family)
        got[frozenset(family)]+=1
    assert valid==got and choices==2*size
    for v in domain:
        assert avals[v]==(1<<q)*rho[k-v.bit_count()]
    assert choices==(1<<q)*sum(comb(k,j)*rho[j] for j in range(1,k+1))
    print(k,'rho',rho[k],'families including {top}',len(valid)+1,
          'E available | skip',Fraction(choices,1<<q),'E size | skip',Fraction(size,1<<q))
