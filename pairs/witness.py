"""Construct an actual permutation by greedy column filling and inverse RSK."""
from itertools import permutations

def desc(w):
    return sum(1<<j for j in range(len(w)-1) if w[j]>w[j+1])

def inverse(w):
    result = [0]*len(w)
    for i, x in enumerate(w,1):
        result[x-1] = i
    return result

def runs(n, mask):
    cuts = [0] + [j+1 for j in range(n-1) if mask>>j&1] + [n]
    return [b-a for a,b in zip(cuts,cuts[1:])]

def transpose(rows):
    return [[row[j] for row in rows if j<len(row)] for j in range(len(rows[0]))]

def tableau(shape, content):
    columns = [[] for _ in range(shape[0])]
    left = [sum(w>j for w in shape) for j in range(shape[0])]
    for i, c in enumerate(content):
        # If a chosen column is missing from some realization, trade it
        # for a used column with smaller or equal residual capacity using
        # a later row that hits the former and misses the latter.
        for j in sorted(range(len(left)), key=left.__getitem__, reverse=True)[:c]:
            assert left[j]>0
            columns[j].append(i)
            left[j] -= 1
    assert not any(left)
    rows = [sorted(col[i] for col in columns if len(col)>i) for i in range(len(shape))]
    cells = sorted((value,j,i) for i,row in enumerate(rows) for j,value in enumerate(row))
    for label,(_,j,i) in enumerate(cells,1):
        rows[i][j] = label
    return rows

def uninsert(P,Q):
    result = []
    for _,i in sorted(((x,i) for i,row in enumerate(Q) for x in row), reverse=True):
        x = P[i].pop()
        for row in reversed(P[:i]):
            j = max(j for j,t in enumerate(row) if t<x)
            x,row[j] = row[j],x
        result.append(x)
    return list(reversed(result))

def witness(n,s,t):
    if s.bit_count()<t.bit_count():
        w = witness(n,t,s)
        return inverse(w) if w else None
    alpha = runs(n,t)
    delta = runs(n,((1<<(n-1))-1)^s)
    a = len(alpha)
    L = [min(n-a+j,sum(min(j,d) for d in delta)) for j in range(a+1)]
    if any(sum(sorted(alpha,reverse=True)[:j])>L[j] for j in range(1,a+1)):
        return None
    shape = [y-x for x,y in zip(L,L[1:])]
    dual = [sum(w>j for w in shape) for j in range(shape[0])]
    P = tableau(shape, alpha)
    Q = transpose(tableau(dual,delta))
    return uninsert(P,Q)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions")
    for n in range(1,9):
        true = {(desc(w),desc(inverse(w))) for w in permutations(range(1,n+1))}
        for s in range(1<<(n-1)):
            for t in range(1<<(n-1)):
                w = witness(n,s,t)
                assert (w is not None)==((s,t) in true)
                if w:
                    assert sorted(w)==list(range(1,n+1))
                    assert (desc(w),desc(inverse(w)))==(s,t)
        print(n,len(true),'realized pairs verified')
