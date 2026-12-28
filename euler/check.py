"""Small direct counts using faces. Masks include the empty vertex set."""
if not __debug__: raise RuntimeError("Enable assertions")
import hashlib
from itertools import combinations
from math import prod
from pathlib import Path
import sys


def powerset(xs):
    xs = sorted(xs)
    for i in range(len(xs)+1):
        for s in combinations(xs, i):
            yield frozenset(s)


def signed(facets):
    faces = {sum(1 << v for v in f) for facet in facets for f in powerset(facet) if f}
    vertices = set().union(*facets)
    assert vertices == set(range(len(vertices)))
    n = len(vertices)
    assert n <= 16
    return sum((-1)**sum((S & f) == f for f in faces) for S in range(1 << n))


def cover(facets):
    n = len(set().union(*facets))
    faces = {sum(1 << v for v in f) for facet in facets for f in powerset(facet) if len(f) >= 2}
    counts = [1]+[0]*((1 << n)-1)
    for f in faces:
        old = counts.copy()
        for u,w in enumerate(old):
            counts[u|f] -= 2*w
    return (-1)**n * counts[-1]


def triangles(n, edges, r=1):
    return [set(e) | set(range(n+r*j,n+r*j+r)) for j,e in enumerate(edges)] + [
        {v} for v in range(n) if all(v not in e for e in edges)]


def graph(n, edges):
    deg = [sum(v in e for e in edges) for v in range(n)]
    return ((-1)**((n-len(edges))%2) * 2**len(edges) *
            sum((-1)**sum(deg[v]+1 for v in T) for T in powerset(range(n))
                if all(not T.issuperset(e) for e in edges)))


def incidence(facets):
    def at(v, parent):
        a,b = 1,1
        for i,F in enumerate(facets):
            if i == parent or v not in F: continue
            ch = [at(u, i) for u in F-{v}]
            R,T = prod(x for x,y in ch),prod(x+y for x,y in ch)
            a *= 2*R-T
            b *= T
        return a,b
    A,B = at(0,None)
    return A-B


def intersections(facets):
    def at(i, parent):
        f = facets[i]
        r = sum(sum(v in g for g in facets) == 1 for v in f)
        R,T = 1,1
        for j,g in enumerate(facets):
            if j in (i, parent) or not f & g: continue
            a,b = at(j,i)
            R *= a
            T *= a + (1-2**len(f & g))*b
        return 2*R-2**r*T, -2**r*T
    return at(0,None)[0]


def run():
    print(sys.version,hashlib.sha256(Path(__file__).read_bytes()).hexdigest())
    count = 0
    for n in range(1,5):
        for E in powerset(combinations(range(n),2)):
            f = triangles(n,E)
            assert signed(f) == graph(n,E) == cover(f), f
            count += 1
            if E and set().union(*E) == set(range(n)):
                thick = signed(triangles(n,E,2))
                assert (thick & -thick) == 1 << len(E)
    print("all labeled graphs through four vertices", count)
    for m in range(1,8):
        path = triangles(m+1, [(i,i+1) for i in range(m)])
        w = signed(path)
        assert w == incidence(path) == intersections(path)
        assert w == (-6,-12,0)[(m-1)%3] * (-8)**((m-1)//3)
        if m >= 3:
            cycle = triangles(m, [(i,(i+1)%m) for i in range(m)])
            assert signed(cycle) == 2**m * (2,1,-1,-2,-1,1)[m%6]
    print("paths 1..7 and cycles 3..7")
    for f in [[{0}], [{0,1,2},{1,3,4},{2,5,6},{0,7,8}],
              [{0,1,2},{0,3,4},{0,5,6},{4,7,8,9},{4,10,11}]]:
        assert signed(f) == incidence(f) == cover(f)
    for f in [[{0,1,2},{1,2,3},{3,4,5}], [{0,1,2,3,4,5},{0,1,6},{2,3,7},{4,5,8,9}]]:
        assert signed(f) == intersections(f) == cover(f)
    print("five branching or degenerate trees")
    # Transfer calculation from (3) on subdivided graphs, without face enumeration.
    for n,E in [(2,[(0,1)]),(3,[(0,1),(1,2)]),(3,[(0,1),(1,2),(0,2)]),
                (4,[(0,1),(1,2),(2,3),(3,0),(0,2)])]:
        for s in range(1,5):
            H=[]
            k=n
            for u,v in E:
                path = [u] + list(range(k,k+s-1)) + [v]
                H.extend(zip(path,path[1:]))
                k += s-1
            if k > 15: continue
            w=graph(k,H)
            assert (w==0) == ((n+len(E))%2==1 if s==3 else graph(n,E)==0)
    print("subdivision comparisons OK")


if __name__ == "__main__":
    run()
