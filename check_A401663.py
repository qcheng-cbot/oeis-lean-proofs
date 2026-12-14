"""Independent planar face walk for OEIS A401663. Standard Python 3 only.

Run python3 check_A401663.py [b401663.txt]. Optionally pass the original table
from https://oeis.org/A401663/b401663.txt to compare all 594 listed entries.
The planar check does not use the semicircle reduction or the counting formula.
"""

from collections import Counter
from pathlib import Path
import sys

SCALE = 10**20
LO = 314159265358979323846
HI = LO + 1  # strict bounds for pi * SCALE from Lean mathlib


def cyclic_order(tags):
    """Sort angles i + k*pi/2, asserting that the rational bounds certify the order."""
    def order(bound):
        raw = [2*i*SCALE + k*bound for i,k in tags]
        return [(v//(4*bound), j) for j,v in
                sorted(enumerate(raw),key=lambda x:x[1]%(4*bound))]
    a, b = order(LO), order(HI)
    # If the quotients and rankings agree, intermediate values use the
    # same integer quotients and satisfy the same linear inequalities.
    assert a == b
    return [j for _,j in a]


def faces(n, visit=None):
    # Half-edge 2*(n*i+j)+s lies on circle i. It starts at c_i+c_j
    # if i!=j, at the origin if i==j. s=0 is counterclockwise.
    # On circle i the direction to vertex j is j, except i+pi for the origin.
    rev = [0]*(2*n*n)
    for i in range(n):
        ids = cyclic_order([(j,2 if i==j else 0) for j in range(n)])
        prev = ids[-1]
        for j in ids:
            a = 2*(n*i+prev)
            b = 2*(n*i+j)+1
            rev[a] = b
            rev[b] = a
            prev = j
    # Permute outgoing half-edges clockwise at each vertex.
    # At c_i+c_j the two outgoing directions on circle i are j +/- pi/2.
    cw = [0]*(2*n*n)
    def rotate(edges):
        idx = cyclic_order([(j,k) for _,j,k in edges])
        for a,b in zip(idx,idx[-1:]+idx[:-1]):
            cw[edges[a][0]] = edges[b][0]
    rotate([(2*(n*i+i)+s,i,3-2*s) for i in range(n) for s in (0,1)])
    for i in range(n):
        for j in range(i):
            rotate([(2*(n*e+f)+s,f,1-2*s)
                    for e,f in ((i,j),(j,i)) for s in (0,1)])
    # Face on the left is preserved by reversing and then rotating
    # one position clockwise. One exterior face has n outer arcs.
    counts = Counter()
    seen = bytearray(2*n*n)
    for start in range(2*n*n):
        if seen[start]:
            continue
        length = 0
        cycle = [] if visit is not None else None
        cur = start
        while not seen[cur]:
            seen[cur] = 1
            length += 1
            if cycle is not None:
                cycle.append(cur)
            cur = cw[rev[cur]]
        assert cur == start
        counts[length] += 1
        if cycle is not None:
            visit(cycle)
    assert counts[n] >= 1
    counts[n] -= 1
    assert all(k in (2,3,4) or v==0 for k,v in counts.items())
    return counts[2],counts[3],counts[4]


def formula(n):
    h,l,p,q = 1,1,0,1
    while h+l < n:
        if (p+q)*HI < (h+l)*SCALE:
            h,p = h+l,p+q
        else:
            assert (p+q)*LO > (h+l)*SCALE
            l,q = h+l,p+q
    assert p*HI < h*SCALE and l*SCALE < q*LO
    assert h*q-l*p == 1 and max(h,l) <= n <= h+l
    d = h if p%2 == 0 else l if q%2 == 0 else 2*n-h-l
    if n < 5:
        d = 3
    return d,3*n-2*d,n*(n-5)//2+d


def main():
    table = []
    for n in range(2,201):
        found = faces(n)
        assert formula(n)==found,(n,formula(n),found)
        table.extend([x for x in found if x])
    print('Planar walks agree with the formula for n = 2..200.')
    if len(sys.argv)>1:
        lines = [s.partition('#')[0].strip() for s in Path(sys.argv[1]).read_text().splitlines()]
        data = [tuple(map(int,s.split())) for s in lines if s]
        assert data[:594] == list(enumerate(table,2))
        print('Published table agrees for all 594 entries in rows 2..200.')
    assert formula(332)[0] == 331 and formula(689)[0] == 335
    assert all(formula(n)[0]==333 for n in range(333,689))
    for n in (332,333,688,689):
        row = faces(n)
        assert row==formula(n)
        print('Direct planar count',n,row)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit("Run without Python's -O flag.")
    main()
