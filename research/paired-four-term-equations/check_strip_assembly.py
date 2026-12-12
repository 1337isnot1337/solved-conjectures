"""Check all matrix entries and both insertions in the strip certificates."""

from fractions import Fraction as F
from math import isqrt, lcm
from pathlib import Path
from runpy import run_path

root = Path(__file__).parent
strip = run_path(str(root/"check_strips.py"))
require = strip["require"]
extract = strip["extract"]
difference = run_path(str(root/"check_assembly.py"))["difference"]


def compare(M, l, u, v, args, scale):
    a, b, c, d, k, g, delta = args
    L = u+v
    t = l*L+u
    size = t+2*(L+1)
    C = [[0]*size for _ in range(size)]

    def add(rows, weight):
        amp = weight*scale
        require(amp == int(amp))
        for row in rows:
            for i, x in row.items():
                for j, y in row.items():
                    C[i][j] += int(amp)*x*y

    Z = [{i:1} for i in range(t)]
    add(difference(Z,L), 1)
    add(Z, -a)
    first = difference(Z,1)
    add(first, b/4)
    add(difference(first,1), g/16)
    for side in range(2):
        ends = Z[:L] if not side else Z[t-L:]
        base = t+side*(L+1)
        W = [{base+i:1} for i in range(L+1)]
        steps = difference(W,1)[1:-1]
        add(ends, -c)
        add(W, 4/d)
        add(steps, k/d)
        add([W[0], W[-1]], delta)
        for x, y in zip(ends, steps, strict=True):
            for i in x:
                for j, vj in y.items():
                    C[i][j] -= scale*vj
                    C[j][i] -= scale*vj
    require(C == M)


def insert(l, u, v, args, scale, M, cols, second):
    h = 2 if args[5] else 1
    pos = (5 if l == 6 else 4)+h+(u if second else 0)
    A, new = strip["assemble"](l, u+(not second)*h, v+second*h, *args, scale)
    mid = sum(new[pos:pos+h], [])
    start = sum(new[:pos], [])
    end = sum(new[pos+h:], [])
    ids = start+end
    left = sum(cols[pos-h:pos], [])
    right = sum(cols[pos:pos+h], [])
    w = len(left)
    require(extract(A, mid, mid) == extract(M, left, left))
    require(extract(A, start[-w:], mid) == extract(M, left, right))
    require(extract(A, mid, end[:w]) == extract(M, left, right))
    require(not any(A[i][j] for i in mid for j in start[:-w]+end[w:]))
    before = sum(cols, [])
    old = extract(M, before, before)
    k = len(start)
    for i in range(k-w,k):
        for j in range(k,k+w):
            old[i][j] = old[j][i] = 0
    require(extract(A, ids, ids) == old)


def run():
    count = 0
    for l, data in strip["DATA"].items():
        _, a, b, g, c, d, k = [F(x, 10**6) for x in data]
        z = (4/d)**2+4*(4/d)*(1/c+k/d)
        delta = (F(isqrt(int(10**12*z)), 10**6)-4/d)/2
        scale = (10**12)*lcm(*(v.denominator for v in (a, b/4, g/16, c, 1/d, k/d, delta)))
        args = (a,b,c,d,k,g,delta)
        sizes = (15,16) if l == 6 else (11,)
        for u in sizes:
            for v in sizes:
                M, cols = strip["assemble"](l, u, v, *args, scale)
                compare(M, l, u, v, args, scale)
                for second in (False, True):
                    insert(l, u, v, args, scale, M, cols, second)
                count += 1
    require(count == 14)
    print(count, "matrix expansions and", 2*count, "insertions passed.")


if __name__ == "__main__":
    run()
