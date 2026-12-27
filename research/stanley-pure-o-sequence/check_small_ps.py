"""Check the 12-vertex PS example in exact arithmetic. Python 3.10+."""
from itertools import combinations
from math import comb

def require(ok, where):
    if not ok:
        raise ValueError(where)

def compositions(n):
    for i in range(n + 1):
        for j in range(n + 1 - i):
            yield (i, j, n - i - j)

def profile():
    a = {0, 1, 2}
    b, y, z = {3}, {4}, {5}
    f, e, g = {6, 7, 8}, {9}, {10, 11}
    sphere = (set(), (a, b | y | e, z | f | g))
    first = (a, (z | f, y | e | g))
    second = (a | b, (e | f | g,))
    rows = (sphere, first, second)
    for i, (core, blocks) in enumerate(rows):
        require(len(core) + sum(len(c)-1 for c in blocks) == 9, (i, 'rank'))
        require(len(set.union(core, *blocks)) == len(core) + sum(map(len,blocks)), (i, 'overlap'))
    fcount = [0] * 10
    for size in range(13):
        for subset in combinations(range(12), size):
            face = set(subset)
            old = False
            for i, (core, blocks) in enumerate(rows):
                inside = face <= set.union(core, *blocks) and all(not c <= face for c in blocks)
                if inside and i:
                    require(old == (not core <= face), (i, subset))
                old = old or inside
            if old:
                fcount[size] += 1
    h = tuple(sum((-1)**(j-i) * comb(9-i,j-i) * fcount[i] for i in range(j+1)) for j in range(10))
    print('Face counts', fcount, 'h-vector', h)
    require(h == (1,3,6,9,12,13,13,10,6,3), h)
    return h

def exhaustive(h):
    boxes = []
    for top in compositions(9):
        layer = [0]*10
        for d in range(10):
            for i, cell in enumerate(compositions(d)):
                if all(u <= v for u,v in zip(cell,top)):
                    layer[d] |= 1 << i
        boxes.append(layer)
    count = [0]*11
    order = (8,7,6,5,4,3,2,1,0,9)
    for a,b,c in combinations(boxes, 3):
        count[0] += 1
        for i,d in enumerate(order,1):
            if (a[d] | b[d] | c[d]).bit_count() != h[d]:
                break
            count[i] += 1
        else:
            raise ValueError('Pure realization found')
    print('Degrees tested', order, 'successive survivors', count)
    require(count[0] == comb(55,3) and count[-1] == 0, count)

if __name__ == '__main__':
    exhaustive(profile())
