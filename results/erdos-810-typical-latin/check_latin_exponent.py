"""Small exact checks of pattern counts in the exponent and finite optimization proofs."""

from collections import Counter
from itertools import combinations, product


def patterns(a, b, c):
    for x, u, y, v, z, w, t in product(
        range(a), range(a), range(b), range(b), range(c), range(c), range(c)
    ):
        triples = (x,y,z), (u,v,z), (x,v,w), (u,y,t)
        yield triples, x != u and y != v and len({z, w, t}) == 3


def all_templates(a, b, c):
    cells = list(product(range(a), range(b), range(c)))
    bit = {v: 1 << i for i, v in enumerate(cells)}
    counts = [0] * (1 << len(cells))
    edges = Counter()
    for triples, good in patterns(a, b, c):
        mask = sum(bit[v] for v in set(triples))
        counts[mask] += 1
        if good:
            edges[mask] += 1
    assert edges and set(edges.values()) == {2}
    for power in bit.values():
        for i in range(len(counts)):
            if power & i:
                counts[i] += counts[i-power]
    total = a*a*b*b*c**3
    # Independent count by averaging the two free symbol coordinates first.
    for mask, h in enumerate(counts):
        labels = {(x, y): {z for z in range(c) if bit[x,y,z] & mask}
                  for x, y in product(range(a), range(b))}
        other = sum(len(labels[x,y] & labels[u,v])
                    * len(labels[x,v]) * len(labels[u,y])
                    for x,u,y,v in product(range(a),range(a),range(b),range(b)))
        assert h == other
        # Keep pairs with symbol density >= q/2. Count the two
        # diagonals using one independent label per opposite pair.
        m = mask.bit_count()
        trimmed = {xy: z if 2*len(z)*a*b >= m else set()
                   for xy, z in labels.items()}
        assert 2*sum(map(len, trimmed.values())) >= m
        intercalates = sum(len(trimmed[x,y] & trimmed[u,v])
                           * len(trimmed[x,v] & trimmed[u,y])
                           for x,u,y,v in product(range(a),range(a),range(b),range(b)))
        assert intercalates * m <= 2*h*a*b
        assert h * len(cells)**6 >= total * mask.bit_count()**6
        actual = sum(1 for e in edges if e & mask == e)
        # Asymmetric version of the five coincidence terms.
        omitted = mask.bit_count() * (b*c*c + a*c*c + 3*a*b*c)
        assert 0 <= h-2*actual <= omitted
    print(f"{a} x {b} x {c}: {len(counts)} templates, {len(edges)} distinct edges")


def codegrees(n):
    edges = Counter(frozenset(triples) for triples, good in patterns(n,n,n) if good)
    assert edges and set(edges.values()) == {2}
    assert len(edges)*2 == (n*(n-1))**3 * (n-2)
    degree = []
    for j in (2, 3, 4):
        counts = Counter(s for e in edges for s in combinations(sorted(e), j))
        degree.append(max(counts.values()))
    assert all(x <= y for x,y in zip(degree, (12*n*n, 24*n, 1)))
    print(f"n={n}: {len(edges)} distinct edges, maximum degrees {degree}")


def check_power():
    # Cyclic template with A={0,1} in Z/3. Its product has 36 triples.
    base = {(i,(i+j) % 3,j) for i in range(3) for j in (0, 1)}
    pair = {tuple(3*x+y for x,y in zip(u,v)) for u,v in product(base,repeat=2)}

    def count(template):
        mult = Counter((x,y) for x,y,_ in template)
        return sum(mult[x,v] * mult[u,y]
                   for (x,y,z),(u,v,w) in product(template,repeat=2) if z == w)

    assert len(pair) == len(base)**2 and count(pair) == count(base)**2 == 36
    print("Twofold cyclic product: 36 triples and 36 ordered pattern maps")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    all_templates(2, 2, 3)
    all_templates(2, 2, 4)
    for n in (3, 4, 5):
        codegrees(n)
    check_power()
