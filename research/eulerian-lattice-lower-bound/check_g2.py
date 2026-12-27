"""Check the Eulerian lattices with negative g_2. Python 3.10+, no other packages."""
from collections import Counter
from itertools import combinations

if not __debug__:
    raise SystemExit("Run this program without -O. It relies on assertions.")


def simplicial_faces(facets):
    """Faces of a simplicial complex, listed by rank 0..4."""
    return [sorted({c for f in facets for c in combinations(sorted(f), k)}) for k in range(5)]


def torus_example():
    torus = [tuple((i + a) % 7 for a in s) for i in range(7) for s in ((0, 1, 3), (0, 2, 3))]
    facets = [t + (apex,) for t in torus for apex in (7, 8)]
    n = 9
    for apex in (7, 8):
        block = (apex, n, n + 1, n + 2, n + 3)
        n += 4
        facets += list(combinations(block, 4))
    return [tuple(sorted(f)) for f in facets]


def design(q):
    """The quadruples {a,b,c,d} on the projective line over F_q whose cross-ratio t has t^2-t+1=0."""
    roots = [t for t in range(q) if (t * t - t + 1) % q == 0]
    assert len(roots) == 2
    hom = lambda z: (1, 0) if z == q else (z, 1)
    det = lambda u, v: (u[0] * v[1] - u[1] * v[0]) % q
    blocks = set()
    for trio in combinations(range(q + 1), 3):
        a, b, c = map(hom, trio)
        for t in roots:
            r, s = det(c, a), t * det(c, b)
            x, y = (r * b[1] - s * a[1]) % q, (s * a[0] - r * b[0]) % q
            d = q if x == 0 else -y * pow(x, -1, q) % q
            blocks.add(tuple(sorted(trio + (d,))))
    return blocks


def design_example(q):
    facets = [tuple(b) for b in design(q)]
    cover = Counter(c for f in facets for c in combinations(f, 3))
    assert len(cover) == (q + 1) * q * (q - 1) // 6 and set(cover.values()) == {2}
    copies, rest = divmod(q * (q - 1) - 6 * q + 12, 12)
    assert rest == 0
    n = q + 1
    for v in range(q + 1):
        for _ in range(copies):
            facets += list(combinations((v, n, n + 1, n + 2, n + 3), 4))
            n += 4
    return facets, copies


def check_complex(facets):
    """Local conditions that make the face poset, with a top added, a connected Eulerian lattice."""
    facets = [tuple(sorted(f)) for f in facets]
    assert len(set(facets)) == len(facets) and all(len(set(f)) == 4 for f in facets)
    faces = simplicial_faces(facets)
    up = Counter()
    for k in range(1, 5):
        for f in faces[k]:
            for j in range(k + 1):
                for c in combinations(f, j):
                    up[c] += (-1) ** k
    # sum of (-1)^rank over [x, top] with rank(top)=5 must vanish for every face x
    for k in range(5):
        for x in faces[k]:
            above = up[x] + (1 if k == 0 else 0)
            assert above == 1, x  # the top element contributes -1
    f = [len(s) for s in faces[1:]]
    vertices = [v for (v,) in faces[1]]
    parent = {v: v for v in vertices}
    def find(v):
        while parent[v] != v:
            parent[v] = parent[parent[v]]
            v = parent[v]
        return v
    for g in facets:
        for v in g[1:]:
            parent[find(v)] = find(g[0])
    assert len({find(v) for v in vertices}) == 1
    return f


def toric_g(rank, below, order):
    """Stanley's g-polynomials of all lower intervals [0, x]; returns the one of the last element."""
    g = {}
    for x in order:
        r = rank[x]
        if r == 0:
            g[x] = [1]
            continue
        f = [0] * r
        for y in below[x]:
            power = [1]
            for _ in range(r - 1 - rank[y]):
                power = [(power[i] if i < len(power) else 0) * -1 + (power[i - 1] if i else 0) for i in range(len(power) + 1)]
            for i, a in enumerate(g[y]):
                for j, b in enumerate(power):
                    f[i + j] += a * b
        assert f == f[::-1]  # the generalized Dehn-Sommerville equations
        g[x] = [f[i] - (f[i - 1] if i else 0) for i in range((r - 1) // 2 + 1)]
    return g[order[-1]]


def lattice_with_pyramids(facets, times):
    """The face lattice, multiplied `times` times by the lattice with two elements, as sets of points."""
    faces = [frozenset(c) for level in simplicial_faces(facets) for c in level]
    points = frozenset(v for f in faces for v in f)
    elements = {f: len(f) for f in faces}
    elements[points] = 5
    for i in range(times):
        elements = {**elements, **{x | {("apex", i)}: r + 1 for x, r in elements.items()}}
    order = sorted(elements, key=lambda x: elements[x])
    below = {x: [y for y in order if elements[y] < elements[x] and y < x] for x in order}
    return elements, below, order


def report(name, f):
    f0, f1, f2, f3 = f
    g2 = f1 - 4 * f0 + 10
    assert f0 - f1 + f2 - f3 == 0 and f2 == 2 * f3 and g2 == 4 * f3 - 3 * f0 - 3 * f3 + 10
    print(f"{name}: f={tuple(f)}, g2={g2}, fatness={(f1 + f2 - 20) / (f0 + f3 - 10):.4f}")
    return g2


small = torus_example()
f = check_complex(small)
assert f == [17, 55, 76, 38] and report("torus example", f) == -3
for times in range(3):
    elements, below, order = lattice_with_pyramids(small, times)
    for x in order:  # every interval has as many even as odd elements
        for z in [y for y in below[x]]:
            total = sum((-1) ** elements[y] for y in below[x] if z <= y) + (-1) ** elements[x]
            assert total == 0
    g = toric_g(elements, below, order)
    assert g == [1, 12, -3] + [0] * (times // 2)
    print(f"rank {5 + times}: Eulerian, toric g-vector {g}")
for q in (7, 19, 31, 43):
    facets, copies = design_example(q)
    f = check_complex(facets)
    k = copies
    assert k == (q * q - 7 * q + 12) // 12
    assert f == [(q + 1) * (4 * k + 1), (q + 1) * (q + 20 * k) // 2, (q + 1) * (q * (q - 1) + 60 * k) // 6, (q + 1) * (q * (q - 1) + 60 * k) // 12]
    assert 5 * (f[1] + f[2] - 20) - 11 * (f[0] + f[3] - 10) >= 0
    report(f"q={q}, {k} copies at each point", f)
print("all checks passed")
