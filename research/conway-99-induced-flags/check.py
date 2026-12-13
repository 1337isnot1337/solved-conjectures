"""Check the switch, exterior identity and optional order-eleven count certificate."""
import argparse
from hashlib import sha256
from itertools import combinations, product
from math import comb
from pathlib import Path
import json
import subprocess

H = (240, 848, 352, 704, 387, 773, 15, 537, 54, 170)


def check(ok):
    if not ok:
        raise ArithmeticError("failed exact check")


def bits(s):
    while s:
        bit = s & -s
        yield bit.bit_length() - 1
        s -= bit


def deficit(g, i, j):
    return 2 - (g[i] >> j & 1) - (g[i] & g[j]).bit_count()


def append(g, neighbors):
    return tuple(r | ((neighbors >> i & 1) << len(g)) for i, r in enumerate(g)) + (neighbors,)


def pair_test(graphs, aut, y):
    root = graphs[5570]
    check(root == (432, 160, 448, 192, 257, 3, 12, 15, 21))
    first = append(root, 352)
    pair = append(first, 82)
    adjacent = append(first, 82 + 512)
    for pat, index in [(first, 31491), (pair, 382826), (adjacent, 437569)]:
        check(embeddings(pat, graphs[index]) == aut[index] == 1)
    check((y[31491], y[382826], y[437569]) == (45007, 44512, 1196))
    check(y[382826] + y[437569] > y[31491])


def switch(g, i, j, u, a, b):
    """Add the forced common neighbor of i,j, then forget u."""
    n = len(g)
    check(deficit(g, i, j) == 1 and u not in (i, j))
    check(all(not deficit(g, i, t) or not deficit(g, j, t)
              for t in range(n) if t not in (i, j)))
    new = append(g, (1 << i) + (1 << j))
    check((g[u] >> a & 1) and (g[u] >> b & 1) and deficit(new, a, b) == 0)
    keep = (1 << u) - 1
    return tuple((r & keep) | ((r >> 1) & ~keep) for t, r in enumerate(new) if t != u)


F = switch(H, 3, 5, 2, 5, 6)


def embeddings(pattern, host, fixed=False):
    """Induced labelled injections. Optionally send vertex 0 to 0."""
    n = len(pattern)
    order = [0] if fixed else []
    while len(order) < n:
        def score(i):
            return (sum(pattern[i] >> j & 1 for j in order), pattern[i].bit_count())
        order.append(max((i for i in range(n) if i not in order), key=score))
    image = [0] * n

    def visit(t, free):
        if t == n:
            return 1
        x = order[t]
        available = free
        for y in order[:t]:
            row = host[image[y]]
            available &= row if pattern[x] >> y & 1 else ~row
        total = 0
        for z in bits(available):
            image[x] = z
            total += visit(t + 1, free ^ (1 << z))
        return total

    return visit(int(fixed), (1 << len(host)) - 1 - int(fixed))


def exterior(v, k, degrees):
    r = len(degrees)
    return v - (k + 1)*r + r*(r - 1) + sum(degrees)//2 - sum(comb(d, 2) for d in degrees)


def controls(joint=False):
    rook = tuple(sum(1 << j for j in range(9) if i != j and (i//3 == j//3 or i%3 == j%3))
                 for i in range(9))
    # Davis's degree-five field construction. The coefficient vector gives
    # a degree-five factor of the cyclotomic polynomial for 11 over F_3.
    pts = list(product(range(3), repeat=5))
    for poly in pts:
        a = (1, 0, 0, 0, 0)
        steps = set()
        for _ in range(11):
            steps.update([a, tuple(-x % 3 for x in a)])
            a = tuple((x - a[-1]*y) % 3 for x, y in zip((0,) + a[:-1], poly))
        if a == (1, 0, 0, 0, 0) and len(steps) == 22:
            break
    golay = tuple(sum(1 << j for j, y in enumerate(pts)
                      if tuple((s - t) % 3 for s, t in zip(x, y)) in steps) for x in pts)
    small = (10, 17, 24, 21, 14)
    other = switch(small, 1, 4, 3, 0, 4)
    for g, k, expected in [(rook, 4, (8, 8)), (golay, 22, (440, 8360))]:
        v = len(g)
        check(all(r.bit_count() == k and not (r >> i & 1) for i, r in enumerate(g)))
        check(all((g[i] >> j & 1) == (g[j] >> i & 1) and deficit(g, i, j) == 0
                  for i, j in combinations(range(v), 2)))
        check((embeddings(small, g, True), embeddings(other, g, True)) == expected)
        check(embeddings(H, g, True) == embeddings(F, g, True) == 0)
        # All rook subsets and each prefix of a cyclic ordering in the larger graph.
        subsets = range(1 << v) if v == 9 else ((1 << i) - 1 for i in range(v + 1))
        for mask in subsets:
            deg = [(r & mask).bit_count() for r in g]
            left = sum((d - 1)*(d - 2)//2 for i, d in enumerate(deg) if not (mask >> i & 1))
            check(left == exterior(v, k, [deg[i] for i in bits(mask)]))
        if joint:
            from joint import signed_control
            signed_control(g, 2 if v == 9 else 5)
        print(v, "control passed, rooted switch counts", *expected)


def complete(data, y, r, v=99, k=14):
    """Fill in the r-vertex types with a vertex of degree at most two."""
    graphs, levels, aut, children = data
    # With at most two neighbors, taking all supersets of that mask
    # gives a degree or codegree equation. Process the larger masks first.
    pivots = {}
    for p in levels[r-1]:
        for mask, i in children[p]:
            if mask.bit_count() <= 2:
                pivots[i] = p, mask
    for i in sorted(pivots, key=lambda i: -sum(r.bit_count() for r in graphs[i])):
        p, m = pivots[i]
        g = graphs[p]
        if not m:
            q = v - len(g)
        elif m.bit_count() == 1:
            q = k - g[next(bits(m))].bit_count()
        else:
            q = deficit(g, *bits(m))
        value = q * aut[p] * y[p]
        for s, j in children[p]:
            if s != m and s & m == m:
                value -= aut[j] * y[j]
        y[i], rem = divmod(value, aut[i])
        check(rem == 0 and y[i] >= 0)


def ordinary(data, counts):
    """Convert induced counts to ordinary counts on the minimum-degree-three types."""
    import pynauty
    graphs, _, _, _ = data
    ids = [i for i, g in enumerate(graphs[:len(counts)]) if all(r.bit_count() >= 3 for r in g)]

    def cert(g):
        if not g:
            return b""
        h = pynauty.Graph(len(g), adjacency_dict={i: list(bits(s)) for i, s in enumerate(g)})
        return pynauty.certificate(h)

    index = {cert(graphs[i]): j for j, i in enumerate(ids)}
    check(len(index) == 550)
    out = [0]*len(ids)
    for i in ids:
        g = list(graphs[i])
        edges = [(a, b) for a, b in combinations(range(len(g)), 2) if g[a] >> b & 1]

        def delete(start):
            out[index[cert(g)]] += counts[i]
            for t in range(start, len(edges)):
                a, b = edges[t]
                if min(g[a].bit_count(), g[b].bit_count()) <= 3:
                    continue
                g[a] ^= 1 << b
                g[b] ^= 1 << a
                delete(t + 1)
                g[a] ^= 1 << b
                g[b] ^= 1 << a

        delete(0)
    return out


def archive(repo, joint=False):
    revision = "8fe94fac5cd577f24ae9d8571b3fc7639e8113f4"
    log = "experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01"

    def read(name, digest):
        raw = subprocess.check_output(["git", "-C", repo, "show", revision + ":" + name])
        check(sha256(raw).hexdigest() == digest)
        return raw

    prior = json.loads(read(log + "-round0-rounded-counts.json",
                           "0b78eb2cfc0966f66d72b083f71315e4a079e4b25f59f276c58dd93d189b49df"))
    cuts = json.loads(read(log + ".json",
                          "9230f3b8b4f9fa47bd587b9e58bedf57b3710d689e96ae8db11592c88423f07e"))["cuts"]
    check(len(cuts) == 48)
    # Reuse the pinned, hash-checked catalogue generator of Cinna Davis.
    namespace = {"__name__": "subgraph_counts"}
    exec(read("experiments/workspace/subgraph_counts.py",
              "2cf879fc5e5603f3a6c48f6c2e2c7b2b23e4533206c1c3b946bf1d232881145d"), namespace)
    data = namespace["build"](11)
    graphs, levels, aut, children = data
    check(len(graphs) == 512601)
    first = levels[11][0]
    check(first == 48965)
    sub = graphs[:first], levels[:11], aut[:first], children[:levels[10][0]]
    i, j = 48959, 48301
    check(embeddings(H, graphs[i]) == aut[i] == 2)
    check(embeddings(F, graphs[j]) == aut[j] == 1)
    counts = prior["induced_counts"]
    fixed = counts.copy()
    regular = [i for i in levels[10] if all(r.bit_count() == 4 for r in graphs[i])]
    check(regular == [48962, 48964] and [fixed[t] for t in regular] == [4, 3])
    for t in regular:
        fixed[t] = 0
    fixed[i] = 4
    complete(data, fixed, 10)
    for x in (counts, fixed):
        check(min(x) == 0 and len(x) == first)
        k = 0
        for eq in namespace["identities"](sub, 99, 14):
            check(sum(a*(x[t-1] if t else 1) for t, a in eq.items()) == 0)
            k += 1
        check(k == 180445)
        core = ordinary(sub, x)
        check(all(core[t] == 0 for t in prior["required_zero_coordinates"]))
        vals = [sum(a*b for a, b in zip(cut["coefficients"], core, strict=True)) for cut in cuts]
        check(min(vals) >= 0)
        if x is counts:
            check(core == prior["rounded_core_values"] and vals == prior["exact_held_cut_values"])
            check((x[i], x[j]) == (9, 10))
        else:
            check(min(vals) == 3182 and (x[i], x[j]) == (4, 50))
        print(k, "equalities,", len(vals), "cuts, labelled counts", 2*x[i], x[j])

    cores = [i for i in levels[11] if all(s.bit_count() >= 3 for s in graphs[i])]
    def reconstruct(filename):
        raw = Path(__file__).with_name(filename).read_text(encoding="ascii")
        values = [int(v) for v in raw.split()]
        check(len(cores) == len(values) == 7660 and min(values) >= 0)
        y = fixed + [None]*len(levels[11])
        for i, v in zip(cores, values, strict=True):
            y[i] = v
        complete(data, y, 11)
        check(min(y) == 0 and sum(y[first:]) == comb(99, 11))
        digest = sha256("".join(f"{v}\n" for v in y).encode("ascii")).hexdigest()
        print(filename, len(y), "types, SHA-256", digest)
        return y, digest

    y, digest = reconstruct("core11.txt")
    check(digest == "9866863f1be4fca741e946afe7580acaaa5748d6ad262c5e9a32667bb6f77774")
    pair_test(graphs, aut, y)
    arrays = [y]
    if joint:
        z, digest = reconstruct("joint11.txt")
        check(digest == "0db95ca5c357887d44e597c971c983621caba5b5e2c1373eeae72698ba058db1")
        arrays.append(z)
    # All extension equations, including those unused in reconstruction.
    k = 0
    for eq in namespace["identities"](data, 99, 14):
        for array in arrays:
            check(sum(a*(array[t-1] if t else 1) for t, a in eq.items()) == 0)
        k += 1
    check(k == 1859864)
    print(k, "equalities through order eleven on", len(arrays), "vector(s)")
    if joint:
        from joint import replay
        replay(data, z, bits, append)


if __name__ == "__main__":
    check(embeddings(H, H) == 2 and embeddings(F, F) == 1)
    check(exterior(99, 14, [4]*10) == -1)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", help="local clone of 1337isnot1337/conway-99 with the global branch")
    parser.add_argument("--joint", action="store_true", help="also verify the second vector (requires NumPy)")
    args = parser.parse_args()
    controls(args.joint)
    if args.archive:
        archive(args.archive, args.joint)
