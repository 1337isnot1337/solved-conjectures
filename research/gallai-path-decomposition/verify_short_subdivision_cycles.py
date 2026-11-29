"""Check prescribed marks, exact endpoint costs, and short mixed-cycle lifts."""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

from verify_alternating_spokes import edges_of, shortage
from verify_cycle_chains import glue
from verify_pseudoforests import arcs, forest_paths, verify


def insert(host, cycle, mark):
    """Try the contact-cut operation, independent of the constructive rule."""
    for i, v in enumerate(host):
        if v not in cycle:
            continue
        for a, b in permutations(arcs(cycle, v, mark)):
            p, q = host[:i+1] + a[1:], b[::-1] + host[i+1:]
            if len(p) == len(set(p)) and len(q) == len(set(q)):
                return [p, q]
    return None


def square_obstruction():
    s, t, x, y = 0, 8, 9, 10
    host = list(range(9))
    square = [1, 3, x, 5, 7, y]
    graph = set(edges_of(host)) | set(edges_of(square + square[:1]))

    def paths(start, end):
        def visit(p):
            if p[-1] == end:
                yield p
            else:
                for e in graph:
                    if p[-1] in e:
                        (v,) = e - {p[-1]}
                        if v not in p:
                            yield from visit(p + [v])
        return visit([start])
    for m in (x, y):
        target = [set(edges_of(p)) for p in paths(m, t)]
        possible = any(graph-set(edges_of(p)) in target for p in paths(s, m))
        assert possible == (m == y)


def check_words():
    for cycle in (False, True):
        for k in range(2, 8):
            for w in product("UOE", repeat=k):
                old = shortage(w, cycle)
                for i in range(1, k+int(cycle)):
                    for t, max_cost in zip("OEU", (0, 1, 2)):
                        assert shortage(w[:i]+(t,)+w[i:], cycle) <= old+max_cost


def check_mixed():
    rng = Random(58307)
    total = Counter()
    for _ in range(5000):
        # Begin with a single lifted path. Attach edge-disjoint triangles,
        # choosing up to three already visible core contacts.
        num = 0
        def vertex():
            nonlocal num
            v = num
            num += 1
            return v

        core = [vertex() for _ in range(rng.randint(4, 11))]
        host = [core[0]]
        for v in core[1:]:
            host.extend([vertex(), v])
        parts = [host]
        edges = set(edges_of(host))
        used = {frozenset(e) for e in zip(core, core[1:])}
        direct_vertices = set()
        pending = []
        for j in range(rng.randint(2, 11)):
            for _ in range(30):
                u, v = rng.sample(core, 2)
                if not (u in direct_vertices or v in direct_vertices) and \
                        frozenset((u,v)) not in used:
                    break
            else:
                break
            existing = [w for w in core if w not in (u,v) and
                        all(frozenset((z,w)) not in used for z in (u,v))]
            if existing and rng.randrange(3):
                w = rng.choice(existing)
            else:
                w = vertex()
                core.append(w)
            direct_vertices.update((u,v))
            used.update(frozenset(e) for e in combinations((u,v,w), 2))
            x, y = vertex(), vertex()
            cycle = [u,v,x,w,y]
            pending.append((cycle, x, y))
            edges.update(edges_of(cycle + cycle[:1]))

        ts = [rng.choice("UOE") for _ in range(num)]
        forest = []
        for v in range(num):
            if rng.random() < .35:
                forest.append((v, len(ts)))
                ts.append(rng.choice("UOE"))
        fs, deg = forest_paths(len(ts), forest)
        for c, x, y in pending:
            if deg[x]%2 or deg[y]%2:
                mark = x if deg[x]%2 else y
                kind = "odd"
            elif "O" in (ts[x], ts[y]):
                mark = x if ts[x] == "O" else y
                kind = "O"
            elif ts[x] == ts[y] == "E":
                parts.extend(arcs(c, x, y))
                total["pairs"] += 1
                continue
            else:
                mark = y if ts[y] == "E" else x
                kind = ts[mark]
            i = next(i for i, p in enumerate(parts) if set(p).intersection(c))
            p = parts[i]
            inserted = insert(p, c, mark)
            assert inserted is not None
            parts[i:i+1] = inserted
            total[kind] += 1
            total["three"] += len(set(p).intersection(c)) == 3
        paths, splices = glue(fs, parts, deg)
        edges.update(map(frozenset, forest))
        verify(ts, edges, paths)
        total.update(paths=len(paths), splices=splices)
    assert all(total[k] for k in ("odd", "O", "E", "U", "three"))
    print(dict(total))


def main():
    c = [0, 1, 3, 2, 4]
    for k in (1, 2, 3):
        for order in permutations(range(3), k):
            # Always include private tails, and test trimming either or both.
            host = [5]
            for v in order:
                host.extend((v, max(host)+1))
            for left, right in product((0, 1), repeat=2):
                p = host[left:len(host)-right]
                if len(p) >= 2:
                    for m in (3,4):
                        assert insert(p, c, m)
    check_words()
    square_obstruction()
    check_mixed()
    print("All contact, endpoint word, and square obstruction checks passed")


if __name__ == "__main__":
    main()
