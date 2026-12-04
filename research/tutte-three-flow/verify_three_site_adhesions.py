"""Check the girth bounds and a 3-connected exterior with path adhesions."""

from fractions import Fraction
from itertools import product

from verify_sparse_tutte_parts import add_site, choose_star, quartic_orientation
from verify_two_forest_terminal_responses import cayley_graph, distances, exhaust, join, remove


def moore(d):
    return 1 + d*sum((d-1)**i for i in range(5))


def check_bounds():
    assert moore(4-Fraction(18,11)) > 25
    assert moore(4-Fraction(18,26)) > 164
    assert moore(4-Fraction(96,100)) > 100
    assert moore(4-Fraction(12,11)) > 78
    assert moore(4-Fraction(12,79)) > 389
    assert moore(5-Fraction(17,29)) > 185
    for a, b, p in product(range(4), range(16), range(4)):
        inside = 2 if a == 3 else 0
        assert 4*p+min(3*b, 8*a-b-4*inside) <= 24


def check_core_connectivity(base):
    # Translation in this Cayley graph moves either deleted site to 0.
    for other in range(1, len(base)):
        absent = {0, other}
        root = next(v for v in range(len(base)) if v not in absent)
        order, visited = [root], {root}
        for v in order:
            for u in base[v] - absent - visited:
                visited.add(u)
                order.append(u)
        assert len(visited) == len(base)-2


def make_bag(base, base_arcs, ends):
    graph, arcs = [set(row) for row in base], set(base_arcs)
    used, paths = set(), []
    for _ in range(ends):
        a, b = next((a, b) for a, b in sorted(base_arcs) if not {a, b} & used)
        used.update((a, b))
        remove(graph, a, b)
        arcs.remove((a, b))
        path = tuple(add_site(graph) for _ in range(3))
        paths.append(path)
        route = (a,) + path + (b,)
        for i, j in zip(route, route[1:]):
            join(graph, i, j)
            arcs.add((i, j))
        for source in path:
            depth = distances(graph, source)
            target = next(i for i in range(len(base)) if i not in used and depth[i] >= 8)
            used.add(target)
            join(graph, source, target)
            arcs.add((source, target))
    assert all(sum((u, v) in arcs for v in row) == 2 for u, row in enumerate(graph))
    return graph, paths


def build_chain(copies):
    base = cayley_graph()
    check_core_connectivity(base)
    base_arcs = quartic_orientation(base)
    graph, previous, cores = [], None, []
    for j in range(copies):
        bag, paths = make_bag(base, base_arcs, int(j > 0)+int(j < copies-1))
        mapping = dict(zip(paths[0], previous)) if previous is not None else {}
        for i in range(len(bag)):
            if i not in mapping:
                mapping[i] = add_site(graph)
        for u, row in enumerate(bag):
            for v in row:
                if u < v:
                    join(graph, mapping[u], mapping[v])
        cores.append([mapping[v] for v in range(len(base))])
        previous = tuple(mapping[u] for u in paths[-1]) if j < copies-1 else None
    return graph, cores


if __name__ == '__main__':
    check_bounds()
    copies = 5
    graph, cores = build_chain(copies)
    order = len(graph)
    size = sum(map(len, graph))//2
    assert size-2*order == 4*(copies-1)
    assert all(len(row) in (4, 5) for row in graph)
    first, last = choose_star(graph, cores[0]), choose_star(graph, cores[-1])
    assert all(distances(graph, u)[v] >= 7 for u in first for v in last)
    frozen = {u for u, row in enumerate(graph) if len(row) == 5} | set(first+last)
    words, corrections = exhaust(graph, first+last, frozen)
    print(f'{order} sites and {size} edges, exceeding twice the order by {size-2*order}.')
    print(f'{words} two-star words, {corrections} parity corrections; all 659 translated deletion pairs passed.')
