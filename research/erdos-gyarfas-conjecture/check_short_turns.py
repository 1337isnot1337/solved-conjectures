"""Check the radius-two classification and the six boundary paths in SHORT-TURNS.md.

Run with Python 3.12. The only requested graph properties are simplicity,
maximum degree three, and absence of cycles of lengths 4, 8 and 16.
"""

from collections import Counter
from itertools import combinations


def require(condition):
    if not condition:
        raise ValueError("failed check")


def bits(mask):
    while mask:
        yield (mask & -mask).bit_length() - 1
        mask &= mask - 1


# A graph is a tuple of neighbor masks. Its vertices have consecutive labels.
def edge(graph, u, v):
    g = list(graph)
    if v == len(g):
        g.append(0)
    require(u != v and not (g[u] >> v & 1))
    g[u] |= 1 << v
    g[v] |= 1 << u
    return tuple(g)


def chain(graph, x, y, k):
    for _ in range(k - 1):
        graph = edge(graph, x, len(graph))
        x = len(graph) - 1
    return edge(graph, x, y)


def reaches(graph, x, y, blocked, lengths):
    """Is there a simple path of a listed length in increasing 'lengths'?"""
    target = 1 << y

    def visit(u, used, d):
        choices = graph[u] & ~used
        if d in lengths and choices & target:
            return True
        if d < lengths[-1]:
            choices &= ~target
            while choices:
                bit = choices & -choices
                if visit(bit.bit_length() - 1, used | bit, d + 1):
                    return True
                choices -= bit
        return False

    return visit(x, blocked | (1 << x), 1)


def conflicts(graph, x, y, k):
    # Any new cycle uses the entire fresh chain. Nonpositive lengths
    # are inert since reaches starts at one and x != y.
    return reaches(graph, x, y, 0, (4 - k, 8 - k, 16 - k))


def new_neighbor(graph, v):
    for w, adjacent in enumerate(graph):
        if w == v or adjacent >> v & 1 or adjacent.bit_count() == 3:
            continue
        if not conflicts(graph, v, w, 1):
            yield edge(graph, v, w)
    yield edge(graph, v, len(graph))


RETURNS = (1, 3, 7)


def complete_turn(parent, x, center, y):
    """Enumerate simple returns from x to y missing center.

    At each step take a parent edge or add the next interval between
    visits to the parent. Earlier new interiors are already visited.
    """
    available = sum(1 << v for v, a in enumerate(parent) if a.bit_count() < 3)

    def grow(graph, u, used, d):
        for v in bits(parent[u] & ~used):
            if v == y:
                if d + 1 in RETURNS:
                    yield graph
            elif d + 1 < 7:
                yield from grow(graph, v, used | (1 << v), d + 1)
        if graph[u].bit_count() == 3:
            return
        # At an unvisited parent vertex the current degree is unchanged.
        for v in bits(available & ~used):
            for k in range(1, 8 - d):
                if v == y and d + k not in RETURNS:
                    continue
                if v != y and d + k == 7:
                    continue
                if k == 1 and parent[u] >> v & 1:
                    continue
                if conflicts(graph, u, v, k):
                    continue
                larger = chain(graph, u, v, k)
                if v == y:
                    yield larger
                else:
                    yield from grow(larger, v, used | (1 << v), d + k)

    yield from grow(parent, x, (1 << x) | (1 << center), 0)


def branch(graph):
    # Centers are at distance at most two from 0 in the named subgraph.
    centers = 1 | graph[0]
    for v in bits(graph[0]):
        centers |= graph[v]
    best = None
    for v in bits(centers):
        for x, y in combinations(bits(graph[v]), 2):
            if reaches(graph, x, y, 1 << v, RETURNS):
                continue
            choices = []
            for larger in complete_turn(graph, x, v, y):
                choices.append(larger)
                if best is not None and len(choices) >= len(best):
                    break  # discard this tie or worse, keep the complete list
            if not choices:
                return []
            if best is None or len(choices) < len(best):
                best = choices
    if best is not None:
        return best
    return min(
        (list(new_neighbor(graph, v)) for v in bits(centers)
         if graph[v].bit_count() < 3),
        key=len, default=None,
    )


EDGES = (
    (0, 1), (0, 2), (0, 3), (1, 2), (1, 4), (2, 7), (3, 9), (3, 11),
    (4, 5), (4, 10), (5, 6), (6, 7), (7, 8), (8, 9), (9, 12), (10, 11),
    (11, 13), (12, 13),
)
SITES = (5, 6, 8, 10, 12, 13)
PATCH = (0,) * 14
for a, b in EDGES:
    PATCH = edge(PATCH, a, b)


def contains_patch(graph):
    # Positive containment, rooted at 0. Each new label has an earlier neighbor.
    order = (0, 1, 2, 3, 4, 7, 9, 11, 5, 6, 8, 10, 12, 13)
    image = {0: 0}

    def extend(free):
        if len(image) == len(order):
            return True
        u = order[len(image)]
        choices = free
        for j in bits(PATCH[u]):
            if j in image:
                choices &= graph[image[j]]
        for v in bits(choices):
            image[u] = v
            if extend(free ^ (1 << v)):
                return True
            del image[u]
        return False

    return extend((1 << len(graph)) - 2)


def prove(graph, counts, depth=0):
    counts["nodes"] += 1
    counts["depth"] = max(counts["depth"], depth)
    counts["order"] = max(counts["order"], len(graph))
    require(all(a.bit_count() <= 3 for a in graph))
    children = branch(graph)
    if children is None:
        require(contains_patch(graph))
        counts["patch"] += 1
    elif not children:
        counts["impossible"] += 1
    else:
        for larger in children:
            prove(larger, counts, depth + 1)


def check_boundary():
    require(branch(PATCH) is None and contains_patch(PATCH))
    require(all(a.bit_count() == 3 - int(i in SITES) for i, a in enumerate(PATCH)))
    require(all(not conflicts(PATCH, x, y, 1) for x, y in EDGES))
    table = {
        (x, y, k) for x, y in combinations(SITES, 2) for k in range(1, 9)
        if (k > 1 or not (PATCH[x] >> y & 1)) and not conflicts(PATCH, x, y, k)
    }
    require(table == {
        (5, 6, 6), (5, 13, 3), (6, 12, 3), (8, 10, 5), (8, 10, 8),
        (8, 13, 3), (10, 12, 3), (12, 13, 2),
    })
    active = table - {(5, 6, 6), (8, 10, 8)}
    for (a, b, k), (c, d, length) in combinations(sorted(active), 2):
        left, right = {a, b}, {c, d}
        # A common interior vertex supplies a short external path for
        # every cross pair avoiding shared ends. Some pair forbids this.
        require(any(
            not any({x, y} == {i, j} and t <= k + length - 2 for i, j, t in table)
            for x in left - right for y in right - left
        ))
        # A shared endpoint forces a shared interior neighbor by degree.
        if left.isdisjoint(right):
            require(conflicts(chain(PATCH, a, b, k), c, d, length))
    print(f"{len(table)} admissible exterior path types, {len(active)} active, "
          "all 15 pairs incompatible", flush=True)


if __name__ == "__main__":
    check_boundary()
    stats = Counter()
    prove((14, 1, 1, 1), stats)
    print(dict(stats))
