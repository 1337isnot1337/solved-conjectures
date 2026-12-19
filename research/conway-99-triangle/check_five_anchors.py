"""Verify the 19-term inequality by exhaustive labeled extension. Python 3.10+."""

from collections import Counter
from itertools import combinations, permutations


# Catalogue index, graph code, distinguished center, coefficient, sample count.
# Codes and coefficients alone specify the unrooted inequality.
TERMS = (
    (474578,   160049970530590, 10, -1,  70),
    (482769,  4509724830134430, 10,  1, 510),
    (496591,   147418390288153,  9,  1,   0),
    (506231,  1129511058343453, 10, -1, 394),
    (507422, 18036477340053957,  9, -1, 165),
    (507427,    40417159776931,  9,  2,   8),
    (507760,  5084469548339975, 10,  1,   0),
    (508152, 11303033499241227, 10,  1,   2),
    (508227,  4820620578490125, 10,  1,  16),
    (508327,   303554909914428, 10, -1, 214),
    (508411,  2258707148936982,  8,  1,   9),
    (510147,  6760966495319708,  9,  1,   0),
    (511288,   287304669304709,  9,  1,  10),
    (511476,  2309286383006238, 10,  1,  10),
    (511973, 18050899870167582, 10,  1, 122),
    (512107,   581771092204433,  9,  1,   2),
    (512134,   111348261074785,  9,  1,  24),
    (512162,  1308597398316589,  9,  2,   0),
    (512558,  3382553598388856, 10,  1,  13),
)
LABELS = [p for p in combinations(range(5), 2) if p not in ((0, 1), (2, 3))]
PAIRS = list(combinations(range(8), 2))


def require(test):
    if not test:
        raise ValueError("certificate check failed")


def toggle(graph, x, y):
    graph[x] ^= 1 << y
    graph[y] ^= 1 << x


def decode(code):
    # Undo the row-major lower-triangle encoding, least significant bit first.
    graph = [0] * 11
    require(0 <= code < (1 << 55))
    for i in reversed(range(11)):
        for j in reversed(range(i)):
            if code & 1:
                toggle(graph, i, j)
            code >>= 1
    return graph


def views(graph, center):
    """All coordinate choices for this rooted eleven-set."""
    near = [v for v in range(11) if graph[center] >> v & 1]
    if len(near) != 5:
        return set()
    far = set(range(11)) - set(near) - {center}
    mask = graph[center]
    if sorted((graph[v] & mask).bit_count() for v in near) != [0, 1, 1, 1, 1]:
        return set()

    options = set()
    for order in permutations(near):
        a, b, c, d, _ = order
        if not (graph[a] >> b & 1 and graph[c] >> d & 1):
            continue
        labels = {}
        for v in far:
            p = tuple(i for i, u in enumerate(order) if graph[v] >> u & 1)
            if p not in LABELS:
                return set()
            labels[v] = LABELS.index(p)
        require(len(set(labels.values())) == 5)
        sites = sum(1 << i for i in labels.values())
        edges = sum(
            1 << PAIRS.index(tuple(sorted((labels[x], labels[y]))))
            for x, y in combinations(far, 2) if graph[x] >> y & 1
        )
        options.add((sites, edges))
    return options


def scoring_rules():
    # A rooted view determines all adjacencies, including those to the center.
    seen = set()
    rules = {}
    for _, code, center, coeff, _ in TERMS:
        graph = decode(code)
        all_views = [views(graph, i) for i in range(11)]
        patterns = all_views[center]
        require(patterns and abs(coeff) == all_views.count(patterns))
        require(all(not (s & patterns) or s == patterns for s in all_views))
        for s in all_views:
            require(not s & seen)
        seen.update(set().union(*all_views))
        for sites, edges in patterns:
            mask = sum(
                1 << k for k, (i, j) in enumerate(PAIRS)
                if sites >> i & sites >> j & 1
            )
            rules.setdefault(sites, (mask, {}))[1][edges] = 1 if coeff > 0 else -1
    return tuple(rules.values())


def legal(graph, x, y):
    # Only the pair xy and pairs having a new common neighbor can change.
    if (graph[x] & graph[y]).bit_count() > 1:
        return False
    for a, b in ((x, y), (y, x)):
        for z in range(14):
            if graph[a] >> z & 1:
                if (graph[b] & graph[z]).bit_count() + (graph[b] >> z & 1) >= 2:
                    return False
    return True


def census():
    rules = scoring_rules()
    graph = [0] * 14
    for i in range(5):
        toggle(graph, i, 5)
    toggle(graph, 0, 1)
    toggle(graph, 2, 3)
    for v, pair in enumerate(LABELS, 6):
        for i in pair:
            toggle(graph, i, v)
    require(all(
        (graph[x] & graph[y]).bit_count() + (graph[x] >> y & 1) <= 2
        for x, y in combinations(range(14), 2)
    ))
    totals = Counter()

    def visit(start, edge_bits):
        score = sum(table.get(mask & edge_bits, 0) for mask, table in rules)
        require(score >= 0)
        totals[score] += 1
        for k in range(start, len(PAIRS)):
            i, j = PAIRS[k]
            x, y = 6 + i, 6 + j
            if legal(graph, x, y):
                toggle(graph, x, y)
                visit(k + 1, edge_bits | (1 << k))
                toggle(graph, x, y)

    visit(0, 0)
    return totals


if __name__ == "__main__":
    results = census()
    require(results == {0: 30646, 1: 11480, 2: 3376, 3: 1096, 4: 328, 5: 120, 6: 68, 8: 8})
    print("Labeled configurations", sum(results.values()), sorted(results.items()))
    sample = sum(coeff * count for _, _, _, coeff, count in TERMS)
    require(sample == -109)
    print("Sample score", sample)
