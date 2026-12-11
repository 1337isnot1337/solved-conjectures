"""Small exact checks for the adaptive palette construction. No dependencies."""

from itertools import combinations, product


def require(condition):
    if not condition:
        raise AssertionError("failed finite construction check")


def schedule(words, bound):
    """Build a common table of guesses, indexed only by revealed prefixes."""
    table = {}

    def visit(prefix, used, active, b):
        require(len(active) < 2**b)
        if not active:
            return
        require(b > 0 and len(used) <= bound - b)
        a = len(prefix)
        groups = {}
        for word in active:
            require(sum(bool(h) for h in word[a:]) >= b)
            groups.setdefault(word[a], []).append(word)
        large = [h for h, items in groups.items() if h and len(items) >= 2 ** (b - 1)]
        require(len(large) <= 1)
        guess = min(large[0] - used) if large else None
        table[prefix] = guess
        for h, items in groups.items():
            if guess not in h:
                visit(prefix + (h,), used | ({guess} if large else set()),
                      items, b - int(bool(large or h)))

    visit((), set(), words, bound)
    return table


def hit(table, word):
    used = set()
    for a, h in enumerate(word):
        guess = table[word[:a]]
        if guess is not None:
            require(guess not in used)
            used.add(guess)
            if guess in h:
                return guess
    raise AssertionError("uncovered summary")


def small_lists():
    # Include empty steps, including empty steps after a missed guess.
    alphabet = frozenset(range(4))
    summaries = []
    for a, b in combinations(range(3), 2):
        for pair in combinations(alphabet, 2):
            word = [frozenset()] * 3
            word[a] = frozenset(pair)
            word[b] = alphabet - word[a]
            summaries.append(tuple(word))
    count = 0
    for size in range(1, 4):
        for words in combinations(summaries, size):
            table = schedule(words, 2)
            for word in words:
                hit(table, word)
            count += 1
    require(count == 987)
    return count


def coloring():
    # Three blocks. Each old class takes two of each of the other blocks.
    blocks = [frozenset(range(i, i + 4)) for i in range(0, 12, 4)]
    groups = []
    for missing in blocks:
        left, right = [block for block in blocks if block != missing]
        group = []
        for u, v in product(combinations(sorted(left), 2), combinations(sorted(right), 2)):
            first = frozenset(u + v)
            group.append((missing, first, (left | right) - first))
        groups.append(group)
    vertices = sum(groups, [])
    require(len(set(vertices)) == 108)
    edges = {}

    def put(x, y, i):
        a, b = (next(j for j, h in enumerate(z) if i in h) for z in (x, y))
        require(a != b and x[:min(a, b)] == y[:min(a, b)])
        require((x, y) not in edges)
        edges[x, y] = edges[y, x] = i

    for group in groups:
        for x, y in combinations(group, 2):
            put(x, y, min(x[1] ^ y[1]))
    adaptive = 0
    for xs, ys in combinations(groups, 2):
        A, D = ys[0][0], xs[0][0]
        summary = {x: (x[1] & A, x[2] & A) for x in xs}
        words = sorted(set(summary.values()), key=lambda h: sorted(h[0]))
        require(len(words) == 6)
        # Use two complementary responses, three summaries per response.
        choices = sorted(D)
        first = frozenset(choices[:2])
        response = {h: (first if j < 3 else D - first) for j, h in enumerate(words)}
        for y in ys:
            residual = []
            for x in xs:
                guesses = response[summary[x]]
                good = (guesses & y[1]) | ((D - guesses) & y[2])
                if good:
                    put(x, y, min(good))
                else:
                    residual.append(x)
            table = schedule(set(summary[x] for x in residual), 2)
            for x in residual:
                put(x, y, hit(table, summary[x]))
                adaptive += 1
    require(len(edges) == 108 * 107 and adaptive > 0)
    triples = 0
    for x, y, z in combinations(vertices, 3):
        require(not (edges[x, y] == edges[y, z] == edges[z, x]))
        triples += 1
    return len(edges) // 2, triples, adaptive


if __name__ == "__main__":
    print(f"{small_lists()} nonempty lists checked")
    pairs, triples, adaptive = coloring()
    print(f"108 histories, {pairs} pairs, {triples} triples, {adaptive} adaptive edges")
