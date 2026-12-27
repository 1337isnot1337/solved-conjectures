"""Exact examples for the adaptive palettes and the five-cycle bound."""

from itertools import combinations, permutations, product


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


def five_cycle_check():
    """Test the two types of neighbourhoods on all labelled six-vertex graphs."""
    vertices = range(6)
    edges = list(combinations(vertices, 2))
    bit = {e: 1 << i for i, e in enumerate(edges)}

    def cycles(size):
        masks = set()
        for path in permutations(vertices, size):
            cycle = zip(path, path[1:] + path[:1], strict=True)
            masks.add(sum(bit[tuple(sorted(e))] for e in cycle))
        return masks

    fives = cycles(5)
    fours = cycles(4)
    require(len(fives) == 72 and len(fours) == 45)
    graphs = triangles = 0
    for mask in range(1 << len(edges)):
        if any(mask & cycle == cycle for cycle in fives):
            continue
        graphs += 1
        g = [set() for _ in vertices]
        for (x, y), edge in bit.items():
            if mask & edge:
                g[x].add(y)
                g[y].add(x)
        s = [{y for y in g[x] if not g[x] & g[y]} for x in vertices]
        t = [set().union(*(s[y] for y in g[x])) for x in vertices]
        for x in vertices:
            require(not s[x] & t[x] and not g[x] & t[x])
            for group in (s[x], t[x]):
                require(all(not g[y] & group for y in group))
            for y in g[x]:
                require(s[x] <= t[y])
        # To retain a four-cycle after discarding witnesses, each of
        # its four edges would need a witness outside those four vertices.
        if g != s:
            triangles += 1
            for cycle in fours:
                if mask & cycle != cycle:
                    continue
                pairs = [e for e in edges if bit[e] & cycle]
                ends = set().union(*pairs)
                require(any(not (g[x] & g[y]) - ends for x, y in pairs))
    require((graphs, triangles) == (13922, 8745))
    print(f"{graphs} labelled C5-free graphs, {triangles} with triangles")


def alternating_records():
    """Check Section 2 by direct enumeration on two variable-width alphabets."""
    for widths in ((4, 2, 2), (2, 3, 2)):
        alphabets = [range(w) for w in widths]
        words = list(product(*alphabets))
        bit = {word: 1 << i for i, word in enumerate(words)}
        prefixes = [prefix for depth in range(len(widths))
                    for prefix in product(*alphabets[:depth])]
        options = [alphabets[len(prefix)] for prefix in prefixes]
        # Play each possible deterministic rule. Passing cannot help, since
        # the next stage always has fresh guesses, whatever happened earlier.
        possible = bytearray(1 << len(words))
        strategies = 0
        for values in product(*options):
            guess = dict(zip(prefixes, values))
            mask = sum(bit[w] for w in words if any(
                guess[w[:b]] == x for b, x in enumerate(w)))
            possible[mask] = 1
            strategies += 1
        # A rule that wins on a set of words also wins on any sublist.
        for mask in range(len(possible) - 1, 0, -1):
            if possible[mask]:
                for flag in bit.values():
                    possible[mask & ~flag] = 1

        def trees(prefix):
            if len(prefix) == len(widths):
                return [bit[prefix]]
            children = [trees(prefix + (x,)) for x in alphabets[len(prefix)]]
            return [a | b for left, right in combinations(children, 2)
                    for a in left for b in right]

        obstructions = trees(())
        require(len(obstructions) == len(set(obstructions)))
        require(all(t.bit_count() == 2 ** len(widths) for t in obstructions))
        for mask, win in enumerate(possible):
            require(bool(win) == all(mask & t != t for t in obstructions))
        print(f"{widths}, {strategies} strategies, {len(obstructions)} trees, "
              f"{len(possible)} lists, {possible.count(0)} losing")


if __name__ == "__main__":
    alternating_records()
    print(f"{small_lists()} nonempty lists checked")
    pairs, triples, adaptive = coloring()
    print(f"108 histories, {pairs} pairs, {triples} triples, {adaptive} adaptive edges")
    five_cycle_check()
