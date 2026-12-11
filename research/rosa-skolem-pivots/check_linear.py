"""Check the linear bound's construction, including ordinary and hooked orders."""

from collections import Counter

from check import check_incidence, decoration_counts, differences, grow


def skolem(order):
    """Exhaustive search for the small central segment (orders at most 12)."""
    def place(i, free):
        if not i:
            return []
        for a in sorted(free):
            if a + i in free:
                tail = place(i - 1, free - {a, a + i})
                if tail is not None:
                    return tail + [(a, a + i)]
    return place(order, set(range(1, 2 * order + 1)))


# Zero-based left endpoints in the suffix, keyed by difference. Each row
# changes the preceding sequence to one with an extra pair. The complete
# position partition and differences are checked below before use.
CHANGES = {
    16: [
        {50: 18, 18: 36, 27: 0, 33: 33},
        {51: 19, 19: 41, 37: 30, 30: 38, 50: 4, 18: 18},
        {52: 17, 17: 44, 47: 18, 49: 22, 22: 14, 18: 16},
    ],
    49: [
        {149: 50, 50: 100, 75: 0, 99: 99},
        {150: 1, 125: 75, 100: 102, 75: 26, 51: 0},
        {151: 50, 149: 5, 104: 95, 95: 14, 113: 77, 77: 127},
    ],
}


def examples(h, t):
    working = [(b * h + u, a * h + 2 * u % h)
               for b, a in [(0, 3), (1, 5), (4, 6), (8, 9), (2, 7)]
               for u in range(h)]
    initial = [(10 * h + a, 10 * h + b) for a, b in skolem(h // 2)]
    prefix = [(10 * h - a, 10 * h - b) for b, a in working] + initial
    q = 2 * t + 1
    left = {q + (2 * j % q) - j: j for j in range(q)}
    for change in [{}] + CHANGES.get(t, []):
        left.update(change)
        n = t + len(left)
        suffix = [(2 * t + 1 + j, 2 * t + 1 + j + i) for i, j in left.items()]
        positions = set(range(1, 2 * n + 1))
        if n % 4 >= 2:
            positions.remove(2 * n)
            positions.add(2 * n + 1)
        assert len(prefix + suffix) == n
        assert {x for p in prefix + suffix for x in p} == positions
        assert {b - a for a, b in prefix + suffix} == set(range(1, n + 1))
        yield n, initial, prefix + suffix, choices(h, t, n, working, suffix)


def choices(h, t, n, working, suffix):
    """Check the candidate sets for every possible parent coordinate."""
    f = {a - 2 * t: b - a for a, b in suffix}
    table = {}

    def high(x):
        return n + 2 * t + x

    def low(y):
        return h - 1 + y

    for x in range(2 - h, 5 * h + 1):
        table[high(x)] = []
        for b, a in working:
            if b // h == (8 if x <= 0 else 4):
                assert 4 * h <= x + b < x + a <= 13 * h
                labels = low(x + b), low(x + a)
                table[high(x)].append((a - b, labels, labels, ()))
    for y in range(4 * h, 13 * h + 1):
        table[low(y)] = []
        for b, a in working[:4 * h]:
            if y - 5 * h <= b < a < y:
                labels = high(y - a), high(y - b)
                aux = f[y - a], f[y - b]
                table[low(y)].append((a - b, labels, aux, aux))
    for candidates in table.values():
        assert len(candidates) >= h
        assert len({x for _, _, lows, _ in candidates for x in lows}) == 2 * len(candidates)
    return table


def verify(pattern, m, n, initial, pairs, table):
    queue = []
    for (left, right), (a, b) in zip(pattern, initial, strict=False):
        queue.extend(((n + a, left), (n + b, right)))
    changes = {}
    used = set()
    low_labels = set()
    for v, branches in queue:
        for left, right in branches:
            j = len(used)
            assert len(low_labels) == 2 * j
            for i, children, costs, auxiliary in table[v]:
                if i not in used and low_labels.isdisjoint(costs):
                    break
            else:
                raise AssertionError((v, pattern))
            used.add(i)
            low_labels.update(costs)
            changes[i] = (v, *children)
            for k in auxiliary:
                assert k not in changes
                changes[k] = (0, k, n + pairs[k])
            a, b = children
            queue.extend(((a, left), (b, right)))
    assert len(used) == m
    triples = [changes.get(i, (0, n + b - i, n + b)) for i, b in pairs.items()]
    assert sum(0 in block for block in triples) == n - m
    required = set(range(1, 3 * n + 1))
    if n % 4 >= 2:
        required.remove(3 * n)
        required.add(3 * n + 1)
    top = max(required)
    assert all(0 <= v <= top for block in triples for v in block)
    assert differences(triples) == Counter(required)
    check_incidence(triples, pattern)


if __name__ == "__main__":
    counts = decoration_counts(8)[2]
    patterns = {()}
    total = 0
    for m in range(1, 9):
        patterns = {new for old in patterns for new in grow(old, hub=True)}
        assert len(patterns) == counts[m]
        h = max(2 * m + 1, 3 * m - 2)
        while h % 8 not in (1, 3):
            h += 1
        t = 5 * h + h // 2
        assert 3 * t + 1 <= 50 * m + 49
        for n, initial, pairs, table in examples(h, t):
            right = {b - a: b for a, b in pairs}
            for pattern in patterns:
                verify(pattern, m, n, initial, right, table)
            total += len(patterns)
            print(f"m={m}, n={n}, checked {len(patterns)} configurations", flush=True)
    print("Verified", total, "complete labellings.")
