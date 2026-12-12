"""Exact finite check in the local palette lemma. Standard Python only."""

from itertools import combinations, permutations, product

COLORS = range(6)
PALETTES = tuple(combinations(COLORS, 3))
RELABELINGS = tuple(permutations(COLORS))
PATTERNS = (
    "012 034 135 245",
    "012 013 023 135 235 045",
    "012 013 124 234 135 235 145",
    "012 013 023 123 014 024 124 034 134 234",
)
# First field is the list of free palettes. The six strings encode the rows of W.
TABLE = (
    ("012 013 023 123 014 024 034 015 025 035", "000011 131100 113100 111300 200030 200003"),
    ("012 013 023 123 014 024 124 015 025 125", "000000 000000 000000 111300 111030 111003"),
    ("012 013 023 014 024 124 134 015", "001000 000010 213000 110300 120030 110003"),
    ("012 013 023 014 024 124 034 134 234", "211100 120010 102010 100210 011120 000002"),
    ("012 013 023 123 014 234 125 135", "110000 110001 001100 001100 000010 010001"),
    ("012 013 234 235 045 145", "110000 110000 001100 001100 000011 000011"),
)


def parse(words):
    return frozenset(tuple(map(int, word)) for word in words.split())


def move(t, p):
    return tuple(sorted(p[i] for i in t))


def inequalities():
    for words, rows in TABLE:
        free = parse(words)
        w = [list(map(int, row)) for row in rows.split()]
        trace = sum(w[i][i] for i in COLORS)
        bound = {}
        for a, b in combinations(COLORS, 2):
            bound[a, b] = bound[b, a] = min(
                w[a][c] + w[b][c] for c in COLORS
                if c in (a, b) or tuple(sorted((a, b, c))) in free
            )
        assert trace > 0 and sum(bound.values()) == 2 * sum(map(sum, w))
        loss = {t: max(0, max(bound[a, b] - w[a][c] - w[b][c]
                              for a, b, c in permutations(t))) for t in PALETTES}
        for p in RELABELINGS:
            yield trace, {move(t, p): value for t, value in loss.items()}


def main():
    # Exactly one member of each complementary pair contains zero.
    pairs = [(t, tuple(i for i in COLORS if i not in t)) for t in PALETTES if 0 in t]
    assert len(pairs) == 10
    patterns = {frozenset(move(t, p) for t in parse(row))
                for row in PATTERNS for p in RELABELINGS}
    checks = list(inequalities())
    seen = set()
    cases = failures = 0
    for family in product(*pairs):
        if frozenset(family) in seen:
            continue
        seen.update(frozenset(move(t, p) for t in family) for p in RELABELINGS)
        cases += 1
        patterns_here = [sum(1 << family.index(t) for t in pattern)
                         for pattern in patterns if pattern.issubset(family)]
        tests = {sum(1 << j for j, t in enumerate(family) if loss[t] > 0)
                 for trace, loss in checks if 6 * sum(loss[t] for t in family) <= 5 * trace}
        for heavy in range(1 << 10):
            if not any(heavy & pattern == pattern for pattern in patterns_here):
                failures += 1
                assert any(heavy & test == 0 for test in tests)
    assert len(seen) == 1024
    print(f"{len(patterns)} labeled patterns, {cases} completion orbits, {len(seen)} completions")
    print(f"{failures} subsets without a pattern in the representatives, all excluded")


if __name__ == "__main__":
    main()
