"""Checks of the rank-four three-part count in TRIPLE.md."""

from itertools import combinations, product
from pathlib import Path
from runpy import run_path

tools = run_path(str(Path(__file__).with_name("check_pairs.py")))
Graph, turan, exact_budget = (tools[key] for key in ("Graph", "turan", "exact_budget"))


def split(n, m, budget):
    return divmod(
        budget - turan(n, 4) + turan(n - 3, 4)
        + 13 * m - 4 * m * (m - 1) + 3 * 2**m + m + 3, m - 1
    )


def check(n, m, a, b):
    """Check an integer-budget example. The theorem concerns large orders."""
    assert 2 * b < 4 * a <= 3 * b
    budget = exact_budget(n, a, b)
    h, rho = split(n, m, budget)
    parts = [range(3 + i, n, 4) for i in range(4)]
    endpoint = 4 * a == 3 * b
    if endpoint:
        counts = [len(parts[0]) - 2 * m - 1, len(parts[1]) - m - 1]
        counts.append(h - sum(counts))
    else:
        # Divide the single-letter words evenly, then place the m special users.
        counts = [(h - m + 2 - i) // 3 + (m if i == 0 else 0) for i in range(3)]
    g = Graph(n, 4)
    expected = set(range(3))
    deleted = set()
    rows = [dict(zip("uvbcd", [parts[0][s], parts[0][m + s], *[p[s] for p in parts[1:]]],
                     strict=True)) for s in range(m)]
    for s, row in enumerate(rows):
        expected.update(row.values())
        for z, v in product(range(3), row.values()):
            g.join(z, v)
        for x, y in ["ub", "vc"]:
            deleted.add(frozenset((row[x], row[y])))
        for t, other in enumerate(rows):
            if t != s:
                for letter in "uvbc":
                    deleted.add(frozenset((row["d"], other[letter])))

    def add(v, profile, contacts):
        assert v not in expected
        expected.add(v)
        for z in contacts:
            g.join(z, v)
        for row, letters in zip(rows, profile, strict=True):
            for letter in letters:
                deleted.add(frozenset((v, row[letter])))

    for i, alphabet in enumerate(["bcd", "ucd", "vbd"]):
        start = m * (1 + int(i == 0))
        vertices = parts[i][start:start + counts[i]]
        if i == 0:
            for s, v in enumerate(vertices[:m]):
                add(v, ["bc" if t == s else "d" for t in range(m)], range(3))
            vertices = vertices[m:]
        required, spare = [], []
        for word in product(alphabet, repeat=m):
            contacts = {i}
            if i == 0:
                if "b" not in word:
                    contacts.add(1)
                if "c" not in word:
                    contacts.add(2)
            if i == 1 and "u" not in word:
                contacts.add(0)
            if set(word) == {"d"}:
                contacts = set(range(3))
            forced = len(contacts) > 1 or any(word.count(j) >= m - 1 for j in alphabet)
            (required if forced else spare).append((word, contacts))
        assert len(required) <= len(vertices) <= 3**m
        for v, data in zip(vertices, (required + spare)[:len(vertices)], strict=True):
            add(v, *data)
        free = parts[i][start + counts[i]:]
        if endpoint and i < 2:
            assert len(free) == 1
            expected.add(free[0])
        else:
            assert len(free) >= 2
    assert len(parts[3]) >= m + 2
    for p, other in combinations(parts, 2):
        for v, w in product(p, other):
            if frozenset((v, w)) not in deleted:
                g.join(v, w)
    assert len(deleted) == 2 * m + 4 * m * (m - 1) + m * h + m
    assert len(expected) == 3 + 5 * m + h + 2 * int(endpoint)
    assert g.deficit() == budget - rho
    assert split(n, m, g.deficit() - 1) == (h - 1, m - 2)
    assert split(n, m, g.deficit() + m - 1) == (h + 1, 0)
    assert g.finish(0, expected) == g.deficit()
    return n * (n - 1) // 2 - turan(n, 4) + g.deficit()


def profiles():
    """Enumerate the last three charges of Section 4.

    Keep at most one member of each nonempty contact type in part 4. More
    members can only increase the charged edges, with no additional saving.
    """
    count, best = 0, 0
    # Bits 0,1,2 encode z1,z2,z3. Every type marked present in part 4 is
    # available as a forced nonneighbor, even when it has no positive saving.
    for included in product((0, 1), repeat=7):
        ys = [mask for mask in range(1, 8) if included[mask - 1]]
        for active in product((0, 1), repeat=6):
            chosen = [m for m, bit in zip([7, 3, 7, 5, 6, 7], active, strict=True) if bit]
            # Only contacts beyond a part's own and recipient contacts can
            # be absent, and each such absence requires a witness in part 4.
            if any(not any(mask & bit for mask in ys)
                   for m in chosen for bit in [1, 2, 4] if not m & bit):
                continue
            charges = 0
            for bit, m, optional in zip(active, [7, 3, 7, 5, 6, 7], [0, 4, 4, 3, 3, 3],
                                        strict=True):
                if bit:
                    charges += sum(bool(mask & m & optional) for mask in ys)
            for bonus in range(1 + int(3 in ys)):
                value = sum(m.bit_count() - 1 for m in chosen) + bonus - charges
                assert value <= 6
                best = max(best, value)
                count += 1
    assert best == 6
    return count


if __name__ == "__main__":
    examples = [
        (n, 4, a, b)
        for a, b in [(3, 4), (2, 3), (3, 5)]
        for n in range(3 * b * 3**4 // a - 3, 3 * b * 3**4 // a + 1)
    ]
    print("Three-part graphs", len(examples), "maximum order", max(row[0] for row in examples),
          "nonedges", sum(check(*row) for row in examples))
    print("Contact profiles", profiles())
    cap = 3 * 3**3 + 3
    for n in [192, 193, 194]:
        h, _ = split(n, 3, exact_budget(n, 3, 5))
        assert h == cap + n - 193
        if h <= cap:
            check(n, 3, 3, 5)
    print("Three-part capacity", cap, "orders 192-194, graphs at 192 and 193")
