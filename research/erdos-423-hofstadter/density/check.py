"""Finite checks on the dyadic residue argument for Erdős 423."""

from collections import Counter
from itertools import accumulate
from pathlib import Path
from runpy import run_path


def check():
    # Reuse the generator accompanying the original growth bound.
    terms = run_path(str(Path(__file__).resolve().parents[1] / "check.py"))[
        "hofstadter"
    ](65536)
    present = set(terms)
    prefix = dict(zip(terms, accumulate(terms)))
    totals = Counter()
    for k in range(1, 11):
        q = 2**k
        m = q // 2
        residues = [i for i in range(1, q + 1) if i != m]
        orbit = {s % q for s in accumulate(residues, initial=0)}
        assert len(orbit) == m and all((t + m) % q not in orbit for t in orbit)
        assert sum(residues) % q == 0
        for r in range(q):
            j = 2 * q + r
            block = range(j - m + 1, j + m + 1)
            assert [x for x in block if x % q == m] == [2 * q + m]
            assert sum(block) == q * j + m
            totals["cells"] += 1
        for a in range(m, 65537, q):
            if a in present:
                continue
            j = a // q
            if j >= m:
                assert any(t not in present for t in range(j - m + 1, j + m + 1))
                totals["missing targets"] += 1
            if a % 3 == 0 and a > 3:
                assert any(t not in present for t in range(a // 3 - 1, a // 3 + 2))
                totals["triples"] += 1
        for y in (32, 64, 96, 128):
            ell = y // 2
            low = {v for a in terms if a <= ell and a % q == m
                   for v in (prefix[a], prefix[a] - a)}
            high = []
            for d in range((-y) % q + y, 2 * y - m + 2, q):
                block = list(range(d, d + m))
                if not all(t in present for t in block):
                    continue
                values = [prefix[t] for t in block]
                high.extend(values)
                for a in terms:
                    if a > ell:
                        break
                    if a % q != m:
                        continue
                    hits = [h - u for h in values for u in (prefix[a], prefix[a] - a)
                            if (h - u) % q == m]
                    assert len(hits) == 1 and hits[0] in present
                    totals["seed pairs"] += 1
            differences = Counter(b - a for b in high for a in high if a < b)
            assert all(y * n <= t for t, n in differences.items())
            cross = Counter(b - a for b in high for a in low)
            assert set(cross) <= present
            collisions = sum(n * n for n in cross.values())
            assert collisions * y <= (
                y * len(low) * len(high) + ell**2 * len(low)**2
            )
            totals["differences"] += sum(cross.values())
    print(dict(totals))


if __name__ == "__main__":
    check()
