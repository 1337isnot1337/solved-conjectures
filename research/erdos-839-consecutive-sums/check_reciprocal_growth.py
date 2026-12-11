"""Finite cross-checks for the consecutive-sum construction. Python 3.10+."""

from itertools import accumulate, combinations


def blocks(values):
    """Return all (start, end, sum) triples, with the end excluded."""
    for i in range(len(values)):
        total = 0
        for j in range(i, len(values)):
            total += values[j]
            yield i, j + 1, total


def check_periods():
    cases = 0
    for q in range(1, 8):
        for mask in range(1, 1 << q):
            residues = [a for a in range(q) if mask >> a & 1]
            h = len(residues)
            c = [h * a - q * j for j, a in enumerate(residues)]
            offsets = {
                2 * h * sum((c + c)[j:j + s]) - 2 * s * sum(c)
                for j in range(h) for s in range(h)
            }
            # Directly enumerate the set, starting well before index zero.
            values = [x for x in range(-3 * q, 5 * q) if x % q in residues]
            for i, j, n in blocks(values):
                r = j - i
                error = 2 * h * h * n - r * (h * q * (2 * (i - 3 * h) + r - 1) + 2 * sum(c))
                assert error in offsets
                cases += 1
    return cases


def check_joins():
    cases = 0
    # Count new windows after arbitrary deletions in two adjacent lists.
    template = [1, 3, 4, 6, 7, 10, 11, 12, 15, 16, 17, 20]
    for mask in range(1 << len(template)):
        kept = [i for i in range(len(template)) if mask >> i & 1]
        deleted = len(template) - len(kept)
        for length in (2, 3, 5, 8):
            joins = holes = 0
            for i, j, _ in blocks(kept):
                if j - i > length:
                    continue
                left, right = kept[i], kept[j - 1]
                if left < 5 <= right:
                    joins += 1
                elif right - left + 1 > j - i:
                    holes += 1
            assert joins <= length**2
            assert holes <= deleted * length**2
            cases += 1
    return cases


def check_extension():
    cases = 0
    for x in range(5, 19):
        for count in range(4):
            for prefix in combinations(range(1, x), count):
                if sum(prefix) >= x:
                    continue
                old = list(prefix)
                if any(j - i >= 2 and n in old for i, j, n in blocks(old)):
                    continue
                for d in (1, 2, 5, 12):
                    # At toy sizes replace the periodic exclusion by all old
                    # block sums, computed as differences of partial sums.
                    marks = list(accumulate(old, initial=0))
                    bad = {b - a for a, b in combinations(marks, 2)}
                    available = set(range(d * x, 2 * d * x)) - bad
                    if available:
                        u = min(available)
                        available -= {u + marks[-1] - a for a in marks[:-1]}
                    old.extend(sorted(available))
                chosen = set(old)
                assert all(j - i == 1 or n not in chosen for i, j, n in blocks(old))
                cases += 1
    return cases


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    print("Periodic windows", check_periods())
    print("Deletion and boundary cases", check_joins())
    print("Admissible prefix extensions", check_extension())
