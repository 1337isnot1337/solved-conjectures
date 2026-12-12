"""Cross-check the order-27 example using carries and exact subset counts."""

from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
import re

root = Path(__file__).resolve().parent


def digits_and_labels():
    data = (root / "COUNTEREXAMPLE.md").read_text()
    rows = re.findall(r"^\| ([0-9, ]+) \| ([0-9, ]+) \| [0-9, ]+ \|$", data, re.M)
    digits = {int(i): list(map(int, d.split(","))) for ids, d in rows for i in ids.split(",")}
    assert len(digits) == 10
    spectrum = (root / "SPECTRUM.md").read_text()
    labels = re.search(r"\(u_i\)=\((.*?)\)", spectrum)[1]
    values = spectrum.split("```text\n")[1].split("```")[0]
    return digits, list(map(int, labels.split(","))), list(map(int, values.split(",")))


def collisions(digits, types):
    # Keep exactly the same-type pairs still equal below the current position.
    pairs = frozenset((i, j) for i, j in combinations(range(5), 2) if types[i] == types[j])
    start = (0, pairs)
    reached, queue = {start}, [start]
    columns = list(product(*(digits[i] for i in types)))
    while queue:
        carry, equal = queue.pop()
        for column in columns:
            above, here = divmod(carry + sum(column), 23)
            if here != 22:
                continue
            keep = frozenset((i, j) for i, j in equal if column[i] == column[j])
            assert above or keep, (types, column)
            if (above, keep) not in reached:
                queue.append((above, keep))
                reached.add((above, keep))


def cross_check():
    digits, labels, values = digits_and_labels()
    assert len(set(labels)) == 10 and len(set(values)) == 24
    m = 900
    # Do not prescribe which pairs or which patterns the example should force.
    hits = 0
    for types in combinations_with_replacement(range(10), 5):
        total = sum(labels[i] for i in types)
        for value in values:
            if (total - value) % m == 0:
                assert total == value
                collisions(digits, types)
                hits += 1
    print("No unequal accepting state for any of", hits, "five-word matches.")

    # Dynamic programming for the whole 24-marker set, including each count.
    omissions = [{0}] + [set() for _ in values]
    for value in values:
        for j in range(24, 0, -1):
            omissions[j].update((a + value) % m for a in omissions[j - 1])
    word_sums = [set() for _ in range(10)]
    for p in combinations(range(10), 4):
        reachable = {0}
        for i in p:
            reachable = {a + b for a in reachable for b in digits[i]}
        if set(range(23)) - reachable:
            continue
        totals = {sum(labels[i] for i in p) % m}
        for k in range(4, 10):
            word_sums[k].update(totals)
            totals = {(a + labels[i]) % m for a in totals for i in range(10) if i not in p}

    checked = 0
    for r in range(27, 33):
        for k in range(r - 23, r + 1):
            j = k + 24 - r
            if k >= 9:
                assert len(word_sums[9]) == m and omissions[j]
            else:
                residues = {(a - b) % m for a in word_sums[k] for b in omissions[j]}
                if (r, k) == (28, 5):
                    assert 0 not in residues
                    continue
                assert len(residues) == m, (r, k, j)
            checked += 1
    print(checked, "of 144 order and word-count choices cover every residue.")
    print("The exception is order 28 with five words, as required.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    cross_check()
