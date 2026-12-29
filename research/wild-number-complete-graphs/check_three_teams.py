"""Exact closure counts for three teams of seven and up to three exceptions.

Each letter represents a point in that team. For a residual matching,
its wholly unexposed pairs are two-letter strings, and a remaining
unmatched point is a one-letter string. No external dependencies.
"""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb, factorial, prod


ROWS = ("AAC", "AAC", "ABB", "ABB", "BCC", "BCC")


def sizes(word):
    return tuple(word.count(team) for team in "ABC")


def subsets(words):
    """Count subsets by their three numbers of points, keeping copies distinct."""
    out = Counter()
    for bits in product((0, 1), repeat=len(words)):
        out[sizes("".join(w for w, take in zip(words, bits) if take))] += 1
    return out


UNIONS = subsets(ROWS)
del UNIONS[0, 0, 0]


def loss(words):
    residual = subsets(words)
    return sum(
        Fraction(count * residual[u], prod(comb(6, a) for a in u))
        for u, count in UNIONS.items()
    )


def regular():
    unit = Fraction(19, 450)
    for h, i, j in (("A", "B", "C"), ("B", "C", "A"), ("C", "A", "B")):
        for fixed, paired in ((0, 0), (0, 1), (1, 0)):
            atoms = [h + h] * (2 + fixed) + [h] * (1 - fixed)
            atoms += [i + j] * (5 + paired)
            assert loss(atoms) == (1 - fixed + paired) * unit
    return unit


def exceptional(m, k):
    """k = 1 for a BB edge at the B seed point in colour e, else zero."""
    e = ["AA"] * m + ["BB"] * (3 - m - k)
    e += ["AC"] * (5 - 2 * m) + ["BC"] * (2 * m + k)
    f = ["AA"] * (3 - m) + ["BB"] * (m - 1 + k)
    f += ["AC"] * (2 * m) + ["BC"] * (5 - 2 * m - k) + ["B"]
    assert len(e) == len(f) == 8
    return loss(e), loss(f)


def two_home(i, j, k, a, b, c, reverse):
    signatures = ("A", "A", "B")
    prices = []
    for home, t, partners in zip(signatures, (i, j, k), zip(a, b, c)):
        other = "B" if home == "A" else "A"
        words = [home, *([home * 2] * t), *([other * 2] * (3 - t))]
        words += [home + "C"] * (6 - 2 * t) + [other + "C"] * (1 + 2 * t)
        for point, partner in zip("ABC", partners):
            edge = point if partner == "-" else "".join(sorted(point + partner))
            words.remove(edge)
        if reverse:
            words = [x.translate(str.maketrans("AB", "BA")) for x in words]
        prices.append(loss(words))
    regular_cost = (18 + (a + b + c).count("-")) * regular()
    count = 729000 * (1 - regular_cost - sum(prices))
    print((i, j, k), a, b, c, *prices, count)
    return count


def main():
    w = regular()
    partitions = factorial(6) ** 3 // 2**9
    assert partitions == 729000
    all_regular = (7**3 - 21 * 7) * partitions * (1 - 21 * w)
    print("All regular", all_regular)
    rates = {}
    print("m k De Df margin per_seed")
    for m, k in ((0, 1), (1, 1), (2, 1), (2, 0)):
        e, f = exceptional(m, k)
        margin = 1 - 20 * w - e - f
        rates[m, k] = partitions * margin
        print(m, k, e, f, margin, rates[m, k])
    e = loss(["AA", "BB", "AC", "AC", "BC", "BC", "BC", "A"])
    f = loss(["AA", "BB", "AC", "AC", "AC", "BC", "BC", "B"])
    ordinary = partitions * (1 - 19 * w - e - f)
    print("Ordinary seed", e, f, ordinary)
    assert ordinary == 27648
    assert rates[1, 1] == 9504 and ordinary >= 2 * rates[1, 1]
    assert rates[2, 1] >= 12000 and rates[2, 0] >= 24000
    bounds = (
        all_regular,
        36 * rates[0, 1],
        4 * 6 * rates[1, 1],
        2 * 2 * (12000 + 2 * 24000),
    )
    assert min(bounds) == 228096
    print("With at most two exceptions", min(bounds))
    print("Three exceptions in two homes")
    first = two_home(1, 2, 0, "ACA", "CC-", "ABB", True)
    rest = [two_home(2, 2, 1, "CAA", b, "ABB", False) for b in ("BCC", "CBC", "CCB")]
    assert [first, *rest] == [29754, 27648, 23976, 8451]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Keep Python assertions enabled")
    main()
