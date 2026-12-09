#!/usr/bin/env python3
"""Exact checks for the distribution of obstructing shifts in Erdős #36."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_plateau_exchanges import correlate_heights, derivative, moves, pairs, require


def word_data(word):
    length = len(word)
    red = sum(bit << index for index, bit in enumerate(word))
    blue = red ^ ((1 << length) - 1)
    overlaps = correlate_heights(word, 1)
    peak = max(overlaps)
    active = [i - length + 1 for i, value in enumerate(overlaps) if value == peak]
    transfers = [moves(red, blue, s) for s in range(length + 1)]

    def overlap(k):
        return overlaps[k + length - 1] if abs(k) < length else 0

    def slopes(k):
        return [derivative(red, blue, k, *transfer) for transfer in transfers]

    return red, blue, peak, active, overlap, slopes


def check_word(word):
    length = len(word)
    n = length // 2
    red, blue, peak, active, overlap, slopes = word_data(word)
    first = min(map(abs, active))
    scores = {k: abs(k) + overlap(-k) for k in active}
    thresholds = [t for t in set(scores.values()) if t > max(peak, length - 3 * peak)
                  and first <= n and first * (t - peak) < 2 * peak * (t - length + 3 * peak)
                  and all(abs(k) == first or z >= t for k, z in scores.items())]

    for k in range(1 - length, length):
        observed = overlap(k)
        require(observed == pairs(red, blue, k), "signed lag convention")
        row = slopes(k)
        flat = length - abs(k) - 3 * observed - overlap(-k)
        require(sum(row) == n * flat, "uniform exchange identity")
        require(abs(observed - overlap(-k)) <= abs(k), "end mass inequality")
        paired = [2 * row[s] + row[length - s] for s in range(n + 1)]
        for s in range(1, n + 1):
            second = overlap(k - s) + overlap(k + s) - 2 * observed
            allowance = s * (1 + (abs(k) < s))
            require(paired[s] <= 4 * second + 2 * allowance, "paired boundary correction")
        if k not in scores:
            continue
        integral = double_deficit = 0
        for h in range(1, n + 1):
            integral += paired[h - 1] + paired[h]
            double_deficit += (4 * peak - overlap(k - h) - overlap(k - h + 1)
                               - overlap(k + h - 1) - overlap(k + h))
            upper = -4 * double_deficit + 2 * (h * h + max(0, h * h - k * k))
            require(integral <= upper, "integrated boundary correction")
        for t in thresholds:
            slope = (t - peak) * paired[first] + 4 * peak * flat
            upper = 2 * first * (t - peak) - 4 * peak * (t - length + 3 * peak)
            require(slope <= upper < 0, "explicit common descent")
    return len(thresholds)


def endpoints(word, active):
    red = set()
    blue = set()
    for k in active:
        for i, bit in enumerate(word):
            j = i + k
            if bit and 0 <= j < len(word) and not word[j]:
                red.add(i)
                blue.add(j)
    return red, blue


def direction(word, s):
    length = len(word)
    return [sum(word[j] - bit for j in (i - s, i + s) if 0 <= j < length)
            for i, bit in enumerate(word)]


def check_descent():
    base = list(map(int, "10000001011011101111111010000010"))
    required = [-16, -15, -13, -11, -9, -8, -7, -6, -5, 1, 5, 6, 7, 8, 9, 11]
    _, _, peak, active, overlap, slopes = word_data(base)
    require(peak == 7 and active == required, "32-cell contacts")
    require([len(end) for end in endpoints(base, active)] == [16, 16], "32-cell endpoints")
    require([k for k in active if abs(k) + overlap(-k) < 12] == [1], "exceptional lag")
    rows = [slopes(k) for k in active]
    require(all(max(col) >= 0 for col in zip(*rows)), "failure of every pure native slope")
    uniform = [32 - abs(k) - 3 * peak - overlap(-k) for k in active]
    paired = [2 * row[1] + row[31] for row in rows]
    require((max(uniform), max(paired), max(x + y for x, y in zip(uniform, paired))) ==
            (4, 1, -1), "common slope at the contacts")
    for scale in (1, 2, 5):
        word = [bit for bit in base for _ in range(scale)]
        near, far = (direction(word, s * scale) for s in (1, 31))
        heights = [10 * bit + 2 * x + y + 1 - 2 * bit for bit, x, y in zip(word, near, far)]
        require(min(heights) >= 0 and max(heights) <= 10 and sum(heights) == 5 * len(word),
                "feasible heights")
        result = correlate_heights(heights, 10)
        maximizers = [i - len(word) + 1 for i, v in enumerate(result) if v == max(result)]
        require(maximizers == [-6 * scale] and
                Fraction(2 * max(result), 100 * len(word)) == Fraction(43, 100), "full peak")


def check_limit():
    word = list(map(int, "0000100100111010111111110101100111000000"))
    length = len(word)
    n = length // 2
    _, _, peak, active, overlap, slopes = word_data(word)
    weights = {-10: 1, -9: 3, -8: 1, 5: 1, 6: 1, 7: 2}
    require(peak == 8 and set(weights) <= set(active) and sum(weights.values()) == 9,
            "barrier weights")
    require([len(end) for end in endpoints(word, active)] == [n, n], "barrier endpoints")
    exact = [0] * length
    missing = [0] * length
    paired = [0] * (n + 1)
    flat = 0
    for k, mass in weights.items():
        row = slopes(k)
        flat += mass * (length - abs(k) - 3 * peak - overlap(-k))
        red, blue = endpoints(word, [k])
        for s in range(1, length):
            second = overlap(k - s) + overlap(k + s) - 2 * peak
            budget = sum((i < s) + (i >= length - s) for i in red | blue)
            bound = 2 * second + budget
            require(row[s] <= bound, "missing incidence bound")
            missing[s] += mass * bound
            exact[s] += mass * row[s]
            if s <= n:
                paired[s] += mass * (2 * second + s * (1 + (abs(k) < s)))
    require((flat, min(missing[1:]), min(paired[1:])) == (8, 0, 6), "relaxed tests")
    require(exact[5] == min(exact[1:]) == -12, "actual weighted slope")
    pair_sum = sum(x * y * overlap(k + j) for k, x in weights.items() for j, y in weights.items())
    require(pair_sum == 638 and Fraction(pair_sum, 81) >= Fraction(2 * peak**2, n),
            "earlier pair-sum test")


def main():
    theta = Fraction(25, 132)
    half = Fraction(1, 2)
    beta = (3 * theta - half) / (half - theta)
    require(beta == Fraction(9, 41) and 4 * beta / (1 + beta) == Fraction(18, 25),
            "universal constants")
    words = cases = 0
    for n in range(1, 7):
        for red in combinations(range(2 * n), n):
            word = [0] * (2 * n)
            for i in red:
                word[i] = 1
            cases += check_word(word)
            words += 1
    check_descent()
    check_limit()
    print(f"{words} balanced words through twelve cells, {cases} constructive thresholds")
    print("32-cell peak 43/100 at -6, with dilations checked at factors 2 and 5")
    print("40-cell upper bounds allow the weights, actual slope -12/9 at distance 5")


if __name__ == "__main__":
    main()
