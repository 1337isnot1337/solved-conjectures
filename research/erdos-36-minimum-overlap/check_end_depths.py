#!/usr/bin/env python3
"""Exact checks for the Erdős 36 end transfers and sharp short-exchange ranges."""

from fractions import Fraction
from itertools import combinations
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from check_plateau_exchanges import correlate_heights, derivative, moves, require
from check_shift_distribution import direction


def data(word):
    length = len(word)
    red = sum(bit << i for i, bit in enumerate(word))
    blue = ((1 << length) - 1) ^ red
    counts = correlate_heights(word, 1)
    peak = max(counts)
    positive = [k for k in range(1, length) if counts[length - 1 + k] == peak]
    negative = [u for u in range(1, length) if counts[length - 1 - u] == peak]
    return red, blue, peak, positive, negative


def end_width(word):
    h = 0
    while h < len(word) // 2 and word[h] and not word[-1-h]:
        h += 1
    return h


def plateau_width(knots):
    start = previous = knots[0]
    width = 0
    for k in knots[1:]:
        if k != previous + 1:
            start = k
        width = max(width, k - start)
        previous = k
    return width


def end_slope(word, j, k):
    u = abs(k)
    imbalance = word[j + u] - word[-1-j-u]
    if k < 0:
        return 1 + imbalance
    return imbalance - 1 + 2 * (u <= j)


def moved_peak(heights, denominator):
    length = len(heights)
    require(0 <= min(heights) and max(heights) <= denominator, "box")
    require(2 * sum(heights) == length * denominator, "balance")
    overlaps = correlate_heights(heights, denominator)
    peak = max(overlaps)
    knots = [i + 1 - length for i, y in enumerate(overlaps) if y == peak]
    return Fraction(2 * peak, length * denominator**2), knots


def exact_move(word, coeff, denominator, lift=False):
    length = len(word)
    n = length // 2
    weights = coeff.copy()
    if lift:
        weights = {s: denominator - n * coeff.get(s, 0) for s in range(1, length)}
        require(min(weights.values()) >= 0, "nonnegative complement coefficients")
        denominator *= n
    heights = [denominator * bit for bit in word]
    for s, w in weights.items():
        if w:
            heights = [y + w * v for y, v in zip(heights, direction(word, s))]
    return moved_peak(heights, denominator)


def depth_coefficients(length, radius, depths, multiplier):
    coeff = {s: 1 for s in range(1, radius + 1)}
    for j in depths:
        s = length - 1 - j
        coeff[s] = coeff.get(s, 0) + multiplier
        if j:
            coeff[s + 1] = coeff.get(s + 1, 0) - multiplier
    return coeff


def certify(word, depths, radius):
    length = len(word)
    red, blue, peak, positive, negative = data(word)
    require(plateau_width(negative) < 4 * radius, "short range")
    lags = positive + [-u for u in negative]
    transfers = [moves(red, blue, s) for s in range(1, radius + 1)]
    short = {k: sum(derivative(red, blue, k, *t) for t in transfers) for k in lags}
    end = {k: sum(end_slope(word, j, k) for j in depths) for k in lags}
    require(max(end[k] for k in positive) < 0 and all(end[-u] == 0 for u in negative),
            "end transfers at both signs")
    scale = max(1, 1 + max(short[k] for k in positive))
    coeff = depth_coefficients(length, radius, depths, scale)
    v = [0] * length
    for s, w in coeff.items():
        v = [a + w * b for a, b in zip(v, direction(word, s))]
    zero = []
    for k in lags:
        slope = short[k] + scale * end[k]
        require(slope <= 0, "first-order decrease")
        if slope == 0:
            q = sum(v[i] * v[i+k] for i in range(max(0, -k), min(length, length-k)))
            require(k < 0 and q > 0, "strict second-order decrease")
            zero.append(k)
    require(bool(zero) == (plateau_width(negative) >= 2 * radius), "first-order threshold")
    size = max(map(abs, v))
    denominator = 4 * length * (1 + size)**2 + length * (1 + scale)
    value, knots = exact_move(word, coeff, denominator)
    reflected, opposite = exact_move(word, coeff, denominator, lift=True)
    require(value == reflected < Fraction(2 * peak, length) and
            knots == [-k for k in reversed(opposite)], "strict full-peak decrease and lift")
    return zero


def check_word(word):
    length = len(word)
    h = end_width(word)
    red, blue, peak, positive, negative = data(word)
    if not positive or not negative:
        return 0, 0
    require(peak >= h and all(h < u <= length - 2*h - peak for u in negative),
            "location of negative contacts")
    depths = []
    for j in range(h):
        outer = direction(word, length - 1 - j)
        previous = direction(word, length - j)
        transfer = [a - b for a, b in zip(outer, previous)]
        expected = [0] * length
        expected[j], expected[-1-j] = -1, 1
        require(transfer == expected, "individual end transfer")
        forward = moves(red, blue, length - 1 - j)
        backward = moves(red, blue, length - j)
        for k in positive + [-u for u in negative]:
            observed = derivative(red, blue, k, *forward) - derivative(red, blue, k, *backward)
            require(end_slope(word, j, k) == observed, "clipped end formula")
        if j < min(positive) and all(end_slope(word, j, -u) == 0 for u in negative):
            depths.append(j)
    if not all(any(end_slope(word, j, k) < 0 for j in depths) for k in positive):
        return 1, 0
    tested = 0
    for radius in range(1, h + 1):
        if plateau_width(negative) < 4 * radius:
            certify(word, depths, radius)
            tested += 1
    return 1, tested


def dilate(word, scale):
    return [bit for bit in word for _ in range(scale)]


def endpoint_counts(word, lags):
    length = len(word)
    cuts = [(i, i+k) for k in lags for i in range(max(0, -k), min(length, length-k))
            if word[i] and not word[i+k]]
    return len({i for i, _ in cuts}), len({j for _, j in cuts})


def check_extreme_strips():
    strips = same_ends = 0
    for n in range(1, 8):
        length = 2 * n
        for red in combinations(range(length), n):
            word = [0] * length
            for i in red:
                word[i] = 1
            first_red = red[0]
            last_blue = length - 1 - word[::-1].index(0)
            extent = last_blue - first_red
            opposite = red[-1] - word.index(0)
            h = extent - opposite
            if h <= 0:
                continue
            for j in range(h):
                if not word[first_red + j] or word[last_blue - j]:
                    break
                current = direction(word, extent - j)
                previous = direction(word, extent - j + 1)
                expected = [0] * length
                expected[first_red + j], expected[last_blue - j] = -1, 1
                require([x - y for x, y in zip(current, previous)] == expected,
                        "distinct extreme displacements")
                strips += 1
                same_ends += (j > 0 and word[0] == word[-1])
    return strips, same_ends


def check_selected_depth():
    word = list(map(int, "111110110000011100010000100000001101110111111101011000"))
    length = len(word)
    _, _, peak, pos, neg = data(word)
    require((length, peak, end_width(word), pos, neg) ==
            (54, 13, 3, [3, 6, 7, 8, 9, 10, 16], [14, 15, 16, 19]), "selected-depth example")
    require(endpoint_counts(word, pos + [-u for u in neg]) == (27, 27), "selected-depth endpoints")
    require(all(end_slope(word, 2, k) < 0 for k in pos) and
            all(end_slope(word, 2, -u) == 0 for u in neg), "third cell from each end")
    for scale in (1, 2, 5):
        fine = dilate(word, scale)
        coeff = {scale: 1, 51*scale: 1, 52*scale: -1}
        value, knots = exact_move(fine, coeff, 27)
        require((value, knots) == (Fraction(9472, 19683), [-15*scale, 8*scale]),
                "dilated explicit move")
        # Scale the original nonnegative implementation at its original distances.
        lifted = {s*scale: 1 - {1: 1, 51: 1, 52: -1}.get(s, 0) for s in range(1, 54)}
        require(min(lifted.values()) == 0 and
                exact_move(fine, lifted, 27) == (value, [-8*scale, 15*scale]), "explicit complement")
        a, b, m, pp, nn = data(fine)
        require(m == peak*scale and all(k in pp for k in range(6*scale, 10*scale+1)),
                "dilated five-member plateau")
        for s in [*range(scale+1), *range(51*scale, 54*scale+1)]:
            t = moves(a, b, s)
            price = derivative(a, b, 8*scale, *t) + 4*derivative(a, b, -15*scale, *t)
            require(price >= 2*min(scale, s, 54*scale-s), "direct end mixtures")
    fine = dilate(word, 3)
    require(-45 in certify(fine, [6, 7, 8], 2), "second order at range two thirds")
    require(not certify(fine, [6, 7, 8], 4), "first order at range four thirds")
    # The midpoint of the negative plateau survives at exactly one half.
    half = dilate(word, 2)
    _, _, m, _, _ = data(half)
    coeff = depth_coefficients(len(half), 1, [4, 5], 3)
    v = [0] * len(half)
    for s, w in coeff.items():
        v = [x + w * y for x, y in zip(v, direction(half, s))]
    heights = [50*x+y for x, y in zip(half, v)]
    require(correlate_heights(heights, 50)[len(half)-1-30] == m*50**2, "sharp finite threshold")


def check_four_runs():
    word = list(map(int, "110011111000010000000111100000000111011111111001011100"))
    length = len(word)
    red, blue, peak, pos, neg = data(word)
    require((length, peak, pos, neg) ==
            (54, 13, [3, 4, 5, 6, 8, 9, 10, 11], [4, 5, 19, 21, 22, 23, 24]), "four-run example")
    require(plateau_width(pos) == plateau_width(neg) == 3 and
            endpoint_counts(word, pos + [-u for u in neg]) == (27, 27), "four-run endpoints")
    require(sum(k in pos for k in range(3, 9)) >= 5 and sum(u in neg for u in range(19, 25)) >= 5
            and sum(k in pos for k in range(3, 11)) >= 6, "earlier clustering requirements")
    cols = [moves(red, blue, s) for s in (1, 2, 53, 52)]
    rows = [[derivative(red, blue, k, *op) for op in cols] for k in (9, -22)]
    require(rows == [[2, 2, -2, -4], [0, -2, 2, 4]], "four-run separating rows")
    require(end_width(word) == 2 and all(end_slope(word, j, -22) == 2 for j in (0, 1)),
            "each available depth increases the negative contact")
    require(exact_move(word, {2: 1, 53: 1}, 3) == (Fraction(116, 243), [8]), "finite improvement")


def main():
    words = tied = ranges = 0
    for n in range(1, 8):
        for rest in combinations(range(1, 2*n-1), n-1):
            word = [0] * (2*n)
            for i in (0, *rest):
                word[i] = 1
            checked, trials = check_word(word)
            tied += checked
            ranges += trials
            words += 1
    strips, same_ends = check_extreme_strips()
    check_selected_depth()
    check_four_runs()
    print(f"{words} oriented words through fourteen cells, {tied} with ties on both signs")
    print(f"{strips} extreme-pair identities, including {same_ends} inner depths with matching board ends")
    print(f"{ranges} word/range checks of the full decrease and its nonnegative implementation")
    print("Selected end cells give peak 9472/19683, with both sharp range thresholds checked")
    print("Four consecutive shifts on each sign give finite peak 116/243 at shift 8")


if __name__ == "__main__":
    main()
