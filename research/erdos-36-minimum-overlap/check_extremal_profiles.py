#!/usr/bin/env python3
"""Check the finite examples for the extremizer obstructions in Erdős #36."""

from fractions import Fraction as Q
from functools import cache
from itertools import combinations


def require(condition, message):
    if not condition:
        raise ValueError(message)


def overlaps(red, denominator=1):
    """All signed counts for integer heights red / denominator, without scaling."""
    blue = [denominator - value for value in red]
    length = len(red)
    return [sum(a*b for a, b in zip(red[max(0, -k):], blue[max(0, k):]))
            for k in range(-length, length+1)]


def check_binary_words():
    count = padded = isolated = tied_isolated = 0
    flat_control = None
    for length in range(2, 11, 2):
        for places in combinations(range(length), length//2):
            word = [0]*length
            for index in places:
                word[index] = 1
            counts = overlaps(word)
            peak = max(counts)
            positive = max(counts[length:])
            negative = max(counts[:length+1])
            gap = abs(positive-negative)
            if gap:
                # Orient the large peak towards blue on the left and red on the right.
                ordered = word if positive > negative else word[::-1]
                padded_word = [0]*gap + [a for a in ordered for _ in range(2)] + [1]*gap
                new_counts = overlaps(padded_word)
                require(2*sum(padded_word) == len(padded_word), "unbalanced padding")
                require(max(new_counts[len(padded_word):]) == 2*peak and
                        max(new_counts) == 2*peak, "signed padding estimate")
                padded += 1

            jumps = sum(a != b for a, b in zip(word, word[1:]))
            q = 2*jumps+2
            fine = [a for a in word for _ in range(q)]
            # Constant continuation at the two board ends. Each new height is half
            # the sum of the original heights one fine unit on either side.
            smooth = [a+b for a, b in zip([fine[0]]+fine[:-1], fine[1:]+[fine[-1]])]
            require(sum(smooth) == len(smooth), "smoothing changed the mass")
            new_peak = max(overlaps(smooth, 2))
            has_plateau = any(a == b == peak for a, b in zip(counts, counts[1:]))
            if not has_plateau:
                require(new_peak <= 4*(q*peak-1), "isolated binary peak bound")
                isolated += 1
                tied_isolated += (positive == negative)
            elif new_peak >= 4*q*peak and flat_control is None:
                flat_control = ("".join(map(str, word)), Q(new_peak, 4*q), peak)
            count += 1
    require(count == 350 and padded > 0 and tied_isolated > 0 and flat_control is not None,
            "lost a case or a rejection control")
    print(f"{count} balanced words; {padded} signed improvements; {isolated} isolated-peak bounds")
    print(f"{tied_isolated} isolated cases had equal signed peaks. Plateau control: {flat_control}")


# The board is [0,2]. The base profile is |x-1|. Its two maxima are at ±2/3.
# Two copies of (+1,-2,+1) on pieces of width 1/36 preserve mass and first moment.
WIDTH = Q(1, 36)
LEFT = (6, 30)
BREAKS = sorted({Q(0), Q(1), Q(2)} | {WIDTH*(a+j) for a in LEFT for j in range(4)})
PEAK = Q(11, 27)
CAP = PEAK - Q(1, 30000)


def detail(x):
    for left in LEFT:
        j = (x-left*WIDTH)//WIDTH
        if 0 <= j < 3:
            return (1, -2, 1)[j]
    return 0


def height(x, epsilon):
    return abs(x-1)+epsilon*detail(x)


@cache
def correlation(t, epsilon):
    """Integrate affine pieces using their midpoints, slopes and exact boundaries."""
    lo = max(Q(0), -t)
    hi = min(Q(2), 2-t)
    if hi <= lo:
        return Q(0)
    cuts = sorted({lo, hi} | {a for a in BREAKS if lo < a < hi}
                  | {a-t for a in BREAKS if lo < a-t < hi})
    total = Q(0)
    for a, b in zip(cuts, cuts[1:]):
        x = (a+b)/2
        slope_red = 1 if x > 1 else -1
        slope_blue = -1 if x+t > 1 else 1
        total += ((b-a)*height(x, epsilon)*(1-height(x+t, epsilon))
                  + (b-a)**3*slope_red*slope_blue/12)
    return total


def check_cubics(epsilon):
    # Between differences of breakpoints, both integration bounds are affine in
    # the shift and each integrated product has total degree at most three.
    knots = sorted({a-b for a in BREAKS for b in BREAKS})
    todo = [(a, b, 0) for a, b in zip(knots, knots[1:])]
    cells = 0
    depth_used = 0
    while todo:
        a, b, depth = todo.pop()
        v0, v1, v2, v3 = [correlation(a+(b-a)*j/3, epsilon) for j in range(4)]
        u = 27*v1-8*v0-v3
        v = 27*v2-v0-8*v3
        bernstein = (v0, (2*u-v)/18, (2*v-u)/18, v3)
        if max(bernstein) <= CAP:
            cells += 1
            depth_used = max(depth_used, depth)
            continue
        require(depth < 14, f"could not certify cubic on [{a}, {b}]")
        mid = (a+b)/2
        todo.extend(((a, mid, depth+1), (mid, b, depth+1)))
    return cells, depth_used


def check_fractional_profile():
    knots = sorted({a-b for a in BREAKS for b in BREAKS} | {Q(2, 3), -Q(2, 3)})
    for t in knots:
        r = abs(t)
        base = (Q(1, 3)+r*r/2-r**3/2 if r <= 1 else (2-r)**2/2-(2-r)**3/6)
        require(correlation(t, Q(0)) == base, "wrong unperturbed overlap")
    for epsilon in (Q(1, 64), -Q(1, 64)):
        mass = first = Q(0)
        for a, b in zip(BREAKS, BREAKS[1:]):
            x = (a+b)/2
            y = height(x, epsilon)
            require(0 <= y-(b-a)/2 and y+(b-a)/2 <= 1, "profile leaves its box")
            mass += (b-a)*detail(x)
            first += (b-a)*x*detail(x)
        require(mass == first == 0, "template lost a moment")
        for t in (Q(2, 3), -Q(2, 3)):
            require(correlation(t, epsilon) == PEAK-epsilon**2/6, "wrong contact reduction")
        cells, depth = check_cubics(epsilon)
        print(f"epsilon {epsilon}: peak <= {CAP} on {cells} cubic intervals, split depth {depth}")


if __name__ == "__main__":
    check_binary_words()
    check_fractional_profile()
