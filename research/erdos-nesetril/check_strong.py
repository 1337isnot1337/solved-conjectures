"""Exact scalar checks for the odd-degree strong edge coloring note.

Run with Python 3. The arguments for monotonicity, the graph constructions and
the two cited computer-assisted theorems are outside the scope of this check.
"""

from fractions import Fraction as F


def numbers(line):
    return tuple(map(F, line.split()))


def check():
    ell = F(1, 425)
    assert 1 / (F("1.25") + ell / 2) > F(".799")
    assert (1 - 2 * ell) / 2 > F(".49")
    assert F(3, 16) ** 2 / 2 < F(".133") ** 2

    # Left, right, intercept, slope, -epsilon, xi and L^2/(2p) bound
    rows = [
        ".49 .865 .92 .24 .0085840402 0 1.10",
        ".865 1.03 .599 .545 .0034109793 0 .664",
        "1.03 1.14 .599 .545 .002853072 0 .655",
        "1.14 1.2 .55 .56 .0025482423 .12 .623",
        "1.2 1.25 .55 .56 .0036 .43 .625",
    ]
    margins = []
    for row in rows:
        lo, hi, base, slope, gain, xi, bound = numbers(row)
        for p in (lo, hi):
            assert (base + slope * p) ** 2 / (2 * p) <= bound
        loss = bound * (F("2.799") - F("1.598") * lo) * ell
        margins.append(gain - loss - F(".04") * F(".133") * xi)
    assert min(margins) > 0

    core, deficit, cut, h, gap, m = numbers(".455 .09 .045 .0475 .046 .00275")
    f = F("1.25") - ell / 2
    j = gap + deficit
    assert 3 * core - 2 * gap > 1
    assert deficit / (2 - gap / core) < h
    assert gap * h + h * h / 4 < m
    assert gap + h < F(".094")
    assert cut / core**2 < F(".5")
    assert 2 * m / (F(".29") - ell) < F(".02")
    assert 2 * (gap + h) < F(".29") < core - gap - F(".02")

    # The cut quota and both cases of the greedy selection
    cap = F(".292")
    assert F(".9") ** 2 / (4 * F(".7")) + ell < cap
    assert F(".092") < F(".2") * F(".728")

    def used(w):
        return cut * (F(".9") - F(".7") * w) + ell**2

    assert F(".22") + h < F(".268")
    for x in (gap, F(".268")):
        assert x * (core - x) > used(F(".78"))
    assert F(".39") - deficit > cap
    assert F(".34") - h > cap
    assert (core - gap - cap) * core > used(0)
    assert min(core - cap, core - gap - cap) > 2 * cut * F(".7")
    assert (core - gap - cap) * (core - cap) > used(3 * cap)
    assert min(core - gap - F(".34"), core - F(".39")) > cut * F(".7")
    assert -2 * core + gap + F(2, 3) + 3 * cut * F(".7") < 0
    for lo, hi, first in (
        (F(1, 3), F(".34"), core - gap),
        (F(".34"), F(".39"), core),
    ):
        for b in (lo, hi):
            assert (first - b) * (core - 1 + 2 * b) > F(".0092")
    assert used(1) < F(".00901")

    # Extension and vertex cover bounds
    assert max(1 - F(".05") + deficit + 3 * gap, 1 + j) + cut < f
    assert 4 * j + 2 * m + cut < f
    assert f - 2 * m - cut - 2 * j > F(".92")
    assert cut / F(".92") < F(".049")
    assert 2 * gap * h + F(".049") + ell / 2 < F(".055")
    assert 1 + core - F(".055") / core > 1 / F(".75")
    assert 2 * gap * h + 3 * ell < F(".0115")
    assert 1 + core - F(".0115") / core > 1 / F(".7")
    a = F(".488")
    assert F(".5") - F("4.5") * ell / (2 * core) > a
    assert F("2.5") * ell / a**2 < F(".03")
    assert F("1.4") - F(".6") * F(".03") > F("1.35")
    for q in (1, 3):
        assert F("1.35") * a * max(1, F(q, 2)) - F(".10") * q > F(".5")
    assert F(".4") / F("1.35") < F(".297")
    assert F(".5") - ell / 2 > F(".498")
    assert (F(".498") - j - F(".297")) ** 2 > F("1.69") * ell
    assert (a - 2 * j) ** 2 > F("1.69") * ell
    assert F(".5") + ell / 2 + 2 * F(".297") < 1 / F(".7")

    # Three units of deficit
    assert F(".2") / F("1.35") < F(".149")
    m, e = F(".149") * ell, F("1.8") * ell
    a, s, t = numbers(".496 .418 .0145")
    assert F(".5") - 3 * ell / 2 > a
    assert 5 * m + F(".7") * e + ell / 2 <= F("2.505") * ell
    assert F("1.5") - 3 * ell / 2 - F("2.505") * ell / a > 1 / F(".676")
    assert (core - j - F(".05")) ** 2 > 2 * m + e
    assert (a - j - F(".35")) * a > 2 * m + e
    assert (a - s - t) * (a - s) > 2 * m + e
    assert 2 * m / t < F(".049") and s - m / t > F(".39")
    xmin, xmax = gap, 1 - 2 * s
    assert xmin < xmax < a / 2
    avail = xmin * (a - xmin) - 4 * m - e
    assert avail > 0
    assert 3 * ell + (1 - a + 2 * xmax) * m / avail < F(".028")
    assert F(".049") < F(".676") * F(".35") ** 2 - F(".02")
    assert 1 / (4 * F(".676")) < F(".39") - F(".02")
    assert F(".014") / F("1.64") < F(".009")
    assert F(".014") / F(".352") < F(".04")
    assert 4 * F(".009") + F("1.5") + 2 * F(".009") + F(".014") < F("1.57")
    assert a - 2 * F(".009") > F(".47")
    assert F(".47") ** 2 > F("1.57") * ell
    assert F(".47") * 4 > F("1.57")
    print("Scalar bounds passed. Minimum flag inequality margin =", min(margins))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without the optimization flag to enable assertions.")
    check()
