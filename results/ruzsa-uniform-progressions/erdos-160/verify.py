"""Verify interval repairs, modular progressions and the all-length bound."""

import ast
import json
import sys
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))

import progressions as ap


EXPECTED = {'chain': [[3, 12],
           [4, 22],
           [6, 53],
           [8, 98],
           [11, 213],
           [16, 339],
           [20, 543],
           [26, 1329],
           [30, 2973],
           [48, 9651],
           [102, 65181],
           [240, 112595]],
 'cosets': {'records': [[4, 5, 1],
                        [6, 7, 1],
                        [7, 19, 3],
                        [10, 31, 3],
                        [11, 71, 7],
                        [16, 113, 7],
                        [20, 181, 9],
                        [26, 443, 17],
                        [30, 991, 33],
                        [38, 1559, 41],
                        [40, 1721, 43],
                        [48, 3217, 67]],
            'survived': 64435,
            'tried': 77082,
            'valid': 56},
 'input_profiles': [[0, 0, 18, 0], [0, 0, 62, 8], [0, 0, 148, 39], [0, 0, 327, 115]],
 'modular': [[4, 5, 1, [0, 0, 12, 8]],
             [6, 7, 1, [0, 0, 12, 30]],
             [7, 19, 3, [0, 0, 216, 126]],
             [10, 31, 3, [0, 0, 396, 534]],
             [11, 71, 7, [0, 0, 2520, 2450]],
             [16, 113, 7, [0, 0, 4116, 8540]],
             [20, 181, 9, [0, 0, 8748, 23832]],
             [26, 443, 17, [0, 0, 42636, 153170]],
             [30, 991, 33, [0, 0, 190476, 790614]],
             [38, 1559, 41, [0, 0, 374412, 2054510]],
             [40, 1721, 43, [0, 0, 433956, 2526164]],
             [48, 3217, 67, [0, 0, 1274340, 9071532]],
             [102, 21727, 213, [0, 0, 27638028, 444402774]]],
 'nodes_by_edits_left': [371, 2954, 4046, 1421, 784],
 'repairs': [{'counts': [0, 0, 946, 606],
              'edits': [[71, '1'], [80, '4'], [89, '6'], [90, '2']],
              'word': '03540411635057237663002115447242676554303526703770114626122542433505341154160754036771276260027374'},
             {'counts': [0, 0, 947, 605],
              'edits': [[71, '5'], [80, '4'], [89, '6'], [90, '2']],
              'word': '03540411635057237663002115447242676554303526703770114626122542433505345154160754036771276260027374'}]}


def require(test, message):
    if not test:
        raise AssertionError(message)


def source_checks():
    for path in ROOT.glob("*.py"):
        for node in ast.walk(ast.parse(path.read_text(encoding="utf-8"))):
            require(not isinstance(node, ast.Assert), "bare assertion")
            if isinstance(node, ast.Constant):
                require(not isinstance(node.value, (float, complex)), "inexact constant")


def profile(word):
    """Count interval progressions by the number of distinct colours."""
    counts = [0] * 4
    for left, right in combinations(range(len(word)), 2):
        step, residue = divmod(right - left, 3)
        if not residue:
            colours = {word[left], word[left + step], word[right - step], word[right]}
            counts[len(colours) - 1] += 1
    return counts


def cyclic(word):
    """Count all starts and nonzero steps, including steps of small order."""
    counts = [0] * 4
    n = len(word)
    for step in range(1, n):
        for start in range(n):
            colours = {word[(start + t * step) % n] for t in range(4)}
            counts[len(colours) - 1] += 1
    return counts


def circular_bits(word):
    """Bit i is the start i. Count starts in parallel for each positive step."""
    n = len(word)
    mask = (1 << n)-1
    labels = {c: j for j, c in enumerate(sorted(set(word)))}
    bits = [sum(1 << i for i, c in enumerate(word) if (labels[c] >> j) & 1)
            for j in range((len(labels)-1).bit_length())]
    counts = [0]*4
    for step in range(1, n):
        # Differences of the first colour with each of its three successors.
        a = b = c = ab = ac = bc = 0
        for x in bits:
            y = (x >> step) | ((x << (n-step)) & mask)
            z = (y >> step) | ((y << (n-step)) & mask)
            w = (z >> step) | ((z << (n-step)) & mask)
            a |= x ^ y
            b |= x ^ z
            c |= x ^ w
            ab |= y ^ z
            ac |= y ^ w
            bc |= z ^ w
        # Count first occurrences after the first slot.
        u, v, w = a, b & ab, c & ac & bc
        one = n-(u | v | w).bit_count()
        four = (u & v & w).bit_count()
        three = ((u & v) | (u & w) | (v & w)).bit_count()-four
        counts[0] += one
        counts[1] += n-one-three-four
        counts[2] += three
        counts[3] += four
    return counts


def validate_word(word, size, colours):
    require(len(word) == size and len(set(word)) == colours, "length or palette")
    hist = profile(word)
    require(sum(hist[:2]) == 0, "interval progression")
    collisions = [ap.repeated(word, e) for e in ap.intervals(size)]
    require(hist[2:] == [collisions.count(1), collisions.count(0)], "pair histogram")
    return hist


def colourings():
    solutions, visits = ap.extensions()
    require(len(solutions) == 2 and len(ap.SEED) == 97, "repair count")
    validate_word(ap.SEED, 97, 8)
    repaired = []
    for slot, word in solutions:
        require(slot == 98 and word[-1] == '4', "insertion")
        edits = [[i, c] for i, (c, d) in enumerate(zip(word, ap.SEED), 1) if c != d]
        require(len(edits) == 4, "repair distance")
        repaired.append(dict(word=word, edits=edits, counts=validate_word(word, 98, 8)))
    words = ap.interval_words()
    profiles = [validate_word(words[k], n, k) for k, n in [(3, 12), (4, 22), (5, 35), (6, 53)]]
    records = ap.frontier(48)
    modular = []
    for k, p, m in records["records"] + [[102, 21727, 213]]:
        word = ap.power_word(p, m, k)
        counts = circular_bits(word)
        if p <= 991:
            require(cyclic(word) == counts, "bit planes")
        require(len(set(word)) == k and sum(counts) == p*(p-1) and not any(counts[:2]),
                "modular progression")
        modular.append([k, p, m, counts])
    chain = [[k, len(words[k])] for k in (3, 4, 6)] + [[8, len(solutions[0][1])]]
    chain.extend([k, 3*p] for k, p, _, _ in modular if k in (11, 16, 20, 26, 30, 48, 102))
    chain.append([5*48, len(words[5])*3217])
    require([48, 3217, 67] in records["records"], "final product")
    previous = 4
    for k, stop in chain:
        require(stop > previous and 4**6*k**13 <= 3**13*previous**6, "base interval")
        previous = stop
    require(previous >= 4*21727 and 102**13 > 21727**6 and 102**41 < 21727**19, "induction")
    return dict(repairs=repaired, nodes_by_edits_left=visits, input_profiles=profiles,
                cosets=records, modular=modular, chain=chain)


def controls(data):
    def reject(action, reason):
        try:
            action()
        except AssertionError as exc:
            require(str(exc) == reason, "unexpected diagnostic")
            return
        raise AssertionError("invalid coloring accepted")

    good = data["repairs"][0]["word"]
    for i in range(6):
        swapped = good[:i]+good[i+1]+good[i]+good[i+2:]
        require(sorted(swapped) == sorted(good) and swapped != good, "matched counts")
        reject(lambda: validate_word(swapped, 98, 8), "interval progression")
    reject(lambda: validate_word(ap.SEED+'4', 98, 8), "interval progression")
    reject(lambda: ap.power_word(71, 7, 10), "invalid cosets")
    reject(lambda: ap.power_word(71, 10, 7), "invalid cosets")
    reject(lambda: ap.power_word(21729, 213, 102), "domain")
    bad = ap.power_word(71, 7, 11)
    bad[0] = 1
    require(cyclic(bad)[1] > 0, "zero must be fresh")
    require(validate_word(good[::-1], 98, 8) == data["repairs"][0]["counts"], "reversal")


def main():
    source_checks()
    data = colourings()
    require(data == EXPECTED, "finite counts")
    controls(data)
    print(json.dumps(data, sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
