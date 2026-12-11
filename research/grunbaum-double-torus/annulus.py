"""Overapproximate the possible two-color paths between two exceptional vertices."""

from itertools import combinations, product

COLORS = (1, 2, 3)
PAIRS = list(combinations(COLORS, 2))
BALANCED = [w for w in product(COLORS, repeat=4) if w[0] ^ w[1] ^ w[2] ^ w[3] == 0]


def pairings(ends):
    if not ends:
        yield ()
    else:
        for i in range(1, len(ends)):
            for rest in pairings(ends[1:i] + ends[i+1:]):
                yield ((ends[0], ends[i]),) + rest


def possible(ends):
    for matching in pairings(ends):
        # An opposite self-pair would separate the remaining two ends.
        if any(a // 4 == b // 4 and b - a == 2
               and all(j in ends for j in range(a // 4 * 4, a // 4 * 4 + 4))
               for a, b in matching):
            continue
        if len(matching) == 4 and all(a < 4 <= b for a, b in matching):
            # Four disjoint through paths preserve cyclic order up to reversal.
            if abs(matching[0][1] - matching[1][1]) == 2:
                continue
            if abs(matching[1][1] - matching[2][1]) == 2:
                continue
        yield matching


def successors(w, pair, matching):
    for subset in product((0, 1), repeat=len(matching)):
        s = list(w)
        for flag, (i, j) in zip(subset, matching):
            if flag:
                s[i] ^= pair[0] ^ pair[1]
                s[j] ^= pair[0] ^ pair[1]
        s = tuple(s)
        if s[:4] in BALANCED and s[4:] in BALANCED:
            yield s


def check():
    states = [a+b for a, b in product(BALANCED, repeat=2)]
    bad = {w for w in states if w[0] == w[2] or w[4] == w[6]}
    print(len(states), 'balanced pairs')
    while bad:
        print(len(bad), 'unresolved')
        smaller = {w for w in bad if all(
            any(all(s in bad for s in successors(w, pair, matching))
                for matching in possible(tuple(i for i, x in enumerate(w) if x in pair)))
            for pair in PAIRS)}
        if smaller == bad:
            raise RuntimeError('nonempty stable set')
        bad = smaller
    print('0 unresolved')


if __name__ == '__main__':
    check()
