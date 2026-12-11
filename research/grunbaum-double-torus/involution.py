"""Six terminal colors and a fixed-point-free involution. Use Python 3."""

from collections import Counter
from itertools import combinations, product

from annulus import pairings
from check_cylinder import rename


WORDS = sorted({rename(w) for w in product('123', repeat=6)
                if all(w.count(c) % 2 == 0 for c in '123')})


def mate(w):
    return rename(w[i ^ 1] for i in range(6))


def consequences(w, x, y):
    ends = tuple(i for i, c in enumerate(w) if c in (x, y))
    change = {x: y, y: x}
    for paths in pairings(ends):
        reached = set()
        for flags in product((0, 1), repeat=len(paths)):
            result = list(w)
            for (i, j), switch in zip(paths, flags):
                if switch:
                    result[i] = change[w[i]]
                    result[j] = change[w[j]]
            reached.add(rename(result))
        yield frozenset(reached)


OPTIONS = {w: [set(consequences(w, x, y)) for x, y in combinations('123', 2)]
           for w in WORDS}


def reduce_words(words):
    while True:
        smaller = frozenset(w for w in words if all(
            any(required <= words for required in choices)
            for choices in OPTIONS[w]))
        if smaller == words:
            return words
        words = smaller


def main():
    pairs = [(w, mate(w)) for w in WORDS if w < mate(w)]
    assert len(WORDS) == 31 and len(pairs) == 10
    classes = Counter(reduce_words(frozenset(s)) for s in product(*pairs))
    empty = classes.pop(frozenset())
    assert empty == 832 and len(classes) == 12
    print('Maximal choices, empty reductions, distinct nonempty reductions:',
          2 ** len(pairs), empty, len(classes))
    for s in sorted(classes, key=sorted):
        equal = [(i, j) for i, j in combinations(range(6), 2)
                 if all(w[i] == w[j] for w in s)]
        assert len(equal) == 1 and len(s) == 6 and classes[s] == 16
        assert all(not reduce_words(s - {w}) for w in s)
        print('Equal positions', equal[0], *sorted(s))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O to keep assertions enabled.')
    main()
