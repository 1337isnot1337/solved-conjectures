"""Identify the normalized six-symbol outputs up to separate permutations."""
from collections import Counter
from itertools import permutations, product


def edges(word):
    return [(i//8, i%8, ord(ch)-65) for i, ch in enumerate(word) if ch != "."]


def matches(E, missing=None):
    choices = [[e for e in E if e[2] == s] for s in range(6) if s != missing]
    for selected in product(*choices):
        if (len({r for r, c, s in selected}) == len(selected)
            and len({c for r, c, s in selected}) == len(selected)):
            yield selected


def images(word):
    E = edges(word)
    for m in matches(E):
        extra, = set(range(7)) - {r for r,c,s in m}
        a, b = set(range(8)) - {c for r,c,s in m}
        for seq in permutations(m):
            rows = {r:i for i,(r,c,s) in enumerate(seq)}
            rows[extra] = 6
            cols = {c:i for i,(r,c,s) in enumerate(seq)}
            names = {s:chr(65+i) for i,(r,c,s) in enumerate(seq)}
            for j,k in ((a,b),(b,a)):
                cols[j], cols[k] = 6, 7
                letters = ["."]*56
                for r,c,s in E:
                    letters[8*rows[r]+cols[c]] = names[s]
                yield "".join(letters)


def classify(words):
    pending = set(words)
    while pending:
        rep = min(pending)
        bucket = {f for f in images(rep) if f in pending}
        assert rep in bucket
        pending -= bucket
        yield rep, bucket


if __name__ == "__main__":
    with open("boards6.txt") as stream:
        words = stream.read().split()
    print("sizes", Counter(len(edges(w)) for w in words))
    for x, group in classify(words):
        print("class",len(group),"size",len(edges(x)),"full",len(list(matches(edges(x)))), x)
