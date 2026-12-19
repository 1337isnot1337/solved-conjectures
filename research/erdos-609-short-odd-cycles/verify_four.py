"""Check the affine four-coordinate expansion for every repetition count."""

from itertools import combinations, product
from pathlib import Path


def require(condition, context):
    if not condition:
        raise ValueError(context)


def load_table():
    note = Path(__file__).with_name("four-outputs.md").read_text(encoding="utf-8")
    table = []
    for line in note.split("```text\n")[1].split("\n```")[0].splitlines():
        h, *cols = line.split()
        require(int(h) == len(table) and len(cols) == 4, line)
        require(all(len(s) == 8 and all("A" <= c <= "Z" for c in s) for s in cols), line)
        table.append([tuple(ord(c) - 64 for c in row) for row in zip(*cols)])
    require(len(table) == 18, len(table))
    return table


TABLE = load_table()
POINTS = ((0, 0), (1, 0), (0, 1))


def labels(h, t, j, k):
    a, b, c, d = TABLE[h][k]
    if h < 2:
        return (a + 4*j, b + 6*t - 4*j, c + 4*t - 2*j,
                d + (2*j if d <= 13 else 4*t - 2*j))
    if h < 14:
        return a + 4*t, b + 2*t, c + 2*t, d + 2*t
    if k < 4:
        return a + 4*t + 2*j, b + 2*t - 2*j, c + 2*t + 2*j, d + 2*t
    return a + 4*t - 4*j, b + 2*t + 4*j, c + 2*t - 2*j, d + 2*t


def upper(t):
    return (26 + 6*t, 26 + 6*t, 26 + 4*t, 26 + 4*t)


def nonnegative(f):
    # f(0,0) is the constant, the two increments are the slopes.
    return 0 <= f[0] <= min(f[1:])


def ranges():
    for h, k, i in product(range(18), range(8), range(4)):
        values = []
        gaps = []
        for p, q in POINTS:
            t = p + q
            j = t if h >= 16 else p
            v = labels(h, t, j, k)[i]
            values.append(v - 1)
            gaps.append(upper(t)[i] - v)
        require(nonnegative(values) and nonnegative(gaps), ("range", h, k, i))


def endpoints():
    for h, k in product((0, 17), range(8)):
        choices = set(product(range(4), (0, 1)))
        for t in (0, 1):
            row = labels(h, t, 0 if h == 0 else t, k)
            choices = {(i, b) for i, b in choices if row[i] == (1, upper(t)[i])[b]}
        require(choices, ("endpoint", h, k))


def families():
    # Instantiate one or two groups at p,q. Return triples (t,j_left,j_right).
    for h in range(18):
        yield h, h, [(p+q, p, p) if h < 16 else (p+q, p+q, p+q) for p, q in POINTS]
    for h in range(17):
        if h in (0, 14):
            params = [(p+q, p, p) for p, q in POINTS]
        elif h == 13:
            params = [(p+q, 0, 0) for p, q in POINTS]
        else:
            params = [(p+q, p+q, p+q) for p, q in POINTS]
        yield h, h+1, params
    for h in (1, 15):
        yield h, h-1, [(p+q+1, p, p+1) for p, q in POINTS]


def pairs():
    total = 0
    for h, g, params in families():
        indices = combinations(range(8), 2) if h == g else product(range(8), repeat=2)
        for k, l in indices:
            choices = set(product(range(4), (-1, 1)))
            for t, j, r in params:
                x = labels(h, t, j, k)
                y = labels(g, t, r, l)
                choices = {(i, s) for i, s in choices if x[i] - y[i] == s}
            require(choices, ("pair", h, g, k, l))
            total += 1
    require(total == 18*28 + 19*64, total)
    return total


if __name__ == "__main__":
    ranges()
    endpoints()
    print(f"Checked 576 label ranges, 16 endpoint rows and {pairs()} affine pair cases.")
