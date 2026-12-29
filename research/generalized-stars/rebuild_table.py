"""Recompute the reciprocal bounds in StarSharpTable.lean (Python 3)."""

from pathlib import Path
import re


def up(a, b):
    return (a + b - 1) // b


def step(q, j, k, t):
    c = q+j
    a = (j+1)*c+(k+1)*(c-1)
    u = t*(a+k*(j+1)) // a
    for s in range(1, k):
        for e in range(s*(c-1)//(j+1)):
            x = s*(c+e)+e
            h = max(s+j+1, up((t-1000)*x+t*s*s, 1000*s))
            if s == 1:
                if j+e >= q:
                    continue
                h = max(h, up((c+e)*j, q-j-e))
            if h*(e+1) <= s*(c+e):
                u = min(u, 1000+1000*s*h//x)
    return u


def bounds(q, k):
    t = 1000+500//q
    for j in range(1, 2*q+1):
        t = step(q, j, k, t)
        yield t
        if (q+j)*t <= 3*q*(t-1000):
            return
    raise ArithmeticError(q)


if __name__ == "__main__":
    source = Path(__file__).with_name("StarSharpTable.lean").read_text(encoding="utf-8")
    table = [(int(k), list(map(int, row.split(","))))
             for k, row in re.findall(r"⟨([0-9]+), \[([0-9, ]+)\]", source)]
    cutoffs = (5, 8, 6, 6, 5, 5, 4, 4, 4, 4, 4)
    actual = [(k, list(bounds(q, k))) for q, k in enumerate(cutoffs, 1)]
    assert actual == table
    print(f"Reproduced {len(actual)} lists and {sum(len(row) for _, row in actual)} entries")
