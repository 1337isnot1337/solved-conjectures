"""Check the two tables and the finite path bound in layers.md, without game labels."""

from pathlib import Path
from itertools import product
import re


def require(statement, detail):
    if not statement:
        raise ValueError(detail)


def tables():
    lines = Path(__file__).with_name("layers.md").read_text(encoding="utf8").splitlines()
    layers, moves = {}, {}
    for line in lines:
        cells = [part.strip() for part in line.split("|")[1:-1]]
        if not cells or not cells[0].isdecimal():
            continue
        s = int(cells[0])
        if len(cells) == 4:
            require(s not in layers, ("duplicate", s))
            layers[s] = {
                h: [(int(a), int(b)) for a, b in re.findall(r"\((\d+),(\d+)\)", cell)]
                for h, cell in zip((3, 5, 7), cells[1:])
            }
        else:
            require(len(cells) == 3 and s not in moves, ("bad row", cells))
            moves[s] = int(cells[1]), [
                (int(a), int(b), int(c))
                for a, b, c in re.findall(r"\((\d+)r,(\d+),(\d+)\)", cells[2])
            ]
    return layers, moves


def first_occurrences(s):
    """Generate literal words in the two generators and keep the earliest of each label."""
    seen = {}
    for h in (1, 3, 5, 7):
        for word in product((1, s), repeat=h):
            r = sum(word) % 16
            value = h, word.count(s)
            seen[r] = min(seen.get(r, value), value)
    require(set(seen) == set(range(1, 16, 2)), ("coverage", s))
    return {
        h: sorted(((r, j) for r, (k, j) in seen.items() if h == k), key=lambda p: p[1])
        for h in (3, 5, 7)
    }


def check():
    layers, moves = tables()
    expected = {s: first_occurrences(s) for s in range(3, 16, 2)}
    require(layers == expected, ("first table", layers, expected))
    bad = {s for s, row in expected.items() if len(row[3]) % 2}
    require(bad == {3, 11}, ("parity", bad))
    require(set(moves) == set(expected) - bad, "missing ratio")
    for s, (h, stated) in moves.items():
        layer = expected[s][h]
        upper, j = layer[-1]
        steps = [(r, upper * pow(r, -1, 16) % 16, j - k) for r, k in layer[:-1]]
        require(steps == stated and steps, ("second table", s, steps))
        require(all(t in moves and gain >= 1 for _, t, gain in steps), ("transition", s))

    # The lower residue is r, the upper one r*s. At a collision with a
    # previous ordered pair we need a strict guaranteed increase since then.
    def walk(r, s, gain, path):
        current = r, r * s % 16
        for old, old_gain in path:
            if current == old[::-1] or (current == old and gain > old_gain):
                return [len(path)]
        require(len(path) < 20, ("counterpath", path, current))
        answers = []
        for multiplier, new_s, factor in moves[s][1]:
            answers += walk(
                r * multiplier % 16, new_s, gain * factor, path + [(current, gain)]
            )
        return answers

    lengths = [n for r in range(1, 16, 2) for s in moves for n in walk(r, s, 1, [])]
    require(4 + 1 + 20 + 3 * 20 + 1 + 2 + 4 <= 100, "round budget")
    print("7 layer rows and 5 transition rows agree")
    print(f"{len(lengths)} branches, longest {max(lengths)} transitions, bound 20")
    print("Proof budget 92 of 100 rounds. No game position evaluated.")


if __name__ == "__main__":
    check()
