"""Check binary offsets on XOR squares independently of the Lean argument."""

from itertools import combinations


def xor_feasible(n):
    # Eliminate offset equations over F2, using a single bit for the RHS.
    pivots = {}
    for i, j in combinations(range(n), 2):
        for x in range(n):
            y = i ^ j ^ x
            if x > y:
                continue
            row = 1
            for r in (i, j):
                for c in (x, y):
                    row ^= 1 << (1 + r * n + c)
            while row > 1:
                k = row.bit_length()
                if k not in pivots:
                    pivots[k] = row
                    break
                row ^= pivots[k]
            if row == 1:
                return False
    return True


def boxes():
    masks = [0, 1, 3, 6, 7, 4, 5, 2]
    seen = 0
    for i, j in combinations(range(8), 2):
        for x, y in combinations(range(8), 2):
            if i ^ x != j ^ y:
                continue
            assert i ^ y == j ^ x
            assert sum((masks[r] & c).bit_count() for r in (i, j) for c in (x, y)) % 2 == 1
            seen += 1
    assert seen == 112
    feasible = {n: xor_feasible(n) for n in (2, 4, 8, 16, 32, 64)}
    assert all(ok == (n <= 8) for n, ok in feasible.items())
    print(f"XOR offset check passed for {seen} rectangles of order 8.")
    print(f"XOR consistency by order {feasible}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    boxes()
