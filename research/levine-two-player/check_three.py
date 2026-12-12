"""Check the cube estimate in THREE.md with integer arithmetic."""
from collections import Counter


def partitions(n, labels=(0,)):
    if len(labels) == n:
        yield labels
    else:
        for color in range(max(labels) + 2):
            yield from partitions(n, labels + (color,))


def check_opposite(labels):
    counts = sorted(Counter(labels).values(), reverse=True)
    n = len(counts)
    if sum(counts[:2]) >= 7:
        return False
    score = 0
    for x in range(1 << n):
        word = sum(((x >> label) & 1) << i for i, label in enumerate(labels))
        # On eight inputs, four times the absolute degree-one coefficient.
        best = max(abs(4 - (word ^ axis).bit_count()) for axis in (170, 204, 240))
        score += max(0, best - 2)
    if 2 * score > 1 << n:
        raise ArithmeticError(("opposite cell", labels, score))
    return True


def main():
    tables = used = 0
    for labels in partitions(8):
        tables += 1
        used += check_opposite(labels)
    if (tables, used) != (4140, 3536):
        raise ArithmeticError("unexpected partition count")
    print(f"Passed {tables} tables ({used} beyond concentration).")


if __name__ == "__main__":
    main()
