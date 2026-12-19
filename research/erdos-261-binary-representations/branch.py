"""Compare two exact descriptions of rational branch pairs in continuum.md."""

from math import gcd

MAX_K = 256
MAX_GAP = 13


def residual_pairs(q, c):
    """Forward tree from the smaller end selected by the first branch."""
    pairs = set()
    for k in range(1, MAX_K + 1):
        states = {c}
        for t in range(1, MAX_GAP + 1):
            step = (k + t) * q
            children = set()
            for r in states:
                if step <= 2*r <= step + 2*q:
                    pairs.add((k, t, 2*r - step))
                if 2*r <= step + 2*q:
                    children.add(2*r)
                if 2*r >= step:
                    children.add(2*r - step)
            states = children
    return pairs


def word_pairs(q, c):
    """Solve (1) for integral K, using the monotone floor expression."""
    pairs = set()
    for t in range(1, MAX_GAP + 1):
        previous = 0
        for n in range(1, 1 << t, 2):
            s = sum((n >> i) << i for i in range(1, t))
            assert previous <= s <= t*n
            previous = s
            # The endpoint is in [0,2q] and equals 2^t c modulo q.
            for b in range((c << t) % q, 2*q + 1, q):
                k, rem = divmod((c << t) - b + q*(s - t*n), q*n)
                if rem == 0 and 1 <= k <= MAX_K:
                    pairs.add((k, t, b))
    return pairs


def main():
    total = endpoints = cases = 0
    for q in range(1, 16, 2):
        for c in range(1, 2*q + 1):
            if gcd(c, q) != 1:
                continue
            a, b = residual_pairs(q, c), word_pairs(q, c)
            assert a == b, (q, c, sorted(a ^ b)[:5])
            total += len(a)
            endpoints += sum(r in (0, 2*q) for _, _, r in a)
            cases += 1
    print(f"{cases} start types, {total} branch pairs, {endpoints} extreme endpoints")


if __name__ == "__main__":
    main()
