"""Second implementation of the level maxima. Python 3.9+ with NumPy."""
from itertools import islice

import numpy as np

from check import TABLE


def rooted(n):
    """Start at vertex 0. Scan discovered vertices and label new P, then Q, targets."""
    def step(i, p, q, seen):
        if i == n:
            if seen == n:
                yield p, q
            return
        if i >= seen:
            return
        for a in range(min(seen+1, n)):
            if a == i or a in p:
                continue
            r = max(seen, a+1)
            for b in range(min(r+1, n)):
                if b == i or b == a or b in q:
                    continue
                yield from step(i+1, p+(a,), q+(b,), max(r, b+1))
    return step(0, (), (), 1)


def replay(n):
    count = 0
    m = 2**n
    iterator = rooted(n)
    bits = (np.arange(m)[:, None] >> np.arange(n)) & 1
    sizes = bits.sum(axis=1)
    high = np.zeros(n+1, dtype=np.int64)
    while batch := list(islice(iterator, 256)):
        count += len(batch)
        arr = np.asarray(batch, dtype=np.int8)
        f = np.where(bits[None, :, :], arr[:, 1:2, :], arr[:, :1, :]).reshape(-1, n)
        # Count weak components of every map by merging labels.
        labels = np.broadcast_to(np.arange(n, dtype=np.int8), f.shape)
        idx = np.arange(len(f))
        for i in range(n):
            u = labels[:, i]
            v = labels[idx, f[:, i]]
            labels = np.where(labels == u[:, None], v[:, None], labels)
        cycles = (labels == np.arange(n)[None, :]).sum(axis=1, dtype=np.int64)
        x = (1 << cycles).reshape(-1, m)
        # The value at a corner is 2^n times the corresponding entry of x.
        # Walsh inversion divides by 2^n, so no further scaling is required.
        for j in range(n):
            t = x.reshape(-1, 2, 2**j)
            a = t[:, 0, :].copy()
            t[:, 0, :] += t[:, 1, :]
            t[:, 1, :] = a-t[:, 1, :]
        x *= x
        levels = [x[:, sizes == j].sum(axis=1).max() for j in range(n+1)]
        high = np.maximum(high, levels)
    return count, list(high)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    for order, _, _, *values in TABLE:
        total, found = replay(order)
        assert found == values
        print(order, total, "all levels match", flush=True)
