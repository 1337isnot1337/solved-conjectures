"""Check endpoint-only extensions in the two-terminal Gallai model.

Each word describes a component of the endpoint multigraph. The entries are
spoke masks: 0 = undominated, 1 = u, 2 = v, 3 = both. A two-vertex cycle has
parallel endpoint edges, representing two distinct private paths.
"""

from itertools import product

LABELS = (0, 1, 2)


def pairing(mask, used):
    return (0, 1) if mask == 3 and not used else (0,)


def attainable(word, cycle=False):
    """Transfer scan, including the initial incoming label on cycles."""
    profiles = set()
    for first in LABELS if cycle else (0,):
        states = {(first, 0, 0)}
        for i, mask in enumerate(word):
            nxt = set()
            for incoming, f, z in states:
                if incoming and not incoming & mask:
                    continue
                if i + 1 == len(word) and not cycle:
                    profiles.update((f, z + p) for p in pairing(mask, incoming))
                    continue
                for left, right in product(LABELS, repeat=2):
                    if left and (left == right or left == incoming or not left & mask):
                        continue
                    if i + 1 == len(word) and right != first:
                        continue
                    for p in pairing(mask, incoming | left):
                        nxt.add((right, f + (not (left or right)),
                                 z + bool(left and right) + p))
            states = nxt
        if cycle:
            profiles.update((f, z) for _, f, z in states)
    return profiles


def brute(word, cycle=False):
    """Independently assign each spoke to a path or leave it unused."""
    n = len(word)
    edges = [(i, (i + 1) % n) for i in range(n if cycle else n - 1)]
    inc = [[i for i, edge in enumerate(edges) if v in edge] for v in range(n)]
    spokes = [(v, label) for v, mask in enumerate(word)
              for label in LABELS[1:] if mask & label]
    ans = set()
    for allocation in product(*[[-1, *inc[v]] for v, _ in spokes]):
        attachment = [0] * len(edges)
        used = [0] * n
        occupied = set()
        for (v, label), i in zip(spokes, allocation):
            if i < 0:
                continue
            if attachment[i] & label or (v, i) in occupied:
                break
            occupied.add((v, i))
            attachment[i] |= label
            used[v] |= label
        else:
            f = attachment.count(0)
            z = attachment.count(3)
            optional = sum(mask == 3 and not use for mask, use in zip(word, used))
            ans.update((f, z + k) for k in range(optional + 1))
    return ans


def gap(word, cycle=False):
    """The explicit gap orientation's (free paths, transits) profile."""
    n = len(word)
    undominated = [i for i, mask in enumerate(word) if not mask]
    c = word.count(3)
    if not undominated:
        loss = not cycle and n > 1 and word[0] == word[-1] == 3
        return 0, c - loss
    if cycle:
        ends = undominated[1:] + [undominated[0] + n]
        loss = 0
    else:
        ends = undominated[1:]
        loss = int(word[0] == 3) + int(word[-1] == 3)
    f = 0
    for a, b in zip(undominated, ends):
        if any(word[j % n] == 3 for j in range(a + 1, b)):
            loss += 1
        else:
            f += 1
    return f, c - loss


def profile_suffices(n, du, dv, f, z):
    return 2*f <= n - max(du, dv) and 2*(z-f) >= du+dv-n


def main():
    scanned = compared = 0
    for n in range(1, 9):
        for word in product(range(4), repeat=n):
            for cycle in range(1 + (n > 1)):
                profiles = attainable(word, cycle)
                f, z = gap(word, cycle)
                assert (f, z) in profiles, (word, cycle, f, z)
                assert f == min(x for x, _ in profiles), (word, cycle, f)
                scanned += 1
                if n <= 5:
                    assert profiles == brute(word, cycle), (word, cycle)
                    compared += 1

    chain = (0, 0, 0, 0)
    bridge = (1, 2)
    assert not profile_suffices(8, 2, 2, *gap(chain))
    assert (3, 0) in attainable(chain)
    assert (0, 1) in attainable(bridge)
    assert (0, 0) in attainable(bridge)
    assert profile_suffices(8, 2, 2, 3, 1)
    bad = attainable((0, 1, 0, 2), True)
    good = attainable((1, 2), True)
    assert not any(profile_suffices(4, 1, 1, f, z) for f, z in bad)
    assert (1, 1) in good and profile_suffices(4, 1, 1, 1, 1)
    print(f"{scanned:,} gap checks; {compared:,} complete brute-force comparisons")


if __name__ == "__main__":
    main()
