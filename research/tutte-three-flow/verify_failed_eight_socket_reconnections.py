"""Check which failed two-vertex reconnections can share one eight-socket exterior."""

from collections import Counter
from itertools import combinations

from verify_euler_word_matching_parity import perfect_matchings


def mask(items):
    return sum(1 << i for i in items)


def mates_across(pairing, side):
    return all(((side >> a) ^ (side >> b)) & 1 for a, b in pairing)


def mates_within(pairing, side):
    return all(not (((side >> a) ^ (side >> b)) & 1) for a, b in pairing)


def main():
    partitions = [mask(c) for c in combinations(range(8), 4) if 0 in c]
    pairings = list(perfect_matchings(list(range(8))))
    assert len(partitions) == 35 and len(pairings) == 105
    # For each matching, record exactly the projective equipartitions it accepts.
    compatible = [mask(i for i, s in enumerate(partitions) if mates_across(m, s))
                  for m in pairings]
    traces_balanced_on = [mask(i for i, t in enumerate(partitions) if (s & t).bit_count() == 2)
                          for s in partitions]

    # No culled matching, or all nine closures internal to one width-three cut.
    available = [list(range(len(pairings)))]
    available.extend([[i for i, m in enumerate(pairings) if not mates_within(m, cut)]
                      for cut in partitions])
    assert all(len(row) == 96 for row in available[1:])
    trials = Counter()
    for i, j in combinations(range(len(partitions)), 2):
        s, t = partitions[i], partitions[j]
        intersection = traces_balanced_on[i] & traces_balanced_on[j]
        overlap = min((s & t).bit_count(), (s & (255 ^ t)).bit_count())
        if overlap == 2:
            cells = (s & t, s & (255 ^ t), (255 ^ s) & t, 255 ^ (s | t))
            transversals = mask(k for k, u in enumerate(partitions)
                                if all((u & cell).bit_count() == 1 for cell in cells))
            assert transversals.bit_count() == 8
            assert (intersection ^ transversals).bit_count() == 1
            # Check that T and the optional diagonal are the complete alternatives.
            assert sum((transversals & ~b) == 0 for b in traces_balanced_on) == 3
            assert sum((intersection & ~b) == 0 for b in traces_balanced_on) == 2
        for usable in available:
            options = [intersection & compatible[k] for k in usable]
            if overlap == 1:
                assert 0 in options
                trials["impossible overlapping pair"] += 1
            else:
                assert all(options)
                forced = 0
                for support in options:
                    if support.bit_count() == 1:
                        forced |= support
                assert forced == transversals
                trials["all eight transversals forced"] += 1

    # The nine residual matchings after pairing the exchanged labels. Every
    # partial matching on six labels extends to a full one, so testing all
    # full forbidden matchings includes the worst case of the laminar-cut test.
    triad = mask([0, 1, 2])
    six = list(perfect_matchings(list(range(6))))
    choices = [m for m in six if sum(bool(((triad >> a) ^ (triad >> b)) & 1)
                                     for a, b in m) == 1]
    assert len(choices) == 9
    kept = [sum(set(candidate).isdisjoint(forbidden) for candidate in choices)
            for forbidden in six]
    assert min(kept) > 0
    # The bare-wire exterior is an actual tensor at the algebraic bound.
    for m_ports in pairings:
        traces = mask(i for i, t in enumerate(partitions) if mates_across(m_ports, t))
        assert all(traces & row for row in compatible)
        assert sum((traces & ~row) == 0 for row in traces_balanced_on) == 3
        # The extremal rank-four system has a width-three cut for each pair.
        # Its only realized traces are constant on each pair.
        equated = mask(i for i, t in enumerate(partitions) if mates_within(m_ports, t))
        assert equated.bit_count() == 3
        assert sum((equated & ~row) == 0 for row in traces_balanced_on) == 8
        avoiding = [i for i, m in enumerate(pairings) if set(m).isdisjoint(m_ports)]
        assert len(avoiding) == 60 and all(compatible[i] & equated for i in avoiding)
    print("Overlap/cut checks:", dict(trials))
    print("Each of the 15 forbidden full matchings leaves at least", min(kept),
          "of nine crossing choices. All 105 paired-label controls passed both extremal counts.")


if __name__ == "__main__":
    main()
