"""Measure endpoint hits on one dyadic interval. A histogram gives exact survivor counts."""

from argparse import ArgumentParser
from array import array
from bisect import bisect_left, bisect_right
from itertools import accumulate
from math import exp, fsum, log, log1p

from check_doubling import greedy


def measure(scale, terms):
    end_limit = bisect_right(terms, 2 * scale)
    marks = list(accumulate(terms[:end_limit], initial=0))
    missing = end_limit + 1
    first = array("I", [missing]) * scale

    def block_indices(end):
        # X < marks[end] - marks[start] <= 2X, with length >= 2.
        first_start = bisect_left(marks, marks[end] - 2 * scale, 0, end - 1)
        stop = bisect_left(marks, marks[end] - scale, first_start, end - 1)
        return range(first_start, stop)

    for end in range(2, end_limit + 1):
        for start in block_indices(end):
            slot = marks[end] - marks[start] - scale - 1
            if first[slot] == missing:
                first[slot] = end

    removed = [0] * (missing + 1)
    for when in first:
        removed[when] += 1
    survivors = [scale - count for count in accumulate(removed)]
    atoms = set(terms[bisect_right(terms, scale):end_limit])
    assert {scale + 1 + index for index, when in enumerate(first) if when == missing} == atoms

    total_blocks = 0
    remote = []
    for end in range(2, end_limit + 1):
        cutoff = 9 * end // 10
        starts = block_indices(end)
        total_blocks += len(starts)
        hits = sum(first[marks[end] - marks[start] - scale - 1] > cutoff for start in starts)
        remote.append(hits / survivors[cutoff])
    immediate = [removed[j] / survivors[j - 1] for j in range(1, end_limit + 1)]
    log_survival = fsum(log1p(-p) for p in immediate)
    assert abs(log_survival - log(len(atoms) / scale)) < 1e-11
    mean = total_blocks / scale
    return len(atoms), mean, fsum(immediate) / mean, fsum(remote) / mean, exp(log_survival)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("scales", type=int, nargs="*", default=[1024, 8192, 65536])
    args = parser.parse_args()
    if min(args.scales) < 16:
        parser.error("choose scales of at least 16")
    data = greedy(2 * max(args.scales))
    for scale in args.scales:
        atoms, mean, immediate_ratio, remote_ratio, survival = measure(scale, data)
        print(f"X={scale} atoms={atoms} survival={survival:.6f} mean={mean:.6f} "
              f"immediate/mean={immediate_ratio:.6f} remote/mean={remote_ratio:.6f}")
