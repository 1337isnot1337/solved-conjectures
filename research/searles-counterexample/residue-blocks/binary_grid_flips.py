"""Count flippable pairs in a binary block with extra positive weights."""

import argparse
from functools import lru_cache

from binary_blocks import fib
from extension_sweep import flippable_count
from flippable_sweep import submasks


@lru_cache(maxsize=65536)
def disjoint_prefix(difference, bound):
    """Count 0 <= x <= bound with x & (x + difference) == 0."""
    if bound < 0:
        return 0
    if difference == 0 or bound == 0:
        return 1
    half = difference // 2
    count = disjoint_prefix(half, bound // 2)
    if difference % 2:
        count += disjoint_prefix(half + 1, (bound - 1) // 2)
    return count


def unblocked_indices(first, second, scale, last, offsets, shifts, low, high):
    """Restrict indices a so scale*a+[first, second] is an adjacency."""
    left, right = sorted((first, second))
    for shift in shifts:
        for offset in offsets:
            first_blocker = (left + shift - offset) // scale + 1
            last_blocker = (right + shift - offset - 1) // scale
            if first_blocker > last_blocker:
                continue
            blocked_low = -last_blocker
            blocked_high = last - first_blocker
            if blocked_high < low or blocked_low > high:
                continue
            if blocked_low <= low:
                low = blocked_high + 1
            else:
                assert blocked_high >= high
                high = blocked_low - 1
            if low > high:
                return 1, 0
    return low, high


def grid_flips(binary_size, scale, extra_weights):
    """Count for distinct subset sums and binary weights scale * 2**i."""
    last = (1 << binary_size) - 1
    offsets = [0]
    for weight in extra_weights:
        offsets += [offset + weight for offset in offsets]
    full_extra_mask = len(offsets) - 1
    shifts = tuple(offsets)
    count = 0
    for h in range(binary_size):
        low, high = unblocked_indices(
            0, scale, scale, last, offsets, shifts, (1 << h) - 1, (1 << h) - 1
        )
        count += low <= high
    for left_mask, left in enumerate(offsets):
        for right_mask in range(left_mask + 1, len(offsets)):
            if left_mask & right_mask:
                continue
            right = offsets[right_mask]
            if left > right:
                earlier, later = right, left
            else:
                earlier, later = left, right
            free_mask = full_extra_mask ^ (left_mask | right_mask)
            shifts = tuple(offsets[mask] for mask in submasks(free_mask))
            gap = later - earlier
            if gap > scale * last:
                # Separated grids can meet only at the last and first indices.
                low, high = unblocked_indices(
                    earlier + scale * last, later, scale, last, offsets, shifts, 0, 0
                )
                count += low <= high
                continue

            floor, remainder = divmod(gap, scale)
            if remainder == 0:
                raise ValueError("subset sums must be distinct")
            for difference in (floor, floor + 1):
                low, high = unblocked_indices(
                    earlier + scale * difference,
                    later,
                    scale,
                    last,
                    offsets,
                    shifts,
                    0,
                    last - difference,
                )
                count += disjoint_prefix(difference, high) - disjoint_prefix(difference, low - 1)
    return count


def interior_terms(p, k, last, case):
    """Return the (difference, cutoff) terms in one of the four fractional cases."""
    difference = k - p
    if case == 0:
        translated_shift = p
        boundary = ((p + 1, difference - 1), (k + 1, p - 1))
        middle_boundary = (difference + 1, p - 1)
    elif case == 1:
        translated_shift = k
        boundary = ((p, difference - 1), (p + 1, k - 1))
        middle_boundary = (difference - 1, p)
    elif case == 2:
        translated_shift = k + 1
        boundary = ((p, k), (p + 1, difference - 1))
        middle_boundary = (difference + 1, p - 1)
    else:
        translated_shift = p + 1
        boundary = ((p, difference - 1), (k, p))
        middle_boundary = (difference - 1, p)
    cyclic = ((difference, last), (p + k + 1, last), (translated_shift, last))
    return (*cyclic, *boundary, middle_boundary)


def interior_two_extra_flips(binary_size, scale, t, u):
    """Count when both extra weights are below the binary span."""
    p, f = divmod(t, scale)
    k, r = divmod(u, scale)
    last = (1 << binary_size) - 1
    if not (0 < t < u < scale * last):
        raise ValueError("the extra weights must be ordered and below the binary span")
    if not f or not r or f == r or f + r == scale:
        raise ValueError("the four extra subset sums must have distinct residues")
    case = 2 * (f + r > scale) + (r < f)
    score = 0
    for d, bound in interior_terms(p, k, last, case):
        # The reflected blocker imposes the same bound on last - d - x.
        low, high = max(0, last - d - bound), min(last - d, bound)
        if low <= high:
            score += disjoint_prefix(d, high) - disjoint_prefix(d, low - 1)
    return score


@lru_cache(maxsize=65536)
def prefix_count_bounds(prefix_size, difference_prefix, bound_prefix):
    """Return coefficients bounding a clipped count with arbitrary suffix bits."""
    last = (1 << prefix_size) - 1
    high_counts = []
    for difference in (difference_prefix, difference_prefix + 1):
        total = last - difference
        low = max(0, total - bound_prefix)
        count = disjoint_prefix(difference, total) - disjoint_prefix(difference, low - 1)
        high_counts.append(count)
    return max(high_counts), sum(high_counts)


def interior_prefix_bounds(prefix_size, p, k, case):
    """Bound all counts sharing these prefixes of the two integer parts."""
    last = (1 << prefix_size) - 1
    difference = k - p
    p_or_next = (p, p + 1)
    k_or_next = (k, k + 1)
    diff = (difference - 1, difference)
    diff_plus_one = (*diff, difference + 1)
    # Each term lists its possible shift prefixes and an upper prefix for y.
    shared = ((diff, last), ((p + k, p + k + 1), last))
    rows = (
        (((p,), last), (p_or_next, difference), (k_or_next, p), (diff_plus_one, p)),
        (((k,), last), ((p,), difference), (p_or_next, k), (diff, p)),
        ((k_or_next, last), ((p,), k), (p_or_next, difference), (diff_plus_one, p)),
        ((p_or_next, last), ((p,), difference), ((k,), p), (diff, p)),
    )
    first = second = 0
    for prefixes, bound in (*shared, *rows[case]):
        options = [
            prefix_count_bounds(prefix_size, d, bound) for d in prefixes if 0 <= d <= last
        ]
        first += max((a for a, _ in options), default=0)
        second += max((b for _, b in options), default=0)
    return first, second


def suffix_carry_profiles(blocks, include_parity=False):
    """All joint carry patterns for two suffixes of a common binary length."""
    profiles = set()
    for block in blocks:
        for x in range(block):
            for y in range(block):
                delta = y - x
                profile = (
                    (x + 1) // block, (y + 1) // block,
                    (x - 1) // block, (y - 1) // block,
                    delta // block, (delta - 1) // block, (delta + 1) // block,
                    (x + y + 1) // block,
                )
                profiles.add((*profile, x % 2, y % 2) if include_parity else (*profile, 0, 0))
    return tuple(sorted(profiles))


SUFFIX_CARRIES = suffix_carry_profiles((1, 2, 4, 8, 16))
SUFFIX_CARRIES_WITH_PARITY = suffix_carry_profiles((4, 8, 16, 32), include_parity=True)


def correlated_terms(p, k, last, case, profile):
    """Return the (difference, cutoff, odd shift) terms for a joint profile."""
    p_up, k_up, p_down, k_down, a, a_down, a_up, sum_up, x, y = profile
    difference = k - p
    odd_difference = (y - x) % 2
    shared = ((difference + a, last, odd_difference), (p + k + sum_up, last, 1 - odd_difference))
    if case == 0:
        row = (
            (p, last, x), (p + p_up, difference + a_down, 1 - x),
            (k + k_up, p + p_down, 1 - y), (difference + a_up, p + p_down, 1 - odd_difference),
        )
    elif case == 1:
        row = (
            (k, last, y), (p, difference + a_down, x),
            (p + p_up, k + k_down, 1 - x), (difference + a_down, p, 1 - odd_difference),
        )
    elif case == 2:
        row = (
            (k + k_up, last, 1 - y), (p, k, x),
            (p + p_up, difference + a_down, 1 - x),
            (difference + a_up, p + p_down, 1 - odd_difference),
        )
    else:
        row = (
            (p + p_up, last, 1 - x), (p, difference + a_down, x),
            (k, p, y), (difference + a_down, p, 1 - odd_difference),
        )
    return (*shared, *row)


def correlated_prefix_bounds(prefix_size, p, k, case, use_parity=False):
    """Bound a prefix cell without choosing different carries for each term."""
    last = (1 << prefix_size) - 1
    first = second = 0
    profiles = SUFFIX_CARRIES_WITH_PARITY if use_parity else SUFFIX_CARRIES
    for profile in profiles:
        if p == k and (profile[4] < 0 or (case in (1, 3) and profile[5] < 0)):
            continue
        first_sum = second_sum = 0
        for d, bound, odd in correlated_terms(p, k, last, case, profile):
            if 0 <= d <= last and bound >= 0:
                initial, next_value = prefix_count_bounds(prefix_size, d, bound)
                if use_parity:
                    first_sum += next_value + odd * initial
                    second_sum += initial + next_value + odd * next_value
                else:
                    first_sum += initial
                    second_sum += next_value
        first = max(first, first_sum)
        second = max(second, second_sum)
    return first, second


def unresolved_prefixes(prefix_size, use_parity=False):
    """Yield cells outside the proved regions and the prefix Fibonacci bound."""
    if prefix_size > 8:
        candidates = (
            (2 * p + p_bit, 2 * k + k_bit, case)
            for p, k, case in unresolved_prefixes(prefix_size - 1, use_parity)
            for p_bit in (0, 1)
            for k_bit in (0, 1)
        )
    else:
        size = 1 << prefix_size
        candidates = (
            (p, k, case)
            for p in range(3 * size // 4)
            for k in range(max(p, (size - p - 1) // 2), size)
            for case in range(4)
        )
    size = 1 << prefix_size
    first_limit, second_limit = fib(prefix_size + 3), fib(prefix_size + 4)
    for p, k, case in candidates:
        if k < p or p >= 3 * size // 4 or p + 2 * k < size - 2:
            continue
        first, second = interior_prefix_bounds(prefix_size, p, k, case)
        if first > first_limit or second > second_limit:
            first, second = correlated_prefix_bounds(prefix_size, p, k, case)
            if first > first_limit or second > second_limit:
                if use_parity:
                    first, second = correlated_prefix_bounds(prefix_size, p, k, case, use_parity=True)
                    if first <= fib(prefix_size + 5) and second <= fib(prefix_size + 6):
                        continue
                yield p, k, case


def two_extra_max(binary_size):
    """Maximize using the proved exterior bound and four interior fraction cases."""
    size = 1 << binary_size
    last = size - 1
    best = fib(binary_size + 3), (8 * (2 * size // 3) + 6, 8 * size + 4)
    use_parity = binary_size >= 10
    prefix_size = min(binary_size - 2 if use_parity else binary_size, 12)
    block = 1 << (binary_size - prefix_size)
    fractions = ((1, 2), (2, 1), (3, 6), (6, 3))
    # The proved regions include p=0, p>=3*size/4, and p+2*k<last.
    for p_prefix, k_prefix, case in unresolved_prefixes(prefix_size, use_parity):
        f, r = fractions[case]
        for p in range(max(1, p_prefix * block), (p_prefix + 1) * block):
            low = max(p, (last - p + 1) // 2, k_prefix * block)
            for k in range(low, min(last, (k_prefix + 1) * block)):
                if p == k and f > r:
                    continue
                t, u = 8 * p + f, 8 * k + r
                score = interior_two_extra_flips(binary_size, 8, t, u)
                if score > best[0]:
                    best = score, (t, u)
    count, extra = best
    witness = (*(8 << i for i in range(binary_size)), *extra)
    assert flippable_count(witness) == count
    return count, witness


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=8)
    parser.add_argument("--start", type=int, default=1)
    args = parser.parse_args()
    if not 1 <= args.start <= args.through:
        parser.error("require 1 <= start <= through")
    for size in range(args.start, args.through + 1):
        score, weights = two_extra_max(size)
        print(
            f"binary={size} total={size + 2} exact_max={score} "
            f"Fibonacci={fib(size + 3)} witness={weights}",
            flush=True,
        )
