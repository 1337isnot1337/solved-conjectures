"""Exact finite examples for geometric-blocks.md. Python 3.12, standard library."""

from decimal import Decimal, localcontext


def require(ok, what):
    if not ok:
        raise ValueError(what)


def progression(left, count, q, b):
    """Use Q_s = count/log 2. Bound the real progression by integer arithmetic."""
    scale = 10**18
    degree = 2 * count
    with localcontext() as ctx:
        ctx.prec = 44
        seed = int(scale * (Decimal(2) ** (Decimal(1) / degree)))
    # The floating estimate is used only to guess the following certificate.
    require(seed**degree < 2 * scale**degree < (seed + 1)**degree, "root")
    low = left * seed
    high = left * (seed + 1)
    lo_sum = hi_sum = rounded = kept = 0
    terms = []

    def nearest(total, j):
        mult = (2 * (total - j * b * scale) + q * scale) // (2 * q * scale)
        return j * b + q * mult

    for _ in range(count):
        lower, upper = (left + q) * scale, (2 * left - q) * scale
        if lower <= low and high < upper:
            kept += 1
            lo_sum += low
            hi_sum += high
            new = nearest(lo_sum, kept)
            require(new == nearest(hi_sum, kept), "ambiguous rounding")
            value = new - rounded
            require(left <= value < 2 * left and value % q == b, "range")
            require(not terms or value > terms[-1], "order")
            terms.append(value)
            rounded = new
        else:
            require(high < lower or low >= upper, "ambiguous trimming")
        low = low * seed**2 // (scale**2)
        high = (high * (seed + 1)**2 + scale**2 - 1) // (scale**2)
    return terms


def sums_at_most(seq, cutoff, cap):
    """Scan by first summand. Only sums small enough to hit a point are needed."""
    for start, first in enumerate(seq):
        total = first
        for stop in range(start + 1, min(start + cap, len(seq))):
            total += seq[stop]
            if total > cutoff:
                break
            yield total


def stage(old, x, width, k, q, b, cap):
    parts = [progression(x << j, width << j, q, b) for j in range(k)]
    candidate = {v for part in parts for v in part}
    cutoff = (x << k) - 1
    raw = 0
    for part in parts:
        for value in sums_at_most(part, cutoff, len(part)):
            require(value not in candidate, "internal separation")
            raw += 1

    seq = list(old)
    initial = extra = 0
    for j, part in enumerate(parts):
        end = (x << (j + 1)) - 1
        bad = set(sums_at_most(seq, end, cap))
        allowed = [u for u in part if u not in bad]
        initial += len(part) - len(allowed)
        require(allowed, "unexpected empty piece")
        # The proof permits an empty piece. This example has none.
        total = allowed[0]
        suffix_hits = set()
        for v in reversed(seq):
            total += v
            if total > end:
                break
            suffix_hits.add(total)
        keep = [u for u in allowed if u not in suffix_hits]
        extra += len(allowed) - len(keep)
        seq.extend(keep)
    print(f"x={x} q={q} b={b}: raw windows {raw}, terms {len(candidate)}, "
          f"deleted {initial}+{extra}, retained {len(seq) - len(old)}")
    return seq


def independent_check(seq, cap):
    """Scan by last summand, testing the final list after all deletions."""
    values = set(seq)
    require(seq == sorted(values) and min(seq) > 0, "not strictly increasing")
    tested = 0
    for end, value in enumerate(seq):
        total = value
        for i in range(end - 1, max(-1, end - cap), -1):
            total += seq[i]
            if total > seq[-1]:
                break
            tested += 1
            require(total not in values, (i, end, total))
    print(f"checked {tested} windows on {len(seq)} final terms")


def main():
    # The old prefix is valid and has total below the new left endpoint.
    unrestricted = stage([1, 2, 4, 8, 18], 16384, 671, 4, 1, 0, 10**9)
    independent_check(unrestricted, len(unrestricted))

    # Three contiguous intervals. A length at most four cannot reach the
    # third one from the first alone. Adjacent intervals have different tags.
    short = []
    for j, (count, residue) in enumerate([(200, 3), (818, 2), (2813, 3)]):
        short = stage(short, 12288 * 4**j, count, 2, 6, residue, 4)
    independent_check(short, 4)


if __name__ == "__main__":
    main()
