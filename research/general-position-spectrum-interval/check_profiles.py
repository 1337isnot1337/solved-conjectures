"""Larger tests of the profile-shrinking argument with exact set operations."""


def check(ok, *why):
    if not ok:
        raise ValueError(why)


def passages(rows, s):
    """Represent R by its s sets of possible heads."""
    targets = [0]*s
    for p in rows:
        for a in range(s):
            if not p >> a & 1:
                targets[a] |= p
    return targets


def reduce_rows(rows, s, expected=None):
    """Take the first available shrink until stable."""
    r = len(rows)
    relation = passages(rows, s)
    # For each b, column[b] is the set of vertices whose profile contains b.
    column = [sum(1 << i for i, p in enumerate(rows) if p >> b & 1) for b in range(s)]
    steps = 0
    while True:
        private = [set() for p in rows]
        closure = [0]*s
        for b in range(s):
            for a in range(s):
                witnesses = column[b] & ~column[a]
                check(bool(relation[a] >> b & 1) == bool(witnesses), a, b)
                if not witnesses:
                    closure[b] |= 1 << a
                elif witnesses.bit_count() == 1:
                    private[witnesses.bit_length()-1].add(b)
        for i, heads in enumerate(private):
            new = 0
            for b in heads:
                new |= closure[b]
            if new != rows[i]:
                check(new & ~rows[i] == 0, i)
                for b in range(s):
                    if (new ^ rows[i]) >> b & 1:
                        column[b] ^= 1 << i
                rows[i] = new
                steps += 1
                break
        else:
            break
    check(passages(rows, s) == relation, s, r)
    if expected is not None:
        check(sorted(rows) == sorted(expected), s, r)
    m = sum(bool(p) for p in rows)
    single = sum(len(heads) == 1 for heads in private)
    size = min(2, m)
    for b in range(s):
        group = [i for i, heads in enumerate(private) if b in heads]
        size = max(size, len(group))
        for i in group:
            check(len(private[i]) > 1 or len(group) == 1, b, i)
            for j in group:
                check(i == j or rows[i] & ~rows[j], b, i, j)
    check(2*(m-single) <= (s-single)*size, m, single, size)
    check((size+r-m)*s >= 2*r, r, s)
    # The lower certificate meets or abuts the balanced clone construction.
    check(size+r-m+1 >= 2*((r+s)//(s+1)), r, s)
    return steps, m, size


def grid(k):
    """A k by k stable family on 4k labels, with two private heads per row."""
    a = (1 << k)-1
    c = a << (2*k)
    return [(a ^ (1 << i)) | (1 << (k+j)) | (c ^ (1 << (2*k+j))) | (1 << (3*k+i))
            for i in range(k) for j in range(k)]


def examples():
    for k in (10, 12, 16):
        stable = grid(k)
        yield 4*k, stable[:], stable
        # Duplicate rows, singleton profiles and initially empty rows.
        units = [1 << (4*k+i) for i in range(3)]
        yield 4*k+3, stable[:k] + stable + units + [0], stable + units + [0]*(k+1)
        # A dense family of cuts on 4k labels with private pairs (i,3k+j).
        a = (1 << (3*k))-1
        dense = [(a ^ (1 << i)) | (1 << (3*k+j)) for i in range(3*k) for j in range(k)]
        yield 4*k, dense, None
        # Each bit expands to two equivalent labels in the preorder.
        a = (1 << k)-1
        tied = [sum(3 << (2*i) for i in range(2*k) if p >> i & 1) for p in
                [(a ^ (1 << i)) | (1 << (k+j)) for i in range(k) for j in range(k)]]
        yield 4*k, tied, None


if __name__ == "__main__":
    cases = moves = 0
    for s, rows, expected in examples():
        steps, final, size = reduce_rows(rows, s, expected)
        print("s, r, changes, nonempty, certificate", s, len(rows), steps, final, size+len(rows)-final)
        cases += 1
        moves += steps
    check((cases, moves) == (12, 2038), cases, moves)
    print(cases, "families,", moves, "profile changes")
