"""Finite checks for trailing.md. Python 3.10+, standard library only."""

from itertools import combinations, combinations_with_replacement, product
from random import Random


def first_level_checks():
    """Exact maxima for n=3, D=2 and just level one active."""
    maxima = []
    for r in (2, 3):
        rows = list(product(range(3), repeat=r))
        candidates = {(1 << len(rows)) - 1}
        for first in range(r):
            # Choose a target and one forbidden target symbol for each
            # value of the first coordinate. Every smaller fibre also fits.
            masks = set()
            for target in range(r):
                if first == target:
                    continue
                for omit in product(range(3), repeat=3):
                    masks.add(sum(1 << j for j, row in enumerate(rows)
                                  if row[target] != omit[row[first]]))
            candidates = {c & mask for c in candidates for mask in masks}
        maxima.append(max(map(int.bit_count, candidates)))
    if maxima != [6, 12]:
        raise ValueError(maxima)
    return maxima


def cover_checks():
    """Covering and maximal enlargement on small union-closed families."""
    total = 0
    for m in range(1, 5):
        full = (1 << m) - 1
        points = [1 << i for i in range(m)]
        for code in range(1 << full):
            safe = {0} | {i for i in range(1, full + 1) if code >> (i - 1) & 1}
            if any(x | y not in safe for x in safe for y in safe):
                continue
            free = {s for s in range(full + 1) if all(t & ~s for t in safe if t)}
            for s in free:
                outside = [x for x in points if not s & x]
                if any(s | x in free for x in outside):
                    continue
                # Assign each outside point its first available safe set.
                labels = [(x, min(t for t in safe if t and not (t & ~(s | x))))
                          for x in outside]
                u0 = 0
                for _, t in labels:
                    if t & s & ~u0:
                        u0 |= t
                h = (u0 & s).bit_count()
                unused = full & ~(s | u0)
                if u0 not in safe or unused.bit_count() < m - s.bit_count() - h:
                    raise ValueError((safe, s, u0))
                # Hold fixed some points outside U0. Their unused indices
                # play the role of N. Take the largest safe set avoiding them.
                for fixed in range(full + 1):
                    if fixed & u0:
                        continue
                    u = 0
                    for t in safe:
                        if not t & fixed:
                            u |= t
                    if u not in safe or any(u | x not in safe for x in outside
                                             if x & fixed & unused):
                        raise ValueError((safe, s, u0, fixed, u))
                    y = full & ~(fixed | u)
                    while y:
                        # A nonempty remainder must fail to extend U.
                        if u | y in safe:
                            raise ValueError((safe, u, y))
                        y &= y - 1
                    total += 1
    return total


def boundary_checks():
    """Test possible targets at r=3b-1 for b from 2 to 5."""
    total = 0
    for b in range(2, 6):
        base = range(b)
        extra = list(range(2 * b, 3 * b - 1))
        for labels in product(range(-1, b), repeat=b - 1):
            # Each mate b+i forms a safe pair with i. Each extra point
            # is safe alone (-1) or in a pair with its specified label.
            safe = [{i, b + i} for i in base]
            safe += [{x} if j == -1 else {x, j} for x, j in zip(extra, labels)]

            def candidates(prefix):
                # Permit every possible split and discard all protected targets.
                possible = []
                for split in range(1, b + 1):
                    known = set(prefix[:split])
                    protected = set.union(set(), *(s for s in safe if not s & known))
                    possible += [(split, x) for x in set(range(3 * b - 1)) - known - protected]
                return possible

            for i in base:
                if candidates(extra + [i]) != [(b, b + i)]:
                    raise ValueError((b, labels, i))
            i = next(i for i in base if i not in labels)
            if candidates(extra[:-1] + [i, b + i]) != [(b - 1, b + i)]:
                raise ValueError((b, labels, i))
            total += 1
    return total


def workload_checks(costs):
    """Compare longest-job deletion to the minimum-slot recurrence."""
    length = len(costs)
    best = [0] + [length+1]*length
    kept = []
    seen = [0]*15
    for j, work in enumerate(costs, 1):
        for i in range(j, 0, -1):
            end = best[i-1] + work
            if end <= j:
                best[i] = min(best[i], end)
        kept.append(work)
        if sum(kept) > j:
            kept.remove(max(kept))
        if best[len(kept)] > j:
            raise ValueError((costs, j, kept))
        restricted = 0
        for t in range(2, 15):
            seen[t] += work <= t
            restricted += t*kept.count(t)
            if restricted <= seen[t] - t:
                raise ValueError((costs, j, kept, t))
    return max(i for i in range(length+1) if best[i] <= length)


def deadline_checks():
    """Test the workload estimate and extremal deadline lists."""
    tested = 0
    for length in range(1, 9):
        for jobs in product(range(2, 6), repeat=length):
            k = workload_checks(jobs) + 1
            for t in range(2, 15):
                lower = (t-1)*length - ((t+1)**2//4)*(k-1) - t*(t-1)//2
                if sum(jobs) - 2*length < lower:
                    raise ValueError((jobs, k, t))
            tested += 1


    for k in range(1, 21):
        jobs = list(range(2, 7)) + [7]*(7*k-6) + list(range(8, 15))
        attachments = sum(jobs) - 2*len(jobs)
        if workload_checks(jobs) != k-1 or attachments != 35*k+43:
            raise ValueError(k)
        for t in (13, 14):
            if attachments != (t-1)*len(jobs) - ((t+1)**2//4)*(k-1) - t*(t-1)//2:
                raise ValueError((k, t))
    return tested


def cutoff(b):
    if b == 2:
        return 5
    if b >= 79:
        return (94*b + 122)//37
    e = next(i for i in range(12) if (i+1)*(i+2)//2 >= b)
    return (5*b + e + 1)//2


def schedule_bounds():
    """At the cutoff, check the workload estimate for every positive deficit."""
    total = 0
    for b in range(3, 501):
        r = cutoff(b)
        z = 2*r-5*b
        for delta in range(1, 3*b-r+1):
            # Twice the lower bound for each t, using a >= 0.
            bounds = [2*(t-1)*(z+2*delta) - ((t+1)**2//4)*(delta-1) - t*(t-1)
                      for t in range(2, 15)]
            if max(bounds) <= 2*(b-delta) or z < 1:
                raise ValueError((b, r, delta, z))
            total += 1
    return total


def transfer_trial(gen, b):
    """Construct a prefix and directly check every possible conditioning cut."""
    r = cutoff(b)
    h = gen.randint((r-b)//2 + 1, b)
    delta = gen.randint(1, 2*h+b-r)
    p = r-b-h+delta
    f = gen.randint(p, h)
    n = b-delta
    # The first p sets cover H. No set covers two of the distinguished
    # points 0,...,p-1, so no smaller cover is possible.
    sets = [{i} for i in range(p)] + [set() for _ in range(n)]
    for x in sets[p:]:
        if gen.randrange(6):
            x.add(gen.randrange(p))
    reserved = set()
    for j in range(p, f):
        for _ in range(gen.randint(1, 4)):
            sets[gen.randrange(p)].add(j)
        reserved.add(min(i for i in range(p) if j in sets[i]))
        for _ in range(gen.randint(0, 3)):
            sets[gen.randrange(p, p+n)].add(j)
    candidates = set(range(p)) - reserved
    u = gen.choice((b+1, 2*b, r+1))
    order = list(range(h))
    gen.shuffle(order)
    if gen.randrange(3):
        # Earlier candidates have harder deadlines.
        order.sort(key=lambda x: x not in candidates)
        order.extend([None]*(u-h))
    else:
        order.extend([None]*(u-h))
        gen.shuffle(order)
    slots = [j for j, x in enumerate(order[:b]) if x is None or x < f]
    prefix = [None if j in slots else x for j, x in enumerate(order[:b])]
    v = len(slots)-n
    chosen = set()
    extra = set(range(p, p+n))
    if v > 0:
        late = [x for x in candidates if x not in order[:b]]
        chosen.update(late[:v])
        if len(late) < v:
            k = (v-len(late)+1)//2
            early = [x for x in order[:b] if x in candidates]
            # Minimum workload for each feasible candidate count.
            best = {0: (0, [])}
            for x in early:
                work = 2 + sum(x in sets[y] for y in extra)
                for i in sorted(best, reverse=True):
                    size, seq = best[i]
                    finish = size + work
                    if (finish <= slots.index(order.index(x))+1
                            and finish < best.get(i+1, (10**6,))[0]):
                        best[i+1] = (finish, seq+[x])
            chosen.update(best[k][1])
    before = [x for x in order[:b] if x in chosen]
    for x in before:
        prefix[order.index(x)] = x
    fillers = list(chosen)
    for x in before:
        group = [x] + [y for y in extra if x in sets[y]]
        fillers.remove(x)
        extra.difference_update(group)
        for j in group:
            prefix[prefix.index(None)] = h+j
    for j in fillers:
        prefix[prefix.index(None)] = h+j
    for j in extra:
        if None not in prefix:
            break
        prefix[prefix.index(None)] = h+j
    if None in prefix or len(set(prefix)) != b:
        raise ValueError(prefix)
    known = set()
    stars = [x | {h+i} for i, x in enumerate(sets)]
    retained = chosen | set(range(f, h))
    for j in range(1, b+1):
        known.add(prefix[j-1])
        if not (known & set(range(h))) <= set(order[:j]):
            raise ValueError((prefix, j, order))
        safe = set().union(*(x for x in stars if not x & known))
        if set(range(r)) - known - safe - retained:
            raise ValueError((prefix, j, order, sets))
    return 1


def extension_checks():
    """Extend unions of stars while excluding prescribed outside indices."""
    total = 0
    for h in range(4):
        for m in (h + 2, h + 3):
            for rows in combinations_with_replacement(range(1 << h), m):
                # Mask P has one bit per outside index. Its union has
                # the chosen outside points plus the covered subset of I.
                cover = [0] * (1 << m)
                sizes = [0] * (1 << m)
                for p in range(1, 1 << m):
                    j = p.bit_length() - 1
                    cover[p] = cover[p ^ (1 << j)] | rows[j]
                    sizes[p] = p.bit_count() + cover[p].bit_count()
                for c in range(h + 1, m):
                    candidates = [s for s, size in enumerate(sizes) if size == c]
                    for p in range(1 << m):
                        if p.bit_count() > c - h - 1:
                            continue
                        extensions = [s for s in candidates if p & s == p]
                        for n in range(1 << m):
                            if not n & p and n.bit_count() <= m - c:
                                if not any(not s & n for s in extensions):
                                    raise ValueError((h, m, rows, c, p, n))
                                total += 1
    return total


def greedy_checks():
    """Enumerate all prefixes of chosen lines, including ties."""
    total = 0
    for prime in (2, 3, 5):
        # Points (x,y) mapped to prime*x + y.
        h = prime**2
        rows = [{prime*x + (a*x+b) % prime for x in range(prime)}
                for a, b in product(range(prime), repeat=2)]
        rows += [{prime*x+y for y in range(prime)} for x in range(prime)]
        # No t < prime chosen lines cover any further line.
        for t in range(1, prime):
            for i in range(t + 1):
                for prefix in combinations(range(len(rows)), i):
                    covered = set().union(*(rows[j] for j in prefix))
                    left = [r - covered for j, r in enumerate(rows) if j not in prefix]
                    if not all(left):
                        raise ValueError((prime, prefix))
                    if i < t:
                        for q in range(1, len(rows) - h + 1):
                            if max(map(len, left)) <= (t-i) // q:
                                raise ValueError((prime, prefix, q))
                            total += 1
    return total


def equality_checks():
    """Test the final extension when the lower count of covered points is tight."""
    total = 0
    for g in range(1, 3):
        for q in range(1, g + 1):
            k = 2*g - q
            width = 2 if q == 1 else 1
            choices = [u for u in range(1, 1 << k) if u.bit_count() <= width]
            # The first two possible values of L with p = min(d,g).
            for ell in (2, 5):
                b = ell + 2*g
                for zeros in range(q):
                    for rows in combinations_with_replacement(choices, b+1-zeros):
                        if k == 1:
                            if not all(rows):
                                raise ValueError((q, k, rows))
                        else:
                            z = min((1 << j for j in range(k)),
                                    key=lambda bit: sum(bool(x & bit) for x in rows))
                            rem = [x for x in rows if not x & z]
                            if not rem or len(rows)-len(rem) > ell+q+1:
                                raise ValueError((ell, q, k, rows))
                            # One nonempty row plus further residual rows must
                            # give k+1 new points in total, omitting z.
                            y = rem.pop()
                            states = {(1, y)}
                            for x in rem + [0]*zeros:
                                states |= {(n+1, mask | x) for n, mask in states}
                            if not any(n + mask.bit_count() == k+1 for n, mask in states):
                                raise ValueError((ell, q, k, rows, z))
                        total += 1
    return total


def threshold_checks():
    """Minimize the cover bound and check the cost interpolation."""
    cases = gaps = forced = 0
    for a in range(1, 21):
        for g in range(1, a + 1):
            b = a + g
            for d in range(1, a + 2):
                p = min(d, g)
                limit = p + 2*d - 1 + sum(j // p for j in range(1, d))
                values = [sum(1 + j // q for j in range(1, d + q))
                          for q in range(1, g + 1)]
                if limit != min(values) or limit < 3*d - 1:
                    raise ValueError((a, g, d, values))
                if d >= (a-g)//3 + 1 and limit < a - g:
                    raise ValueError((a, g, d))
                cases += 1
                if a >= 2 and limit >= a - g:
                    # Loss exponents for A=B=x and n=x^(r+3).
                    r = 2*b + d
                    loss = min((b + 1)*(r + 1), (a + 1)*(r + 1) + g)
                    older = [(a + 1)*(r + 1), g*(r + 2), 2*r + 4]
                    if g == 1:
                        older.append(3*r + 1 - a)
                    if loss < max(older) + g:
                        raise ValueError((a, b, d, loss, older))
                    gaps += 1
            for q in range(g):
                h = b - q
                for j in range(q + 1):
                    # Unknown positions and the extra indices are disjoint.
                    if not (h - (a - g) > g and g - j > 0 and b - (g-j) - j == a):
                        raise ValueError((a, g, q, h, j))
                    forced += 1
                for A, B in product((2, 3), repeat=2):
                    D = A * B
                    for n in (D+1, D*B, 2*D*B):
                        first = D**(b + 1)
                        second = n**g * D**(a + 1 - g) * A**g
                        count = n**(q+1) * D**(h-q-1) * A**(q+1)
                        if count**g != first**(g-q-1) * second**(q+1):
                            raise ValueError((a, g, q, A, B, n))
    return cases, gaps, forced


def word_checks():
    """Check projection injectivity for cyclic, constant and prime-field words."""
    total = 0
    for p in range(2, 6):
        for size in range(2, 6):
            for k in range(p):
                if k == 0:
                    words = [(0,) * p]
                elif k == 1:
                    words = [(x,) * p for x in range(size)]
                elif k == p - 1:
                    words = [x + (-sum(x) % size,) for x in product(range(size), repeat=k)]
                elif size in (2, 3, 5) and size >= p:
                    words = [tuple(sum(c * x**i for i, c in enumerate(row)) % size
                                   for x in range(p)) for row in product(range(size), repeat=k)]
                else:
                    continue
                for keep in combinations(range(p), k):
                    rows = {tuple(w[i] for i in keep) for w in words}
                    if len(rows) != size**k or len(words) != size**k:
                        raise ValueError((p, size, k, keep))
                    total += 1
    return total


if __name__ == "__main__":
    print("First-level maxima", *first_level_checks())
    print("Cover and enlargement checks", cover_checks())
    print("Boundary checks", boundary_checks())
    print("Deadline lists", deadline_checks())
    print("Slot bounds", schedule_bounds())
    gen = Random(9)
    print("Prefix checks", sum(transfer_trial(gen, b) for b in range(4, 41) for _ in range(20)))
    print("Cover extensions", extension_checks())
    print("Greedy checks", greedy_checks())
    print("Tight covers", equality_checks())
    print("Thresholds, gaps and charged steps", *threshold_checks())
    print("Word projections", word_checks())
