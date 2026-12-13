"""Exact replay for n=e=0 assuming that the cubic support avoids F."""

from itertools import product
from pathlib import Path

# First twelve entries partition the graph. G, + and - are additional sets.
NAMES = "ApCRSUZWrcPOG+-"
A, TIP, C, R, S, U, Z, W, RS, CS, P, O, G, X, Y = range(15)
SIZES = (2, 1, 3, 3, 12, 12, 3, 3, 6, 6, 12, 36, 12, 6, 6)


def base(h):
    # Class, membership in G, neighbour counts through the G column.
    yield A, 0, [1, 1, 0, 0, 6, 6, 0, 0, 0, 0, 0, 0, 0]
    yield TIP, 0, [2, 0, 0, 0, 0, 0, 0, 0, 6-h, 6-h, h, h, 12]
    yield C, 0, [0, 0, 0, 2, 4, 0, 2, 0, 0, 2, 4, 0, 2]
    yield R, 0, [0, 0, 2, 0, 0, 4, 0, 2, 2, 0, 4, 0, 2]
    for m in range(3):
        yield S, 0, [1, 0, 1, 0, 0, 2, 1, 0, 2-m, 3-m, m, 4+m, 1]
        yield U, 0, [1, 0, 0, 1, 2, 0, 0, 1, 3-m, 2-m, m, 4+m, 1]
    for k, c, r in ((Z, 2, 0), (W, 0, 2), (RS, 0, 1), (CS, 1, 0),
                    (P, 1, 1), (O, 0, 0)):
        for g, a, b, m in product(range(2), range(3), range(3), range(6)):
            if k in (Z, W) and g:
                continue
            if k != O and (a, b) != (int(k == RS), int(k == CS)):
                continue
            if abs(a-b) > 1:
                continue
            w = [0, g, c, r, 2-g+c-r, 2-g-c+r, a, b,
                 4+g-c-2*r-2*b-m, 4+g-2*c-r-2*a-m, m]
            w.extend([14-sum(w), 2-g])
            if min(w) >= 0:
                yield k, g, w


def types(h, eps, d, j):
    # In each tuple: name, class, local quantities, their neighbour sums,
    # global quantities, and extra indicators of sets of prescribed size.
    for k, g, counts in base(h):
        a, b, m = counts[Z], counts[W], counts[P]
        sign = a-b if k == O else 0
        bp, bm = a+counts[RS], b+counts[CS]
        if sign:
            own, other = (bp, bm) if sign > 0 else (bm, bp)
            other_z = b if sign > 0 else a
            if own != 3+other or other_z > d or other-other_z > eps-d:
                continue
            pairs = [(0, 3)] if sign > 0 else [(3, 0)]
        elif k in (Z, W, RS, CS):
            limit = d if k in (Z, W) else eps-d
            pairs = [(i + 2*(k in (Z, RS)), i + 2*(k in (W, CS)))
                     for i in range(1+limit)]
        elif k in (A, C, R):
            pairs = [(0, 0)]
        elif k == TIP:
            pairs = [(j, j)]
        else:
            pairs = [(0, 0), (1, 1), (2, 2)]
        for x, y in pairs:
            # The argument before the finite check excludes high sites in O.
            if k == O and x+y == 4:
                continue
            q = [int(i == k) for i in range(12)] + [g, int(sign > 0), int(sign < 0)]
            w = counts + [x, y]
            assert sum(w[:12]) == 14
            high, zero = int(x+y == 4), int(x+y == 0)
            values = q + w + [zero-high]
            targets = w + [12*q[i]+2*SIZES[i]-w[i] for i in range(15)]
            targets.append(4-5*abs(sign)-2*(zero-high))
            joint = int(k == O and a == b == 2)
            global_row = q + [g*q[O], g*q[P], high, zero]
            global_row += [high*q[i] for i in (Z, W, RS, CS)]
            for i in (X, Y):
                global_row += [g*q[i], min(bp, bm)*q[i]]
            global_row.append(joint)
            extra = [(q[i], SIZES[i]) for i in range(12)]
            for i, v in ((RS, 6-h), (CS, 6-h), (P, h), (O, h)):
                extra.extend([(q[i]*g, v), (q[i]*(1-g), SIZES[i]-v)])
            for i, v in ((Z, d), (W, d), (RS, eps-d), (CS, eps-d)):
                extra.extend([(q[i]*high, v), (q[i]*(1-high), SIZES[i]-v)])
            extra.extend([(joint, 3-d), (int(k == O and a == b == 1), 6),
                          (int(k == O and a == b == 0), 15+d),
                          (int(k == O and not sign and g), h-2*j),
                          (int(high and k in (S, U, P, O)), 3-2*eps-(j == 2))])
            for i in (X, Y):
                extra.extend([(q[i]*g, j), (q[i]*(1-g), 6-j),
                              (q[i]*min(bp, bm), eps), (q[i]*(b if i == X else a), d)])
            assert all(v in (0, 1) and total >= 0 for v, total in extra)
            assert all(0 <= values[i] <= 6 and 0 <= targets[i] <= 84 for i in INDEX)
            if any(v and total == 0 for v, total in extra):
                continue
            singles = {i for i, (v, total) in enumerate(extra) if v and total == 1}
            name = NAMES[k] + 'g'*g + f'{a}{b}{m}-{x}{y}'
            yield name, k, values, targets, global_row, singles


def compatible(left, right):
    _, _, u, t, p, a = left
    _, _, v, s, q, b = right
    if a & b or (p[-1] and q[-1]):
        return False
    if any(u[i] > s[i] or v[i] > t[i] for i in range(30)):
        return False
    # Adjacent vertices can have at most one common neighbour.
    forced = [max(0, u[i+15]+v[i+15]-SIZES[i]) for i in range(15)]
    return sum(forced[:12]) <= 1 and sum(forced[X:]) <= 1 and forced[G] <= 1


# A byte for each count. Every entry is at most 6, so even a sum
# over 14 neighbours is at most 84. A negative component difference
# is detected by the high bit in its least significant failing byte.
INDEX = (G, X, Y, 15+Z, 15+W, 15+P, 15+X, 15+Y)
GUARD = int.from_bytes(bytes([128])*8)


def pack(row):
    return int.from_bytes(bytes(row[i] for i in INDEX))


def support(target, options):
    # Use a type as often as desired. The bit union for a partial sum tells
    # which types occur in at least one way of making that sum.
    slots = sorted([options[k] for k in range(12) for _ in range(target[k])], key=len)
    if any(not z for z in slots):
        return 0
    limits = []
    low = high = 0
    for choices in reversed(slots):
        limits.append((low, high))
        for shift in range(0, 64, 8):
            vals = [(v >> shift) & 255 for v, _ in choices]
            low += min(vals) << shift
            high += max(vals) << shift
    states = {pack(target): 0}
    for choices, (lo, hi) in zip(slots, reversed(limits)):
        new = {}
        for amount, used in states.items():
            for w, flag in choices:
                diff = amount-w
                if ((diff-lo) | (hi-diff)) & GUARD:
                    continue
                new[diff] = new.get(diff, 0) | used | flag
        states = new
    return states.get(0, 0)


def survivors(rows):
    adj = [{j for j, r in enumerate(rows) if compatible(t, r)} for t in rows]
    words = [pack(t[2]) for t in rows]
    work = set(range(len(rows)))
    while work:
        i = work.pop()
        options = [[] for _ in range(12)]
        for j in adj[i]:
            options[rows[j][1]].append((words[j], 1 << j))
        good = support(rows[i][3], options)
        for j in list(adj[i]):
            if not good >> j & 1:
                adj[i].discard(j)
                adj[j].discard(i)
                work.add(j)
    return adj


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def check(par, weights):
    h, eps, d, j = par
    rows = list(types(*par))
    assert len({a[0] for a in rows}) == len(rows)
    adj = survivors(rows)
    active = [i for i, a in enumerate(adj) if a]
    if not active:
        return 0
    global_target = list(SIZES) + [h, h, 3, 24, d, d, eps-d, eps-d,
                                   j, eps, j, eps, 3-d]
    g = weights['all']
    local = [weights.get(a[0], [0]*31) for a in rows]
    vmin = min(dot(g, rows[i][4])-dot(local[i], rows[i][3]) for i in active)
    emin = min(dot(local[i], rows[k][2])+dot(local[k], rows[i][2])
               for i in active for k in adj[i] if i <= k)
    margin = 99*vmin+693*emin-dot(g, global_target)
    assert margin > 0, (par, len(active), vmin, emin, margin)
    return margin


def main():
    text = Path(__file__).with_name('cubic-cases.txt').read_text()
    todo = {(h, eps, d, j) for h in range(3, 7) for eps in range(2)
            for d in range(1+eps) for j in range(1+min(h//2, 2))}
    margins = []
    for block in text.strip().split('\n\n'):
        key, *lines = block.splitlines()
        par = tuple(map(int, key.split()))
        todo.remove(par)
        weights = {}
        for line in lines:
            name, *w = line.split()
            weights[name] = list(map(int, w))
        m = check(par, weights)
        if m:
            margins.append(m)

    assert not todo
    print('33 cases,', 33-len(margins), 'empty and', len(margins),
          'certificates, minimum margin', min(margins))


if __name__ == '__main__':
    main()
