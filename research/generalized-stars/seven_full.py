"""Extra clauses for the seven-coordinate argument with all six splits active."""

from functools import lru_cache
from itertools import permutations, product

from six_order import mask

LEVELS = tuple(range(1, 7))
POINTS = tuple(1 << i for i in range(7))
FULL = sum(POINTS)
INTERVALS = sorted(mask(LEVELS[i:j]) for i in range(6) for j in range(i + 1, 7))


def last_two(cnf, atoms, before):
    """Two final costs must have product greater than n d_6."""
    last = 1 << 6
    for t, u in product(INTERVALS, repeat=2):
        common = (t & u) & ~last
        rest = mask(LEVELS) & ~(t | u)
        if not t & u & last:
            rest |= last
        gaps = {q for q in INTERVALS if q & rest == q}
        maximal = [q for q in sorted(gaps) if not any(q != r and q & r == q for r in gaps)]
        after = [[before(q, common)] for q in maximal] if common else [[]]
        for x, y in permutations(POINTS, 2):
            premise = [-atoms["support", FULL ^ x ^ y, x, t],
                       -atoms["support", FULL ^ y, y, u]]
            cnf.extend(premise + tail for tail in after)


def compare_states(cnf, atoms, words, before):
    """Identify equal costs and compare each necessary upper bound with the target."""
    @lru_cache(None)
    def exponents(w):
        rows = {(len(r), *(sum(not t & (1 << i) for t in r) for i in LEVELS))
                for r in product(*w)}
        return tuple(sorted(v for v in rows if not any(
            u != v and all(a <= b for a, b in zip(v, u)) for u in rows
        )))

    fixed = {v for w in words if len(exponents(w)) == 1 for v in exponents(w)}

    @lru_cache(None)
    def consequences(alpha):
        forced = set()
        for beta in fixed:
            if beta[0] > alpha[0]:
                continue
            diff = [b - a for b, a in zip(beta[1:], alpha[1:])]
            peak = max(diff)
            if peak <= 0:
                return None
            if min(diff) > -peak:
                continue
            positive = [i for i, u in enumerate(diff) if u > 0]
            first, last = min(positive), max(positive)
            high = mask(LEVELS[first:last + 1])
            i = 0
            while i < len(LEVELS):
                if first <= i <= last or diff[i] > -peak:
                    i += 1
                    continue
                j = i + 1
                while j < len(LEVELS) and not first <= j <= last and diff[j] <= -peak:
                    j += 1
                forced.add(before(mask(LEVELS[i:j]), high))
                i = j
        return sorted(forced)

    same = {}
    for key, v in atoms.items():
        if key[0] != "extensions" or not key[2]:
            continue
        _, S, w = key
        sig = exponents(w)
        u = same.setdefault((S, sig), v)
        if u != v:
            cnf.extend([[-u, v], [-v, u]])
            continue
        forced = set()
        for alpha in sig:
            required = consequences(alpha)
            if required is None:
                cnf.append([-v])
                break
            forced.update(required)
        else:
            cnf.extend([-v, z] for z in sorted(forced))


def tied_prefixes(cnf, atoms):
    """Maximize the sequence of passing test rows over all permutations."""
    def lit(*key):
        return atoms.setdefault(key, len(atoms) + 1)

    def guard(T):
        return lit("reachable", T)

    for T in range(1, FULL):
        k = T.bit_count()
        S = (1 << k) - 1
        y = 1 << k
        if k == 1 or T == S:
            cnf.append([guard(T)])
        for x in POINTS:
            if x & T or (T, x) == (S, y):
                continue
            out = [-guard(T), guard(T | x)]
            for t in INTERVALS:
                c = atoms["support", S, y, t]
                d = atoms["support", T, x, t]
                cnf.append([-guard(T), -d, c])
                if k < 6:
                    u = lit("strict", T, x, t)
                    cnf.extend([[-u, c], [-u, -d]])
                    out.append(u)
            if k < 6:
                cnf.append(out)


def strengthen(cnf, atoms, words):
    def before(t, u):
        return atoms["order", t, u] if t < u else -atoms["order", u, t]

    last_two(cnf, atoms, before)
    compare_states(cnf, atoms, words, before)
    tied_prefixes(cnf, atoms)
