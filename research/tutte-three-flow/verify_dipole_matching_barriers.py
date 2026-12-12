"""Compare physical dipoles with maximum matchings and Tutte/Rado barriers."""

from functools import cache
from itertools import combinations
from random import Random

from verify_four_contact_diamond_reductions import components


def matching_defect(neighbors):
    @cache
    def size(mask):
        if not mask:
            return 0
        bit = mask & -mask
        rest = mask ^ bit
        options = neighbors[bit.bit_length()-1] & rest
        best = size(rest)
        while options:
            partner = options & -options
            best = max(best, 1+size(rest ^ partner))
            options ^= partner
        return best

    n = len(neighbors)
    return n-2*size((1 << n)-1)


def slot_test(banks):
    owners = {}
    for i, contacts in enumerate(banks):
        for site, restricted in contacts:
            owners.setdefault(site, []).append((2*i,) if restricted else (2*i, 2*i+1))
    neighbors = [0] * (2*len(banks)+4)

    def edge(a, b):
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a

    for i in range(len(banks)):
        edge(2*i, 2*i+1)
    for site, choices in owners.items():
        if site < 4:
            for group in choices:
                for a in group:
                    edge(a, 2*len(banks)+site)
        elif len(choices) == 2:
            for a in choices[0]:
                for b in choices[1]:
                    edge(a, b)
    defect = matching_defect(neighbors)
    states = {0}
    for contacts in banks:
        pairs = [(1 << s) | (1 << t) for (s,x), (t,y) in combinations(contacts, 2)
                 if not (x and y)]
        states = {old ^ choice for old in states for choice in [0, *pairs]}
    assert (15 in states) == (defect == 0)
    return defect


def test(edges, nb, ear_count):
    true = list(range(nb, nb+4))
    poles = set(range(nb+4, nb+6-ear_count))
    private = set(true[:ear_count]) | poles
    nodes = set(range(nb+4)) | poles
    if len(components(nodes, edges)) != 1:
        return None
    banks = [[] for _ in range(nb)]
    next_site = 6-ear_count
    for u, v in edges:
        if u == v or (u in poles and v in true):
            return None
        if v in true:
            site = v-nb
        elif u in poles:
            site = u-nb
        else:
            site = next_site
            next_site += 1
        if u < nb:
            banks[u].append((site, u >= 2))
        if v < nb:
            banks[v].append((site, False))
    if any(len({site for site,_ in contacts}) != len(contacts) for contacts in banks):
        return None
    defect = slot_test(banks)
    scores = []
    ranks = {}
    for mask in range(1 << nb):
        chosen = {i for i in range(nb) if mask >> i & 1}
        deleted = [(u,v) for u,v in edges if u in chosen]
        kept = [(u,v) for u,v in edges if u not in chosen]
        parts = components(nodes, kept)
        ranks[mask] = len(deleted) + 1 - len(parts)
        assert ranks[mask] >= len(chosen) - 1
        removed = chosen & {0, 1}
        pieces = [part for part in parts if not part <= removed]
        budget = len(removed)
        odd = 0
        for part in pieces:
            m = len(part & ((chosen - removed) | set(true)))
            s = len(part & {0, 1})
            assert sum(v in part for _,v in deleted) == 2*m - 3*s - len(part & private)
            budget += m // 2
            odd += m % 2
        cost = len(chosen) + len(removed)
        assert odd-cost == 4-2*budget
        scores.append((cost-odd, cost, mask, pieces))
    negative, cost, mask, pieces = min(scores, key=lambda row: row[:3])
    assert negative == -defect
    if defect:
        assert defect == 2 and mask & 3 == 0
        common = next(part for part in pieces if 0 in part)
        assert 1 in common and not common & private
        assert ranks[mask] == cost-1
        assert all(ranks[sub] >= sub.bit_count() for sub in ranks
                   if sub != mask and sub & mask == sub)
    return bool(defect)


def main():
    rng = Random(4375)
    total = deficient = 0
    for ear_count in range(3):
        for diamonds in range(1, 6):
            nb = diamonds + 2
            src = [0]*3 + [1]*3 + [z for z in range(2, nb) for _ in range(2)]
            src += list(range(nb+4, nb+6-ear_count))
            dst = [z for z in range(2, nb) for _ in range(2)]
            dst += [nb+i for i in range(4) for _ in range(1 if i < ear_count else 2)]
            checked = 0
            for _ in range(3000):
                rng.shuffle(dst)
                result = test(list(zip(src, dst)), nb, ear_count)
                if result is not None:
                    total += 1
                    checked += 1
                    deficient += result
                if checked == 12:
                    break
    assert total >= 150 and deficient > 0, (total, deficient)
    print(f"{total} directed networks checked against physical dipoles; "
          f"{deficient} deficient cases passed the shared Tutte/Rado circuit test")


if __name__ == "__main__":
    main()
