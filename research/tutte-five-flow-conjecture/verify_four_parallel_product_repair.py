"""Check the partition identities and Boolean refutations for the two product tests."""

import json
import lzma
from itertools import permutations, product
from pathlib import Path

from four_connector_rup import required_inputs, verify_case
from verify_connected_seven_port import partitions
from verify_four_connector_joint_table import active_partitions


def ordinary(first):
    return tuple(y for x in first for y in (x, -x % 5))


def normalize(word):
    k = pow(word[0], -1, 5)
    return tuple(x * k % 5 for x in word)


def make_sector(words, active_pair):
    sector = []
    firsts = []
    for i, w in enumerate(words):
        flux = tuple((w[j] + w[j+1]) % 5 for j in range(0, 8, 2))
        if tuple(j for j in range(4) if flux[j]) != active_pair:
            continue
        k = pow(flux[active_pair[0]], -1, 5)
        sector.append(i)
        firsts.append(tuple(k * x % 5 for x in w[::2]))
    assert len(sector) == 144
    return sector, firsts


def support_axioms(firsts, active_pair, nine_on_b):
    clauses = []
    i, j = active_pair
    grid = [(w[i], w[j]) for w in firsts]
    for bank in (0, 1):
        for p, r in sorted(set(grid)):
            if bank == 1 and not nine_on_b and (p+r) % 5 == 0 and (r-p+1) % 5 == 0:
                continue
            clauses.append(tuple(1 + 144*bank + k for k, s in enumerate(grid) if s == (p, r)))
    cell_count = len(clauses)
    for i, u in enumerate(firsts):
        for j, v in enumerate(firsts):
            if all(x != y for x, y in zip(u, v)):
                clauses.append((-1-i, -145-j))
    assert len(clauses) == cell_count + 5184
    return dict(enumerate(clauses, start=1))


def legal_relabelings(words, sector, allowed, targets):
    # Only the implications are transported; the two supports can be asymmetric.
    labels = {words[w]: j for j, w in enumerate(sector)}
    relabel = [{}, {}]
    for code, (perm, swap) in enumerate(product(permutations(range(4)), range(2))):
        order = tuple(2*i + (end ^ swap) for i in perm for end in (0, 1))

        def transform(w):
            return normalize(tuple(w[i] for i in order))

        image = [labels.get(transform(words[w])) for w in sector]
        if None in image:
            continue
        for bank, positive in enumerate(targets):
            if (transform(positive[0]) in positive
                    and {transform(w) for w in allowed[bank]} == allowed[bank]):
                relabel[bank][code] = image
    return relabel


def prove(name, data, words, active, word_index, through):
    nine_on_b = name == 'two'
    active_pair = (0, 3) if nine_on_b else (0, 1)
    sector, firsts = make_sector(words, active_pair)
    a0 = ordinary((1, 1, 1, 1))
    b0 = ordinary((1, 2, 3, 4))
    b1 = ordinary((1, 3, 2, 4))
    allowed_a = {a0, ordinary((1, 4, 4, 1))} if nine_on_b else {a0}
    allowed_b = {b0, b1} if nine_on_b else {ordinary((1, *s)) for s in permutations((2, 3, 4))}
    allowed = (allowed_a, allowed_b)
    targets = ((a0,), (b0, b1))  # The four-port identity equates the two B weights.
    relabel = legal_relabelings(words, sector, allowed, targets)
    db = support_axioms(firsts, active_pair, nine_on_b)
    positive_clauses = 0
    for bank, divisor, coefficients, through_terms, copies in data['seeds']:
        assert bank in (0, 1) and divisor > 0
        # Compare the two sides on all 715 individual partition indicators.
        sums = [0] * 715
        for j in active[word_index[targets[bank][0]]]:
            sums[j] -= divisor
        assert len({u for u, _ in coefficients}) == len(coefficients)
        for u, weight in coefficients:
            assert 0 <= u < len(sector)
            for j in active[sector[u]]:
                sums[j] += weight
        for z, weight in through_terms:
            assert z in through and words[z] not in allowed[bank]
            for j in active[z]:
                sums[j] += weight
        assert not any(sums)
        support = [u for u, weight in coefficients if weight > 0]
        assert support
        for number, code in copies:
            assert number not in db and 1 <= number <= data['original']
            g = relabel[bank][code]
            db[number] = tuple(sorted(1 + 144*bank + g[u] for u in support))
            positive_clauses += 1
    used = required_inputs(name)
    initial = {i: db[i] for i in used}
    lemmas, hints = verify_case(name, initial)
    print(f'{name}: {len(data["seeds"])} integer identities, {positive_clauses} positive-support clauses, '
          f'{len(initial)} inputs, {lemmas} Boolean lemmas, {hints} unit-propagation steps')


def main():
    words = [(1, *tail) for tail in product(range(1, 5), repeat=7) if (1+sum(tail)) % 5 == 0]
    word_index = {w: i for i, w in enumerate(words)}
    blocks = [tuple(sorted(sum(1 << i for i in b) for b in p)) for p in partitions(8)]
    assert len(blocks) == 715 and len(words) == 3277
    active = active_partitions(words, blocks)
    through = {i for i, w in enumerate(words) if w == ordinary(w[::2])}
    path = Path(__file__).with_name('four_parallel_product_identities.json.xz')
    data = json.loads(lzma.decompress(path.read_bytes()))
    for name in ('two', 'three'):
        prove(name, data[name], words, active, word_index, through)


if __name__ == '__main__':
    main()
