"""Exact Boolean degrees, physical changes of Euler coordinates and composed fibers."""

from itertools import combinations

from verify_euler_word_matching_parity import (
    edges, interlacement, path_count, rotated, syndrome, visit_profiles,
)


WORD = [0, 9, 2, 1, 8, 9, 6, 3, 0, 1, 4, 5, 2, 3, 4, 7, 8, 5, 6, 7]
MATCHING = ((4, 9), (3, 8), (2, 7), (0, 5), (1, 6))
PINS = (0, 1, 2)


def physical_coordinates(word):
    """Index each unoriented-reversal pair by its unique representative on edge zero."""
    pairs = [tuple(sorted(edge)) for edge in edges(word)]
    labels = {edge: i for i, edge in enumerate(sorted(pairs))}
    assert len(labels) == len(word)
    full = (1 << len(word)) - 1
    result = []
    for selected in range(1 << (len(word) // 2)):
        seen = direction = mask = 0
        for j, v in enumerate(word):
            w = word[(j + 1) % len(word)]
            bit = 1 << v
            if selected & bit == seen & bit:
                direction ^= 1
            if direction ^ (v > w):
                mask |= 1 << labels[pairs[j]]
            seen |= bit
        result.append(mask ^ full if mask & 1 else mask)
    assert len(set(result)) == len(result)
    return result


def verify_changes(word, matching):
    n = len(word) // 2
    source = physical_coordinates(word)
    z = [syndrome(row, matching) for row in visit_profiles(word)]
    checked = 0
    for vertex in range(n):
        a = word.index(vertex)
        b = word.index(vertex, a + 1)
        new_word = word[:a + 1] + list(reversed(word[a + 1:b])) + word[b:]
        target = {f: x for x, f in enumerate(physical_coordinates(new_word))}
        change = [target[f] for f in source]
        columns = [change[1 << j] ^ change[0] for j in range(n)]
        nz = [syndrome(row, matching) for row in visit_profiles(new_word)]
        for x in range(1 << n):
            value = change[0]
            for j, col in enumerate(columns):
                if x >> j & 1:
                    value ^= col
            assert value == change[x] and z[x] == nz[value]
        checked += len(change)
    return checked


def selector_masks(n):
    """The j-th mask has bit x set if visit bit j is one in x."""
    size = 1 << n
    full = (1 << size) - 1
    masks = []
    for j in range(n):
        step = 1 << j
        # Repeat one high run and one low run with period 2*step.
        masks.append((full // ((1 << step) + 1)) << step)
    return full, masks


def truth_table(words, matching):
    n = sum(map(len, words)) // 2
    full, masks = selector_masks(n)
    block = {v: j for j, pair in enumerate(matching) for v in pair}
    functions = [0] * len(matching)
    for word in words:
        seen = set()
        odd_rank = 0
        for v in word:
            selected = masks[v] if v in seen else full ^ masks[v]
            functions[block[v]] ^= selected & odd_rank
            odd_rank ^= selected
            seen.add(v)
        assert odd_rank == 0
    return full, masks, functions


def fiber(full, functions, target):
    result = full
    for j, function in enumerate(functions):
        result &= function if target >> j & 1 else full ^ function
    return result


def degree(table, masks):
    """Fast Boolean Möbius transform, followed by top-degree coefficient lookup."""
    n = len(masks)
    for j, high in enumerate(masks):
        table ^= (table << (1 << j)) & high
    packed = table.to_bytes(((1 << n) + 7) // 8, 'little')
    all_sites = (1 << n) - 1
    for omitted in range(n + 1):
        for subset in combinations(range(n), omitted):
            index = all_sites ^ sum(1 << j for j in subset)
            if (packed[index // 8] >> (index % 8)) & 1:
                return n - omitted
    return -1


def pinned_counts(table, masks, pins):
    full = (1 << (1 << len(masks))) - 1
    counts = []
    for given in range(1 << len(pins)):
        selected = table
        for j, pin in enumerate(pins):
            selected &= masks[pin] if given >> j & 1 else full ^ masks[pin]
        counts.append(selected.bit_count())
    return counts


def check_ten_sites():
    full, masks, functions = truth_table([WORD], MATCHING)
    literal = [syndrome(y, MATCHING) for y in visit_profiles(WORD)]
    feasible = [z for z in range(32) if z.bit_count() % 2]
    base = fiber(full, functions, 4)
    for z in feasible:
        table = fiber(full, functions, z)
        assert all((table >> x) & 1 == int(target == z) for x, target in enumerate(literal))
        assert degree(table, masks) == 7
        assert degree(table ^ base, masks) <= 6
        assert all(v % 2 for v in pinned_counts(table, masks, PINS))
    assert pinned_counts(base, masks, PINS) == [9, 7, 9, 11, 7, 9, 7, 13]
    assert pinned_counts(fiber(full, functions, 31), masks, PINS) == [15, 13, 11, 13, 13, 11, 13, 15]
    adj = interlacement(WORD)
    assert all(path_count(adj, MATCHING, u, v) % 2 == 0 for u, v in combinations(range(10), 2))
    ordinary = {tuple(sorted(e)) for e in edges(WORD)}
    quintic = ordinary | set(MATCHING)
    assert quintic == {tuple(sorted((a, b))) for a in range(0, 10, 2) for b in range(1, 10, 2)}
    return literal


def check_splice():
    left = rotated(WORD, WORD.index(2))
    right = [v + 10 for v in WORD]
    combined = left[:1] + right[:1] + left[1:] + right[1:]
    matching = MATCHING + tuple((a + 10, b + 10) for a, b in MATCHING)
    full, masks, functions = truth_table([combined], matching)
    # The gates are sites 2 and 10. Four of the original six pins remain.
    free_pins = (0, 1, 11, 12)
    tested = 0
    for z in range(1 << len(matching)):
        if z.bit_count() % 2:
            continue
        table = fiber(full, functions, z)
        assert degree(table, masks) == 16
        assert all(value % 2 for value in pinned_counts(table, masks, free_pins))
        tested += 1
    return tested


def check_components():
    words = [[0, 1, 2, 3, 0, 2, 1, 3], [4, 5, 4, 5], [6, 7, 6, 7]]
    matching = ((0, 4), (1, 5), (2, 6), (3, 7))
    c = len(words)
    full, masks, functions = truth_table(words, matching)
    component = {v: i for i, word in enumerate(words) for v in word}
    switch_words = {sum((((g >> component[v]) ^ (g >> component[w])) & 1) << j
                        for j, (v, w) in enumerate(matching))
                    for g in range(1 << c)}
    assert len(switch_words) == 1 << (c - 1)
    targets = [z for z in range(1 << len(matching)) if not z.bit_count() % 2]
    n = len(masks)
    first = None
    classes = sorted({min(z ^ switch for switch in switch_words) for z in targets})
    assert len(classes) == 2
    outputs = []
    for selection in range(1 << n):
        z = sum(((f >> selection) & 1) << j for j, f in enumerate(functions))
        outputs.append(classes.index(min(z ^ switch for switch in switch_words)))
    slices = check_syndrome_law(outputs, 1, c)
    for target in targets:
        table = 0
        for switch in switch_words:
            table |= fiber(full, functions, target ^ switch)
        assert degree(table, masks) <= n - 2 * c
        if first is None:
            first = table
        assert degree(table ^ first, masks) <= n - 2 * c - 2
        assert table == 0 or table.bit_count() >= 4 ** c
        # Count every initial component orientation and every literal transversal.
        physical = 0
        for g in range(1 << c):
            turn = sum((((g >> component[v]) ^ (g >> component[w])) & 1) << i
                       for i, (v, w) in enumerate(matching))
            physical += fiber(full, functions, target ^ turn).bit_count()
        assert physical == 2 * table.bit_count()
    return len(targets), slices


def check_syndrome_law(outputs, r, c):
    n = len(outputs).bit_length() - 1
    _, masks = selector_masks(r)
    checked = 0
    for change in (lambda x: x, lambda x: x ^ (x >> 1),
                   lambda x: ((x << 2) ^ x) % (1 << n)):
        transformed = [change(x) for x in range(1 << n)]
        assert len(set(transformed)) == 1 << n
        for pins in range(n + 1):
            sections = [0] * (1 << pins)
            for coord, target in zip(transformed, outputs):
                sections[coord % len(sections)] ^= 1 << target
            for profile in sections:
                bound = (pins - 2 * c) // 2
                if bound < 0:
                    assert profile == 0
                else:
                    assert degree(profile, masks) <= min(r, bound)
                    assert not profile or profile.bit_count() >= 1 << max(0, r - bound)
            checked += len(sections)
    return checked


def main():
    literal = check_ten_sites()
    print(f"{check_syndrome_law([z & 15 for z in literal], 4, 1)} affine sections "
          "satisfy the syndrome-degree and support bounds")
    changes = verify_changes(WORD, MATCHING)
    other = [0, 7, 4, 1, 6, 3, 4, 5, 2, 1, 0, 3, 2, 7, 6, 5]
    changes += verify_changes(other, tuple((v, v + 4) for v in range(4)))
    print(f"{changes} physical point changes under Euler-tour reversals agree with affine maps")
    print("All 16 ten-site targets have degree 7, 45 even path counts, "
          "and 128 odd three-pin fibers")
    print(f"{check_splice()} twenty-site targets over 1,048,576 visit choices each "
          "have degree 16 and all four-pin cells odd")
    target_count, sections = check_components()
    print(f"{target_count} disconnected targets agree with literal relative reversals, "
          f"{sections} disconnected affine sections satisfy the syndrome law")


if __name__ == '__main__':
    main()
