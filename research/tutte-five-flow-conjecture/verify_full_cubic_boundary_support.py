"""Check the universal socket load bounds and replay a physical four-socket example."""

from itertools import product

from verify_ternary_triple_restoration import divergence, integral_test


def verify_loads():
    for sign in (-1, 1):
        for b in (-3, -1, 1, 3):
            change = -2 * sign if b == -3 * sign else 0
            charge = 5 * sign + 15 * change - 3 * b
            assert abs(charge) <= 16
            assert charge != -16 * sign or b == -3 * sign
            assert abs(charge) <= 8 or charge == -16 * sign
    assert max(abs(sum(c for c, keep in zip((20, -10, 20), subset) if keep))
               for subset in product((False, True), repeat=3)) == 40


def physical_check():
    size = 6

    def vertex(x, y, side):
        return 2 * (size * (x % size) + y % size) + side

    edges = [(vertex(x, y, 0), vertex(x+dx, y+dy, 1))
             for x in range(size) for y in range(size)
             for dx, dy in ((0, 0), (-1, 0), (0, -1))]
    deleted = [(vertex(x, y, 0), vertex(x, y, 1)) for x, y in ((0, 0), (3, 3))]
    edges = [edge for edge in edges if edge not in deleted]
    ports = [u for edge in deleted for u in edge]
    reserves = [[vertex(x, y, 0), vertex(x, y, 1), vertex(x+1, y, 0), vertex(x+1, y, 1)]
                for x, y in ((1, 2), (4, 5))]
    unordered = {frozenset(edge) for edge in edges}
    assert all(frozenset(pair) in unordered for path in reserves for pair in zip(path, path[1:]))
    hub = 2 * size * size
    marks = [(u, hub) for u in ports]
    unit = divergence(hub+1, edges, [1] * len(edges))
    accepted = 0
    witnesses = 0
    corrections = set()
    for word in product((-3, -1, 1, 3), repeat=4):
        if sum(word) % 5:
            continue
        sigma = [1 if u % 2 == 0 else -1 for u in range(hub)]
        target_sum = sum(word) // 5
        for u, b in zip(ports, word):
            if b == -3 * sigma[u]:
                sigma[u] *= -1
        difference = target_sum - sum(sigma)
        assert difference % 2 == 0 and abs(difference) // 2 <= len(reserves)
        corrections.add(difference // 2)
        initial = sigma
        signs_seen = set()
        for moves in product((-1, 0, 1), repeat=len(reserves)):
            if 2 * sum(moves) != difference:
                continue
            sigma = initial.copy()
            for path, move in zip(reserves, moves):
                if move:
                    start = int(sigma[path[1]] != move)
                    for u in path[start:start+3]:
                        sigma[u] *= -1
            assert tuple(sigma) not in signs_seen
            signs_seen.add(tuple(sigma))
            assert sum(sigma) == target_sum

            # The existing integer checker represents fixed edges by even currents.
            # Shift the socket by five toward the opposite sign and adjust its endpoints.
            directions = [1 if b > 0 else -1 for b in word]
            even_holes = [(5*sign-b)//2 for b, sign in zip(word, directions)]
            target = [5*s for s in sigma] + [5*(sum(directions)-target_sum)]
            for u, sign in zip(ports, directions):
                target[u] -= 5*sign
            assert integral_test(hub+1, edges, marks, even_holes, target, unit)
            witnesses += 1
        accepted += 1
    assert accepted == 52 and corrections == {-1, 0, 1}
    print("All 52 balanced boundary words restore exact physical five-flows on the "
          f"72-vertex four-socket fragment, giving {witnesses} distinct physical witnesses.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    verify_loads()
    physical_check()
