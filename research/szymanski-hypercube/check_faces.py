"""Check the obstruction on a witness face, with integer-encoded vertices."""


def check(k):
    q = 1 << k
    full = q - 1
    gray = [i ^ (i >> 1) for i in range(q)]
    successor = dict(zip(gray, gray[1:] + gray[:1]))
    bits = [1 << j for j in range(k)]
    spare = 1 << (3 * k)
    packets = {}
    targets = set()
    arcs = set()

    def send(source, target, steps):
        assert source not in packets and target not in targets
        assert source // q != target // q
        assert (source ^ target).bit_count() == len(steps)
        packets[source] = target
        targets.add(target)
        u = source
        for step in steps:
            v = u ^ step
            assert step.bit_count() == 1 and (u, v) not in arcs
            arcs.add((u, v))
            u = v
        assert u == target

    for v in range(q):
        w = successor[v]
        first = v ^ w
        order = [first] + [bit for bit in bits if bit != first]
        hub = v * q
        next_hub = w * q
        send(hub + v, next_hub + w, [first, first * q])
        for a in range(q):
            send(spare + hub + a, spare + next_hub + a, [first * q])
        for i in range(q):
            if i == v:
                continue
            t = i ^ v
            j = i if t == full else i ^ full
            p = hub + t * q**2
            r = p + spare
            route = [bit * q**2 for bit in bits if bit & t]
            send(hub + i, p + j, ([] if i == j else order) + route)
            send(r + j, hub + j, [spare] + route[::-1])
            for a in range(q):
                send(p + a, r + a, [spare])
                if a != j:
                    send(r + a, p + a, [spare])

    assert set(packets) == targets == set(range(2 * spare))
    incoming = {y: x for x, y in packets.items()}
    for c in range(q):
        v = c ^ full
        hub = v * q
        cost = 0
        for i in range(q):
            if i == v:
                assert packets[hub + i] == successor[v] * (q + 1)
                assert successor[incoming[hub + i] % q] == v
                cost += 2 * (v ^ c).bit_count()
                continue
            p = hub + (v ^ i) * q**2
            pair = [s + a for s in (p, p + spare) for a in range(q)]
            inside = set(pair)
            entry = [incoming[y] for y in pair if incoming[y] not in inside]
            exit_vertices = [packets[x] for x in pair if packets[x] not in inside]
            assert entry == [hub + i]
            assert len(exit_vertices) == 1 and exit_vertices[0] // q == v
            j = exit_vertices[0] % q
            cost += min((i ^ a).bit_count() + (j ^ a).bit_count()
                        for a in range(q) if a != c)
        assert cost > q * k
    return len(targets), len(arcs)


if __name__ == "__main__":
    assert 2 * 704 * 12**12 < 2**12 * 11**12
    assert all(256 * n < 2**n for n in range(12, 24))
    for dimension in range(1, 5):
        print(dimension, *check(dimension))
