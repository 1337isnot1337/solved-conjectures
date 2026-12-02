"""Check the carry congruence against the complete finite multiplication transducer."""

from itertools import product, permutations


def check_contexts(digits, k):
    base = len(digits)
    n = len(digits[0])
    identity = tuple(range(n))

    def compose(a, b):
        return tuple(b[x] for x in a)

    def word(x):
        a = identity
        while x:
            x, r = divmod(x, base)
            a = compose(digits[r], a)
        return a

    zero = digits[0]
    assert compose(zero, zero) == zero
    monoid = [identity]
    seen = {identity}
    for x in monoid:
        for d in digits:
            y = compose(x, d)
            if y not in seen:
                monoid.append(y)
                seen.add(y)
    r = min(len(set(x)) for x in monoid)

    def pad(x):
        return compose(compose(zero, x), zero)

    def compose_all(*xs):
        x = identity
        for a in xs:
            x = compose(x, a)
        return x

    queue = [(0, identity, identity)]
    seen = set(queue)
    joint_image = set()
    for c, x, y in queue:
        joint_image.add((pad(x), pad(compose(word(c), y))))
        for i, d in enumerate(digits):
            cc, dr = divmod(c + i * k, base)
            v = cc, compose(d, x), compose(digits[dr], y)
            if v not in seen:
                seen.add(v)
                queue.append(v)
    verified = 0
    for e in monoid:
        if not (
            len(set(e)) == r and e == compose(e, e) == pad(e) and (e, e) in joint_image
        ):
            continue

        def sandwich(x):
            return compose(compose(e, x), e)

        kernel = {sandwich(y) for x, y in joint_image if sandwich(x) == e}

        def same(g, h):
            return any(compose(v, g) == h for v in kernel)

        left_contexts = {compose(e, x) for x in monoid}
        right_contexts = {compose(x, e) for x in monoid}
        for u, a, d in product(range(base), range(base), range(1, base)):
            c, r0 = divmod(a + d, base)
            if u + c >= base:
                continue
            left = compose_all(digits[u], digits[a], zero, digits[d])
            right = compose_all(digits[u + c], digits[r0])
            for p, s in product(left_contexts, right_contexts):
                assert same(compose_all(p, left, s), compose_all(p, right, s))
            verified += 1
    return verified


n = 0
relations = 0
for g0, g1, g2 in product(permutations(range(2)), repeat=3):
    # State = (last-bit memory, group coordinate); zero resets the memory.
    zero = (0, 1, g0[0], g0[1])
    one = tuple(2 + x for x in (*g1, *g2))
    for k in (5, 7, 11, 13):
        relations += check_contexts([zero, one], k)
        n += 1
for p0, p1 in product(permutations(range(3)), repeat=2):
    zero = tuple(range(3)) * 2
    one = tuple(3 + x for x in (*p0, *p1))
    relations += check_contexts([zero, one], 7)
    n += 1
for g0, g1, g2, g3 in product(permutations(range(2)), repeat=4):
    zero = (0, 1, 0, 1)
    one = tuple(2 + x for x in (*g0, *g1))
    two = tuple((*g2, *g3))
    for k in (11, 13):
        relations += check_contexts([zero, one, two], k)
        n += 1
print(
    n,
    "state-merging automaton/multiplier pairs;",
    relations,
    "carry laws over all monoid contexts",
)
