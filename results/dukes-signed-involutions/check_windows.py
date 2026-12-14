"""Direct signed-window counts, independent of the length formulas."""

from itertools import permutations, product

from check_range import layer

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def direct(n):
    b = [0] * (n * n + 1)
    d, o = ([0] * (n * (n - 1) + 1) for _ in range(2))
    for pi in permutations(range(n)):
        if any(pi[j] != i for i, j in enumerate(pi)):
            continue
        reps = [i for i, j in enumerate(pi) if i <= j]
        for signs in product((1, -1), repeat=len(reps)):
            w = [0] * n
            for i, sign in zip(reps, signs):
                j = pi[i]
                w[i] = (j + 1) * sign
                w[j] = (i + 1) * sign
            neg = sum(x < 0 for x in w)
            s = sum((x > y) + (x + y < 0) for j, y in enumerate(w) for x in w[:j])
            (d, o)[neg % 2][s] += 1
            b[s + neg] += 1
    return b, d, o


def main():
    pre = direct(0)
    now = direct(1)
    assert pre == ([1], [1], [0])
    assert now == ([1, 1], [1], [1])
    total = 0
    for n in range(2, 10):
        b, d, o = now
        computed = (
            layer(n, 0, pre[0], b, b),
            layer(n, 1, pre[1], d, o),
            layer(n, 1, pre[2], o, d),
        )
        exact = direct(n)
        assert computed == exact
        if n == 6:
            print("B6 even", exact[0][::2])
        print(n, sum(exact[0]), sum(exact[1]), sum(exact[2]), flush=True)
        total += sum(exact[0])
        pre, now = now, exact
    print("Signed involutions at ranks 2 through 9", total)


if __name__ == "__main__":
    main()
