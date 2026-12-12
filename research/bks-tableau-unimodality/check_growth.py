from itertools import combinations_with_replacement, pairwise

from flint import arb, ctx

ctx.prec = 110


def growth():
    n = cnt = trials = 0
    for d in range(2, 7):
        for h in combinations_with_replacement(range(1, 7), d):
            if not (1 in h or 2 in h and 3 in h):
                continue
            n += 1
            P = [1] + [0] * 130
            for u in h:
                for k in range(u, len(P)):
                    P[k] += P[k - u]
            for r in (5, 9, 13, 21, 31):
                rho = arb(r) / 100
                D = sum(u / (rho * u).expm1() for u in h)
                R = 2 + (sum(h) + D) / d
                K = min(len(P) - 1, int(D.lower().floor().unique_fmpz()))
                first = int(R.upper().ceil().unique_fmpz())
                if first > K:
                    continue
                trials += 1
                for j in range(first, K + 1):
                    count = K - j + 1
                    a, b = max(
                        ((P[k - j], P[k]) for k in range(j, K + 1)),
                        key=lambda t: t[0] / t[1],
                    )
                    assert all(P[k - j] * b <= a * P[k] for k in range(j, K + 1))
                    assert a <= b * (-rho * (j - R)).exp()
                    cnt += count
    assert (n, cnt) == (587, 2357449)
    print("growth", n, trials, cnt, flush=True)


def shapes():
    count = total = 0
    for m in (27, 28, 30, 36, 50, 60):
        for lower in {
            (m,),
            (1,) * m,
            (m - 1, 1),
            tuple([m // 2] * 2 + ([1] if m % 2 else [])),
            (3,) * (m // 3) + ((m % 3,) if m % 3 else ()),
            (m - 6, 3, 2, 1),
            (m // 2,) + (1,) * (m - m // 2),
        }:
            for L in (4 * m, 5 * m + 1):
                t = (L,) + lower
                n = sum(t)
                col = [sum(v >= j for v in t) for j in range(1, L + 1)]
                h = [
                    v - j + col[j - 1] - i
                    for i, v in enumerate(t)
                    for j in range(1, v + 1)
                ]
                assert min(h) >= 1 and len(h) == n
                D = n * (n + 1) // 2 - sum(h)
                P = [1] + [0] * (D // 2)
                b = [0] + [1] * n
                for u in h:
                    b[u] -= 1
                for j in range(1, n + 1):
                    for _ in range(-b[j]):
                        for k in range(j, len(P)):
                            P[k] += P[k - j]
                for j in range(1, n + 1):
                    for _ in range(b[j]):
                        for k in range(len(P) - 1, j - 1, -1):
                            P[k] -= P[k - j]
                assert all(x <= y for x, y in pairwise(P))
                total += D // 2
                count += 1
    assert (count, total) == (84, 317284)
    print("profiles", count, total)


growth()
shapes()
