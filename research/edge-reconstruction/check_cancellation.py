"""Finite cross-checks for CANCELLATION.md. Run with Python 3.10 or later."""

from itertools import combinations, permutations

if not __debug__:
    raise SystemExit("Run without -O so that assertions are enabled.")


def check_cards():
    # Direct linear system, with all ordered triples and five constants.
    indices = {key: j for j, key in enumerate(permutations(range(5),3))}
    rows = []
    for p in permutations(range(5)):
        a,b,c,e,z = p
        s = (-1)**sum(i > j for i,j in combinations(p, 2))
        flip = [0]*65
        flip[indices[b,c,e]] = flip[indices[b,e,c]] = 1
        card = [0]*65
        card[indices[b,c,e]] = card[indices[c,b,a]] = 1
        card[60+z] = -s
        rows.extend([flip, card])

    def rank(mod):
        basis = {}
        for row in rows:
            v = [x % mod for x in row]
            for j in range(65):
                if v[j] == 0:
                    continue
                if j in basis:
                    v = [(x-v[j]*y) % mod for x,y in zip(v,basis[j])]
                else:
                    inv = pow(v[j],-1,mod)
                    basis[j] = [(x*inv) % mod for x in v]
                    break
        return len(basis)

    ranks = {p: rank(p) for p in (2,3,5,7)}
    assert all(ranks[p] == 65 for p in (3,5,7))
    assert ranks[2] < 65 and all(sum(row[:60]) % 2 == 0 for row in rows)
    print(f"#2444: {len(rows)} signed and skew equations, 65 unknowns. Ranks by prime {ranks}.")


if __name__ == "__main__":
    check_cards()
