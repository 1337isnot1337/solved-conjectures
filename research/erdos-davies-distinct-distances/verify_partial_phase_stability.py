"""Exact finite checks for the reflection estimate under ambiguous offsets."""

from random import Random


def main():
    rng = Random(65709)
    systems = reflections = 0
    for _ in range(4000):
        n = rng.randrange(3, 70)
        if rng.randrange(2):
            k = rng.choice([d for d in range(1,n+1) if n % d == 0])
            remainders = {rng.randrange(k), rng.randrange(k)}
            S = {x for x in range(n) if x % k in remainders}
            S.symmetric_difference_update(rng.sample(range(n), rng.randrange(3)))
            if not S:
                continue
        else:
            S = set(rng.sample(range(n), rng.randrange(1,n+1)))
        count = {h: {int((x+h) % n in S)+int((x-h) % n in S) for x in S}
                 for h in range(n)}
        B = {h for h in range(n) if len(count[h]) > 1}
        P = {h for h in range(n) if count[h] == {2}}
        if len(S) > 14*len(B):
            assert len(S) in (len(P), 2*len(P))
        for p in S:
            for q in S:
                h = (q-p) % n
                if h in B or h in P:
                    continue
                assert count[h] == {1}
                reflect = {(p+q-x) % n for x in S}
                assert len(S ^ reflect) <= 4*len(B)
                reflections += 1
        systems += 1
    print(f"{systems} exact systems; {reflections} good nonperiod reflections")


if __name__ == "__main__":
    main()
