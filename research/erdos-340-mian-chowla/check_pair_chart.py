from itertools import product
from math import gcd


def crt(rank, val, p):
    return (rank + (p - 1) * ((rank - val) % p)) % (p * (p - 1))


charts = 0
pairs = 0
for p in (7, 13, 23, 43):
    modulus = p * (p - 1)
    units = [
        candidate for candidate in range(2, modulus)
        if gcd(candidate, modulus) == 1
    ]
    for g in (2, 3, 5, 7, 11, 13, 17):
        ranks = {pow(g, i, p): i for i in range(p - 1)}
        if len(ranks) != p - 1:
            continue
        for multiplier, shift in ((1, 0), (units[0], 17), (units[-2], 5)):
            def mark(field_element):
                return (multiplier * crt(ranks[field_element], field_element, p) + shift) % modulus

            marks = set(map(mark, ranks))
            assert not {1, 2, 4, 8} <= marks
            inverse = pow(multiplier, -1, modulus)
            differences = {
                (b - a) % modulus: (b, a)
                for b, a in product(marks, repeat=2) if b != a
            }
            for x in range(modulus):
                if x in marks:
                    continue
                original_x = ((x - shift) * inverse) % modulus
                s = original_x % p
                t = pow(g, original_x % (p - 1), p)
                chart = {}
                for u in ranks.keys() - {s, t}:
                    ratio = (s - u) * pow((t - u) % p, -1, p) % p
                    v, w = t * ratio % p, u * ratio % p
                    chart[mark(u)] = mark(v), mark(w)
                brute = {
                    b: differences[(x - b) % modulus]
                    for b in marks if (x - b) % modulus in differences
                }
                assert chart == brute
                charts += 1
                pairs += len(chart)
print(f"{charts:,} exact outsider charts, {pairs:,} ordered pairs")
