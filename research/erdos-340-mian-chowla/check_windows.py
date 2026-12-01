from collections import defaultdict
from itertools import combinations_with_replacement, product

windows = 0
witnesses = 0
for prime in (17, 31, 67, 131, 257):
    modulus = prime * (prime - 1)
    root = next(
        g for g in range(2, prime)
        if len({pow(g, i, prime) for i in range(prime - 1)}) == prime - 1
    )
    residues = [
        (i + (prime - 1) * ((i - pow(root, i, prime)) % prime)) % modulus
        for i in range(prime - 1)
    ]
    marks = sorted((v - residues[0]) % modulus + 1 for v in residues)
    assert len(marks) == prime - 1 and marks[0] == 1
    differences = {(x - y) % modulus for x, y in product(marks, repeat=2) if x != y}
    assert len(differences) == len(marks) * (len(marks) - 1)
    for scale in (32, 65, 113, modulus // 7, modulus // 2, modulus):
        left = [a for a in marks if scale <= 16 * a and 8 * a <= scale]
        right = [b for b in marks if scale <= 2 * b and 4 * b <= 3 * scale]
        hits = defaultdict(set)
        for a in left:
            for b, c in combinations_with_replacement(right, 2):
                value = b + c - a
                x = (value - 1) % modulus + 1
                if scale <= x and 8 * x <= 9 * scale:
                    assert value == x and a < b <= c < x
                    packet = {a, b, c}
                    assert not hits[x] & packet
                    hits[x].update(packet)
                    witnesses += 1
        windows += 1
print(f"{windows} exact window controls, {witnesses:,} unordered witnesses, no overlap or wrap")
