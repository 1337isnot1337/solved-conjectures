"""Arithmetic checks for the two-code test. No graph or pair of codes is assumed."""
from itertools import product


def first_lattice():
    table = []
    survivors = []
    for s in range(50):
        for q in range(1, 33):
            if q < s or (q-s) % 2:
                continue
            # |t| <= sqrt(99*65) with t=25*s+99*c and 0 <= s <= 49.
            for c in range(-14, 2):
                t = 25*s+99*c
                if 9*(99*q-s*s)+t*t > 99*65:
                    continue
                table.append((s, q, c))
                p, n = (q+s)//2, (q-s)//2
                need = (57*q+8*s*s+50*s*c+99*c*c-65+31)//32
                if need <= p*p//3+n*n//3:
                    survivors.append((s, q, c, need))
    assert len(table) == 17
    assert survivors == [(1, 1, 0, 0), (7, 7, -2, 14)]
    assert (2*14)**2 > 7*84
    return table


def scaled_dual():
    residues = []
    for r in range(1, 4):
        s = abs((25*r+49) % 99-49)
        residues.append(s)
        assert 9*(s*99-s*s) > 114*99
    assert residues == [25, 49, 24]
    assert [73*q-8*q*q for q in [2, 4, 6]] == [114, 164, 150]
    assert 73*8-16*28 > 114
    for q in (10, 12):
        assert [v for v in range(9*q, 115) if (v-73*q) % 32 == 0] == [9*q]


def reconstruction():
    # Check all congruence and size tests before using the row sums.
    sums = [(s, d) for s, d in product(range(-80, 81), range(-8, 9))
            if s % 2 and s % 33 == 25 and (65+8*d+s) % 33 == 0]
    assert sums == [(-41, -3), (25, -3)]
    assert 65+64+99-48+16-2*41 == 114
    pairs = [(r, h) for r, h in product(range(-8, 9), range(-32, 33))
             if (h+8*r+25) % 33 == 0 and 162-2*h-32*r >= 114]
    assert max(h+8*r for r, h in pairs) == 8
    assert 25**2+8*25-8*99 == 65-24-8 == 33
    assert [q for q in range(1, 114//9+1) if (114-9*q) % 16 == 0] == [2]
    assert 146-16*2 == 114 and (65-9)//4*99 == 1386
    return pairs


if __name__ == "__main__":
    rows = first_lattice()
    scaled_dual()
    pairs = reconstruction()
    print(f"{len(rows)} small length cases, scaled dual bounds, {len(pairs)} local pairs checked.")
