"""Verify the four-label Gram certificates of FOUR-GRAM.md with integers."""

from itertools import combinations, permutations, product

BITS = (1, 2, 4, 8)
TYPES = tuple(range(1, 16))
AXES = ((3, 12), (5, 10), (6, 9))
EDGES = [(i, j) for i, j in combinations(TYPES, 2) if i & j]
SCALE, LARGE, SMALL = 10000, 5123, 4580

# Keys specify the three discounted doubleton pairs. Rows correspond to
# cliques in lexicographic order, with the doubletons and triples inside
# a row in increasing mask order. Singletons and the full type are added
# in check_vectors.
DATA = {
    ((3, 5), (3, 6), (5, 6)): (
        (5444, 5444, 5147, 5163, 5146, 5146),
        (5444, 5444, 5147, 5163, 5146, 5146),
        (2362, 2362, 2362, 345, 1570, 1570, 1570),
        (3266, 3266, 941, 3098, 1155, 1155, 2702),
        (3266, 3266, 941, 3098, 1155, 2702, 1155),
        (3714, 1905, 3523, 3523, 325, 1928, 1928),
        (5444, 5444, 5147, 5163, 5146, 5146),
        (3266, 3266, 941, 2702, 3098, 1155, 1155),
        (3714, 1905, 3523, 1928, 3523, 325, 1928),
        (3714, 1905, 3523, 1928, 3523, 1928, 325),
        (2612, 3307, 3307, 736, 3307, 736, 736),
        (5288, 5288, 5144, 5288, 5144, 5144),
    ),
    ((3, 5), (3, 6), (5, 9)): (
        (5512, 5241, 5140, 5240, 5139, 5141),
        (5344, 5344, 5139, 5344, 5139, 5141),
        (2663, 2801, 2663, 400, 1758, 1601, 1715),
        (3156, 3001, 1009, 3001, 1162, 1044, 2586),
        (3230, 3230, 871, 3230, 1019, 2653, 1163),
        (3682, 1800, 3501, 3329, 380, 1929, 2054),
        (5704, 5424, 5140, 5158, 5141, 5141),
        (3676, 3495, 1122, 2901, 3324, 1159, 1194),
        (3100, 1863, 3100, 1756, 3100, 418, 1701),
        (3501, 1809, 3501, 1697, 3329, 1939, 410),
        (2738, 3465, 3295, 841, 3465, 978, 983),
        (5444, 5176, 5138, 5443, 5140, 5139),
    ),
    ((3, 5), (3, 6), (9, 10)): (
        (5607, 5320, 5138, 5593, 5133, 5138),
        (5607, 5320, 5138, 5593, 5133, 5138),
        (2432, 2580, 2580, 385, 1831, 1533, 1533),
        (3198, 3035, 984, 3191, 1129, 1177, 2735),
        (3198, 3035, 984, 3191, 1129, 2735, 1177),
        (3274, 1630, 2954, 2954, 263, 1956, 1956),
        (5723, 5723, 5137, 5132, 5136, 5136),
        (3440, 3440, 1099, 2911, 3085, 1017, 1017),
        (3350, 2022, 3523, 1750, 3359, 370, 1903),
        (3350, 2022, 3523, 1750, 3359, 1903, 370),
        (2574, 2999, 2999, 600, 3162, 973, 973),
        (5327, 5327, 5131, 5617, 5136, 5136),
    ),
    ((3, 5), (3, 9), (5, 9)): (
        (5226, 5226, 5148, 5226, 5148, 5148),
        (5523, 5238, 5149, 5238, 5149, 5149),
        (3184, 3184, 3020, 352, 1784, 1784, 1850),
        (2903, 2903, 967, 2903, 967, 967, 2465),
        (3668, 3479, 937, 3479, 937, 2846, 1144),
        (3184, 1784, 3184, 3020, 352, 1784, 1850),
        (5523, 5238, 5149, 5238, 5149, 5149),
        (3668, 3479, 937, 2846, 3479, 937, 1144),
        (3184, 1784, 3184, 1784, 3020, 352, 1850),
        (3430, 1768, 3430, 1768, 3430, 1768, 352),
        (2846, 3668, 3479, 937, 3479, 937, 1144),
        (5523, 5238, 5149, 5238, 5149, 5149),
    ),
    ((3, 5), (3, 9), (6, 10)): (
        (5138, 5450, 5139, 5450, 5139, 5140),
        (5773, 5209, 5141, 5209, 5141, 5138),
        (3133, 2972, 3125, 406, 1776, 1909, 1753),
        (2831, 3003, 870, 3003, 870, 1127, 2527),
        (3552, 3204, 1172, 3204, 1172, 2790, 1042),
        (3133, 1776, 2972, 3125, 406, 1909, 1753),
        (5319, 5593, 5140, 5334, 5139, 5138),
        (3407, 3582, 1017, 2823, 3416, 989, 1115),
        (3539, 1720, 3539, 1720, 3174, 392, 2126),
        (2950, 1801, 2950, 1801, 3111, 1493, 345),
        (2823, 3407, 3582, 1017, 3416, 989, 1115),
        (5319, 5593, 5140, 5334, 5139, 5138),
    ),
    ((3, 5), (6, 12), (9, 10)): (
        (5473, 5143, 5137, 5752, 5138, 5139),
        (5556, 5556, 5138, 5556, 5138, 5138),
        (2788, 2967, 3118, 329, 1988, 1735, 1525),
        (3161, 2970, 806, 3322, 1129, 1027, 2716),
        (3416, 3416, 1126, 3416, 1126, 2892, 1126),
        (3118, 1525, 2967, 2788, 329, 1735, 1988),
        (5752, 5473, 5138, 5143, 5139, 5137),
        (3322, 3161, 1129, 2716, 2970, 1027, 806),
        (3433, 1951, 3433, 1951, 3433, 371, 1951),
        (2788, 1988, 3118, 1525, 2967, 1735, 329),
        (2716, 2970, 3161, 806, 3322, 1027, 1129),
        (5143, 5473, 5137, 5752, 5139, 5138),
    ),
}


def check(condition):
    if not condition:
        raise ValueError("failed four-label Gram certificate")


def pair(i, j):
    return min(i, j), max(i, j)


def relabel(i, perm):
    return sum(new for old, new in zip(BITS, perm) if i & old)


def cliques():
    labels = [tuple(i for i in TYPES if i & bit) for bit in BITS]
    large = [i for i in TYPES if i.bit_count() >= 3]
    choices = [tuple(sorted(large + list(t))) for t in product(*AXES)]
    result = sorted(labels + choices)
    for clique in result:
        check(all(i & j for i, j in combinations(clique, 2)))
    return result


def check_vectors(key, data, weak):
    vectors = {i: [] for i in TYPES}
    for clique, row in zip(cliques(), data, strict=True):
        single = set(clique).intersection(BITS)
        entries = iter(row)
        for i in TYPES:
            if i not in clique:
                z = 0
            elif i in BITS:
                z = SCALE
            elif i == 15:
                z = (SMALL if weak in single else LARGE) if single else 170
            else:
                z = next(entries)
            check(isinstance(z, int) and z >= 0)
            vectors[i].append(z)
        check(not list(entries))

    def dot(i, j):
        return sum(x * y for x, y in zip(vectors[i], vectors[j], strict=True))

    for i in TYPES:
        check(dot(i, i) <= SCALE**2)
    for i, j in EDGES:
        low = (i, j) in key or (i, j) == (weak, 15)
        check(dot(i, j) >= SCALE * (SMALL if low else LARGE))


def main():
    # Certification for the low-score bound and the peak at 2 - sqrt(2).
    check((SCALE - SMALL) * 7 * 527 <= SCALE * 2000)
    # 1.4142 < sqrt(2) gives 2 - sqrt(2) < .5858.
    check(14142**2 < 2 * 10000**2)
    check((SCALE - LARGE) * 7 * 5858 <= SCALE * 20000)

    choices = [[pair(i, j) for i in a for j in b]
               for a, b in combinations(AXES, 2)]
    expected = {tuple(sorted(es)) for es in product(*choices)}
    seen = set()
    for key, data in DATA.items():
        for weak in BITS:
            check_vectors(key, data, weak)
        for perm in permutations(BITS):
            seen.add(tuple(sorted(pair(relabel(i, perm), relabel(j, perm))
                                  for i, j in key)))
    check(seen == expected)
    print(f"{len(DATA)} representatives, {len(DATA) * len(BITS)} vector checks, "
          f"{len(seen) * len(BITS)} choices covered")


if __name__ == "__main__":
    main()
