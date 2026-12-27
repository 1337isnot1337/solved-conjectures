"""Examples with 5 internal, 6 crossing and four mixed colours."""

from itertools import combinations


# One hexadecimal partner at each vertex, one word per perfect matching.
examples = {
    (1, 1, 3, 3): (
        "7654321098ecbfad 2b06543acf718ed9 43710652fbd9eac8 "
        "69472d03e1cfa58b 10657324bef8dc9a 32106745ac8d9bfe "
        "54321076da9ef8bc 97dcfe8160ba3254 a8cedbf917052436 "
        "fced9ab874561320 b58fc1ae2d604973 cfb9a8ed53420761 "
        "8dabef9c06237145 defa89cb45376012 ea98bcdf32145607 "
    ),
    (1, 2, 2, 3): (
        "76b43e10dcf2985a 290e548f61cdab37 43710652ea9fdc8b "
        "65472103bfd8eac9 10657324ab89fedc 32106745fdecb9a8 "
        "54321076ceba8f9d e8fbacd917435602 9cdfe8ba50761243 "
        "8bed9afc04517326 bd98cfae32604175 dfac89eb45273061 "
        "ce8afb9d26350714 a7c6bd31980425fe fa59d2c8731e64b0 "
    ),
    (2, 2, 2, 2): (
        "76543210cfba8ed9 27065431ecdf9a8b 43710652bdf8e9ca "
        "6a492e08731dfb5c 1065732498ceafbd 32106745fbe9dca8 "
        "94321bcad07568fe c5d7b1f3ae840296 5e8df0762a9cb314 "
        "a9c8dfbe31062475 edfac89b56374102 db9e8caf42615037 "
        "8feb9adc04537621 bcafed8967201543 f8bca9ed15423760 "
    ),
}


def check(b):
    if not b:
        raise ValueError("invalid example")


def cycle(a, b, z):
    x = z
    for t in range(2, 17, 2):
        x = a[b[x]]
        if x == z:
            return t
    raise ValueError("invalid pair")


V = range(16)
for key, data in examples.items():
    matchings = [[int(d, 16) for d in w] for w in data.split()]
    check(all(len(m) == 16 and all(m[m[i]] == i for i in V) for m in matchings))
    check(all(sorted(m[i] for m in matchings) == [j for j in V if j != i] for i in V))
    signatures = [tuple(sorted(cycle(a, b, z) for a, b in combinations(matchings, 2)))
                  for z in V]
    check(len(set(signatures)) == 16)
    check(all(any(cycle(a, b, z) != 4 for z in V) for a, b in combinations(matchings, 2)))
    for rest in combinations(range(1, 16), 7):
        team = {0, *rest}
        counts = sorted(sum(i < m[i] and m[i] in team for i in team) for m in matchings)
        if 7 == max(team):
            check(counts == [0] * 6 + list(key) + [4] * 5)
        else:
            check(sum(0 < c < 4 for c in counts) >= 11)
    print(key, "unique split with at most four mixed colours")
