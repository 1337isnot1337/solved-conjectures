"""Check a polynomial certificate for five consecutive sums of four cubefull integers."""

from math import comb


def prime_valuations(n):
    divisor = 2
    while divisor*divisor <= n:
        exponent = 0
        while n % divisor == 0:
            n //= divisor
            exponent += 1
        if exponent:
            yield divisor, exponent
        divisor += 1
    if n > 1:
        yield n, 1


def main():
    baseline = (8, 631, 81, 193)
    delta = (4, -6, 4, -1)
    nodes = (1, 2, 3, 4)
    moments = [sum(z*b**j for z, b in zip(baseline, nodes)) for j in range(4)]
    rows = []
    congruences = {}
    for h in range(5):
        if h == 3:
            b, z = (1, 2, 3, 6), (96, 328, 473, 19)
        else:
            b, z = nodes, [w+h*d for w, d in zip(baseline, delta)]
        rows.append(list(zip(b, z)))
        for j in range(4):
            assert sum(w*x**j for x, w in rows[-1]) == moments[j]+(h if j == 0 else 0)
        for x, w in rows[-1]:
            assert x > 0 and w > 0
            for p, exponent in prime_valuations(w):
                if exponent < 3:
                    root = -pow(x, -1, p) % p
                    assert congruences.setdefault(p, root) == root

    t, modulus = 0, 1
    for p, root in sorted(congruences.items()):
        t += modulus*((root-t)*pow(modulus, -1, p) % p)
        modulus *= p
    for h, row in enumerate(rows):
        for b, z in row:
            assert all(exponent >= 3 or (1+b*t) % p == 0
                       for p, exponent in prime_valuations(z))
        for x in (t, t+modulus):
            poly = sum(comb(3, j)*moment*x**j for j, moment in enumerate(moments))
            assert sum(z*(1+b*x)**3 for b, z in row) == poly+h
    print(f"Five coefficient identities and all cubefullness congruences verified "
          f"for t = {t} modulo {modulus}.")


if __name__ == "__main__":
    main()
