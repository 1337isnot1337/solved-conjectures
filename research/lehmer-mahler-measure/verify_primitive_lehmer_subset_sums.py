"""Verify the primitive multiplier and bounds in the accompanying proof."""

from collections import Counter
from fractions import Fraction
from math import gcd


PRIME = 39 * 2**10217 + 1
WIDTH = PRIME.bit_length() - 1
ROOT = int(
    "4a5c5ffd5d31cb18c1978bd059d2430c06d09c76ee922931bbdee9f2eb30cf695fa54f9eecf89981"
    "1533c7208eb62515cc5abd22ee661e12cc67bb208d560bece13d24b9b7afbf984f6891c328ffe255"
    "7b6344a031c232b0199e9c15565bc3a03fd93d95ac4f18e65fe2c25233def09e448443fdad9df598"
    "2315061d3e2eee6a18e6b3238d7201d9fc7e19ef36385b4a3867a6d80e41e57f6a0325a954334e3f"
    "7cc4b981cc3105cbb27282a9d0963ac9b8d68fec91ec866cc7c6853e876f8e93aac43488e95d1458"
    "f71ed26d84b6d8db43856042553c73b6ecc7bf294e286c8a935a17e72f3e8de2138863ae1657473f"
    "ef405dbb8c46c426c578e63a9dd168a05f3bb1c34e4cad0c08d8b0aae7183fe226634f1e9444aadd"
    "e1063c00da09afb88c19e842212765255fabc87e755c33eefec19f2eb51c869cae0b6f8e15c91a17"
    "c82418fcc270b779ff990514975a19d078af99529392e2448398faf37b68a41cfe3d9a3d4c0b51f3"
    "5420c466525536967c6c56bd559ad0caf3c6a2b1ad4716c81281b4be6a3384eb90fa24e07fd20d60"
    "aec9ccbc430f2b143d89f2e330e43d1def4bf97cc088828bacea8ff258a38b4f9ee0e3a0553b69df"
    "5534f2f3c54f66f546dfecdbce57d7b6ff5905be48061807e529b501dc12b27508557af16f56d668"
    "663254737c2848a545916ee2a4439787f817c64cd6228b225c33e5cef3fa954bb1a2644f9027dbc1"
    "71207c11be36691ddaabcb38a35890c2574ba4f4416c4be6e87d26c604ff0590e723b973432171fe"
    "ad018bddc9570d2bef32dc4edd9fa5ed0891e83587e7d0cc7b8931d601896f9332adb646ca1b91d4"
    "1e14cf5a0e8fa09677ad023664c77f581600d0adc61cd382b49e038b32542a65a8887e91d60ff934"
    "f165c472ec2d8110286c63a4578f71175f24fa6f623e0062ff9a256d599015b33a03b34479e319b4"
    "bcadb9da84fdb4195acd6cb386474385dd5c097a2b20a103ccdaa4f64a11aa10f072e93b371cfa87"
    "f67dae0ee34612141e5d969c9316599b96211269beb9015d0ff9d971109bc6b6b014555c9a7e2dd2"
    "c74909478a75ab48b6d8a7b383d31d82e39715470b4b1aef28dfeeb98256fc3031cba09b00452ccc"
    "bbe5a9d008efa6acf313e0b09a1c8f6a12d30a8bcdc7247ca8cc441b8e1b85e06be0be5503a59582"
    "30a71d193033535b211c3cb93de5cd8e49b9619c2f68d73b0f828f83338f1bdbcbdf44bb6ff36fbd"
    "c47d46b5e7644b5f0fea6a151a0cf61ca52850e37d8f347b8072180dbd4a22644706b66625f3f948"
    "b0344650d3c5f25dae7e5e2c7eee52d575afce08492834de86a592a47c1d6b748cb6cc883fce529f"
    "63afcc20fd8beedc8f162a8bd37e024a81ab9ee50f18a3a634bbc88a11c5903e1ae6d008c8ef59cc"
    "242be66cea1314ae037e3faa34eb6ac632ef571818d0d3f9c00625a6b07ff20fb4731b300f270fbb"
    "bf3a88a5fb5dad2e451038e1e3fc02a97cb509b08ddbcb488750a7ad7ad7142df6e5bf783ead5833"
    "ac2c010da0db0c6c9d05eb1d33574634aaadd89ac8d3cf0be0d0ccc4f0a3b9580263462d40937598"
    "a6e5fb559f81a5b902a88682839a5e4854dfc304f8612187e2f149b32cebfff712943169f8711327"
    "f9802af7d11b6e41424bbfc44d0e54d9d5e40c724d899d72723b5acf7b92660ae3132c60283619ab"
    "39ee0d5d47760689995ee846b61d8f1532539aa70b0433fd9219d383884fc122d9925cb25da62216"
    "8f610a8fc4d8c5eff110ebafeea81b504e82dbed56c6fad7b55ffc0d6a53bd725e2f9aa9a07f",
    16,
)


def check(statement, description):
    if not statement:
        raise ArithmeticError(description)


def trace_polynomial(v):
    return v**5 + v**4 - 5*v**3 - 5*v**2 + 4*v + 3


def verify():
    p, x, n = PRIME, ROOT, WIDTH
    check(n == 10222 and 0 < x < p, "width and residue")
    check(p - 1 == 2**10217 * 3 * 13, "complete factorization of p-1")

    # Lucas's criterion proves primality and full order in the same computation.
    check(pow(x, p-1, p) == 1, "Fermat congruence")
    for prime_divisor in (2, 3, 13):
        reduced_power = pow(x, (p-1)//prime_divisor, p)
        check(gcd(reduced_power - 1, p) == 1, "Lucas order certificate")

    coeffs = (1, 1, 0, -1, -1, -1, -1, -1, 0, 1, 1)
    remainder = 0
    for coefficient in coeffs:
        remainder = (remainder*x + coefficient) % p
    check(remainder == 0, "Lehmer polynomial at the primitive root")

    lower = Fraction(1176280, 10**6)
    upper = Fraction(1176281, 10**6)
    points = (-2, Fraction(-3, 2), -1, 0, 1, lower + 1/lower,
              upper + 1/upper)
    signs = (-1, 1, -1, 1, -1, -1, 1)
    check(all(sign*trace_polynomial(v) > 0 for sign, v in zip(signs, points)),
          "five distinct trace roots and the rational Salem interval")
    check(upper / (lower - 1)**2 < 41 and upper**2 < 2,
          "real-coordinate widths")
    check(n**20 < 2**n, "all modular and native word equalities agree")

    # Upper support bound: 32*41*n^8 * lambda^n < 2^(246*n/1000).
    check(17**10 < 2*16**10, "rounding the number of cells per coordinate")
    check(upper**10000 < 2**2343, "log2(lambda) < 2343/10000")
    check((1312*n**8)**10000 < 2**(117*n), "remaining packing factor")

    # The real subset sums have maximum gap at most one.
    check(lower**10000 > 2**2342 and 2342*n > 2340*(n+1),
          "native support exceeds p^(117/500)")

    # A second set of primitive generators consists of all eighth roots of two.
    order = (p-1)//8
    check(pow(2, order, p) == 1, "order of two divides (p-1)/8")
    for prime_divisor in (2, 3, 13):
        check(pow(2, order//prime_divisor, p) != 1, "order of two is exact")
    check(19**4 < 2*16**4 and 2**10220 < p, "fast prefix norm bound")
    check(10204*500 > (n+1)*499, "fast support exceeds p^(499/500)")

    # Enumerate the first 11 bits to check the first differing punctured trace.
    endpoints = [0]
    power = 1
    for width in range(1, 12):
        endpoints += [(a+power) % p for a in endpoints]
        power = power*x % p
        counts = Counter(endpoints)
        collision = Fraction(sum(count**2 for count in counts.values()), 4**width)
        expected = Fraction(1, 2**width)
        if width == 11:
            expected += Fraction(1, 2**19)
        check(collision == expected, "finite return probability at each width")

    totient = 24 * 2**10216
    mean = Fraction(1, 2**n) + Fraction(n-1, totient)
    check(p*mean < 34000 and 3400000**500 < 3**500*p,
          "over 97 percent of primitive multipliers exceed the fast threshold")
    print(f"Certified a {p.bit_length()}-bit prime and a primitive root.")
    print(f"Width {n}: p^(117/500) < slow support < p^(123/500).")
    print("Each eighth root of 2 is primitive with support > p^(499/500).")
    print("Over 97 percent of primitive roots exceed the same fast threshold.")


if __name__ == "__main__":
    verify()
