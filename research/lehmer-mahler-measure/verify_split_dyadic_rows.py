"""Check the split dyadic packet and stabilizer counts used in (DR2), (DR5)."""

from fractions import Fraction
from itertools import product


def verify_field(degree, modulus):
    q = 2**degree

    def multiply(a, b):
        result = 0
        while b:
            if b & 1:
                result ^= a
            a <<= 1
            if a & q:
                a ^= modulus
            b >>= 1
        return result

    field = range(q)
    inverses = {a: next(b for b in field if multiply(a, b) == 1) for a in range(1, q)}
    packets = {}
    for r0, r1, s0, s1 in product(field, repeat=4):
        if multiply(r0, s1) ^ multiply(r1, s0) != 1:
            continue
        orbit = min(
            (multiply(t, r0), multiply(t_inv, r1), multiply(t, s0), multiply(t_inv, s1))
            for t, t_inv in inverses.items()
        )
        packets.setdefault((r0, r1), set()).add(orbit)
    assert len(packets) == q**2 - 1
    assert all(len(orbits) == q for orbits in packets.values())
    assert packets[1, 0].isdisjoint(packets[0, 1])
    assert len(set().union(*packets.values())) == q * (q + 1)

    # For each vector y with B(y,v)=1, count the isotropic choices Q(y)=0.
    # At isotropic v there is one such y per incident hyperbolic plane.
    # At v of norm one there is one on each of its two isotropic lines.
    isotropic_count = 0
    unit_count = 0
    for z0, z1, z2, z3 in product(field, repeat=4):
        complement_norm = multiply(z0, z1) ^ multiply(z2, z3)
        for first in field:
            if first ^ complement_norm == 0:  # B(y,e)=1 sets second=1
                isotropic_count += 1
            if multiply(first, 1 ^ first) ^ complement_norm == 0:
                unit_count += 1
    assert isotropic_count == q**4
    assert unit_count == q**2 * (q**2 + 1)
    assert Fraction(unit_count, isotropic_count) == 1 + Fraction(1, q**2)
    return q, len(packets), isotropic_count, unit_count // 2


if __name__ == "__main__":
    for degree, modulus in ((1, 0b11), (2, 0b111), (3, 0b1011), (4, 0b10011)):
        q, positions, isotropic, unit = verify_field(degree, modulus)
        print(f"q={q}: {positions} packet positions; {isotropic} isotropic and {unit} unit incident planes.")
