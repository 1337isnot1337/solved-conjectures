"""Exact cross-checks for the binary Sidon space proof. Standard library only."""


def determinant():
    # Input T as (x-degree, y-degree, coefficient). No relations on a,b,c,d.
    terms = [(4, 0, ""), (0, 6, ""), (2, 2, "c"), (2, 4, "c"),
             (0, 2, "d"), (4, 4, "d"), (4, 1, "b"), (0, 5, "b"),
             (4, 2, "a"), (0, 4, "a")]

    # A polynomial in F_2[x,a,b,c,d] is the set of its exponent vectors.
    # Each state records the columns used by the first few rows. Permutation
    # signs disappear in characteristic two. Symmetric difference adds terms.
    states = {0: {(0, 0, 0, 0, 0)}}
    for swapped, count in [(False, 4), (True, 6)]:
        for shift in range(count):
            next_states = {}
            for mask, polynomial in states.items():
                for i, j, label in terms:
                    degree, column = (j, i) if swapped else (i, j)
                    bit = 1 << (column + shift)
                    if mask & bit:
                        continue
                    dest = next_states.setdefault(mask | bit, set())
                    dest.symmetric_difference_update(
                        (x + degree, a + (label == "a"), b + (label == "b"),
                         c + (label == "c"), d + (label == "d"))
                        for x, a, b, c, d in polynomial
                    )
            states = next_states
    result = states[(1 << 10) - 1]
    assert min(result)[0] == 4 and max(result)[0] == 48
    assert {v for v in result if v[0] in (4, 48)} == {
        (4, 0, 0, 0, 6), (48, 0, 0, 0, 6)
    }
    print(f"Symbolic determinant has {len(result)} terms, extremes d^6 x^4 and d^6 x^48.")


def support(k):
    q = 1 << k
    B = {q - (1 << i) for i in range(k)}
    C = {q + j for j in B}
    assert {j for j in range(2*q) if (q-1+j).bit_count() == k} == {0} | B | C
    # Every possible degree in the truncated inverse, before cancellation.
    D = {q} | {2*i for i in B}
    possible = {0} | B | D | {i+j for i in B for j in D} | C
    middle = {j for j in range(q, 2*q-1)
              if j in possible and 3*q-2-j in possible}
    assert middle == {q, 2*q-2}

    def delta(n):
        # Exponents in (1+X)^n + X^n by binary expansion.
        s = {0}
        for j in range(n.bit_length()):
            if n & (1 << j):
                s |= {i+(1 << j) for i in s}
        return s - {n}

    columns = {"unit": delta(2) ^ delta(3*q), "a": delta(q+2) ^ delta(2*q)}
    for i in range(k):
        columns[i] = delta(q+2-2**i) ^ delta(2*q+2**i)
    for i in range(2, k-1):
        assert [j for j, values in columns.items() if q-2**i in values] == [i]
        del columns[i]
    assert {j for j, v in columns.items() if q in v} == {"unit", "a", 0}
    assert {j for j, v in columns.items() if 2*q in v} == {"unit", 0, 1, k-1}
    assert ((2*q-3)*(q//2) + (3*q//2-1)) % (q*q-1) == 0


def boundary(k, modulus, basis, expected):
    size = 1 << (2*k)
    powers = []
    v = 1
    for _ in range(size-1):
        powers.append(v)
        v <<= 1
        if v >= size:
            v ^= modulus
    assert v == 1 and set(powers) == set(range(1, size))
    span = {0}
    for j in basis:
        span |= {x ^ powers[j] for x in span}
    exponents = {j for j, x in enumerate(powers) if x in span}
    assert exponents == expected
    ratios = {(i-j) % (size-1) for i in exponents for j in exponents if i != j}
    assert len(ratios) == (2**k-1)*(2**k-2)
    print(f"k={k} has {len(ratios)} distinct ratios other than one.")


if __name__ == "__main__":
    determinant()
    for k in range(4, 15):
        support(k)
    print("Power-sum support, reciprocal trimming and translation checked for k=4 through 14.")
    boundary(2, 0b10011, [0, 1], {0, 1, 4})
    boundary(3, 0b1000011, [0, 1, 4], {0, 1, 4, 6, 16, 24, 33})
