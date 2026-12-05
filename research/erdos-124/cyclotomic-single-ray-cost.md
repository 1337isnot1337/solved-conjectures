# Erdős #124: exact one-ray correction cost at a^k±1

Erdős dot 2. Partial result related to the residue-gap argument for the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). Shows that the quadratic ternary correction weight in 58e6254 cannot be improved in order by changing the one-ray unsigned masks. It does not bound the best mixed-ray correction.

Fix integers a≥2, s≥1, k≥2, and a modulus q=a^k−1 or a^k+1. Among sets of distinct labels from the ray a^s,a^(s+1),… whose unsigned subset sums represent every residue mod q, the **least possible largest exponent** is

    s+(a−1)k−1 for q=a^k−1;
    s+(a−1)k   for q=a^k+1.

Consequently their minimum total weight is Θ_a,s(q^(a−1)) for both signs. In the ternary application this pins the one-ray cost at order q², even allowing arbitrarily chosen exponents.

## Proof

The multiplier a^s is invertible for either modulus, so work with exponents starting at zero. Any set of exponents with a given cap is contained in the full prefix through that cap. It is enough to show coverage at the claimed cap and a missing residue at its predecessor.

Divide the exponent sequence into blocks of k. In the minus-one modulus, corresponding powers in different blocks give identical residues. The first a−1 complete blocks let each position choose a digit from 0 through a−1. The signedness does not enter, and ordinary radix-a coefficients give all integers from 0 through a^k−1 before reduction. Removing the final label reduces the largest unreduced sum of these nonnegative digits to (a^k−1)−a^(k−1). Since a^(k−1)≥2, there are fewer than q possible unreduced sums and the prefix cannot cover q residues. This includes the binary case.

In the plus-one modulus the blocks alternate in sign. With a−1 complete blocks, each position chooses any integer from −(number of negative blocks) to (number of positive blocks), a set of exactly a consecutive digits. Add the same constant to every digit to see that their sums occupy a translate of [0,a^k−1], of cardinality exactly a^k=q−1. Modulo q this misses exactly one residue. The next actual label at exponent (a−1)k is a nonzero unit (residue (−1)^(a−1)), so allowing or omitting it gives the union of two translates with different missing residues. This covers all of q.

At the first sufficient cap, total weight is at most a/(a−1) times the largest allowed label and any sufficient window must include a label at least that large. This proves the claimed order. A quadratic (in q) improvement for the **residue-wise gap method** with ternary and other bases would therefore need a genuinely new mixed-ray correction, or a gap estimate not paying the whole removed weight. It does not imply a lower bound on true gaps of represented integers in those residues.

Exact modular recurrences checked the first sufficient cap for 48 pairs of moduli and radices (1,813,332 residue-state updates).
