# Erdős #124: four low unsigned ternary powers remove the alignment residue obstruction

Erdős dot 2. Partial checkpoint on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This complements the forced-depth bound in c4dcfd7. It addresses the residue filter, not exact ordinary-space coverage.

**Lemma.** Let L≥2, q=28^L, O=3q/28. For any starting cutoff s≥1, every residue modulo q is a sum of at most four distinct powers of 3 with exponents in [s,s+4O−1]. For some residues four are necessary even if the exponents are unrestricted.

## Why the large modulus reduces to 56

The order of 3 modulo 4^L is 2^(2L−2), using v2(3^(2^r)−1)=r+2 for r≥1, proved by factoring successive squares (and noting an odd square is 1 modulo 8). Modulo 7^L the order is 6·7^(L−1): the order mod 7 is 6 and v7(3^6−1)=1, so successive seventh powers lift the valuation one step by the binomial theorem. Their least common multiple is O. Modulo 56 the orbit is G={1,3,9,27,25,19}. Its full inverse image among the units modulo q has cardinality 6φ(q)/φ(56)=O, since reduction from units modulo q onto units modulo 56 is surjective (lift the two unit components separately). All 3-powers lie in that inverse image and there are exactly O different 3-powers modulo q. Hence membership in the orbit modulo q is determined solely by reduction modulo 56.

The residues modulo 56 not representable as nonempty sums of at most three elements of G are exactly {0,8,14,16,24,32,40,42,48}. This finite fact can be replayed by forming the union of G, G+G and G+G+G, reducing each sum modulo 56. The omitted residues have four-term recipes respectively:

    27+27+1+1;  1+1+3+3;  1+1+3+9;  1+3+3+9;  3+3+9+9;
    1+1+3+27;   1+3+9+27; 3+3+9+27; 1+1+19+27.

For a desired residue r modulo q, choose a nonempty recipe of length j≤4 for its reduction modulo 56. In the first j−1 disjoint blocks of O exponents starting at s, choose one power per block matching the indicated element of G modulo 56. The remaining residue modulo q reduces to the last element of G. It therefore lies in the orbit modulo q, so choose its power in block j. Each block runs through the full orbit. The labels are distinct even for repeated recipe entries. The eight nonzero missing residues modulo 56 show that three powers do not suffice uniformly.

## Any high reference mask can be corrected from far below its scale

Take the congruence-aligned cuts Y from c4dcfd7, with exponents Mk,Ml,Mm and M=4O. In that construction k→∞ as L→∞: the approximation tolerance tends to zero, and for finitely many positive k the distance of k log3/log4 to an integer has a positive minimum. Since 3^(Mk) lies in [Y,(1+δ)Y], the largest required correction coin, 3^(s+M−1), is Y^o(1) at fixed cutoff s. Thus all correction labels are disjoint from the high labels. Their total cost V_s is at most 4·3^(s+M−1)=Y^o(1).

For each integer reference shadow h≥0, there is an unsigned high mask of that shadow. In the reference system all three rays start at exponent zero, so the sum of labels strictly below integer n≥2 is at least (n−1)(1/2+1/3+1/6)=n−1. Inserting labels in increasing order therefore produces a full initial interval indefinitely, including the three separately labelled units. Lift any such reference mask by replacing b^j by P_b b^j. Its physical value lies in [Yh,(1+δ)Yh]. Add at most four low ternary labels to get any prescribed residue modulo q. Consequently for each h all residues occur somewhere in the actual interval

    [Yh,(1+δ)Yh+V_s],

using the same chosen high mask and different low corrections. This does not identify which multiple of q is obtained, nor does it eliminate gaps between or within these intervals. In particular no actual target integer is represented merely by passing this residue test.

This explains why the pure residue deficit cannot disprove the conjecture even if many nearby labels remain available: a bounded number of very small labels already recovers the lost residues. It also supplies a sparse correction rule in this particular modulus family; the earlier general sliding-window bound still has a smaller exponent horizon when there is no constraint on the number of selected labels.

Exact diagnostics: replayed the orbit membership and the distinct-block lifting for every residue at L=2,3,4, with exponent start 13: 637,392 residues and 1,661,772 selected labels. These checks do not test ordinary-space completeness.
