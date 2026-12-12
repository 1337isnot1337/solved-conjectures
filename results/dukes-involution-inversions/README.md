# Dukes’s step-two inversion conjecture

**Proposed full affirmative answer to [Conjecture 4.1(ii)](https://arxiv.org/pdf/math/0412222#page=11).** Count involutions on $`n\ge4`$ letters, including the identity, by their ordinary inversion numbers. The even and odd subsequences are log-concave separately. The only ties in the step-two inequalities occur at sizes 4 and 6. This also answers [Hart–Rowley 6.1(a)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17).

Start with the [theorem and proof map](INVERSION.md). The key is to weight the involutions so the chosen index is the mean. A Fourier integral tests a second difference. How to control the movement of the conditional means depends on which inversion counts the weights favor.

- [Finite certificate and error analysis](FINITE.md) with [the certifier](check_determinants.cpp) and [an exact cross-check](check_inversions.py)
- [Matching representation and digit estimates](PATH.md)
- [Independent-sum estimate](FOURIER.md) and [rational checker](check_inversion_bounds.py)
- [Middle of the distribution](MIDDLE.md)
- [High inversion counts](RIGHT.md)
- [Low inversion counts](LEFT.md)
- [Verification, authorship and earlier work](AUDIT.md)
- [Tracking issue #1689](https://github.com/1337isnot1337/solved-conjectures/issues/1689)

This computer-assisted written proof has author checks. There is no independent mathematical review or Lean verification. [Research commit](https://github.com/1337isnot1337/solved-conjectures/tree/ce703150d0bebe3e7908c0067f042cac239682ae/research/dukes-involution-inversions).

## Consequence for finite Coxeter groups

Combining the ordinary theorem with the [proposed signed-profile theorem](https://github.com/1337isnot1337/solved-conjectures/blob/51d26992644bd8358863842c552fab873db53d90/research/dukes-signed-involutions/PROOF.md) gives a broader conclusion. In **every irreducible finite Coxeter system**, the numbers of involutions at successive odd lengths form a weakly unimodal sequence.

Indeed type $`A`$ follows here. The signed theorem supplies types $`B_n,D_n`$ for $`n\ge4`$, and its recurrence gives $`3,3,2,1,1`$ at odd lengths for $`B_3`$. Rank one is immediate. [Hart and Rowley, Table 7, p. 17](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=17) gives the dihedral and exceptional profiles. The three $`E`$ rows have peaks of heights 61, 317 and 2520, the last with a two-term plateau. The $`F_4,H_4`$ rows are constant, and the $`H_3`$ and dihedral rows are nonincreasing. This exhausts the classification.

The qualifier “irreducible” matters. [Hart–Rowley 6.2(ii) as written](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18) allows products. The system $`I_2(6)\times A_1^3`$ has odd counts $`5,9,8,9,1`$, as shown in the [separate counterexample](https://github.com/1337isnot1337/solved-conjectures/blob/18275009ef70163a1855a8e41171b07a835f5cec/research/hart-rowley-odd-involutions/ODD.md). The proof of the ordinary inversion inequality is self-contained with respect to both companion results.
