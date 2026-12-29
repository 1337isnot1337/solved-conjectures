# Hart–Rowley’s involution length profile conjectures

[Hart and Rowley, Conjecture 6.2, p. 18](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18)
asks two questions about counting involutions by Coxeter length.
One fixes a conjugacy class. The other collects **all** involutions
of odd length, including in reducible groups. They have different answers
according to the arguments here.

**Lean status:** partial. In the order-96 Coxeter system with one edge labeled six and three isolated vertices the first five odd counts are 5, 9, 8, 9, 1. This refutes Conjecture 6.2(ii). Part (i) and the classification remain written. [Lean source](../../lean/Conjectures/HartRowleyOdd.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#hartrowleyodd)

## Part (ii) has a counterexample of order 96

Take a diagram with a single edge labelled 6 and three isolated
vertices. The polynomial counting elements whose square is the
identity is

```math
 L_{I_2(6)\times A_1^3}(t)=(1+2t+2t^3+2t^5+t^6)(1+t)^3.
```

The odd counts **5, 9, 8, 9, 1** fall and then rise. This disproves
weak unimodality for finite Coxeter systems. The [short proof](ODD.md)
also gives the complete rank-five list, the unique minimum-order
example up to system isomorphism, and constructions in every higher rank.
The [source and checks](ODD-AUDIT.md) include a direct enumeration.
The disproof uses no computer calculation and leaves the irreducible
restriction open here.

## Part (i) has a proposed affirmative solution

[Scott Schubr, edition 12, 12 December](https://research.luminaryoddities.org/LO-2026-0395/v/12) reports all multiplicity vectors for cycle lengths at most six, including all involution classes in type A. He credits the method of Davis and contributors and gives separate certificates. This covers the symmetric-group case of part (i).

For each individual conjugacy class of involutions in the symmetric
or signed permutation groups, read the length counts in the parity
of that class. The proposed proof shows that the counts rise weakly
to a mode and fall weakly thereafter. Type A follows from the
[proposed proof of Kurşungöz’s generalized q-Bessel conjecture](https://github.com/1337isnot1337/solved-conjectures/blob/cf249ff037cedc786a45d7a0e90f3eb0ade44dc9/research/kursungoz-generalized-q-bessel/PROOF.md).
The type B proof below uses that result when the fixed points have
one sign.

In type B each fixed point has a sign. Removing the largest letter can
delete a positive fixed point, delete a negative one, or remove a
transposition. Even if the three contributions are unimodal they can have
different modes. The proof puts their modes in one interval and shows
that the sum is strictly concave there. The branch shapes then control
both tails.

* [Main proof](PROOF.md) gives the induction and the signed
  first-difference and second-difference tests.
* [Class calculation](CLASS.md) matches the source recurrence and
  supplies the moments, reversal and tiling formula.
* [Small parameters](SMALL.md) uses a rational generating function
  with a variable number of fixed points.
* [Low frequencies](MOMENTS.md) uses exact polynomials through moment
  order 78 to bound the error in a Gaussian approximation.
* [High frequencies](FREQUENCIES.md) separates the effects of
  transposition intervals and the choice of negative fixed points.
* [Verification guide and audit](VERIFICATION.md) describes the
  source match, earlier work, author checks and reproduction commands.

## Verification and history

The type B proof is computer-assisted. Its audit concerns only part (i).
A further Clang 17 run with undefined-behavior checks reproduced the
GCC 13 moment output for all 223,181 triples byte for byte. The
[part (ii) audit](ODD-AUDIT.md) covers the disproof separately.
These are author checks. Neither argument has independent mathematical
review. The shared Lean proof covers the disproof in part (ii).

* [Class calculation and proof files](https://github.com/1337isnot1337/solved-conjectures/tree/2ad745f6309b4cfd51b30693a5d84c44cb0557de/research/hart-rowley-type-b) · [Issue #1641](https://github.com/1337isnot1337/solved-conjectures/issues/1641)
* [Odd profiles and computation](https://github.com/1337isnot1337/solved-conjectures/tree/18275009ef70163a1855a8e41171b07a835f5cec/research/hart-rowley-odd-involutions) · [Issue #1683](https://github.com/1337isnot1337/solved-conjectures/issues/1683)
