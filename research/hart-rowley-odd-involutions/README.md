# Hart–Rowley’s odd involution conjecture

**Counterexample to [Conjecture 6.2(ii)](https://eprints.bbk.ac.uk/id/eprint/49281/1/1-s2.0-S0022404922001864-main.pdf#page=18).**
In $`I_2(6)\times A_1^3`$ the counts of involutions of lengths
1, 3, 5, 7, 9 are **5, 9, 8, 9, 1**. Extract the odd coefficients of

```math
 (1+2t+2t^3+2t^5+t^6)(1+t)^3.
```

The dip at 8 disproves weak unimodality. The example has minimum
rank and is unique at minimum group order up to isomorphism of Coxeter
systems. We classify all rank-five failures and construct failures in
every higher rank. Every finite Coxeter system occurs as a direct
factor in some example.

* [Proof and classification](ODD.md)
* [Source, verification and earlier work](ODD-AUDIT.md)
* [Small-group check](check_odd.py)
* [Issue #1683](https://github.com/1337isnot1337/solved-conjectures/issues/1683)

The examples are reducible. The irreducible restriction is a separate
question. No independent mathematical review or Lean verification.
