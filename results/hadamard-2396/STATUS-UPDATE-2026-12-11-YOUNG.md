# Hadamard conjecture audit addendum — 2026-12-11

## Primary-source update

Caden Young's *An Asymptotic Form of the Hadamard Conjecture*, arXiv:2612.12372v1 (8 December 2026), proves that for every positive multiple (n) of four there are (n-O(n^{3/4})) pairwise orthogonal sign vectors of length (n). In the paper's notation, (R(n)\ge n-Cn^{3/4}), hence (R(4m)/(4m)\to1).

This is a genuine asymptotic strengthening, but it is a partial-Hadamard result. It does not prove (R(n)=n) for every (4\mid n), nor does it produce a counterexample. The unresolved gap is the final (O(n^{3/4})) rows, with the implied constant and the finite exceptional range still part of the theorem's scope.

## Relation to this repository's order-specific work

The order-2396 automorphism, Legendre-pair, border, and Lean results remain conditional or necessary-condition results. Young's theorem does not change that status and does not validate any order-specific construction. The general named Hadamard conjecture therefore remains open.

The earlier 2396 status note records public construction claims by Robert Hanson and a separate certificate for order 2572; those verifiers have not been executed in this checkpoint. Accordingly, this addendum makes no claim about the current smallest unresolved order.

## Audit boundary and attribution

The statement above is transcribed from the cited arXiv abstract and theorem introduction. No independent proof audit or formalization of Young's paper was performed here. No priority claim is made. This is progress toward the conjecture, not a solution.
