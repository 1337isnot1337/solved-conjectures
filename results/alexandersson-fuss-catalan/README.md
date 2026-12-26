# Alexandersson's Fuss–Catalan conjecture

**Prior work.** [Ryan Halper’s proof on Alexandersson’s site, 19 November 2026](https://github.com/PerAlexandersson/symmetricfunctions.com/commit/3d056f2a6f5e68d69ca614a7a310e4dbc1d6d96f) already proved the all-parameter formula, scalar reduction and real-rootedness before this repository recorded its proof on 20 November. This page records the later derivation and its explicit simple-root counts. It is unranked.

**Lean status: verified.** `Conjectures.FussFinal` proves real-rootedness of the literal sum over Fuss–Dyck words, its closed formula and scalar reduction, including the boundary. `Conjectures.FussRoots` proves the stated simple-negative-root count and proves that any ordinary-case root relation transfers to the Fuss case. The cited ordinary-case interlacing theorems are inputs to that transfer and are not re-proved in Lean. Strict standalone compilation, axiom audit and isolated kernel replay passed; the combined repository gate is pending.

For every $m,n\geq1$ and $1\leq k\leq n$, the polynomial counting $m$-Dyck paths with exactly $k$ factors $NE$, by the number of factors $NNE$, is real-rooted. The Fuss parameter changes this polynomial only by a positive scalar.

The exact refinement is classical Kreweras/cycle-lemma enumeration. Its real-rooted binomial factor is already proved in the ordinary-Dyck work of Bóna et al. and Wang–Zhang. This note gives a self-contained derivation of the same uniform scalar reduction and the exact count of simple roots.

## Exact formula

Let the paths have $n$ north steps and $mn$ east steps, staying weakly above $y=x/m$. For $n>k$,

```math
W_{n,k}^{(m)}(t)
 =\frac1{mn+1}\binom{mn+1}{k}
   \sum_{i=1}^{\min(k,n-k)}
        \binom ki\binom{n-k-1}{i-1}t^i.
```

For $n=k$ the polynomial is the positive constant $\binom{mn+1}{n}/(mn+1)$. Therefore

```math
W_{n,k}^{(m)}(t)
 =\frac{(n+1)\binom{mn+1}{k}}
        {(mn+1)\binom{n+1}{k}}
    W_{n,k}^{(1)}(t).
```

When $n>k$, there is one simple zero at zero and $\min(k-1,n-k-1)$ simple negative zeros. The proof covers every parameter simultaneously. It also transfers the previously established root-order statements for the ordinary-Dyck family.

## Proof and audit

[PROOF.md](PROOF.md) gives the exact cyclic-block count and an elementary Rolle argument for the binomial factor. It includes the empty-path convention, constant boundary, orbit periodicity issue, endpoint multiplicities and degree count. An independent reviewer checked the full argument.

[NOVELTY.md](NOVELTY.md) records the dated earlier proof and the classical attributions.

[verify.py](verify.py) independently enumerates 10,188 paths across 18 small parameter pairs to check the source convention and coefficient formula. It does not approximate roots and is not a proof step. Run it with Python 3; it has no external dependencies.

Conjecture sources:

- https://www.symmetricfunctions.com/realRootedOpenProblems.htm
- https://www.symmetricfunctions.com/realRootedCatalan.htm

Coordination and review: [issue #95](https://github.com/1337isnot1337/solved-conjectures/issues/95).

## Prove2Me submissions

- [The nonconstant enumerator has one simple zero and a prescribed number of simple negative zeros](../../integrations/prove2me/missions/alexandersson-fuss-catalan/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_50/hex_6e/Sol_Prove2MeAlexanderssonFussCatalanSimpleRoots_simple_negative_roots.lean) · [@ichxorya](https://prove2.me/submissions/6f98a5b2-729f-424d-8962-435cc73de852) · 2026-12-17. Reuses Lean code from this repository. Ryan Halper previously proved real-rootedness. @ichxorya ported Cinna Davis’s eight-module Lean development and added FussBridge and the final theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/FussRoots.lean)

**Supporting statements**

- [The peak count equal to n gives the positive constant](../../integrations/prove2me/missions/alexandersson-fuss-catalan/constant-boundary.lean) · [@jianyq](https://prove2.me/submissions/14328180-5ab7-4a8a-90fa-6656541bdac5) · 2026-12-14 · [Lean proof](../../integrations/mission-proofs/live/side/alexandersson-fuss-catalan/constant-boundary.lean)

  For positive m and n, the NNE enumerator of m-Dyck words with exactly n NE peaks is the constant binomial(mn + 1, n) divided by mn + 1. Ryan Halper gave the earlier general formula for Per Alexandersson’s question. @jianyq proved this boundary case in Lean by compressing NE pairs and counting cyclic cuts. [Source revision](https://github.com/PerAlexandersson/symmetricfunctions.com/commit/3d056f2a6f5e68d69ca614a7a310e4dbc1d6d96f)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
