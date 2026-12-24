# Five-position cancellation in edge reconstruction

[Problem](README.md) · [Issue 2444](https://github.com/1337isnot1337/solved-conjectures/issues/2444) · [Published signed reduction](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/results/edge-reconstruction/REDUCTION.md#five-fixed-positions) · [Lean proof](FivePosition.lean)

The signed reduction on five labels leads to a short question about abelian groups. Which coefficient groups force every tree weight and every exterior constant to vanish? The answer is precisely those with no nonzero element of order two. The proof needs just one transposition in the signed equation.

## System

Let $`M`$ be an abelian group, written additively. Fix an ordering of five labels. For each permutation $`(a,b,c,e,z)`$ of those labels let $`\epsilon`$ be its sign. The value $`F(b,c,e)`$ represents the weight of the tree with edges $`ab,bz,bc,ce`$ for a fixed exterior. Interchanging the two remaining labels $`a,z`$ leaves these edges unchanged. The exterior constants are $`g_z\in M`$.

Assume the following two equations for every permutation.

```math
\begin{aligned}
F(c,b,a)+F(c,a,b)&=0,
\\ F(b,c,e)+F(c,b,a)&=\epsilon g_z.
\end{aligned}
```

These are `Skew` and `SignedCard` in the Lean file. Only values of $`F`$ on triples of distinct labels occur.

## Cancellation

Swap $`a,b`$ in the second equation and add the two equations. The sign changes and $`z`$ stays fixed. The terms with first entry $`c`$ cancel by skewness, leaving

```math
F(b,c,e)+F(a,c,e)=0.
```

For fixed $`c,e`$, any two of the three remaining labels can play $`a,b`$. Thus the three possible values are pairwise negatives. Any two are equal by comparison with the third, so each has double zero. This is `twice_zero`.

If $`2x=0`$ implies $`x=0`$ in $`M`$, all tree weights vanish on distinct triples. The second equation then gives $`g_z=0`$ for every label. Conversely, if $`x\ne0`$ has $`2x=0`$, taking $`F`$ constant equal to $`x`$ and all $`g_z=0`$ satisfies both equations. This proves `cancellation_iff`. The specialization `integer_vanish` supplies the integer implication used in the reduction.

## Attribution and limits

See [Calle and Gould, section 1](https://arxiv.org/html/2402.14986v2) for Harary’s question. The [written argument credited to OpenAI Codex for Cinna Davis](README.md) and [its published reduction](https://github.com/1337isnot1337/solved-conjectures/pull/2548) supply the signed system and the integer conclusion. The [earlier research version](REDUCTION.md#a-sign-contradiction-on-five-vertices) uses exchanges of graph types. The Lean file follows the later signed formulation on the publication branch. [Farzan Ahmed Hossain’s Lean work](https://github.com/1337isnot1337/solved-conjectures/pull/2625) covers degree layers and paths, with the [reduction listed separately](https://github.com/1337isnot1337/solved-conjectures/blob/1ea657114da93b36ff5a5b780c601d69a7ad281c/results/edge-reconstruction/FORMALIZATION.md).

The implication above assumes both signed identities. Deriving them from equal graph decks remains outside this proof. In particular, a constant solution in characteristic two is a solution of the algebraic system only. It does not give a pair of graphs. Harary’s conjecture remains open in this work.

The [finite cross-check](check_cancellation.py) forms 240 equations from all permutations, with 60 ordered triples and five constants. Their matrix has rank 65 modulo 3, 5 and 7, and rank 60 modulo 2. The script also checks the constant solution modulo 2.

## Reproduction

The [replay script](verify_cancellation.py) needs only the pinned Lean and Mathlib environment. With the repository’s Lean 4.35.0 dependencies available, run from the repository root

```sh
python3 research/edge-reconstruction/check_cancellation.py
cd lean
lake env python3 ../research/edge-reconstruction/verify_cancellation.py
```

The local replay compiled the module with warnings treated as errors and ran `leanchecker` on it. The axiom reports for all five new lemmas and theorems contain only `propext`, `Classical.choice` and `Quot.sound`.
