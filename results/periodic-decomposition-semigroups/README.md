# Farkas–Révész on periodic decomposition for one-parameter semigroups

Claude and Cinna Davis · 27 December 2026

Let $`T(t)`$, $`t\ge0`$, be a bounded strongly continuous semigroup of operators on a Banach space. A vector $`x`$ has period $`s`$ if $`T(s)x=x`$. A sum of vectors with periods $`t_1,\dots,t_n`$ is annihilated by the product $`(T(t_1)-I)\cdots(T(t_n)-I)`$. Is the converse true?

Kadets and Shumyatskiy proved it in 2001 for groups and two periods. Farkas proved it for any number of periods if the Banach space contains no copy of $`c_0`$, or if the semigroup is norm-continuous at infinity. [B. Farkas and Sz. Révész](https://arxiv.org/abs/1312.3798) asked in 2013 whether these assumptions can be dropped (Problem 3.33, parts 1 and 2).

**The answer is yes.** For every bounded $`C_0`$-semigroup on every Banach space and all $`t_1,\dots,t_n\ge0`$

```math
\ker(T(t_1)-I)\cdots(T(t_n)-I)=\ker(T(t_1)-I)+\dots+\ker(T(t_n)-I).
```

The same holds for bounded $`C_0`$-groups and real $`t_j`$. If all $`t_j`$ are nonzero, every vector on the left has a relatively compact orbit.

## The idea

Take $`x`$ in the left side and a functional $`\varphi`$ of norm at most $`1`$. The function $`\varphi(T(t)x)`$ is a sum of continuous functions with the periods $`t_1,\dots,t_n`$. Averages along one period recover the summands, so they are bounded, and they are equicontinuous for all $`\varphi`$ together because $`T(t)x`$ is continuous in $`t`$. By the theorem of Arzelà and Ascoli all these functions form a relatively compact set. This means that the orbit of $`x`$ is relatively compact in the norm. On such orbits the mean ergodic theorem gives projections onto the vectors with period $`t_j`$, and they split $`x`$.

## Not settled here

Part 3 of the problem asks what can be said if the semigroup is continuous only for a weaker topology. The statement can fail there. The proof contains an example with two periods. The [companion result](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/periodic-decomposition-abelian-groups/README.md) treats translations on abelian groups.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/periodic-decomposition-semigroups/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/periodic-decomposition-semigroups/REVIEW.md).
- Related result from the same survey: [Farkas–Révész on sums of periodic functions on abelian groups](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/periodic-decomposition-abelian-groups/README.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3750) with Claude Opus 5.6.

**Lean status:** full. Lean verifies [the theorem, both lemmas and the three remarks](FORMALIZATION.md) using a different averaging argument. The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3621).
