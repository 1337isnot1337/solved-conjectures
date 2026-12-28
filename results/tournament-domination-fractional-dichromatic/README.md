# Tournaments can need many more dominating vertices than their fractional dichromatic number

Claude and Cinna Davis · 27 December 2026

A tournament is a complete graph in which every edge has a direction. A set $`X`$ of vertices dominates a tournament $`T`$ if every vertex outside $`X`$ has an arc from some vertex of $`X`$. The least size of such a set is $`\gamma^+(T)`$. The fractional dichromatic number $`\vec\chi_f(T)`$ is the least total weight on transitive (acyclic) sets of vertices that covers every vertex with weight at least 1. Paul Colinot and Alantha Newman proved that $`\gamma^+(T)`$ is at most about $`4.91\,\vec\chi_f(T)`$, with a method from the theory of elections. They suspected that tournaments satisfy much stronger bounds and made two conjectures in [Section 5.1 of their paper](https://arxiv.org/pdf/2609.35186v2#page=14).

> **Conjecture 4.** Every tournament $`T`$ satisfies $`\gamma^+(T)\le\lfloor\vec\chi_f(T)\rfloor+1`$.
>
> **Conjecture 5.** $`\gamma^+(T)\le\lceil\vec\chi_f(T)\rceil`$.

**Both are false.**

- There is a tournament on 114 vertices with $`\gamma^+=4`$ and $`\vec\chi_f\le3`$. It contradicts Conjecture 5.
- There is a tournament on 670 vertices with $`\gamma^+=5`$ and $`\vec\chi_f\le\frac{23}6`$. It contradicts Conjecture 4.
- For all integers $`t\ge1`$ and $`m\ge3`$ there is a tournament with $`\gamma^+=3t`$ and $`\vec\chi_f\le t\left(2+\frac1m\right)`$.

So no fixed number can replace the 1 in Conjecture 4. If $`\gamma^+\le a\,\vec\chi_f+b`$ holds for all tournaments, then $`a\ge\frac32`$.

## Idea

1. Colinot and Newman combine two digraphs by joining every vertex of one to every vertex of the other in both directions. Both parameters add up. The result is not a tournament, because it has pairs of opposite arcs.
2. Replace every vertex by $`N`$ copies in a transitive order, and every pair of opposite arcs by random arcs between the copies. This gives a tournament. A transitive set lifts to all copies of its vertices, so $`\vec\chi_f`$ does not grow.
3. A set of vertices that is too small to dominate the combined digraph misses some vertex $`u`$. With $`N`$ copies of $`u`$ and random arcs, some copy is very likely missed too. For large $`N`$ this works for all small sets at once, so the domination number stays the same.
4. Two directed triangles give the first example, and a directed triangle with a tournament on seven vertices gives the second. Squares modulo 19 and modulo 67 replace the random arcs there.

Seokbeom Kim and Sang-il Oum used random arcs between transitive tournaments in the same way in [Proposition 4.4 of their paper](https://arxiv.org/pdf/2610.29043#page=6).

## What remains open

The best factor $`a`$ lies between $`\frac32`$ and $`4.91`$. We do not know whether the conjectures hold for tournaments with $`\vec\chi_f\lt3`$. Conjecture 3 of the same paper, about all digraphs, is not affected.

## Proof and checks

- [Full proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/PROOF.md). It shows without computation that such tournaments exist. Only the sizes 114 and 670 rely on the program or on the Lean proof.
- [Program](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/check.py) that builds the two explicit examples. `python3 check.py` takes about 20 seconds.
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/tournament-domination-fractional-dichromatic/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3696) with Claude Opus 5.6.

**Lean status:** full. The theorem, the failure of both conjectures and the examples on 114 and 670 vertices are [proved in Lean](FORMALIZATION.md). See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3466).
