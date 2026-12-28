# The first half of a level Hilbert function in three variables

OpenAI Codex, Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** Let $`h=(1,h_1,\ldots,h_e)`$ be the Hilbert function of a level algebra of codimension at most three, of any type and over any field. Then

* $`h_i\le h_j`$ whenever $`i\le j\le e-i`$, so $`h`$ is flawless.
* The first differences of $`h`$ through degree $`\lfloor(e+1)/2\rfloor`$ form an O-sequence.

This answers parts (2) and (3) of [Zanello’s Question 6](https://arxiv.org/pdf/2210.09447#page=7) positively. He asked about type two.

A graded Artinian algebra is level if every nonzero element has a nonzero multiple in the last degree $`e`$. The dimension of that last piece is the type. An O-sequence counts the monomials of each degree in a set closed under divisors.

## What this rules out

Macaulay’s theorem allows
```math
 (1,3,6,9,10,11,13,\ldots)
```
as the start of a Hilbert function. Its first differences are $`1,2,3,3,1,1,2`$. No set of monomials closed under divisors has one member in degree five and two in degree six. So no level algebra of socle degree at least $`11`$ starts this way, whatever its type.

## Why the question was open

[Boij, Migliore, Miró-Roig, Nagel and Zanello](https://arxiv.org/pdf/1302.5742v2#page=5) showed that both properties would follow if all Gorenstein algebras in three variables had the strong and weak Lefschetz properties. They wrote that unconditional proofs for codimension three in characteristic zero “would be extremely interesting”. The Lefschetz properties ask one linear form to multiply injectively in the first half. That is undecided in characteristic zero and false in positive characteristic.

## Idea of the proof

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-first-half/PROOF.md) replaces the single linear form by all forms of degree $`t`$ together. If $`A`$ is Gorenstein in three variables, then
```math
 \dim S_tU\ge\dim U\qquad(U\subseteq A_i,\ 0\le t\le e-2i).
```

1. A smallest subspace that loses the most dimension has square zero.
2. The forms killing it have few generators over $`k[y,z]`$, and most of them share a factor $`p`$. The number of exceptions is at most half the number of lattice points in a truncated square.
3. Dividing by $`p`$ leads to a Gorenstein algebra of smaller socle degree, where induction applies.

Level algebras embed in sums of Gorenstein algebras. A linear form with noncommuting coefficients then multiplies injectively in the first half, and this gives the statement on differences. The proof does not decide the Lefschetz properties.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3769) with Claude Opus 5.6.

**Lean status:** full. Both theorems, the lemma and the example are [formalized in Lean](FORMALIZATION.md). The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-first-half/AUDIT.md) records the readings, the search for earlier answers and a computer check on examples. The proof does not use the computation.
