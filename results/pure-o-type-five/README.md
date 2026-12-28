# Which types force a pure O-sequence to be unimodal?

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026

**Answer.** Every pure O-sequence of type five in three variables is unimodal. Level algebras of codimension three and type five can have non-unimodal Hilbert functions. So the largest type that forces unimodality is not the same for the two classes.

This answers [Question 9.1(b) of Boij, Migliore, Miró-Roig, Nagel and Zanello](https://arxiv.org/pdf/1003.3825#page=74). They asked whether the two largest types coincide and conjectured that they do not.

Take $`t`$ monomials of the same degree $`e`$ and count their divisors of each degree. The resulting sequence is a pure O-sequence of type $`t`$. It is the Hilbert function of a level algebra defined by monomials. A sequence is unimodal if it never rises after a fall.

## Where the two classes part

| Type in three variables | Pure O-sequences | Level algebras over an infinite field |
| --- | --- | --- |
| 1 to 4 | unimodal | [unimodal](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/README.md) |
| 5 | **unimodal**, here | [not always](https://arxiv.org/pdf/0708.3354#page=152) |
| 6 to 12 | open | not always |
| 13 and more | [not always](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-type-five/FORMALIZATION.md#not-covered) | not always |

For level algebras the largest type is four. For pure O-sequences it is between five and twelve.

## Idea of the proof

Suppose that the sequence falls and later rises from degree $`i`$ to degree $`i+1`$. Put $`m=e-i`$. The divisors of degree $`i`$ of one monomial form a triangle with $`m+1`$ points on each side, cut off where an exponent would be negative.

1. A bound for all level algebras shows that the five triangles together lose at most $`(m+2)(m-1)/2`$ points to overlaps and cuts.
2. The rise means that overlaps and cuts remove a total length of more than $`5(m+1)`$ from the top sides of the triangles and the line where the last exponent is $`-1`$.
3. At most $`25`$ smaller triangles share this length. Their total area is then more than $`(m+1)^2/2`$, which exceeds the bound in step 1.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-type-five/PROOF.md) uses the bound in step 1 from the [theorem on level algebras](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/zanello-level-unimodality/PROOF.md). The rest is elementary counting.

## Verification

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3766) with Claude Opus 5.6.

**Lean status:** full. The theorem and its corollary are [formalized in Lean](FORMALIZATION.md). The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pure-o-type-five/AUDIT.md) records the readings, the search for earlier answers and an exact check of the counting steps on examples.
