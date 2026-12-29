# Lean formalization of normal continued fractions with sparse digits

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this Lean formalization with Claude Opus 5.6 in [#3867](https://github.com/1337isnot1337/solved-conjectures/pull/3867). The written proof is by OpenAI Codex and Cinna Davis.

The module [QueffelecContinuedFractionNormal](../../lean/Conjectures/QueffelecContinuedFractionNormal.lean) covers the theorem of `PROOF.md`, except its last sentence on computability, and the theorem, word lemma and corollary of `LOWER.md`. No cited theorem is assumed. All names below are in the namespace `QueffelecContinuedFractionNormal`.

## Definitions

The definitions are in [Defs.lean](../../lean/Conjectures/QueffelecContinuedFractionNormal/Defs.lean). Positions are counted from zero.

- `digit b x i` is the digit $`\lfloor b\{b^i x\}\rfloor`$.
- `partialQuotient x i` is the partial quotient obtained by iterating the continued fraction map on the fractional part of the number.
- `NormalCF x` says that every nonempty word of positive integers occurs with limiting frequency equal to the mass of its cylinder for the measure $`dt/((1+t)\log 2)`$. The mass is written through the two endpoints of the cylinder. The theorem `mu_cyl` proves that this is the measure of the cylinder, and `NormalCF.tendsto_mu` states the definition with this measure.
- `complexity b x n` is the number of different blocks of length $`n`$ in the digits after the point.

## The construction

`continuum_many` is the main theorem. Let $`b\ge2`$, $`2\le\theta\le5/2`$, and let $`A`$ be a nondecreasing unbounded function from the natural numbers to the natural numbers. The set of $`x\in(0,1)`$ with the following properties has the cardinality of the continuum.

- The number is a Liouville number and is continued fraction normal.
- All base-$`b`$ digits are 0 or 1, the gaps between the ones tend to infinity, and for all sufficiently large $`M`$ there are at most $`A(M)`$ ones among the first $`M`$ digits.
- A real number $`y`$ is the limit of $`p_b(n,x)/n`$ along a strictly increasing sequence of lengths exactly when $`1\le y\le\theta`$.

`mk_solutions_with_stages` adds two properties to this set and gives the same cardinality. First, there are sequences $`d,m,a,h`$ with

```math
 p_b(n,x)\le n+1+m_j+(n-h_j)_++\min\{(n-a_j)_+,2h_j\}
 \qquad(d_j\le n\le d_{j+1}),
```

and the same expression without $`m_j`$ is a lower bound for $`d_j\le n\le a_j+2h_j`$. The structure `Stages` contains these bounds. Second, the gaps between successive ones tend to infinity and the lower limit of the ratios of successive gaps is 0.

`exists_liminf_limsup` gives a number in the set whose lower and upper limits of $`p_b(n,x)/n`$ are 1 and $`\theta`$.

`two_le_limsup_of_gap_drops` is the sharp bound of Section 5. Suppose that all digits of $`x`$ are 0 or 1, the gaps between successive ones tend to infinity, and the lower limit of the ratios of successive gaps is 0. Then the upper limit of $`p_b(n,x)/n`$ is at least 2. Nothing is assumed on the continued fraction.

`exists_decimal` is the example at the start of `README.md`. Some continued fraction normal number has only the decimal digits 0 and 1, at most $`\log\log M`$ ones among the first $`M`$ digits for all large $`M`$, at least $`n+1`$ blocks of each length $`n`$, and 2 as the upper limit of $`p_{10}(n,x)/n`$.

`succ_le_complexity` proves $`p_b(n,x)\ge n+1`$ for every irrational $`x`$, every $`b\ge2`$ and every $`n`$. Continued fraction normal numbers are irrational by `NormalCF.irrational`.

## The lower bound

`limsup_eq_top_of_highPowers` is the theorem of `LOWER.md`. If $`x`$ is continued fraction normal, $`b\ge2`$, and some nonempty word occurs to arbitrarily high powers in the base-$`b`$ digits, then

```math
 \limsup_{n\to\infty}\left(p_b(n,x)-\tfrac32 n\right)=+\infty .
```

The limit is taken in the extended reals. `limsup_eq_top_of_density` has the same conclusion when the nonzero digits have lower density zero.

`Word.structure` is the word lemma. It is stated for sequences of integers with finitely many values, infinitely many nonzero entries, arbitrarily long zero runs, and at most $`3n/2+C`$ blocks of length $`n`$ for every $`n`$. A tail of the sequence consists of copies of one word that starts and ends with a nonzero letter, separated by zeros, and the end positions satisfy $`m_{i+1}-2m_i\to+\infty`$.

`limitSet_minimal` is the corollary. Let $`x`$ be continued fraction normal and suppose that for some $`C`$ the bound $`p_b(n,x)\le 3n/2+C`$ holds for all $`n`$. Let $`X`$ be the set of two-sided sequences all of whose blocks occur arbitrarily far out in the digits. Then:

- $`X`$ is nonempty, closed and invariant under the shift.
- No sequence in $`X`$ is eventually periodic to the right or to the left.
- Every nonempty closed subset of $`X`$ that the shift maps into itself is equal to $`X`$.
- Every block that occurs infinitely often in the digits has bounded gaps between its occurrences.

## Differences from the written proof

- Almost everywhere normality is proved from a maximal inequality of Garsia type and the ergodicity of the continued fraction map.
- The grid estimates use a bounded ratio of denominators in place of the powers of $`H`$ in Section 2, and some constants differ.
- Direct block counts replace the theorem of Ormes and Pavlov, both in the word lemma and in the corollary.
- The general theorem of Vandehey is not proved. `exists_not_allowed` proves what the argument needs. A nonconstant rational affine image in $`(0,1)`$ of a normal number in $`(0,1)`$ has a partial quotient that is not of the form allowed by the folding.

## Not covered

The sentence that one such number is computable when $`\theta`$ and $`A`$ are computable has no Lean statement here. The length threshold in the Lean construction comes from an existence proof, so the construction does not give an algorithm.
