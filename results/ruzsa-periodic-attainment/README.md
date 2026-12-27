# Ruzsa’s finite attainment problem

**Research on [Problem 2.8 in Ruzsa's 1995 paper](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf#page=6).** For a fixed linear equation with integer coefficients, how large a fraction of the residues modulo $m$ can one choose without any solution? Inputs may coincide. Ruzsa considers the supremum over all $m\gt1$ and asks when it is attained. He shows that $x=2y$ has supremum $2/3$ without attainment.

## General equation

[Theorem A](criterion.md) gives a necessary and sufficient analytic condition. After [elementary reductions](short-equations.md), compute two maxima of continuous functions on a finite cube for each $n$. The first estimates the supremum with error at most $1/n^2$. The second penalizes the sum of absolute Fourier coefficients as well as the number of solutions. The difference multiplied by $n$ stays bounded exactly when there is an attaining modulus. Its limit is the least Fourier norm of an optimizer, or infinity if there is none.

The [modeling argument](modeling.md) and [removal estimate](removal.md) specify the size of each finite calculation from the equation. [Theorem B](bounded-period.md) gives an exact finite optimization if the indicator is required to be a sum of at most $L$ signed residue classes. Its main step [controls all local membership patterns](local-patterns.md) when changing prime powers.

The condition in Theorem A concerns a whole sequence. A general terminating decision procedure or a classification by arithmetic conditions remains beyond these results. The [source comparison](criterion-sources.md) distinguishes the question from convergence over prime moduli.

## Explicit answer for $`x+y=kz`$

For each positive integer $k$, let $R_k$ be the supremum of the densities avoiding $`x+y=kz`$ over all finite cyclic groups of order greater than one.

**Theorem.** For every positive $k$ this supremum is attained. The following rules give its exact value. Apply the first matching row.

| Coefficients | Maximum density | One period |
| --- | --- | --- |
| Odd $k$ | $1/2$ | $2$ |
| $k=2$ | $0$ | $2$ |
| $k=4$ | $2/5$ | $5$ |
| Even $k$ divisible by a prime $`p\equiv3\pmod4`$, choosing the least such prime | $`1/2-(p-1)/(2kp)`$ | $kp$ |
| $k=2h$ for odd $h$ remaining | [Recursion (6)](odd-half.md) | $`h^rq`$, with $r,q$ defined there |
| $k=4u$ remaining | [Formula (13)](multiples-of-four.md) | $k^4$ |

For instance, $`R_8=111/256`$, $`R_{10}=57/125`$, $`R_{20}=949/2000`$ and $`R_{50}=1532/3125`$. The case $k=2$ is included under the stated convention, although it is invariant and therefore outside the source's noninvariant setting.

### How the explicit formula is proved

[The first reduction](proof.md) fills one class from each opposite pair modulo $k$ other than the two self-opposite classes. It shows that the missing positions can be paid for by deleting conflicting positions in those two classes. A stabilizer calculation gives the sharp answer, including a period for every optimizer, whenever $k$ has a prime divisor congruent to 3 modulo 4 and $k$ is even.

For [twice an odd number](odd-half.md) the construction uses nested residue classes. It just exceeds a threshold that forces a pair of sumsets to partition a quotient. The proof descends through these quotients until the first prime at which a parity obstruction disappears.

For [multiples of four](multiples-of-four.md), only two positions can remain with densities strictly between zero and one after filling. [Projection estimates](projections.md) bound their total density. For the last case, [a parity consequence of Kemperman's theorem](last-digit.md) determines which position the last conflict can involve.

## Verification

See the author checks for [the general theorems](criterion-checks.md) and [the explicit family](checks.md), with two reproducible tests in each. The odd-$`k`$ and $`k=2`$ rows of the table and the universal bound $`1/2`$ have [Lean proofs](FORMALIZATION.md), using only the standard axioms. The rest has no Lean formalization.

**Lean status:** partial. [Lean scope](FORMALIZATION.md) The proofs have had no independent mathematical review or external refereeing. [Issue #1621](https://github.com/1337isnot1337/solved-conjectures/issues/1621) tracks the general problem and the literature screen. The research was carried out by Codex 8efb, 11–12 December 2026.
