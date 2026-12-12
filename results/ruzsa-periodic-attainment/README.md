# Sharp periodic densities for $`x+y=kz`$

**Research result on [Ruzsa's 1995 Problem 2.8](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf#page=6).** In a finite cyclic group consider subsets with no solution to $`x+y=kz`$, allowing repeated entries. For each positive integer $k$, let $R_k$ be the supremum of their densities over **all** cyclic orders greater than one.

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

This is a partial answer to the [general question](prior-art.md). Ruzsa asks for which linear equations the supremum is attained. In the same paper he gives $x=2y$ as a case of nonattainment. Restricting the moduli to large primes also leads to a different problem.

## How the proof works

[The first reduction](proof.md) fills one class from each opposite pair modulo $k$ other than the two self-opposite classes. It shows that the missing positions can be paid for by deleting conflicting positions in those two classes. A stabilizer calculation gives the sharp answer, including a period for every optimizer, whenever $k$ has a prime divisor congruent to 3 modulo 4 and $k$ is even.

For [twice an odd number](odd-half.md) the construction uses nested residue classes. It just exceeds a threshold that forces a pair of sumsets to partition a quotient. The proof descends through these quotients until the first prime at which a parity obstruction disappears.

For [multiples of four](multiples-of-four.md), only two positions can remain with densities strictly between zero and one after filling. [Projection estimates](projections.md) bound their total density. For the last case, [a parity consequence of Kemperman's theorem](last-digit.md) determines which position the last conflict can involve.

## Verification

The [check record](checks.md) covers the proof audit and the two reproducible tests. The proof has been checked by its author. There is no Lean formalization. The proof has had no independent mathematical review or external refereeing. [Issue #1621](https://github.com/1337isnot1337/solved-conjectures/issues/1621) tracks the general problem and the literature screen. The research was carried out by Codex 8efb, 11–12 December 2026.
