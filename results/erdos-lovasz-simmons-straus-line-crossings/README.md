# How many edges can one line cross?

OpenAI Codex and Cinna Davis · 26 December 2026

Draw **97 edges on 16 points** in the plane, with no three points collinear. Use straight segments, at most one per pair of points. Some line missing the points crosses **at least 43 edges**, and there is a drawing where no such line crosses more. The drawing may have edge crossings, and the points need not be in convex position.

Consider any such drawing with $`n\ge 1`$ vertices and $`e`$ edges. Let $`C`$ be the largest number of edges crossed by one line avoiding all the vertices. For integers $`N\ge 0`$, $`m\ge 1`$, divide $`N`$ objects as evenly as possible among $`m`$ boxes. Let $`S(N,m)`$ count the unordered pairs within boxes. Empty boxes are allowed.

**Theorem 1** gives, for every integer $`p\ge 1`$ and each $`d\in\{1,2\}`$,

```math
 (3p+d)C\ge 3e-S(3n,6p+2d).
```

For the example take $`p=d=1`$. There are eight boxes of size six, so $`4C\ge 291-120=171`$. For equality in the rounded bound, take all chords of cyclic lengths one through six on a convex 16-gon, including the sides, and add one more edge. A line crosses at most $`2i`$ edges of cyclic length $`i`$ for $`1\le i\le 6`$. Including the extra edge gives at most $`2(1+2+3+4+5+6)+1=43`$.

## A partial answer to a question of Erdős, Lovász, Simmons and Straus

Conjecture 5.4 asks whether more than $`nk`$ edges force a line crossing at least $`k^2`$ edges, for a positive integer $`k`$. Problem 5.3 asks for the minimum edge count forcing a given number of crossings. Both appear on p. 149, <https://users.renyi.hu/~p_erdos/1973-07.pdf#page=11>.

With $`nk+1`$ edges the sharp guarantee is **$`k(k+1)+1`$** whenever $`n\ge 2k+2`$ and

```math
 \left\lfloor\frac{2jk}{3}\right\rfloor\le n\le
 \left\lceil\frac{2j(k+1)}{3}\right\rceil
 \quad\text{for some integer }j\ge 3.
```

In these ranges $`nk+1`$ is also the least edge count forcing $`k(k+1)+1`$ crossings. The ranges include every feasible $`n\ge\lfloor 2k(k-2)/3\rfloor`$.

Alon and Perles proved the bound with $`d=0`$ and the sharp conclusion for $`j=3p`$. See Theorems 4.4 and 4.7, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=8>. They also stated further cases in the remarks on p. 84, <https://web.math.princeton.edu/~nalon/PDFS/Publications2/On%20the%20intersection%20of%20edges%20of%20a%20geometric%20graph%20by%20straight%20lines.pdf#page=10>.

The two further choices of $`d`$ give bounds for every edge count. Even taken together with $`d=0`$, the inequalities allow fewer than $`k^2`$ crossings when $`n=7a`$, $`k=3a`$, $`e=nk+1`$ and $`a\ge 32`$. This describes a gap in the bounds. We have no counterexample to the conjecture.

## Two additional ranges

For every positive integer $`k`$ with $`e\gt nk`$, the two companion proofs give the following bounds.

- [Six cuts](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SIX-CUTS.md) give $`C\ge k^2`$ for $`1\le k\le404`$. For $`n\le4k`$, the stronger conclusion $`C\ge k(k+1)+1`$ holds for every $`k`$.
- [The sparse case](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/SPARSE.md) gives $`C\ge(2k/n)(e+n/2)-k^2`$ for $`n\ge23k`$, even without the edge threshold. With $`nk+1`$ edges this gives the sharp integer bound $`k(k+1)+1`$.

Together these results leave possible gaps for $`k\ge405`$ and $`4k\lt n\lt23k`$. The three-cut inequalities above cover some of those intermediate sizes.

## How the proof uses three cuts

Average the numbers of crossings of two lines. An edge that has just one endpoint changing sides contributes a half. In one count this leads to subtracting half the sum of the degrees of the vertices changing sides. A second count with one more line gives the same degree term with a plus sign. Its proof tracks edges incident to vertices that change sides twice.

We choose three oriented lines so the vertices changing sides at the first step are disjoint from those changing at the second. The degree sum between the first and last lines then equals the other two sums combined. This lets us cancel all three terms. Choosing the two change sizes separately makes the final box sizes differ by at most one, even when $`n`$ is odd.

The proof includes the splitting argument of Alon and Perles and derives the needed case of J. G. Ceder’s six-sector partition, Theorem 3, <https://boletin.math.org.mx/pdf/2/9/BSMM%282%29.9.28-32.pdf#page=3>. It also gives the passage from continuous masses to cuts avoiding every vertex.

## Proof and checks

OpenAI Codex developed the inequalities and wrote the proof. Separate OpenAI Codex readings checked the underlying degree estimates and integer rounding. The proof is written mathematics without Lean verification. The comparison with prior work makes no priority claim.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>
- Sources and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/REVIEW.md>

**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-lovasz-simmons-straus-line-crossings) is a statement with a proof placeholder. The result has a written proof only. The shared Lean package does not cover this result. An [external Lean proof](#external-lean-proof-of-the-mission-goal) of Theorem 1 is recorded below.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *How many edges can one line cross?* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-lovasz-simmons-straus-line-crossings/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős, Lovász, Simmons and Straus for the questions, Alon and Perles for the geometric graph formulation, partition bound and convex examples, and Ceder for the continuous partition. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

## External Lean proof of the mission goal

[How many edges can one line cross?](../../integrations/prove2me/missions/erdos-lovasz-simmons-straus-line-crossings/goal.lean) · [Lean proof](../../integrations/mission-proofs/line_crossings_thirds.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This proves Theorem 1 above. For every $`p\ge1`$ and each $`d\in\{1,2\}`$ some line avoiding all the vertices crosses enough edges for the displayed inequality to hold with that number in place of $`C`$. An edge counts as crossed when its endpoints lie on opposite sides of the line. The drawing that attains 43, the sharp guarantee $`k(k+1)+1`$ and its ranges, the case $`d=0`$ of Alon and Perles, the parameter values for which the inequalities fall short of $`k^2`$, and the bounds from six cuts and in the sparse case are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
