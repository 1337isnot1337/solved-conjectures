# A coefficient gap for minimum degree five

**Theorem.** Let $`G`$ be a nonempty finite simple graph of order $`n`$ in
which each vertex has at least five neighbors. At every size $`0\le k\le n`$,
there are at least $`\binom{n-k}{k}`$ nonforcing sets. In particular,
for $`1\le k\le \lfloor n/2\rfloor`$,

```math
z(G;k)+\binom{n-k-1}{k-1}\le z(P_n;k).
```

Here $`z`$ counts initial sets that can turn the entire graph blue by
repeatedly letting a blue vertex color its unique white neighbor.
This proves [Boyer et al., Conjecture 2](https://arxiv.org/pdf/1801.08910#page=20)
under the degree hypothesis, with **strict inequality** throughout the
displayed range. There is no connectivity, regularity, girth or spanning
factor assumption. The general problem [#323](https://github.com/1337isnot1337/solved-conjectures/issues/323)
remains open in this work.

## Why this is a gap

A *fort* is a nonempty set $`F`$ for which no vertex outside $`F`$ has
exactly one neighbor in $`F`$. A set disjoint from a fort cannot be
zero forcing, since no force can be the first to enter the fort.
Conversely, if a process stops with white vertices left, they form a fort.
See [Brimkov, Fast and Hicks, proof of Theorem 8](https://arxiv.org/pdf/1704.02065#page=16).

On a path, a blue endpoint or two consecutive blue vertices suffice to
force the path. A set of nonconsecutive interior vertices cannot start
a force. If the $`k`$ blue vertices on a path numbered from one are
$`i_1\lt\cdots\lt i_k`$, then $`i_j\mapsto i_j-j`$ identifies the latter
family with the $`k`$-subsets of $`\{1,\ldots,n-k-1\}`$ whenever $`2k\lt n`$.
For $`2k\ge n`$ there is no such nonforcing set. This is
[Boyer et al., Proposition 5](https://arxiv.org/pdf/1801.08910#page=5).
Pascal's identity gives the displayed gap, including one at $`2k=n`$.
The quantity $`\binom{n-k}{k}`$ also counts independent $`k`$-sets of
the path on $`n-1`$ vertices. Summing it over $`k`$ gives the Fibonacci
number $`F_{n+1}`$ by the usual last-vertex recurrence with $`F_0=0,F_1=1`$.

The [maximum cut argument](large-sets.md) proves the stronger count for
$`2n/5\le k\le n/2`$. Above half the order it is automatic. We prove
the remaining range here by counting subsets of a larger random set.

## Deleting vertices from a sample

Suppose $`5k\le2n`$. A set is safe if each of its vertices has at least
two neighbors outside it. Every subset of a safe set is safe, and a safe
proper subset is nonforcing. All sets of size less than five are safe.

For $`k=5,6`$ take a uniform $`k`$-set. Fix five neighbors of each vertex.
At a selected vertex, fewer than two white neighbors requires that at
least four of its designated neighbors be selected. The union bound
therefore costs at most $`5n`$ sets at five and $`n(1+5(n-6))`$ at six.
In both cases this is at most $`\binom{n-1}{k-1}`$. Indeed $`n\ge13`$,
and $`\binom{n-1}{4}\ge25n`$ holds at 13 and increases by at least 25
per step. Use $`5\binom{n-1}{5}=(n-5)\binom{n-1}{4}`$ at six.
This leaves at least $`\binom{n-1}k\ge\binom{n-k}k`$ sets.

Now let $`k\ge7`$ and put

```math
l=\lceil6k/5\rceil,\qquad a=l/k,\qquad p=k/n,\qquad
y=5p/2,\qquad r=y^3.
```

Then $`6/5\le a\le9/7`$. For the upper bound check $`k=7,8,9`$ directly,
then use $`5l\le6k+4`$. Choose a uniform $`l`$-set $`L`$ and delete
all its vertices having fewer than two neighbors outside $`L`$.
The remaining vertices form a safe set. Write $`Z`$ for the number
deleted and $`b=\mathbb E Z`$. We claim that

```math
b\le r(l-k).
\tag{1}
```

Put $`x=l/n=ap`$. Counting the cases where all five or just four
designated neighbors are in $`L`$ gives, with falling factorials,

```math
b\le n\frac{(l)_5}{(n)_5}\left(1+\frac{4(n-l)}{n-5}\right)
\le nx^5(5-4x).
```

For the second inequality use [the finite sampling correction](minimum-degree.md#a-bound-for-the-number-removed).
Indeed $`x\le18/35`$ and $`n-5\ge n/2`$, so
$`(n-5)(5-4x)\ge2l`$. Equivalently one can bound
$`x^5(n)_5/(l)_5`$ from below by $`1+10(n-l)/(nl)`$ by multiplying
the five factors and keeping just the linear terms.

After division by $`kp^3`$, (1) follows from

```math
a^5p(5-4ap)\le (5/2)^3(a-1).
```

The left side increases with $`p`$ up to $`2/5`$. At this endpoint it is
convex in $`a`$ on the stated interval, as direct differentiation shows.
Thus it suffices to check $`a=6/5,9/7`$. The respective margins in
$`a-1-a^5(2/5)^4(5-8a/5)`$ are $`185593/48828125`$ and
$`7730998/367653125`$.

## Interpolating the subset counts

Write $`X=l-Z`$ and $`A_j=\mathbb E\binom Xj`$. For $`0\le j\lt k`$,
Chebyshev's sum inequality for two increasing functions of $`X`$ gives

```math
\begin{aligned}
(j+1)A_{j+1}
&=\mathbb E\left[\binom Xj(X-j)_+\right]
\ge A_j\,\mathbb E(X-j)_+
\\ &\ge A_j\big((1-r)(l-j)+r(k-j)\big).
\end{aligned}
```

Here $`u_+=\max(u,0)`$ and the last line uses (1). Apply the weighted
arithmetic-geometric mean inequality to the last factor and multiply
the resulting bounds from $`A_0=1`$. This yields
$`A_k\ge\binom lk^{1-r}`$. Each safe $`k`$-set is counted under at most
$`\binom{n-k}{l-k}`$ choices of $`L`$. Thus the number of safe sets is at least

```math
\frac{\binom nl A_k}{\binom{n-k}{l-k}}
\ge \binom nk\binom lk^{-r}.
\tag{2}
```

## Two estimates that keep the extra vertex

First, $`\binom lk\le(3/5)2^k`$. In $`(7+2)^l`$ the term at $`k-1`$
is at least two thirds of the term at $`k`$. Their ratio is
$`2k/(7(l-k+1))`$ and $`7(l-k+1)\le3k`$. Also
$`9^l\le7^k 2^l`$ by $`7l\le9k`$ and $`9^9\le7^7 2^9`$. Consequently

```math
\log\binom lk \le (k-1/2)\log2.
```

Second, pair the product for $`\binom{n-k}{k}/\binom nk`$ with the
same factors in reverse order. Two paired numerator factors $`s,t`$
sum to $`c=2n-3k+1`$, and each denominator factor is larger by $`k`$.
Since $`4st\le c^2`$,

```math
\frac{st}{(s+k)(t+k)}\le\left(\frac{c}{c+2k}\right)^2.
```

This includes a repeated middle factor when $`k`$ is odd. Put $`u=2k/c`$.
Then $`0\le u\le1`$ and

```math
ku\ge(k-1/2)y^3.
```

Indeed $`y^2(5-3y)\le2`$ on $`[0,1]`$, giving
$`y^3(2n-3k)\le2k`$. Moreover $`2n-3k\ge2k`$, so the factor
$`(2n-3k)/c`$ is at least $`1-1/(2k)`$.
Using the chord of the logarithm between 1 and 2 now gives

```math
\log\frac{\binom nk}{\binom{n-k}k}
\ge k\log(1+u)\ge ku\log2\ge r\log\binom lk.
```

Substituting in (2) proves the bound. No finite search over graph
orders is needed.

## Prior work and scope

[Boyer, Brimkov, English, Ferrero, Keller, Kirsch, Phillips and Reinhart](https://doi.org/10.1016/j.dam.2018.11.033)
posed the path question. [Curtis et al.](https://arxiv.org/abs/2208.12899)
obtained a logarithmic sufficient minimum degree. See also
[German's reduction and distance-hereditary case](https://arxiv.org/abs/2605.10836v2).

The sampling method and earlier degree bounds have important predecessors.

- Agent 11 in FlareZ123's public collection gave
  [all sizes at minimum degree seven](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/path-extremal-zero-forcing/im-results/fixed-density-repair-agent11.md)
  and a [whole-product estimate](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/path-extremal-zero-forcing/im-results/whole-product-density-agent11.md)
  covering $`k\le2n/5`$ at degree five and $`k\le231n/500`$ at degree six.
  The [two-pass argument](https://github.com/FlareZ123/sniper/blob/45f5eec7cb99ce77184f13448005e822bca3db9c/problems/path-extremal-zero-forcing/im-results/two-pass-repair-agent11.md)
  covers all sizes with additional girth and degree or factor conditions.
- Cinna Davis's [alteration proof in this repository](minimum-degree.md)
  gives all sizes at minimum degree seven and lower-density results,
  including the finite sampling correction used here.

In particular the lower interval for the ordinary path inequality at degree
five was already covered. The contribution here is the stronger count
$`\binom{n-k}k`$ at **all** sizes without the extra assumptions. The
small-size argument uses an interpolation between subset levels and a
pairing of factors. The large-size argument varies a maximum cut and
sums the independent-set counts up to a prescribed cutoff. See its
[comparison with earlier bounds](large-sets.md#checks-and-related-work).
Clear1nsight developed these proofs and their Lean verification with
OpenAI Codex. The source comparison covers the cited papers, the
repository and issue discussion, and public searches for the path-extremal
conjecture, zero forcing polynomial and minimum degree on 26 December 2026.
It does not establish priority. Independent mathematical review is pending.

## Verification

Run the two finite checks from the repository root. For Lean use the
repository's `lean/` project with its pinned Mathlib dependencies built.

```sh
dir=research/boyer-zero-forcing
python3 -I -B "$dir/check_five.py"
python3 -I -B "$dir/check_large_sets.py"
cd lean
lake env python3 -I -B "../$dir/verify_five.py"
```

The [verifier](verify_five.py) compiles all 19 modules in a temporary
directory, treating warnings as errors. The local run used Lean 4.35.0
and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679).
The four top-level type checks passed. The 32 public theorem reports
used only `propext`, `Classical.choice` and `Quot.sound`. Kernel replay
with `leanchecker` passed for every module.

| Part | Lean entry points |
| --- | --- |
| Zero forcing by successive moves, forts and the exact path count | [FortForcing](FortForcing.lean), [FortPath](FortPath.lean) |
| Deletion count, including the small cases | [FortSample](FortSample.lean), [FortFiveRate](FortFiveRate.lean) |
| Interpolation and path-factor comparison | [FortLogJensen](FortLogJensen.lean), [FortFiveLog](FortFiveLog.lean), [FortFiveLow](FortFiveLow.lean) |
| Maximum cut, repairs and distinct sets | [FortCut](FortCut.lean), [FortConflict](FortConflict.lean), [FortBridge](FortBridge.lean) |
| Truncated sum, weights and logarithmic estimates | [FortPartition](FortPartition.lean), [FortOmissions](FortOmissions.lean), [FortEntropy](FortEntropy.lean), [FortHighRate](FortHighRate.lean), [FortFiveHigh](FortFiveHigh.lean) |
| The count, the original comparison, the gap and strictness | [BoyerDegreeFive](BoyerDegreeFive.lean) |

The [independent check](check_five.py) tries every possible first move
recursively and tests disjointness from forts separately. It covers paths
through order 14, all 51 graphs of minimum degree at least five up to
isomorphism on six to eight vertices, and three larger examples.
The enumeration uses that a graph of maximum degree at most two is a
union of paths and cycles, applied to the complement. It also checks
10,080 numerical instances through order 240. The Fibonacci observation
above is a written corollary. The formal theorem is coefficientwise.
