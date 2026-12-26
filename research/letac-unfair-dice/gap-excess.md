# Gap excesses in Letac’s dice problem

**Partial result for [Green’s Problem 28](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#problem.28), [issue 1491](https://github.com/1337isnot1337/solved-conjectures/issues/1491).** Suppose one of two independent, finitely supported integer dice has exactly one label of smaller probability and all its other labels equally likely. We give a restriction on the gaps between those most likely labels. There is no bound on the size of either die, the probabilities of the partner, or the number of representations of a sum.

For example, if the shortest gap is $`r`$ and any gap is $`r+1`$, the sum cannot be uniform on its support. The general restriction combines different gaps, even if they occur far apart.

## Statement

Divide the probabilities on each die by their maximum and call the labels of weight one **units**. Translate both least labels to zero. If the sum is uniform on its support, both end labels on each die are units and the total weight at each attainable sum is one. Indeed, a pair of units gives a total of weight at least one, whereas the least and greatest sums each have just one representation of weight at most one.

Write $`0=u_0<u_1<\cdots<u_m`$ for the units on the first die. Its one lighter label $`t`$ has weight $`0<a<1`$. We use the following results of twinheterodox, [*One lighter label in Letac’s dice problem*, Theorems 1–3 and Lemma 6](https://hexagonmath.org/pdf/2612.03716v1#page=1), abbreviated OL. Under uniformity, the unit set $`U`$ is symmetric about its midpoint and is not an arithmetic progression. Its first gap $`r=u_1`$ is minimal. There are at least two units on each side of $`t`$, so $`t>r`$ in either orientation.

Let $`G`$ be the set of consecutive gaps and $`N`$ the set of positive distances between nonconsecutive units. Put $`\Delta=G\cup N`$. Suppose the initial equally spaced run has $`p`$ gaps, so $`0,r,\ldots,pr`$ are units and $`L=(p+1)r`$ is not. Reflect **both** dice if necessary so that $`t`$ is at least halfway along the first die. The initial and final runs each have $`p`$ gaps and there is a larger gap between them. Thus $`t\ge u_m/2>pr`$. We fix this orientation for the conclusion about partner units. Define
```math
 W=\left\{\sum_{g\in G} n_g(g-r)\ :\ n_g\in\mathbb Z_{\ge0}\right\}\cap[0,L).
```
In particular $`0\in W`$.

**Theorem.** If the sum is uniform on its support, every member of $`W`$ is a unit of the partner. Furthermore,
```math
 (W-W)\cap\Delta=\varnothing,\qquad
 (W+G)\cap(W+N)=\varnothing.
```

Thus $`W`$ has distinct residues modulo $`r`$, since the positive multiples of $`r`$ below $`L`$ belong to $`\Delta`$. In particular, for every positive gap excess $`e=g-r`$,
```math
 \frac{e}{\gcd(e,r)}>p.
```
Otherwise the least common multiple of $`e`$ and $`r`$ would belong to both $`W`$ and $`\Delta`$. This also proves the opening example.

## Proof

Write $`b_j`$ for the partner weights, zero off its support, and set
```math
 c_i=\sum_{u\in U}b_{i-u}+a b_{i-t}\in\{0,1\}.
```
All $`b_j`$ below $`t`$ are binary by induction on $`j`$. Also $`a\ne1/2`$, since OL proves that it is an algebraic integer. If $`b_j=1`$ and $`z`$ is a positive unit distance, then $`b_{j-z}=b_{j+z}=0`$. Indeed, a positive such weight would overfill a sum already receiving weight one.

For $`0\le j<L`$ we prove two assertions by strong induction, in the following order.

1. If $`g\in G`$, $`g>r`$ and $`b_{j-(g-r)}=1`$, then $`b_j=1`$.
2. If $`b_j=1`$, then
```math
 b_{t+j}=1-a,\qquad
 b_{t+j+g}=a\quad(g\in G),\qquad
 b_{t+j+z}=0\quad(z\in N).
```

The second assertion at zero is the matrix argument of [OL, Lemma 6](https://hexagonmath.org/pdf/2612.03716v1#page=5). For a translated matrix the entries above its diagonal need no longer be below $`t`$. The first assertion will force them to vanish.

### Passing from an earlier unit to a new one

Assume the premise of assertion 1 and set $`w=j-(g-r)`$, $`y=j+r=w+g`$. Then $`0\le w<j`$. The earlier assertion 2 gives $`b_{t+y}=a`$, and $`b_y=0`$ because $`b_w=1`$ and $`g\in\Delta`$.

For any $`v<r`$ the weight $`b_v`$ is binary. At total $`t+v`$ all terms from positive units have indices below $`t`$. Consequently $`b_{t+v}`$ is binary if $`b_v=0`$, and equals $`1-a`$ if $`b_v=1`$.

Subtract the equations for $`c_{t+y}`$ and $`c_{t+j}`$. The initial run telescopes to $`b_{t+y}-b_{t+y-L}`$. Every remaining unit $`u>L`$ contributes a difference of two integers. Indeed $`j-u<0`$, and $`v=y-u<r`$ satisfies $`b_v=0`$. Otherwise $`0\le v<j`$ with $`b_v=1`$, so the earlier assertion 2 gives $`b_{t+y}=b_{t+v+u}=0`$ since $`u\in N`$. Hence
```math
 a(1-b_j)-b_{t+y-L}\in\mathbb Z.
```

Now $`v=y-L=j-pr<r`$. If $`b_v=1`$, then $`b_j=0`$ since $`pr\in\Delta`$ and $`b_{t+v}=1-a`$ by the low-index observation. This would make $`2a-1`$ an integer, impossible. Thus $`b_{t+v}`$ is binary and $`a(1-b_j)`$ is an integer in $`[0,1)`$. It follows that $`b_j=1`$.

### Translating the matrix

Suppose $`b_j=1`$. We first prove $`b_{j-z}=0`$ for every nonempty sum $`z=g_1+\cdots+g_\ell`$ of elements of $`G`$, in any order and with repetitions allowed. This holds if $`z>j`$. Otherwise $`\ell r\le j<L`$, so $`1\le\ell\le p`$. Since $`j-z<pr<t`$, the weight $`b_{j-z}`$ is binary. From $`b_{j-z}=1`$, successively adding the positive excesses $`g_i-r`$ would give $`b_{j-\ell r}=1`$ by the earlier instances of assertion 1. All indices used are strictly below $`j`$. This contradicts $`\ell r\in\Delta`$.

We need $`b_{t+j-z}`$ to be binary for these $`z`$. For $`z>j`$ this is immediate. For $`z\le j`$ descend through the positive sums of gaps, using the equation for $`c_{t+j-z}`$. Its lighter term vanishes by the preceding zero property, and each positive unit $`u`$ samples $`b_{t+j-(z+u)}`$ at a larger sum of gaps. Those weights are binary already. Thus $`b_{t+j-z}`$ is binary as well.

The equation at $`t+j`$ now gives $`b_{t+j}=1-a`$. In the matrix $`M_{ik}=b_{t+j+u_i-u_k}`$, every entry above the diagonal is binary and must vanish because its row already has a positive diagonal term. Removing the diagonal leaves row sums $`0,a,\ldots,a`$, since $`b_j=1`$ and $`b_{j+u_i}=0`$ for $`i>0`$. Symmetry of $`U`$ gives $`M_{ik}=M_{m-k,m-i}`$, so the remaining column sums are $`a,\ldots,a,0`$. Row 1 places all of $`a`$ in column 0, exhausting that column. Successively row $`i`$ places all of $`a`$ in column $`i-1`$. This proves assertion 2.

Starting at $`b_0=1`$ and adding the positive excesses in any expression for a member of $`W`$, assertion 1 gives the claimed partner units. Their differences avoid $`\Delta`$ by overfilling. Assertion 2 gives the two different weights $`a`$ and zero at any purported intersection of $`W+G`$ and $`W+N`$, after translating by $`t`$. This completes the proof.

## Short intervals and examples

The following quick tests use only the first die.

* All sums of a first-die label and a member of $`W`$ are distinct. A repeated sum would use at least one first-die unit, since there is just one lighter label. Its pair with a partner unit already gives total weight one.
* More generally, every position in $`t+W+(\{0\}\cup G)`$ has fractional partner weight by assertion 2. None can lie in $`W+(\{0\}\cup\Delta\cup(-\Delta))`$, whose weights are one or zero.
* By distinctness of the sums, for any positive gap excess $`e`$, the first-die labels in an interval of length strictly less than $`L`$ have **distinct residues modulo $`e`$**. Two different ones with the same residue would differ by a positive multiple of $`e`$ below $`L`$, hence by a member of $`W`$.
* In particular, a gap $`r+2`$ forces the gap containing the lighter label to be at least $`L=(p+1)r\ge2r`$. Otherwise its two endpoints and the lighter label are three labels in an interval of length less than $`L`$ with only two residues available. More generally, if an excess is $`p+1`$ and every block of $`p`$ consecutive gaps has total length below $`L`$, any such block containing the lighter label would have $`p+2`$ first-die labels. This excludes every placement between the extreme units.

The congruence test can also detect an obstruction to a particular placement. With gaps $`(5,7,7,5)`$ and $`t=13`$, the unit positions are $`0,5,12,19,24`$. The set $`W=\{0,2,4,6,8\}`$ passes both displayed set tests in the theorem. But $`13=5+8`$ contradicts distinct sums.

Here are three further examples. All have symmetric irregular gaps with minimal end gaps, at least two units on each side of the lighter label, and $`G\cap N=\varnothing`$. These are among the restrictions in OL. They also satisfy the spacing inequality $`u_m r<9t_0^2`$ of [Dev Pratap Singh](https://github.com/DevSingh05/math/blob/ffb5c50229f2353e00c31584baf32d5bb8d52ff8/arxiv-2209.09843/Spacing.md), where $`t_0=\min(t,u_m-t)`$ is the distance to the **nearer** end.

1. **Long initial run.** For any $`p\ge3`$ let $`r=3p+1`$. Take $`p`$ gaps of size $`r`$, then two of size $`r+p`$, then $`p`$ of size $`r`$. Put $`t_0=pr+1`$. The excess $`p`$ repeated $`r`$ times gives the forbidden distance $`pr<L`$. This uses the full length of the initial run. The largest gap is less than $`2r`$, and $`u_m<2(p+2)r`$, giving the claimed comparisons.
2. **Combining different gaps.** For gaps $`(10,14,13,14,10)`$ take $`t=32`$ on a span of 61. Using just multiples of either 3 or 4 below 20 passes both displayed set tests. Their combination gives $`3+3+4=10`$, a unit distance.
3. **Translated gaps.** For $`r\ge5`$, take gaps $`(r,2r+1,4r+2,2r+1,r)`$ and $`t_0=5r`$. The span is $`10r+4`$ and $`N=\{3r+1,6r+3,7r+3,8r+4,9r+4,10r+4\}`$. Here $`W=\{0,r+1\}`$ passes the difference test. But $`4r+2=(r+1)+(3r+1)`$ belongs to both $`W+G`$ and $`W+N`$.

## Sources, scope and checks

This builds on the symmetry and matrix argument in [OL](https://hexagonmath.org/2612.03716v1), which already gives $`G\cap N=\varnothing`$ at the initial unit. The induction above extends that argument to multiple partner units and forces their presence from the first die alone. [Dev Pratap Singh’s five-label proof](https://github.com/DevSingh05/math/blob/ffb5c50229f2353e00c31584baf32d5bb8d52ff8/arxiv-2209.09843/Proof.md) treats four units plus one lighter label. The examples here have at least five units and meet his [additional spacing inequality](https://github.com/DevSingh05/math/blob/ffb5c50229f2353e00c31584baf32d5bb8d52ff8/arxiv-2209.09843/Spacing.md). The [two-representation proof](README.md) addresses a different hypothesis.

A bounded search through the [earlier references](audit.md), recent Hexagon papers and [Is it solved? notes](https://isitsolved.com/journal/afa9dd977f11), repository branches and pull requests, and the public work of twinheterodox, DevSingh05, mh436 and octonion found no earlier proof of this gap restriction. This is a partial result. Arbitrary irregular unit patterns with a single lighter label remain open here, as does the full conjecture. Clear1nsight used OpenAI Codex for the argument, examples, code and review. No external human review is claimed.

The [integer checker](check_gap_excess.py) tests 136 examples including finite portions of the two families. It also compares successive additions with direct enumeration on 2,280 bounded sums. These examples illustrate the restrictions. The proof does not use enumeration.

The six [standalone Lean modules](verify_gap.sh) give two ways to use the result. An optional proof below derives the gap bound directly from the probability dice in OL.

- [GapDice.lean](GapDice.lean) starts with positive weights at natural-number labels, arbitrary origins and equal sums of products on all attainable totals. The four fields of `Dice.Shape` assume the minimal first gap, symmetry of the unit positions, a departure from the initial arithmetic progression, and the orientation $`2t\ge u_m`$. It constructs the run, translates and normalizes the partner, proves the forced maximum weights at the original labels (`Dice.forced_partner`), and excludes the gap $`r+1`$ (`Dice.no_successor`).
- [GapSetup.lean](GapSetup.lean) records the normalized hypotheses. [GapAdvance.lean](GapAdvance.lean) and [GapMatrix.lean](GapMatrix.lean) derive the induction step and translated matrix from convolution using [the supporting lemmas](GapExcess.lean). [GapConclusion.lean](GapConclusion.lean) gives the two disjointness assertions, the residue, interval and gcd bounds, and the $`r+1`$ and $`r+2`$ consequences.

The normalization is related to the proof in [#2586](https://github.com/1337isnot1337/solved-conjectures/pull/2586). Here the number of representations is unrestricted. The Lean argument excludes rational $`a`$ by clearing denominators and using finite support to descend to a smaller common denominator. Irrationality already follows from the stronger algebraic restrictions of OL, Theorem 2. The reduction to the stated position hypotheses, including the reflection of both dice, uses OL in the written proof. See also [twinheterodox’s Lean project](https://github.com/twinheterodox/combinatorics-and-probability/blob/7520f4de1644b031ab164fe6f3b81a6daf8699f5/letac-one-lighter-label/lean/README.md) for the earlier formal results. The six standalone modules take the structural hypotheses explicitly and build without importing that separate project.

From this directory with Python 3 and the repository’s Lean dependencies built, run

```sh
python3 -I -B check_gap_excess.py
cd ../../lean
lake env bash ../research/letac-unfair-dice/verify_gap.sh
```

All six modules compiled on Lean 4.35.0 with warnings treated as errors. The script checked eight conclusions against their hypotheses, audited 46 public theorems and the normalization construction for axioms, and replayed all six modules with `leanchecker`. Only subsets of `propext`, `Classical.choice` and `Quot.sound` were reported.

### Optional proof from finite probability dice

[GapOL.lean](GapOL.lean) uses the integer-labelled probability dice in
[twinheterodox’s pinned formalization](https://github.com/twinheterodox/combinatorics-and-probability/tree/7520f4de1644b031ab164fe6f3b81a6daf8699f5/letac-one-lighter-label/lean).
The argument imports only the dependency chain through `LightLabel.Symmetric`.
It uses twinheterodox’s normalization, symmetry, first-gap bound, and
integrality of the lighter ratio. A gap longer than the first witnesses
irregularity, so this interface does not need the progression exclusion.

Fix a uniform sum with exactly one lighter label on the first die.
Suppose the first gap between most likely labels is $`r`$ and all offsets
$`0,r,\ldots,qr`$ from the minimum are most likely. For each longer gap
$`g`$, `LetacGapExcess.OL.gap_excess` proves
$`q < (g-r)/\gcd(g-r,r)`$. The direct corollary `OL.no_successor`
rules out $`g=r+1`$. The theorem `OL.exists_setup` also supplies normalized
data for the other restrictions, recording the original labels,
the gap and run parameters, the lighter weight ratio, and which orientation
of the lighter position and partner series was used.

With an offline copy of the linked repository at the pinned commit,
run from this repository’s `lean/` directory with Lean 4.35.0 and the
corresponding Mathlib build available.

```sh
lake env python3 ../research/letac-unfair-dice/verify_ol.py /path/to/combinatorics-and-probability
```

[verify_ol.py](verify_ol.py) checks SHA-256 over the required 52 external
source paths and contents, both before and after adapting three proofs from
Lean and Mathlib 4.36 to 4.35. It adjusts an induction case name in
`Letac/Rigid`, adapts simplification of monomial coefficients in
`LetacValues/Integral`, and proves evaluation at one by Laurent polynomial
induction in `Binary`. All three changes preserve the external statements.
It builds in temporary storage, checks the three axiom lists and replays
all 58 modules with `leanchecker`. On Lean 4.35.0 the replay passed.
Each of the three theorems used only `propext`, `Classical.choice` and
`Quot.sound`. The external
[Apache 2.0 licence](https://github.com/twinheterodox/combinatorics-and-probability/blob/7520f4de1644b031ab164fe6f3b81a6daf8699f5/letac-one-lighter-label/lean/LICENSE)
is available with the source. No external checkout is required for
`verify_gap.sh`.
