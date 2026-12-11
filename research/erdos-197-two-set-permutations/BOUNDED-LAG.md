# Unbounded lag is necessary in the two-set permutation problem

**Partial theorem for [Erdős #197](https://www.erdosproblems.com/197).**
Suppose the positive integers have been partitioned into two sets, each
listed in a sequence with no increasing or decreasing three-term arithmetic
progression as a subsequence. Then in at least one list, for every finite
$`C`$, there are arbitrarily large $`m`$ preceded by some $`n>Cm`$.

**Finite strengthening.** For every $`C\ge1`$ there are $`\eta>0`$ and $`N_0`$
such that if $`N\ge N_0`$ and at least $`(1-\eta)N`$ points of $`[N]`$ are
partitioned into two ordered lists of lag at most $`C`$, the lists contain
at least $`\eta N^2`$ monotone three-term arithmetic progressions in total.
Here lag at most $`C`$ means that all predecessors of any listed value $`m`$
are at most $`Cm`$. In particular, allowing a third exceptional class of
density zero cannot save a fixed lag bound in the other two classes.

This rules out every fixed multiplicative bound on displacement in both
lists. It does **not** rule out arbitrary orders. See the
[source and scope notes](LAG-SOURCES.md).

The proof uses a [Fourier limit](FOURIER-LIMIT.md) to retain information
on fine scales such as parity. Fixing those coordinates leaves a problem
on the real line. Limiting scores can tie, and simply ignoring those ties
would lose the constraint needed for the proof. We show that two equal
scores at adjacent points of a monochromatic progression force the third
to be equal as well. A second limit shows that on the real line the
scores must be concentrated on countably many values. A
[geometric argument](REAL-PARTITIONS.md) then yields the contradiction.

## 1. The limit and the two slices of a progression

Suppose instead that the two lists have a common eventual lag bound $`C`$.
Enlarge it to cover the finitely many exceptions, using that every term
has only finitely many predecessors. For $`j`$ in either list define $`s(j)`$
to be its position, counting from one, plus the largest value through that
position in the same list. These integer scores are strictly increasing
within each list. Each occurs at most twice in total, and

```math
j\le s(j)\le Mj,\qquad M=2C .
```

At position $`j/n`$ put the mark consisting of its colour and the score
$`s(j)/n`$. Use the zero measure at nonpositive positions. On bounded spatial
windows the score is bounded, and globally one can use the compactified
range $`[0,\infty]`$. In any vague limit the score marginal over a bounded
window is dominated by twice Lebesgue measure, by the multiplicity bound.
In particular it has no atoms. Take the tests in the
[Fourier limit lemma](FOURIER-LIMIT.md) to specify a colour and a rational
score interval, with rational spatial cutoffs.

We obtain a compact group $`K`$ and laws $`\nu_{x,u}`$ of the marks at real
$`x>0`$ and $`u\in K`$. They have mass one and are supported on scores
in $`[x,Mx]`$ for almost every $`(x,u)`$, by the unmarked marginal and the
closed support bounds. Below, choices of marks at the three positions are
independent given their positions.

At the points

```math
(x,u),\qquad (x+t,u+v),\qquad (x+2t,u+2v)
\tag{1}
```

the probability of three same-colour marks with strictly monotone scores
is zero for almost every pair of starting point and step. Indeed this
event is a countable union of tests using three strictly ordered score
intervals and a common colour. Each count is zero on the lattice, also
for negative steps, and step zero cannot give strict inequalities.
By the last part of the Fourier lemma we have the same conclusion with
$`v=0`$ for almost every $`(x,t,u)`$, and also with $`t=0`$ for almost every
$`(x,u,v)`$. Positions outside the spatial domain carry zero mass.

## 2. Adjacent ties on a slice

We give the argument in both forms, as the second application of the
Fourier lemma will have a different group. The hypotheses here are absence
of strictly monotone monochromatic triples almost everywhere in (1) and
absence of atoms in the overall score marginal on bounded windows.
Write $`q`$ for a coordinate held fixed along a progression and $`z`$ for
the coordinate that varies. Thus $`q`$ is either the group coordinate or
the real coordinate. The variable positions are $`z,z+h,z+2h`$.

On this slice almost surely there is no monochromatic triple with scores

```math
b,a,a\qquad\text{where } b\ne a .
\tag{2}
```

The same holds at the other end by reversing the progression.

To prove this, restrict to finite windows for all real positions. For
fixed $`q`$ the last two variable positions have joint law absolutely
continuous with respect to product measure, by the change of variables
$`(z,h)\mapsto(z+h,z+2h)`$ of determinant one. This is also a group
automorphism in the compact case. Thus an equality of their independently
sampled scores can have positive mass only at an atom of the score law
integrated over the variable coordinate at $`q`$ in that window. The atoms
can be listed by countably many measurable functions of $`q`$. For example
use the quantiles at rational cumulative masses strictly inside jumps,
discarding entries where the indicated atom is absent.

If (2) occurs with positive mass we may therefore fix a colour, such a
measurable atom $`a(q)`$, and a rational separator $`b<c<a(q)`$ on an event
of positive mass. The reverse inequality is treated by reversing the
score order. Let $`L(q,z)`$ indicate positive mass of that colour below $`c`$.
Let $`P(q,z)`$ indicate positive mass of that colour at $`a(q)>c`$.
Take these indicators to be zero outside the windows and off the relevant
domains. We have a positive-measure set of $`(q,z,h)`$ with

```math
L(q,z)P(q,z+h)P(q,z+2h)=1 .
```

For every sufficiently small step $`w`$ in the fixed coordinate, both
rows below hold simultaneously on a set of measure bounded below by a
positive constant.

```math
\begin{aligned}
L(q,z)P(q+w,z+h)P(q+2w,z+2h)&=1,
\\ L(q+3w,z)P(q+2w,z+h)P(q+w,z+2h)&=1 .
\end{aligned}
\tag{3}
```

This follows by translation continuity in $`L^1`$ for each factor, with
bounded windows in the noncompact variables. The two rows concern
progressions with steps $`(w,h)`$ and $`(-w,h)`$ in the indicated coordinates.

For almost every $`(q,w)`$ where both atoms exist their values at
$`q+w,q+2w`$ differ. Indeed the coordinate pair is again given by an
invertible integer matrix of determinant one. On the domain of a genuine
atom the distribution of $`a(q)`$ has no point mass, since a positive
measure of equal atoms would give an atom in the overall score marginal.
Now one of the two rows of (3) permits strictly increasing scores with
positive conditional probability. Integrating also over $`w`$ contradicts
the full progression condition. This proves (2).

## 3. Why real scores must have atoms

We need the following assertion about a measurable family of probability
laws on scores over a measurable subset $`S`$ of the real line. Assume
that for almost every real progression lying in $`S`$, independent choices
from its three laws have zero probability of strict monotonicity.
On each bounded interval the integrated score measure is **purely atomic**.

Suppose that on one such interval it has a nonzero nonatomic part.
Remove from every law the countable set of atoms of the integrated measure.
On the positive-measure set $`S'`$ where mass remains, renormalize to
probability. Their integral with respect to Lebesgue measure has no atoms,
even after restriction to any subinterval. The forbidden event is still
null because these laws are absolutely continuous with respect to the old
ones pointwise.

Take shrinking intervals about a density point of $`S'`$. Rescale each to
$`(0,1)`$. The resulting sets have measure tending to one. In each interval
separately, apply the cumulative distribution function of its normalized
integrated score measure to all scores. This nondecreasing change preserves
the prohibition of strict monotonicity. The aggregate law, normalized
to a probability, is uniform on $`[0,1]`$ by continuity of that distribution
function.

Apply the [Fourier lemma](FOURIER-LIMIT.md) with **real** inputs to these
laws on $`(0,1)`$, zero off their sets, with one colour. The resulting group
$`K'`$ is connected. The limiting laws have mass one almost everywhere in
$`(0,1)\times K'`$. Their overall score marginal is uniform. Strictly
monotone triples are forbidden as in Section 1, and Section 2 applies.

### Fixing the real coordinate

For almost every fixed real $`x`$ the progression in the group alone obeys
the strict prohibition and the adjacent tie rule. Fix such an $`x`$.
For almost every step $`v\in K'`$, doubling the step gives an ergodic
rotation on $`K'`$. Indeed every nontrivial character has the full circle
as image by connectedness, so its value on $`2v`$ is one on a null set.
There are only countably many characters, and their span is dense.

For such a generic $`v`$, draw a Haar starting point $`u`$ and independently
sample scores $`Y_j`$ at $`(x,u+jv)`$ for $`j=0,1,\ldots`$, conditional on $`u`$.
By invariance and a countable intersection every consecutive triple obeys
both rules almost surely. Its two comparison signs are opposite, also
when they are both zero. Thus

```math
\mathop{\mathrm{sgn}}(Y_1-Y_0)=
\mathop{\mathrm{sgn}}(Y_3-Y_2)\qquad\text{almost surely}.
```

These two signs are independent given $`u`$, so both must be deterministic
given $`u`$. The first sign as a function of $`u`$ is invariant under translation
by $`2v`$ and changes to its negative under translation by $`v`$.
By ergodicity it is zero almost everywhere. Averaging over $`v`$ makes
$`u`$ and $`u+v`$ independent Haar points. Two independent draws from the
group-averaged score law at $`x`$ agree almost surely, so that law is a
point mass.

### A real interval cannot carry the resulting score function

We are left with a measurable function $`f:(0,1)\to[0,1]`$ with uniform
distribution. Any two terms of a random real progression have distinct
scores almost surely by absolute continuity of their joint position law.
Thus the comparisons are strict and alternate along any fixed finite
arithmetic ladder, for almost every starting point and step for which
it fits. The same holds for any subladder, by nonsingular linear changes
of the two parameters.

Use the odd-step comparison from Xuyang Peng's
[density-one approximation, Lemma 4.1](https://hexagonmath.org/pdf/2612.00104v1).
For odd $`b`$, take the points

```math
x+(2i-b)t,\qquad 0\le i\le b,
```

and mark each according as its score is above or below $`f(x)`$. The marks
at positions reflected across $`x`$ agree by the
three-term condition. If two successive marks differed, the reflected
edge would have the opposite comparison sign. The starting indices
$`i,b-i-1`$ of these two edges have the same parity, contradicting
alternation. Thus all marks agree.

In particular, for almost every fixed $`x`$, with
$`d=\min(x,1-x)`$, the sign

```math
s(t)=\mathop{\mathrm{sgn}}(f(x+t)-f(x)),\qquad 0\lt t\lt d ,
```

satisfies $`s(t)=s(t/3)=s(t/5)`$ almost everywhere, using $`b=3,5`$.
It is almost everywhere constant. In the coordinate $`\log(d/t)>0`$
extend periodically to the line using period $`\log 3`$. The extension
also has period $`\log 5`$ almost everywhere. Their integer span is dense
by unique factorization, so translation continuity on the circle gives
constancy almost everywhere. By reflection the sign on the other side
of $`x`$ is the same.

Hence for almost every pair of points in $`(1/3,2/3)`$ their two constant
signs must be opposite. This is impossible for almost every triple of
points there, since the signs take only two values. The contradiction
proves pure atomicity as asserted.

## 4. Conclusion on the lattice limit

Return to the first limit and fix a generic group coordinate $`u`$.
For each colour use the law of the score conditional on that colour at
each real position where its probability is positive. The progression
prohibition holds for these laws by the slice $`v=0`$. By Section 3 the
integrated score law for each colour is purely atomic on every bounded
window. Taking a countable exhaustion, almost every position has all its
mass on a countable list of colour-score pairs.

Select the first pair of positive mass in some enumeration of this list
at each such position. This gives a measurable partition into labels
$`(c,r)`$. Each lies in $`[r/M,r]`$ since the scores are comparable with
position. If two adjacent terms carry the same label, the last cannot
carry a different label of that colour, up to a null set of progressions.
Indeed all selected marks have positive conditional probability, so
this follows from Section 2 with the group coordinate fixed, using the
reversed version of (2).

The [real partition lemma](REAL-PARTITIONS.md) rules out exactly this
partition. This proves the theorem.

## 5. Positive density of violations in the finite problem

Otherwise take $`N\to\infty`$ with $`o(N)`$ missing terms and $`o(N^2)`$ monotone
progressions, for the same fixed $`C`$. Let $`\epsilon_N`$ be the maximum of
$`1/N`$, the fraction of missing terms and the number of monotone progressions
divided by $`N^2`$ along this sequence. Use the spatial scale
$`n=\lfloor\epsilon_N^{1/3}N\rfloor`$ and pass to increasing scales.
Then $`n\to\infty`$, $`N/n\to\infty`$, the missing count is $`o(n)`$ and the
progression count is $`o(n^2)`$.

The scores of Section 1 still obey the same bounds. Put zero mass at
unused points. Every fixed bounded positive window has full unmarked
measure in the limit. Each ordered-bin progression test used in Section 1
counts at most twice the number of monotone progressions before division
by $`n^2`$, since there are two directions for each triple. Thus these tests
still tend to zero. The same contradiction proves the finite assertion.
