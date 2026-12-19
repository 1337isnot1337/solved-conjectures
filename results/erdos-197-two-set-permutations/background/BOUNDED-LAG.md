# Real atomicity

This is the real-variable lemma from the bounded-lag argument.
The proof applies to an arbitrary measurable set of real times.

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
monotone triples are forbidden by the Fourier count on separated
rational bins and translation continuity. The crossing argument of
[the limit model](../MODEL.md#2-two-progression-rules-including-arbitrary-directions)
then gives the adjacent tie rule. Its proof uses only the strict
rule for every fixed step and the atomless overall score law, both
of which have just been obtained for this new limit.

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
