# Ruling out the alternating intervals

Assume the [sequence of lists and early entries](REDUCTION.md#2-passing-to-arithmetic-progressions)
exists. Write $`M,P`$ for the varying parameters. Thus $`P`$ is
a full period, $`P\to\infty`$ and $`P/M\to0`$. No integrality of
$`P`$ is needed. Pass to a subsequence on which the red starts tend
to $`b`$ modulo one.

## 1. Scores in the second limit

Repeat Sections 1 and 2 of [the limit model](MODEL.md) at scale
$`M`$ with these lists. Those sections use just ranks within each
list, avoidance and the weighted definition of the score. Include
the frequency $`1/P`$ and the roots $`1/(mP)`$ for every fixed
positive integer $`m`$. They and the fixed rational coordinates can
be left uncorrected in the Fourier extraction. Any bounded relation
between them in rescaled units must have zero rational part modulo
one and zero coefficient of $`1/P`$, since $`M/P\to\infty`$. Thus
the correction functional is zero on the relations among these
coordinates and can be extended to vanish on their whole span.

Write $`\chi`$ for the character with frequency $`1/P`$. It and the
specified roots lie in $`V_0`$, and $`\chi`$ is nonzero. On
$`1\lt x\lt4`$ the limit is red exactly on the half-circle starting
at $`b`$, blue on the other one. This follows from (3) of the
reduction and the null arc boundaries. For either colour use a
fixed real lift $`c`$ of its starting point. Its phases have the
coordinates

```math
(\chi/m)(u)=(j+c+t)/m\bmod1,\qquad
j\in J=\widehat{\mathbb Z},\quad 0\lt t\lt1/2 ,
\tag{1}
```

where the residue of $`j`$ modulo $`m`$ is used. The index $`j`$
and ordinary residue $`z\in J`$ are independent Haar and $`t`$
is independent uniform in this interval conditional on the colour.
The score has the form $`F(j,z)`$ by [the index description](ORDERS.md)
and real constancy on the whole window at fixed phase and residue.
It is atomless under product Haar, by the overall score law.
For almost every $`z`$, $`j\mapsto F(j,z)`$ obeys the two progression
rules on $`J`$ with possible ties. Here and below $`F`$ refers to
the colour under discussion.

## 2. What a single anchor gives

Consider an entry $`a`$ of this colour which may depend on the list,
with $`a/P\to d`$ finite, $`a\to\alpha`$ in $`J`$ and rescaled score
tending to $`s`$. For a middle entry $`n`$ with $`n/M\in(1,2)`$,
the reflected entry $`2n-a`$ is in the window apart from negligible
boundary effects. If its colour is the same, (1) gives new residue
$`2z-\alpha`$, index $`2j+h`$ and offset

```math
t'=c+2t-d-h,\qquad 0\lt t'\lt 1/2 .
```

The allowed integers $`h`$ with positive measure of input offsets
are exactly

```math
c-d-1/2\lt h\lt c-d+1 .
\tag{2}
```

For **each** of them the input score $`F(j,z)`$ cannot lie strictly
between $`s`$ and $`F(2j+h,2z-\alpha)`$ for almost every $`j,z`$.
If the anchor precedes all the entries in the window of its colour,
we have the stronger comparison

```math
F(2j+h,2z-\alpha)\le F(j,z).
\tag{3}
```

For justification take a joint limit sampling one middle integer.
The image marginal is dominated by the full marked limit, since
the integer map is injective. Its base is the affine image under
doubling minus the limiting phase of the anchor, after taking a
further subsequence. Such a phase exists since $`a=o(M)`$ and the
corrected relations hold uniformly there. In particular its root
coordinates are $`d/m`$ modulo one by construction. Both marks are
deterministic on the window, so avoidance excludes strict betweenness.
For an early anchor the finite inequalities already compare the two
scores directly. Integration over the positive-length offset range
gives the assertion for each $`h`$, with the same $`s`$.

For every prescribed $`\alpha\in J`$ the marked early entries give
anchors with $`d=0`$ converging to that residue and preceding all
window entries of the colour. Choose the target class modulo $`i!`$.
The score limit is unnecessary for (3). Hence we can integrate
(3) over $`\alpha`$ to obtain, for each integer $`h`$ in (2) with
$`d=0`$,

```math
F(2j+h,m)\le F(j,z)
\quad\text{for almost every independent }j,z,m\in J .
\tag{4}
```

A comparison with identical second arguments will follow from (4)
by the essential bounds in the next section.

If (2) at $`d=0`$ admits two consecutive integers, averaging their
left sides in (4) gives the same integral as the right side. Indeed
the two images of $`j`$ cover the even and odd classes uniformly.
Thus equality holds for both. Choosing one of the two integers
uniformly at random, independently at each iteration, maps a uniform
$`j`$ to a new uniform index. In fact the equalities force $`F`$ to
be constant. They first remove dependence on $`z`$ by independence.
After $`k`$ iterations the index is $`2^k j`$ plus an integer uniform
in a consecutive interval of length $`2^k`$. Conditional on $`j`$
its law modulo any fixed modulus tends uniformly to the uniform law.
Approximating the bounded function of the index by finite residue
functions in $`L^1`$, and using the uniform unconditional law at every
iteration, shows that its conditional averages tend in $`L^1`$ to
its global mean. The equalities make these averages the function
itself. Constancy contradicts atomlessness.

For $`0\lt c\lt1/2`$ the integers 0 and 1 are both allowed at
$`d=0`$. Unless an endpoint of an arc is zero modulo one, one of the
two colours has such a start. Thus the arcs are aligned at zero.
Name the colour with lift $`c=-1/2`$ blue, interchanging the names
if necessary. The only allowed early shift for blue is $`h=0`$.

## 3. The lower branch of the index order

Use $`F`$ for blue henceforth. For almost every $`j`$, (4) gives

```math
\mathop{\mathrm{ess\,sup}}_m F(2j,m)
\le \mathop{\mathrm{ess\,inf}}_z F(j,z).
\tag{5}
```

In particular $`F(2j,z)\le F(j,z)`$ for almost every $`j,z`$.
For almost every $`z`$ the restriction of $`F(\cdot,z)`$ to
**each** $`2^kJ`$ is nonconstant. Otherwise for some fixed $`k`$
a positive measure of residues gives constant restrictions. Applying
(4) with $`j\in2^kJ`$ to two such residues in both orders makes
their constants equal almost surely, contradicting atomlessness.

By [binary ordering with ties](ORDERS.md#2-binary-ordering-with-ties),
the two children inside every $`2^kJ`$ are strictly ordered up to
null sets of independent pairs. The child $`2^{k+1}J`$ must be the
lower one. Indeed for $`j`$ in the other child, $`2j`$ is in this
child with absolutely continuous law there. The reverse ordering
would give $`F(2j,z)>F(j,z)`$ almost surely. Equality at a common
threshold is null also for this paired sample, since both child laws
cannot charge that threshold. Thus

```math
F(2j,z)\lt F(j,z)\quad\text{for almost every }j,z .
\tag{6}
```

Here we used that $`\bigcap_k 2^kJ`$ has Haar measure zero.

The essential infimum over $`j`$ is a common number $`L`$ for
almost every $`z`$. Indeed (4) implies that the infimum for $`m`$
is at most that for $`z`$ for independent residues, and we can
exchange them. With $`j`$ uniform in $`2^kJ`$ and $`z`$ independently
uniform,

```math
F(j,z)\longrightarrow L\quad\text{in probability}.
\tag{7}
```

For each typical $`z`$ the leftmost branch of mass $`2^{-k}`$
lies below its complement in score order. For fixed $`\epsilon>0`$,
once this mass is smaller than the positive mass below
$`L+\epsilon`$, the branch lies below that threshold almost surely.
Integrate over $`z`$. On the other hand the essential infimum on
the odd child is strictly above $`L`$ for almost every residue,
since the even child is nonconstant and lies below it.

Fix any $`\alpha\in J`$ and put $`m=2z-\alpha`$, of density bounded
by two under uniform $`z`$. We obtain two estimates for these same
samples.

```math
\begin{aligned}
\Pr[F(2j-1,m)>F(j,z)]&\longrightarrow1,
\\ \Pr[F(2j,m)\lt F(j,z)]&\ge1/3 .
\end{aligned}
\tag{8}
```

For the first, the lower bound for the odd child can be within
$`\epsilon`$ of $`L`$ on only a vanishing fraction of residues as
$`\epsilon\downarrow0`$, even under a density bounded by two. Use
(7). For the second, fix a typical $`j`$. By (5) equality is possible
only if the two bounds coincide at some $`a`$. In that case put
$`A=\{z:F(j,z)=a\}`$, $`B=\{z:F(2j,z)=a\}`$. They are disjoint up
to null sets by (6). The equality probability is at most
$`\min(\mu(A),2\mu(B))\le2/3`$, where $`\mu`$ is Haar probability.
This proves (8) for each restricted law of $`j`$ in the second bound.

## 4. A single blue anchor between the scales

There is a blue entry $`a`$ in $`[D,4D]`$ for all sufficiently
large lists here, where $`D=\lfloor P/10\rfloor`$. We give a short
argument using the odd ladder comparison of
[Peng, Lemma 4.1](https://hexagonmath.org/pdf/2612.00104v1).

Suppose the whole integer interval is red. Choose two marked
early red anchors of opposite parities, both $`o(D)`$ and preceding
this interval. Let $`y=\lfloor6D/5\rfloor`$. For each such anchor
$`e`$, $`v=2y-e`$ must precede $`y`$. **To compare opposite parities
to the middle**, use two consecutive choices of the middle,
$`y,y+1`$, and for each choice $`w`$ choose the anchor $`e`$ of
parity opposite to $`w`$. Thus $`v=2w-e`$ runs through both parities,
and $`b'=v-w`$ is odd. The entire interval from $`w`$ to
$`2v-w=3w-2e`$ lies in $`[D,4D]`$. Compare $`v`$ with the points
$`v+(2i-b')`$, $`0\le i\le b'`$. Reflected pairs must lie on the
same side of $`v`$ in rank. If successive sides changed, the mirrored
edges would have opposite comparison signs, although their left
indices have the same parity and signs alternate along any arithmetic
row. Hence all lie on the same side, so $`v`$ precedes $`w`$ exactly
when it precedes $`v-1`$. Since comparisons on consecutive integers
alternate throughout the red interval, this cannot hold for both
parities of $`v`$. This proves existence of the blue entry.

Pass to a subsequence with $`a/P\to d\in[1/10,2/5]`$, residue limit
$`\alpha`$ and score limit $`s`$. We do **not** presume this anchor
precedes the window. With $`c=-1/2`$ both $`h=-1,0`$ occur in (2).
For large $`k`$, (8) gives positive probability that simultaneously

```math
F(2j,2z-\alpha)\lt F(j,z)\lt F(2j-1,2z-\alpha).
```

The middle score is different from $`s`$ almost surely by atomlessness,
also after restricting $`j`$ to $`2^kJ`$. Whichever side of it contains
$`s`$, the other side has one of the two reflected scores. For that
shift the middle is strictly between anchor and reflection, contrary
to Section 2. The two tests use different offsets within a period
but the **same** input score, independent of that offset.

Thus the sequence of alternating intervals is impossible.
