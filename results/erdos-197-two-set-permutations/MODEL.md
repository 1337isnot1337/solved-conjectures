# Limit laws for a putative pair of lists

Assume there are two one-sided lists partitioning the positive integers
with no three-term progression in either list in either direction. Write
$`C`$ for either colour, $`p(n)`$ for rank within the list, and take
$`N\to\infty`$. We use the compactness argument of
[the earlier oscillation analysis](https://github.com/1337isnot1337/solved-conjectures/blob/59f5104947f513cfa0d2f9f2d17e0831630e5a88/research/erdos-197-two-set-permutations/oscillation/orders.md), retaining **all**
the connected phase coordinates. In particular we make no assumption
about disappearing Fourier peaks.

## 1. Coordinates and scores

Give the integer $`n`$ position $`x=n/N`$ and score

```math
s_N(n)=\frac1N\sum_{C(m)=C(n),\ p(m)\le p(n)}e^{-m/N}.
```

With weight $`e^{-x}/N`$ the score marginal for each colour tends,
along a subsequence, to Lebesgue measure on an initial subinterval
of $`[0,1]`$. Indeed these are cumulative sums of masses with jumps
at most $`1/N`$, and the total mass converges after extraction. In
particular on bounded spatial windows the limiting score marginal
with weight $`1/N`$ is atomless.

Apply the [Fourier limit lemma](background/FOURIER-LIMIT.md) to these marks,
using colour and rational score intervals and zero mass off the
positive axis. In the frequency extraction,
include every fixed rational frequency in lattice units and all integer
roots of every coordinate recursively. One can add any specified
countable family of frequency sequences as well. Use additive character
notation. The resulting compact metrizable group $`K`$ has countable
divisible dual $`\Gamma`$. The phase of $`n`$ on a character $`\chi`$
is $`n\tau_{\chi,N}`$ modulo one, up to errors tending uniformly to zero
on bounded windows for any two choices of representative. In the
notation of the Fourier lemma this uses its corrected frequency divided
by $`N`$. Diagonal extraction gives $`\tau_{\chi,N}\to\chi(\omega)`$
modulo one, where $`\omega\in K`$. A nonzero character satisfies
$`N\|\tau_{\chi,N}\|\to\infty`$ and the zero character gives limit zero.
Here the norm is distance to an integer. The torsion subgroup is
$`T=\mathbb Q/\mathbb Z`$ from the fixed rational frequencies. Indeed
if a multiple is zero the representative is within $`o(1/N)`$ of a
fixed rational of the corresponding denominator. Evaluation at
$`\omega`$ on $`T`$ is the usual inclusion in the circle.

Put $`V_0=\ker(\chi\mapsto\chi(\omega))`$. It is torsion-free and
divisible, since any root of one of its elements can be corrected by
a torsion element to have evaluation zero. Split

```math
\Gamma=T\oplus V_0\oplus V_1,\qquad
K=\widehat{\mathbb Z}\times S_0\times S_1,\qquad S=S_0\times S_1 .
```

For example, split off $`T`$ by extending its identity map, zero on
$`V_0`$, to $`\Gamma`$ by divisibility of $`T`$. Its kernel is a rational
vector space so a vector-space complement gives $`V_1`$.
Here $`\widehat{\mathbb Z}`$ denotes the **profinite integers**, the
dual of $`T`$. Both $`S_i`$ are compact connected groups on which
multiplication by any positive integer is an automorphism. The closure
of $`\mathbb Z\omega`$ is

```math
H=\widehat{\mathbb Z}\times\{0\}\times S_1 ,
```

since its annihilator is $`V_0`$. Coordinates on $`S_0`$ have
frequencies tending to zero in lattice units.

The limit laws on the base $`w=(x,z,u)`$, with $`x>0`$,
$`z\in\widehat{\mathbb Z}`$, $`u\in S`$, have Lebesgue times Haar
marginal. Write $`\alpha_C(w)`$ for the conditional colour probability.
A colour is called possible when this is positive. Ignore null sets
in all descriptions of measurable sets or functions.

## 2. Two progression rules including arbitrary directions

For **each fixed step** $`h`$ and almost every start, possible scores
of the same colour in the supports of the three laws at
$`w,w+h,w+2h`$ cannot be strictly monotone. Indeed use three separated
rational bins in the Fourier count, whose lattice count is zero.
Translation continuity gives every fixed step. Only triples inside
the domain are tested.

First take step zero. Each conditional score law given a possible
colour has at most two support points. All these points are therefore
atoms. For each fixed step, **if two adjacent scores agree the third
must agree too** when all three have this colour. Here is a direct
version of the crossing argument for this assertion. In a failure
of positive measure we can reverse the row or the score order to
suppose the first score lies below a rational separator and the last
two agree above it. Fix one of the at most two choices at each point
measurably, yielding a positive-measure set $`D`$ of starts in a
bounded window with tied value $`A(w)`$. The distribution of $`A`$ on
$`D`$ has no atom, by positivity of the conditional masses and the
overall atomless law.

For every sufficiently small translation $`v`$ in the full base group,
there is positive measure of $`w`$ such that
$`w-v,w,w+v,w+2v`$ all belong to $`D`$, by translation continuity.
For almost every such pair $`(w,v)`$, $`A(w)\ne A(w+v)`$ by independence
in the product measure class. Use the two progressions

```math
\begin{array}{ccc}
 w-v & w+h & w+2h+v
\\  w+2v & w+h+v & w+2h .
\end{array}
```

Both first scores are below the separator. Use $`A(w),A(w+v)`$ in
the first row and the reverse in the second. One row increases
strictly, impossible by the strict rule for each fixed $`v`$ and
almost every $`w`$. This works also at $`h=0`$, excluding two support
points. Thus there is a deterministic score $`F_C(w)`$ wherever
the colour is possible.

The null set of starts may depend on the step. Fubini allows any
fixed distribution of steps, including steps in subgroups and along
one-parameter flows. In particular by
[real atomicity](background/BOUNDED-LAG.md#3-why-real-scores-must-have-atoms),
on almost every line parallel to the real axis each possible colour
has just countably many scores up to null sets. More generally on a
line $`w+(at,0,\sigma(t))`$ with any fixed continuous homomorphism
$`\sigma:\mathbb R\to S`$, almost every base point gives the two
progression rules for almost all real starts and steps on the line.
This follows by integrating also in the starting time, translating
the base point by that time, and exhausting bounded windows. The same
atomicity result applies on such a line.

Two useful consequences are the following.

* On an open interval where the colour is possible almost everywhere
  on such a generic line, its score is essentially constant. A value
  occurring on a positive-measure set propagates to a neighborhood of
  any density point by reflecting one point about another. Indeed for
  a set $`A`$ of this value in a bounded interval,
  $`\int 1_A(y)1_A(2y-s)\,dy`$ is continuous and positive at such a
  point. The tie rule then propagates a constant interval $`I`$ to
  $`2I-I`$ within the original interval. Iterate. On a full coset of
  a fixed connected compact subgroup on which the colour is possible
  almost everywhere the same constancy holds for almost every such
  coset. For a generic step $`h`$ there, translation by $`2h`$ is
  ergodic by the character criterion. Consecutive comparison signs
  alternate, including zeros, so the first sign is invariant under
  $`2h`$ and negated by $`h`$. It vanishes. Integration over steps
  gives constancy.
* At almost every fixed $`x`$, the score distribution of each colour
  over $`(z,u)`$ where possible is atomless. Otherwise choose an atom
  measurably on a positive-measure set of positions, using one
  rational quantile lying inside the jump. That atom as a function
  of position has atomless distribution by the overall score law.
  For almost every fixed $`(z,u)`$ it agrees with one of the countably
  many real-line scores only on a null set, contradicting Fubini.

## 3. The anchor inequality

Every open set of $`H`$ contains $`a\omega`$ for positive integers
$`a`$ of each colour by the
[open return argument](background/ANCHOR-RECURRENCE.md#2-two-facts-about-rotations).
For a fixed actual $`a`$ of colour $`C`$, when $`n,2n-a`$ are both
of that colour and $`n`$ is large, $`2n-a`$ must precede $`n`$ since
the anchor precedes both.

As in the [coupling argument](background/oscillation/density.md), sample one
integer $`n`$ with mass $`1/N`$ in bounded windows and pass to joint
limits of both marked points. The second base point is
$`(2x,2(z,u)-a\omega)`$. The integer map is a bijection onto the given
parity, so the second marked marginal is precisely the restriction of
the full limit to that parity and doubled window, with endpoints null.
Doubling on $`K`$ is injective. Hence both individual conditional laws
given the first base point are the specified laws, with no assumption
of independent colour choices. Whenever the second score is strictly
larger than the first, simultaneous colour $`C`$ is forbidden, so
their colour probabilities sum to at most one.

The inequality extends from $`a\omega`$ to any element of $`H`$ by
translation continuity. Indeed use two separated rational score bins
and integrate the positive part of the excess times their indicators.
The second group marginal has bounded density. Average the residue
translation and keep any fixed $`v\in S_1`$, viewed in $`S`$. For
almost every $`x,z,z',u`$, with independent Haar residues, we obtain

```math
F_C(x,z,u)\lt F_C(2x,z',2u-v)
\quad\Longrightarrow\quad
\alpha_C(x,z,u)+\alpha_C(2x,z',2u-v)\le 1 .
\tag{1}
```

Comparisons are required only where both scores exist.

Here is a diagonal consequence. Write
$`p_C(x,z)=\int_S\alpha_C(x,z,u)\,du`$. At almost every $`(x,z)`$
where the scores are constant in phase wherever possible at both
$`x`$ and $`2x`$, with the **same** constant and both masses positive,

```math
\alpha_C(x,z,u)+\alpha_C(2x,z,2u-v)\le1\quad\text{a.e. in }u,
\qquad p_C(x,z)+p_C(2x,z)\le1 .
\tag{2}
```

In fact fix generic $`x`$. On this set of residues the common constant
has atomless distribution by Section 2. If the positive part of the
excess had integral above some $`\epsilon>0`$ for a positive measure
of these residues, restrict further to a positive-measure subset on
which all second profiles are within $`\epsilon/2`$ of each other in
$`L^1(S)`$, by separability. Take two independent residues there in
increasing order of the common constant. The first profile of the
first and second profile of the second still have positive excess,
contradicting (1). Integration gives the last assertion since doubling
preserves Haar measure on $`S`$.
