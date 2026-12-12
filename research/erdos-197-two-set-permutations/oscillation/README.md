# Two lists would force slowly varying combinations of Fourier peaks

[Erdős 197](https://www.erdosproblems.com/197) · [Earlier results](../README.md) · [Sources and checks](audit.md) · [Issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**Partial theorem.** Suppose the positive integers are partitioned into
red and blue, each colour having a one-sided enumeration without a
monotone three-term arithmetic progression as a subsequence. Let $`c`$
be the red indicator. Write $`e(t)=\exp(2\pi i t)`$ and use distance
to the nearest integer for $`\|\cdot\|`$.

On **every** sequence $`N\to\infty`$ there is a subsequence with the
following properties. There are finitely many fixed bounded intervals
$`I_j`$ with positive rational endpoints, a fixed $`\delta>0`$
and frequencies $`\theta_{j,N}\in\mathbb R/\mathbb Z`$ such that

```math
\begin{gathered}
\left|\frac1N\sum_{n\in NI_j}c(n)e(-n\theta_{j,N})\right|\ge\delta
\qquad(1\le j\le k),
\\ \left\|\sum_{j=1}^k\theta_{j,N}\right\|\longrightarrow0,
\qquad
N\left\|\sum_{j=1}^k\theta_{j,N}\right\|\longrightarrow\infty .
\end{gathered}
```

Repetitions are allowed and conjugation permits either sign. The theorem
holds too for the colouring in the index coordinates of **any** fixed
infinite arithmetic progression, by taking the two sublists.

This requires an intermediate scale of oscillation visible to a finite
combination of large Fourier coefficients. It does not require that the
sum itself have a large coefficient. It gives no resolution in the case
where such combinations persist.

## A consequence allowing random-looking errors

In particular on no sequence can the colour have the following property.
For each fixed bounded interval $`I`$ away from zero and each
$`\varepsilon>0`$ there are a finite set $`T`$ of fixed frequencies and
a constant $`B`$ such that eventually every Fourier coefficient on
$`NI`$, normalized as above, of magnitude at least $`\varepsilon`$
has frequency within $`B/N`$ of $`T`$. Indeed, along a subsequence
each selected peak would be within $`O(1/N)`$ of a single fixed
frequency, contradicting one of the two conclusions about the sum.

This rules out, for example, approximation on each such window by
a finite sum

```math
\sum_{j=1}^m g_j(n/N)e(n\gamma_j)
```

with fixed step functions and fixed frequencies, to arbitrarily small
error in the supremum of the normalized absolute Fourier coefficients
of the difference. The sum may depend on the requested accuracy and
window. Use a geometric sum on each step. This includes convergence
in measure as in the [previous theorem](../LIMITS.md), arbitrary
fixed periodic or rotation patterns with Riemann integrable profiles,
and Fourier-uniform perturbations. For the rotation example take the
closure of the rotation with Haar probability, partition the rescaled
interval and approximate on the product by continuous functions and
finite character sums. Equidistribution on every fixed subinterval
follows by the same geometric sum, so upper and lower continuous
approximations give the required error. In particular a balanced colour
with vanishing Fourier bias after subtracting $`1/2`$ is impossible.
For this last case even the distribution of the colour at a typical
point initially gives no preference between the two lists.

## A second conclusion about the remaining case

In any of the full Fourier limits in
[Section 1 of the order argument](orders.md#1-which-frequencies-are-needed),
including the rational and root coordinates there, write
$`\alpha_C(x,u)`$ for the conditional probability of colour $`C`$
at rescaled real position $`x`$ and group point $`u`$.

* For **each** colour the set where $`\alpha_C=0`$ must have positive
  measure. Thus the red probability takes both values zero and one
  on sets of positive measure.
* For at least one colour there must be a fixed open interval in
  the real variable on which that probability vanishes almost
  everywhere for a positive measure of group points.

These are assertions about the colour, since Section 1 shows that
colour probabilities factor through the characters from colour tests
and the rational coordinates alone. We prove these conclusions in
[the remaining case](remaining.md). Recovering the same binary orders
by any other method would also suffice for a contradiction.

## Proof in three steps

1. [From frequencies to orders](orders.md). Suppose the asserted
   subsequence does not exist. We keep the large Fourier coefficients
   of the orders as well as of the colours. The extra connected
   directions cannot affect the order at a fixed colour. In the
   remaining compact group the ordinary integers are dense. This lets
   early list entries act in every direction, even where the limiting
   colour is random. The geometric doubling lemma and an averaging
   argument for finite arithmetic rows give a binary order for each
   colour.
2. [From orders to the two possible density behaviours](density.md).
   The conditional red probability depends only on the real position
   and is complemented by doubling. If it varies, reflections
   determine the score at every integer, including exceptional ones,
   and fixed anchors give a contradiction.
3. [The balanced case](balanced.md). If that probability is constant,
   both colours have density one half and are Fourier uniform on
   bounded rescaled intervals. Exceptional scores can be invisible to
   the limiting order. A single exceptional score forces a deficiency
   of reflected pairs. At the first distance where many colours
   change, translating these deficiencies back to the starting
   points contradicts a mean-square estimate.

The order of the quantifiers matters. The two lists are fixed throughout.
Early entries work on sufficiently distant windows because each has
only finitely many predecessors. The proof needs coverage at **every**
integer and therefore does not exclude the density-one approximation
of [Peng](https://hexagonmath.org/pdf/2612.00104v1).
