# How much prime-size information can miss an entire smooth run?

**Unreviewed research draft, 12 December 2026.** This continues
[Erdős–Straus problem 389](README.md), [issue #232](https://github.com/1337isnot1337/solved-conjectures/issues/232).
It constructs countermodels to a method. The integer existence problem
remains open.

For $`s_0=n-1`$ problem 389 asks for some $`t>s_0`$ with
$`s_0!(2t-s_0)!/(t!)^2`$ integral. In the [relative carry estimate](../../erdos-727-factorial-divisibility/relative-carries.md),
put $`t=m+r`$ and $`2r\ge s_0`$. A successful block there gives
$`(t!)^2\mid(2m)!`$, enough when $`m`$ is large. Thus positive
logarithmic mass of blocks of each fixed length $`r`$, smooth to a
sufficiently small fixed power, would suffice. It would also apply to
[Erdős 727](https://www.erdosproblems.com/727) and
[Erdős 396](https://www.erdosproblems.com/396).

We ask how far towards this input one can get using the statistics of
a bounded number of sites and selected prime factors at many sites.
The answer below permits any fixed number of completely independent
sites. One may reveal almost one unit of normalized logarithmic mass
at **each** additional site in the sense of the tests below. There is
still a model missing the very next run.

A separate [theorem about sets of actual integers](divisor-obstruction.md)
gives stable sets of arbitrarily high density, with pointwise divisor
estimates through any fixed exponent below one, that exclude all
integers smooth to a sufficiently small fixed power.

## A model with no next run

Fix $`k\ge2`$ and $`0<b<1`$. For all sufficiently small fixed
$`s>0`$ there is a deterministic sequence of marked partitions
$`(\lambda(n),\omega(n))`$, indexed by positive integers. Each
partition is a decreasing list of nonnegative masses summing to one.
Each part has a sequence of marks in the circle. Let $`P`$ denote
Poisson–Dirichlet law of parameter one with independent uniform marks.
The model has the following properties.

- For each fixed positive integer $`a`$, outside a set of density
  zero, $`\lambda(an)=\lambda(n)`$ and
  $`\omega(an)=a\omega(n)`$ coordinatewise modulo one.
- At any $`k`$ fixed affine forms $`L_i(n)=a_i n+b_i`$ with integer
  coefficients, $`a_i>0`$ and distinct $`b_i/a_i`$, the limiting
  distribution on **every fixed residue class** of $`n`$ is the
  product of $`k`$ copies of $`P`$. This holds also with fewer forms.
- For any number of these forms the following larger family of tests
  still gives the independent answer. Read up to $`k`$ sites in
  full. At each of the other sites, sum over ordered lists of a
  prescribed number of distinct parts, testing their masses and
  marks. Require the selected masses at each such site to be bounded
  away from zero and have sum at most $`1-b`$. The test can jointly
  depend on all the readings. These are factorial integrals, with no
  information provided about unselected parts at those other sites.
- There are no $`k+1`$ consecutive indices with $`\lambda_1(n)\le s`$.

The distribution statements refer to natural averages and bounded
continuous tests, and hence also to logarithmic averages. Finite mark
coordinates suffice. Tests at continuity sets of the product laws are
allowed. In particular for $`b\le 1-1/(k+1)`$, the third assertion
covers all joint factorial tests supported on total selected mass less
than one. Indeed at most $`k`$ sites can exceed $`1-b`$. One can
partition the test according to which these are, using the assertions
above and the absence of atoms at a fixed interior partial sum under
$`P`$. The conditional laws used in the proof are absolutely continuous
with respect to $`P`$, so this partition causes no discontinuity problem.

For any fixed smoothness cutoff the model has the corresponding
short-interval uniformity on progressions by the pair case, exactly as
in [the stable-set construction](stable-blocks.md). The labels model
normalized logarithms of prime factors. They need not be prime factors
of the indexing integer. In particular the theorem provides no
counterexample to smooth runs in the integers.

## Two conditional laws

Take the set $`A`$ from [the construction](stable-blocks.md) at order $`k`$
of density $`\delta`$. Apply the [partition lemma](partition-tilt.md)
with $`0<\xi<\min(1,\delta/(1-\delta))`$. For $`u=0,1`$ put

```math
 dP_u=\big(1+(u/\delta-1)h\big)\,dP.
```

These are probability measures. On the smooth event $`h=1`$, so
$`P_0`$ assigns that event probability zero. Off it, the bound on
$`\xi`$ gives nonnegativity. Their mixture with weights
$`1-\delta,\delta`$ is $`P`$. Their restricted factorial integrals
are identical to those of $`P`$.

Imagine conditionally independent draws at the distinct forms, with
the draw at $`m`$ using $`P_{1_A(m)}`$. For a restricted site, the
factorial measure after reading selected parts is independent of its
indicator. Integrate out all such sites. The remaining at most $`k`$
indicators are jointly independent in the limiting average by the
stable-set theorem. Averaging the mixture gives exactly the asserted
product answers. This reasoning uses the actual indicator vector only
through the joint law of at most $`k`$ coordinates. No assumption is
made on the distribution of longer words.

## Realizing the averages with stable labels

To ensure compatibility with dilations use the same function $`R`$
as in the [integer construction](divisor-obstruction.md). It removes
all primes at most $`\max(2,\lfloor\log\log(n+3)\rfloor)`$ from $`n`$.
For each positive integer $`r`$ and $`u=0,1`$ draw one independent
sample $`(\lambda_{r,u},\zeta_{r,u})`$ of law $`P_u`$. Use

```math
 \lambda(n)=\lambda_{R(n),1_A(n)},\qquad
 \omega(n)=n\zeta_{R(n),1_A(n)}\pmod1.
```

Multiplication by $`n`$ preserves the law of the independent uniform
marks. The desired dilation property follows from stability of $`A`$
and $`R`$. Almost surely the smooth sites are a subset of $`A`$, so
the last assertion is exact.

For two distinct forms the gcd of the values divides
$`|a_i b_j-a_j b_i|`$, a fixed nonzero integer. Thus at large
arguments a collision of their $`R`$ labels requires the common
label to be 1. By the bound $`M(N)=N^{o(1)}`$ in the integer
construction, there are only $`N^{o(1)}`$ such arguments up to $`N`$.
Off these negligible sets the conditional independence calculation
above is exact.

For a fixed list of forms and bounded test, changing one sample affects
at most $`O(M(CN))`$ of the first $`N`$ terms, with $`C`$ fixed by
the forms. The total over samples of the numbers of affected terms is
$`O(N)`$. The factorial test is bounded because each selected size is
bounded below. Bounded differences therefore give a summable upper
bound $`2\exp(-N^{1/3-o(1)})`$ for the probability of a deviation
above $`N^{2/3}`$ in the sum, with fixed constants understood.
Use real and imaginary parts if necessary.

To see simultaneous validity, take fixed rational lower cutoffs,
integer list lengths and all fixed progressions and forms. For mass
coordinates one may use the compact space of decreasing sequences
with sum at most one, in the coordinate topology, and for marks the
countable product of circles. Choose countable uniformly dense families
of continuous tests on these compact spaces, also with the finite
selected mass and mark coordinates. Include the restriction on selected
mass in the summation domain. Borel–Cantelli gives a single realization
for this countable family. The uniform bound on the number of choices
then extends convergence to all continuous tests. Equivalently the
finite measures of the readings converge weakly, which permits tests
whose discontinuity sets have zero limiting measure. Each limiting
full-site marginal gives mass one to partitions summing to one.
This proves the theorem.

## Scope and comparison

The [book, p. 75](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=71)
uses the start shifted by one relative to [problem 389](https://www.erdosproblems.com/389).
[Ulas and Schinzel](https://doi.org/10.1142/S1793042112501497)
give a digit formulation and results for small starts. The
[Carman manuscript](https://github.com/benthecarman/erdos-389-396-hypothesis-h/blob/e16ea877bb29654c3a0b05621089cc9612159905/PAPER_389_396.md)
uses Schinzel's Hypothesis H. One proposed
[unconditional construction](https://github.com/Etalides/erdos389-external-proof-bonillo/blob/643001bf25f00f1b99d27e7694c5c12a9332f211/erdos389-bonillo.tex#L52-L60)
gives length 8 at start 2, but the products 2 through 9 and 10 through
17 have 3-adic valuations 4 and 2. The [integer construction of
Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf)
gives actual long smooth runs. It does not provide the density
hypothesis in the relative estimate.

- The [joint Dickman theorem](https://github.com/openai/math/tree/main/preprints/The-joint-Dickman-law-for-consecutive-integers-September-24-2026)
  proves an ordinary-density law at two sites, following
  [Teräväinen's logarithmic law](https://arxiv.org/abs/1710.01195).
  Our higher-order product laws are properties of a constructed model.
- [McNamara](https://arxiv.org/abs/2312.08544) gives stable sets with
  missing runs, including sharp density bounds at prime lengths.
  We use a separate phase to impose affine independence at lower
  orders. [Tao and Teräväinen](https://arxiv.org/abs/1904.05096) prove
  positive results under larger density hypotheses.
- [Bharadwaj and Rodgers, Lemma 8](https://arxiv.org/abs/2402.11884)
  explain the relation between divisor estimates and the allowed sum
  of the selected masses. [Granville and Soundararajan, equation (1.5)](https://arxiv.org/abs/math/9909190)
  study the integral equation for multiplicative means used here after
  rescaling. We prescribe a compactly supported mean and invert for
  the prime weight. We also compared [Ford and Maynard's sieve
  constructions](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf).
- The repository's earlier [marked partition example](../../erdos-727-factorial-divisibility/phase-coupling.md)
  keeps the full joint law of largest parts and changes a governor
  probability. Here we keep lower-order product laws and many
  higher factorial integrals, and remove a smooth block event
  entirely. We do **not** impose independence of all largest parts
  beyond order $`k`$. The [small-product phase result](../../erdos-727-factorial-divisibility/joint-phases.md)
  concerns actual primes in prescribed windows. No claim of exact
  matching at the level of individual prime identities is intended.

The [target screen](https://github.com/1337isnot1337/solved-conjectures/issues/232#issuecomment-7657103620)
records the source and repository checks. Additional searches used
stable sets and uniformity in short intervals, Poisson–Dirichlet laws,
well-distributed sequences and smoothness, and the author names above.
They included arXiv, DataCite, Hexagon, Palomar, issue and PR searches,
formal-library records and the earlier work in [#1196](https://github.com/1337isnot1337/solved-conjectures/issues/1196). The search was
bounded, with some truncated records and access gaps. No priority
claim follows from a missed search hit.

## Proof checks

These are written arguments without Lean or independent verification.
The bounds, novelty and transfer limits still need external scrutiny.
The open step is to exploit the arithmetic of actual prime factors across
all sites at once. In particular the artificial partitions cannot justify
any inference about the existence or density of integer witnesses.
The following distinctions matter when checking the constructions.

1. The smooth cutoff $`s`$ can depend on the desired test range,
   order and density. Neither the marked model nor the integer set
   works with a fixed positive cutoff all the way to level one.
2. In the stable set construction the overlapping ranges are needed
   for stability in natural density. The fast phases have small
   differences of order $`k`$, while the derivative test through order
   $`k-1`$ of the shift pattern uses a nonzero Vandermonde minor.
3. For the integer divisor bound the harmonic sum has to vanish on
   an interval of exponents to control the floors. We retain
   $`G_n(d)`$ separately while changing the scale of the quotient.
4. Restricting the total selected mass controls a factorial integral.
   It does not give the observer a list of all parts below some
   threshold, including the information that the list is complete.
