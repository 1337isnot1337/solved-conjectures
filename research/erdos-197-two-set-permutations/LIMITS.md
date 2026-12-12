# Every blow-up must retain colour oscillation

[Question](README.md) · [Parity lemma](PARITY-STABILITY.md) · [Geometric lemma](DOUBLING-RIGIDITY.md) · [Checks](LIMIT-SOURCES.md) · [Issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**Partial theorem for Erdős 197.** Suppose that two sets partition
the positive integers, and that each has a one-sided enumeration
without increasing or decreasing three-term arithmetic progressions
as subsequences. Write $`c(n)`$ for the colour of $`n`$, encoded by
zero or one. There is **no** sequence $`N\to\infty`$ on which

```math
c_N(x)=c(\lceil Nx\rceil)
```

converges in measure on every compact subinterval of $`(0,\infty)`$.
This remains true on every infinite arithmetic progression, using its
index coordinates.

In particular a solution cannot agree, off a set of natural density
zero, with any colouring having a bounded number of runs per dyadic
interval. More generally the same exclusion applies if, along one
sequence of scales, every fixed dyadic interval in rescaled coordinates
can be approximated up to vanishing relative error by a bounded number
of runs, with the bound allowed to depend on that interval. Indeed
pass diagonally to convergent endpoints and fixed colours on each
dyadic interval. The theorem treats arbitrary measurable limiting
colourings, with no rate assumption.

Unlike some earlier obstructions, the proof will use the actual colour
of **every** integer, including exceptional points invisible in the
limit. The argument gives no contradiction yet for a partition whose
rescalings all retain fine oscillation.

## 1. Scores and residues

Suppose such a sequence exists and write $`c(x)`$ also for the limiting
colouring, with real arguments distinguished by context. It takes the
two colour values almost everywhere, and convergence is in local
$`L^1`$. We use red and blue for the colours. A useful consequence is
that on any fixed ordinary residue class modulo $`q`$, the count of
integers of colour $`C`$ in $`NI`$, divided by $`N`$, tends to
$`|\{x\in I:c(x)=C\}|/q`$ for every bounded interval $`I`$ in the
positive line. Approximate the limiting colour set in measure by
finite unions of intervals and use the total error bound. Each colour
of positive limiting measure therefore occurs unboundedly often in
every fixed residue class.

In the list of $`n`$ write $`p(n)`$ for its position, starting from one.
Give it the score

```math
s_N(n)=\frac1N
\sum_{\substack{m:\ c(m)=c(n)\\p(m)\le p(n)}}e^{-m/N}.
```

This strictly preserves list order and takes values in $`[0,1]`$.
For colour $`C`$ the total weight tends to

```math
m_C=\int_{c(x)=C}e^{-x}\,dx.
```

The part near zero and the tail are uniformly negligible as the
respective cutoffs tend to zero and infinity. The score distribution
of that colour with these weights tends to Lebesgue measure on
$`[0,m_C]`$, by cumulative summation with jumps of at most $`1/N`$.

Use the group $`K=\mathbb Z_2`$ of 2-adic integers with Haar probability
$`du`$. Its points specify compatible residues modulo all powers of two.
Put mass $`1/N`$ at

```math
(n/N,\ n\text{ in }K,\ c(n),\ s_N(n)).
```

Pass to a vague limit on the positive real line times the compact
mark space. Its first two coordinates have law $`dx\,du`$ by counting
residues, its colour is $`c(x)`$, and the score has a conditional law
$`\nu_{x,u}`$. The overall score marginal on any bounded spatial window
has no atoms, by the weighted distribution just proved. Write
$`\mu_x=\int_K\nu_{x,u}\,du`$.

## 2. The score is determined by position and residue

Fix a rational score threshold $`t`$ and a residue class modulo
$`2^j`$, including $`j=0`$. For almost every $`x`$, in at least one
of the two child classes modulo $`2^{j+1}`$, the proportion of scores
at most $`t`$ at $`x`$ is zero or one. Here a class proportion is the
average of $`\nu_{x,u}([0,t])`$ over that class.

Indeed take $`x`$ to be a density point of its colour and a Lebesgue
point of the two class proportions. Average first over small fixed
intervals around $`x`$. The finite proportions there converge to the
corresponding averages, since the score threshold is atomless in
the overall marginal. In these intervals the proportion of the wrong
colour tends to zero as the intervals shrink, also in each fixed
residue class. Taking a diagonal sequence of intervals with lengths
in integer coordinates tending to infinity, apply
[parity stability](PARITY-STABILITY.md) to the order of this colour
restricted to the parent progression in the interval. The threshold
is a prefix. This proves the assertion.

Consequently at depth $`j`$ at most one class has proportion strictly
between zero and one, by induction from the root. Thus, for almost
every $`x`$, the conditional probability of a score at most $`t`$ is
zero or one for almost every $`u`$. Indeed all except at most
$`2^{-j}`$ of the group lie in classes where this holds. Taking all
rational thresholds shows that the conditional laws are point masses.
Write their values as $`s(x,u)`$.

We will use the following consequence of determinism. Whenever sampled
lattice marks have a joint limit with each single-position marginal
dominated on compact windows by a fixed multiple of the original
limiting measure, the limiting scores and colours are the given functions
of the corresponding positions and residues. This follows since the
original measure is concentrated on their graph. Domination passes
to limits by testing continuous nonnegative functions. In particular,
a restriction to any fixed residue class of positive measure poses
no problem.

## 3. Comparing positions in one residue fibre

Almost every progression

```math
(x,u),\qquad(y,v),\qquad(2y-x,2v-u)
```

in the positive domain, with $`x,y`$ Lebesgue and $`u,v`$ independent
Haar, avoids strict monotonicity of the scores whenever the colours
agree. To see this, sample the first two integers on bounded rescaled
windows with weight $`1/N^2`$ per pair, and restrict to positive third
positions in a bounded window. The unmarked joint limit is the one
displayed, by counting residues and using ordinary Riemann sums.
Each individual marked marginal is dominated as in Section 2, since an
integer at any one position has $`O(N)`$ representations there. The
forbidden strict event with common colour is open in the marks.
Exhaustion by windows proves the assertion.

We use three steps of the [bounded-lag proof](BOUNDED-LAG.md),
recalling their hypotheses to make explicit why they apply here.

* By translation continuity the prohibition persists on the slice
  $`v=u`$. Indeed test three separated rational score bins of one
  colour, average over the real coordinates and the initial group
  coordinate, and use continuity in the group step for the resulting
  count.
* On this slice equal adjacent scores of one colour force the same
  score at the third position when that position has the same colour,
  for almost every triple. [Section 2](BOUNDED-LAG.md#2-adjacent-ties-on-a-slice)
  uses the full progression prohibition and absence of atoms in the
  overall score marginal on bounded windows. Both hold here.
* For almost every $`u`$, the score on each colour on the real line
  takes just countably many values up to null sets.
  [Section 3](BOUNDED-LAG.md#3-why-real-scores-must-have-atoms)
  gives pure atomicity on bounded windows from the real progression
  prohibition alone. Take a countable exhaustion.

In the other direction, **$`\mu_x`$ is atomless for almost every
$`x`$**. If not, on a bounded set of positive measure choose measurably
an atom $`a(x)`$ of $`\mu_x`$, for example by a rational quantile
strictly inside a jump. Its distribution in $`x`$ has no atom, since
a common value on a positive-measure set would be an atom in the
overall score marginal. For almost every fixed $`u`$ the set on which
$`s(x,u)=a(x)`$ thus has measure zero by the countable-values conclusion.
This contradicts positive measure of this event after integration in
$`u`$.

## 4. Early anchors and doubling

Fix a colour $`C`$ of positive limiting measure and an actual integer
$`a`$ of this colour. For all sufficiently large $`n`$ with $`n,2n-a`$
of colour $`C`$, the latter precedes $`n`$. Indeed $`a`$ precedes all
sufficiently large integers of that list and an increasing progression
is forbidden. With $`X_C=\{x:c(x)=c(2x)=C\}`$, passage to the limit gives

```math
s(2x,2u-a)\le s(x,u)
\qquad\text{for almost every }(x,u)\in X_C\times K .
\tag{1}
```

Use the one-parameter sampling $`n,2n-a`$ and Section 2, since the
second lattice marginal too has bounded multiplicity. The group
marginal of $`2u-a`$ is Haar restricted and normalized on one parity.

The available anchors are dense in $`K`$ by Section 1. Hence (1) holds
with any group element in place of $`a`$, by translation continuity
in $`L^1`$ on bounded windows. The restriction to one parity in the
second argument costs at most a factor two in this estimate.
Integrate over the new anchor with Haar probability. Now $`u`$ and
the resulting second residue are independent. For almost every
$`x\in X_C`$ this gives

```math
\mathop{\mathrm{ess\,sup}}_{v\in K}s(2x,v)
\le
\mathop{\mathrm{ess\,inf}}_{u\in K}s(x,u).
```

Since $`\mu_x`$ is atomless, $`s(2x,u)\ne s(x,u)`$ for almost every
$`(x,u)`$ here. A colour of zero limiting measure contributes a null
set to this assertion.

For almost every fixed $`u`$ we may now use the colour-score pairs
on the real line as countably many labels, dropping null labels.
Sections 3 and 4 give exactly the two hypotheses of the
[doubling rigidity lemma](DOUBLING-RIGIDITY.md). Thus both colours
occur, doubling interchanges them almost everywhere, and for each
colour $`C`$ there is a function $`f_C`$ of the residue alone with

```math
s(x,u)=m_C f_C(u)\quad\text{almost everywhere on }c(x)=C .
\tag{2}
```

One can define the right side by averaging in $`x`$ with weight
$`e^{-x}`$ on this colour. By the weighted score law, $`f_C`$ has
uniform distribution on $`[0,1]`$.

## 5. The orders on residues

Each $`f_C`$ has a continuous version on $`K`$ with the following
property. It assigns to each residue class modulo $`2^j`$ a closed
interval of length $`2^{-j}`$, starting with $`[0,1]`$, and assigns
the two halves in some order to the two child classes. The value at
$`u`$ is the unique point in its nested intervals.

Indeed Section 2 implies that the score distributions on the two
children of any class are ordered with disjoint interiors of their
essential ranges. Otherwise a rational threshold strictly between
the larger essential infimum and the smaller essential supremum would
split both children. More explicitly, neither child distribution
has an atom, and their intervals from essential infimum to essential
supremum cannot overlap in positive length. The uniform parent law
then forces the two child laws to be uniform on the two halves.
Induct on depth, using (2) and multiplying thresholds by $`m_C`$
when working with the original scores. This constructs the announced
continuous versions.

For every $`u,v`$, the two values $`f_C(u),f_C(2v-u)`$ lie weakly on
the same side of $`f_C(v)`$. Indeed at the first bit where $`u,v`$
differ, $`2v-u`$ agrees with $`u`$ through that bit. For fixed $`u`$,
both comparisons with $`f_C(v)`$ are strict for almost every $`v`$.
The comparison with $`f_C(u)`$ uses atomlessness. For the other one,
with $`v\ne u`$ equality across the two halves requires a dyadic endpoint,
also a null event.

## 6. No exceptional integer can have the wrong score

For every $`0<\alpha<\beta<\infty`$, along the sequence under
consideration we claim

```math
\sup_{\alpha N\le n\le\beta N}
\left|s_N(n)-m_{c(n)}f_{c(n)}(n)\right|\longrightarrow0.
\tag{3}
```

This concerns **all** integers in the window. First note that for
every $`a>0`$ and each colour $`C`$ there is a positive measure of
$`y`$ with $`y,2y-a`$ both positive and of this colour. In fact the
limiting set of this colour alternates under doubling and repeats
under multiplication by four. Apply the translation argument at
the start of the [geometric proof](DOUBLING-RIGIDITY.md#getting-a-tail-with-changing-labels)
to this set and the shift $`a`$.

If (3) fails, pass further to offending $`n`$ of fixed colour $`C`$
with $`n/N\to a>0`$, residues tending to $`u\in K`$, and
$`s_N(n)\to b\ne m_C f_C(u)`$. Sample integer midpoints $`j`$ with
$`j/N`$ in a fixed bounded window and $`2j-n`$ in another positive
window. The limiting three positions, residues and scores for the
same-colour triples are

```math
\begin{array}{c|c|c}
a &u& b
\\ y &v& m_C f_C(v)
\\ 2y-a &2v-u& m_C f_C(2v-u).
\end{array}
```

Here the first point is fixed along each sample. The other two
marginals again have bounded multiplicity, so Section 2 applies to
them. Choose the windows large enough that both variable colours
agree with $`C`$ on a positive measure of $`y`$. Independently there
is a positive Haar measure of $`v`$ with $`m_C f_C(v)`$ strictly
between $`b`$ and $`m_C f_C(u)`$. By Section 5 the third score is
strictly on the side of $`m_C f_C(u)`$ for almost every such $`v`$.
The three scores are therefore strictly monotone with positive limiting
mass, impossible by the open strict event argument. This proves (3).

## 7. Two possible relations between the orders

Write $`f_R,f_B`$ for the red and blue functions. We will find a fixed
power of two $`q`$, a residue $`r`$ modulo $`q`$ and a positive multiple
$`h`$ of $`q`$ with the following consequence for all sufficiently
large $`N`$ along our sequence. On any prescribed fixed window bounded
away from zero and infinity in rescaled coordinates,

```math
n\equiv r\pmod q,\quad c(n)=R
\quad\Longrightarrow\quad c(n+h)=R.
\tag{4}
```

This is impossible. The limiting red set repeats under multiplication
by four and turns blue under multiplication by two. Choose a bounded
interval of positive red measure bounded away from zero, narrow enough
to be strictly left of its double. The double has positive blue measure.
In any fixed residue modulo $`h`$ lying in $`r`$ modulo $`q`$, Section 1
gives a red integer in the first interval and a later blue integer in
the second for every sufficiently large scale. Use (4) successively
across a single compact window covering both.

Here is the rule used to obtain (4). For an actual anchor $`a`$ of
colour $`C`$, suppose $`n`$ and $`2n-a`$ are restricted to residue
classes for which the $`f_C`$-interval of $`n`$ lies strictly below
that of $`2n-a`$, with a positive gap. Then they cannot both have
colour $`C`$. Indeed (3) would put the second later, but the fixed
anchor precedes both. We apply this rule a finite number of times
inside enlarged compact windows, with all anchors fixed first.

**A common comparison.** Suppose some $`u,v`$ satisfy
$`f_R(u)\lt f_R(v)`$ and $`f_B(u)\lt f_B(v)`$. Choose $`q`$ large
enough that the classes $`r,s`$ of $`u,v`$ have positive gaps in
both orders. Choose a red anchor $`a\equiv2r-s\pmod q`$, and a blue
anchor $`b>a`$ with $`b\equiv a\pmod{2q}`$. These choices and all
subsequent anchor choices are possible by Section 1. Set $`h=(b-a)/2`$.
The common integer $`2n-a=2(n+h)-b`$ has residue $`s`$. If $`n`$ is
red the rule makes that integer blue. It follows that $`n+h`$ cannot
be blue, proving (4).

**No common comparison.** Then $`f_B=1-f_R`$ everywhere. For fixed
$`u`$, every $`v`$ with $`f_R(v)\lt f_R(u)`$ has
$`f_B(v)\ge f_B(u)`$. The reverse comparison gives the other inclusion
up to null level sets. Taking Haar measures and using both uniform
laws proves the identity.

Choose $`q`$ and three classes $`l,r,s`$ whose red intervals are in
that order with strict gaps, so their blue intervals are in reverse
order. Choose fixed anchors as follows.

* Choose red $`a\equiv2r-s\pmod q`$ and blue $`b_1\equiv2s-r\pmod q`$.
* Choose blue $`b\equiv2r-l\pmod q`$ so large that
  $`2b>2a+b_1`$.
* Choose red $`a_1\equiv2a+b_1-2b\pmod{4q}`$.
  In particular $`a_1\equiv2l-r\pmod q`$.

Put $`h=(2b+a_1-2a-b_1)/4`$, a positive multiple of $`q`$.
If $`n`$ is red and $`n+h`$ blue, the rule forces

```math
z=2n-a\equiv s\pmod q\quad\text{blue},\qquad
z'=2(n+h)-b\equiv l\pmod q\quad\text{red}.
```

But $`2z-b_1=2z'-a_1`$ has residue $`r`$. It cannot be blue by the
comparison from $`z`$ and cannot be red by the comparison from $`z'`$.
Here exact coverage is essential. This proves (4) in the second case,
and completes the contradiction.

Finally restriction to any infinite arithmetic progression and use of
its positive integer index preserves the hypotheses, proving the
assertion for all such progressions.
