# An obstruction for all finite periodic patterns of intervals

[Question and related results](README.md) · [Sources and checks](RUN-SOURCES.md) · [Issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**Partial theorem for Erdős 197.** No pair of lists avoiding monotone
three-term arithmetic progressions can realize alternating runs whose
endpoint ratios approach any finite periodic pattern strictly above one.
There is no restriction on the orders, the number of runs per period or
the rate at which the ratios approach the pattern. A summable error
condition below even allows holes.

## Statement

Let $`a_0\lt a_1\lt\cdots`$ be positive integers, put
$`I_k=[a_k,a_{k+1})\cap\mathbb Z`$, and prescribe red and blue
alternately on these intervals. Suppose that for some $`m\ge1`$
and finite $`\rho_0,\ldots,\rho_{m-1}>1`$ we have

```math
\frac{a_{k+1}}{a_k}-\rho_{k\bmod m}\longrightarrow0 .
```

Take two one-sided lists, one per colour, of distinct positive integers.
An avoiding list has no subsequence $`x,y,z`$ with $`x+z=2y`$.
Write $`n_k=|I_k|`$ and let $`h_k`$ count the integers of $`I_k`$
missing from its prescribed list. Set

```math
e_k=\frac{1+h_k}{n_k},\qquad
w_k=\sqrt{e_k}\log(4/e_k).
```

**Theorem.** If $`\sum_k w_k\lt\infty`$, the two lists cannot both
be avoiding. For this assertion they need not cover the integers or
even be disjoint from one another.

In particular this applies to every exact such colouring, and to
$`h_k=O(n_k^{1-\eta})`$ for any fixed $`\eta>0`$, since the lengths grow
at least geometrically up to a constant factor. It covers a nonconstant
periodic colouring of the logarithm by finitely many arcs of positive
length, with intervals rounded to integers. Indeed consecutive real
endpoints have periodic ratios, and rounding changes them by a relative
error tending to zero. A change at each boundary also costs only a
bounded number of holes per run. Even convergence of the phase is not
needed.

## How a prefix meets an interval

Suppose both lists avoid the progressions. In one list write $`P_t`$
for its prefix up to and including position $`t`$, and $`p(x)`$ for
the position of a listed integer. For a finite nonempty integer interval
$`I`$ let $`S_I`$ be its listed members. When $`S_I`$ is nonempty set

```math
F_I(t)=\frac{|P_t\cap I|}{|S_I|}.
```

Include $`t=0,\infty`$ with values zero and one. For intervals of a
common prescribed colour use its list throughout, and put
$`d(I,J)=\sup_t |F_I(t)-F_J(t)|`$.

First suppose that all $`n`$ members of $`I`$ occur in the list.
Uniformly in $`t`$ and every subinterval $`U\subseteq I`$,

```math
\left|\,|P_t\cap U|-\frac{|U|}{n}|P_t\cap I|\,\right|=O(\log(2n)).
\tag{1}
```

Indeed the induced order on $`I`$ is a 3-free permutation.
[Sharma, Corollary 2.7.2](https://www.maths.tcd.ie/EMIS/journals/EJC/Volume_16/PDF/v16i1r63.pdf#page=12)
shows that the first $`\lfloor n/2\rfloor-6`$ entries have one
parity. Reversing gives a terminal segment of the same length of one
parity, necessarily the other parity when $`n\ge32`$. Only the middle
at most 13 positions are left out. Stably sorting the two parities
in that order thus changes a prefix only within these positions.
For a prefix after this sort there is at most one partially used
parity. The full parity, if any, contributes bounded discrepancy.
On the partial one, after division of the step by two, we have
the same problem for an interval of at most $`\lceil n/2\rceil`$
terms. Replacing $`|U|/n`$ by the corresponding fraction in this
parity costs at most two in the count, since interval parity counts
differ from half the length by at most one. This proves (1) by
induction, using the trivial bound for $`n\lt32`$. The same reasoning
applies in the index coordinates of a fully listed arithmetic progression.

Now allow $`h`$ holes in $`I`$. With $`e=(1+h)/n`$ and
$`w=\sqrt e\log(4/e)`$ we have, whenever $`S_I`$ is nonempty,

```math
\left|\,|P_t\cap U|-|U|F_I(t)\,\right|=O(nw).
\tag{2}
```

It suffices to consider $`e\le1/4`$. Put $`K=\lfloor e^{-1/2}\rfloor`$
and split $`I`$ into residue classes modulo $`q=\lfloor n/K\rfloor`$.
Each class has between $`K`$ and $`2K+1`$ terms. Its intersection
with $`U`$ is consecutive in its own coordinates and its size differs
from $`|U|/n`$ times the class size by at most two. For each class
without a hole apply (1). At most $`h`$ other classes cost $`O(K)`$
each. Thus the discrepancy with $`|P_t\cap I|/n`$ is at most

```math
O(q\log(2K)+hK)=O(nw).
```

Changing the denominator to $`|S_I|`$ costs at most $`h`$ more in
the count. This proves (2), including for empty and full prefixes.

## Comparing three runs by reflection

Consider three runs $`T,I,J`$ prescribed the same colour, allowing
repetitions. Assume their lengths are all comparable to $`N`$ and
that there are subintervals $`U\subseteq I`$ and $`W\subseteq J`$
of lengths at least $`cN`$, for fixed $`c>0`$, with

```math
2y-W\subseteq T\qquad(y\in U).
```

Use the run names also as subscripts on the weights. As the three
indices tend to infinity,

```math
d(I,T)\le d(I,J)+O(w_T+w_I+w_J).
\tag{3}
```

The constant can depend on the comparison constants and $`c`$.
Indeed for $`y\in S_U`$ and $`z\in W`$, if both $`z`$ and $`2y-z`$
are listed, then

```math
1_{P_{p(y)}}(z)=1_{P_{p(y)}}(2y-z).
```

Otherwise the midpoint is between the endpoints in list order. When
$`z=y`$ equality holds directly. The two prefix counts on $`W`$ and
$`2y-W`$ therefore differ by at most $`h_J+h_T`$. Apply (2) to both
and divide by $`|W|`$ to obtain

```math
|F_T(p(y))-F_J(p(y))|=O(w_T+w_J).
```

Thus (3) holds pointwise at all these positions and at zero and
infinity. Between consecutive such positions the increase in $`F_I`$
is $`O(w_I)`$, since the count from $`U`$ increases by at most one
and (2) holds at both positions. Monotonicity of $`F_T`$ now gives
(3) at every prefix. In particular we never need a bound on the time
between successive appearances from $`U`$.

## A forced repetition in the real pattern

Double $`m`$ and repeat the pattern if necessary so that $`m`$ is even.
Define $`b_i`$ for all integer $`i`$ by $`b_0=1`$ and
$`b_{i+1}/b_i=\rho_{i\bmod m}`$. Put $`B_i=(b_i,b_{i+1})`$,
coloured by the parity of $`i`$. These intervals cover the positive
line except for their endpoints, and $`B_{i+m}=Q B_i`$ with
$`Q=\prod_{j=0}^{m-1}\rho_j>1`$.

Start with equality of indices and form the least equivalence relation
$`\sim`$ closed under the following inference on indices of one colour.

* If $`i\sim j`$ and $`(2B_i-B_j)\cap B_s\ne\varnothing`$, infer $`i\sim s`$.
  Here $`2B_i-B_j`$ consists of all $`2y-z`$ with $`y\in B_i`$ and
  $`z\in B_j`$.

Each equivalence has a finite derivation. Indeed the pairs admitting
such derivations, allowing reflexivity, symmetry and transitivity as
well, already form a closed equivalence relation in this sense.
Equivalence preserves colour, and translation of the indices by $`m`$
in either direction preserves equivalence by dilation.

Some class is infinite. Otherwise the classes of the indices
$`0,\ldots,m-1`$ all have finite span, and translation gives a uniform
bound on every span. Use the unions of the $`B_i`$ in each class as
labels. Each label is contained in an interval of bounded endpoint
ratio, uniformly over labels. Also, if two adjacent terms of a
progression are in one label and the remaining term is in the same
colour, that term is in the same label by the inference. The countably
many missing endpoints affect only a null set of pairs. This contradicts
the [real partition lemma](REAL-PARTITIONS.md).

Consequently there are an integer $`i`$ and an integer $`L\ge1`$ with

```math
i\sim i+Lm .
\tag{4}
```

## Returning to the lists

Fix one finite derivation of (4), using a finite set $`D`$ of indices.
For each fixed integer $`j`$, including negative ones,

```math
\frac{a_{rm+j}}{a_{rm}}\longrightarrow b_j \qquad (r\to\infty).
```

This follows by a finite product of consecutive ratios or their
reciprocals. Each inference in the derivation has an interior witness.
Small open intervals about its midpoint and one endpoint have their
closed rectangle still satisfying the three strict interval constraints.
After multiplication by $`N=a_{rm}`$ and restriction to integers this
therefore gives exactly the windows required for (3) in the corresponding
runs, for every sufficiently large $`r`$. Their relative lengths have a
positive lower bound because the derivation is fixed and finite.

Apply (3) for each inference and the triangle inequality for each
transitivity step. Induction through the derivation gives a fixed
constant $`C`$ such that

```math
d(I_{rm+i},I_{(r+L)m+i})\le C\sum_{j\in D}w_{rm+j}.
```

The right side is summable in $`r`$. Along $`r=r_0,r_0+L,\ldots`$
the distribution functions must then be Cauchy in the uniform norm.
This is impossible. For any one run on this tail, a finite prefix
contains all its listed members, while the same prefix misses every
sufficiently late run. Their distance is one. This proves the theorem.

The proof needs the same finite derivation to repeat with windows of
positive relative size. It does not give that repetition for arbitrary
partitions of the integers.
