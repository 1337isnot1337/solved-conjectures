# Alternating intervals of arbitrary relative lengths

[Problem 197](README.md) · [Geometric proof](DOUBLING-RIGIDITY.md) · [Context and checks](RUN-SOURCES.md) · [Issue 926](https://github.com/1337isnot1337/solved-conjectures/issues/926)

**Theorem.** Prescribe alternating colours on successive integer intervals
$`I_k=[a_k,a_{k+1})\cap\mathbb Z`$, where the $`a_k`$ form a strictly
increasing sequence of positive integers. Suppose

```math
\liminf_{k\to\infty}\frac{a_{k+1}}{a_k}>1 .
```

For each colour take a one-sided list of distinct positive integers.
For some fixed $`\eta>0`$, suppose each $`I_k`$ of length $`n_k`$ is
missing at most $`O(n_k^{1-\eta})`$ members from its prescribed list.
Then at least one list contains a three-term arithmetic progression
as a subsequence, increasing or decreasing.

No periodicity, convergence of ratios or order restriction is assumed.
In particular, in any two-set answer to Erdős 197 the successive
maximal monochromatic runs would have endpoint ratios with lower
limit one. There must be infinitely many runs since no avoiding
list contains a tail. This is a partial obstruction. It does not
handle all partitions.

## Prefix counts on fixed small windows

Suppose both lists avoid progressions. Decrease $`\eta`$ if necessary
so $`0\lt\eta\le1`$. Use the prefix notation $`P_t,F_I,d`$ and estimates
(1)–(3) of the [periodic case](PERIODIC-RUNS.md). In particular, for
a run $`I`$ of length $`n`$, the normalized prefix count on any subinterval
of length comparable to $`n`$ differs from $`F_I(t)`$ by
$`O(n^{-\eta/2}\log(2n))`$.

We will also need a local assertion. For any fixed integer $`M\ge2`$,
split $`I`$ from its left end into blocks of length $`M`$, discarding
the final incomplete block. Uniformly in the prefix, the average over
the full blocks $`U`$ satisfies

```math
\frac{1}{\lfloor n/M\rfloor}\sum_U
\left|\frac{|P_t\cap U|}{M}-F_I(t)\right|
\le C\frac{\log(2M)}{\sqrt M}+o_{n\to\infty}(1).
\tag{1}
```

Here $`C`$ is independent of $`M`$. To see this, ignore the discarded
block at cost $`O(M/n)`$ for the overall fraction. Bisect the sequence
of full blocks repeatedly into two groups of sizes differing by at
most one until reaching single blocks. Write $`b(J)=|P_t\cap J|/|J|`$
for any such group as an interval of integers. If $`J'`$ is a child of
$`J`$ and $`h_J`$ counts holes in $`J`$, the prefix discrepancy estimate
(2) of the periodic case gives

```math
|b(J')-b(J)|\le C_1
\sqrt{\frac{1+h_J}{|J|}}\log(4|J|).
```

Indeed a child has at least a third of the parent size and replacing
$`F_J(t)`$ by $`b(J)`$ costs at most $`h_J/|J|`$. If everything is
missing both fractions are zero.

Average the telescoping bound over a uniform random full block.
At any depth, group sizes differ by at most one block, keeping
finished groups unchanged. If the minimum length in integers is
$`m`$, the mean difference at that step is at most

```math
C_2\log(8m)\left(m^{-1/2}+\sqrt{h_I/(M\lfloor n/M\rfloor)}\right)
```

by concavity of the square root with weights proportional to length.
The second terms sum to $`O(n^{-\eta/2}\log^2(2n))`$.
The first sum to $`O(M^{-1/2}\log(2M))`$, since reading the splitting
levels backwards the lengths grow geometrically up to a fixed factor.
Changing the overall fraction to $`F_I(t)`$ costs at most
$`h_I/n+O(M/n)`$. This proves (1).

## Separation near a double

Consider two runs $`I,T`$ of one colour, possibly identical, of lengths
comparable to a scale $`N\to\infty`$. Suppose their endpoints divided
by $`N`$ converge to the endpoints of bounded nondegenerate intervals
$`B,C`$, with $`B`$ bounded away from zero. If $`2B`$ meets $`C`$
in an open interval, then

```math
\liminf d(I,T)>0.
\tag{2}
```

The same holds if the left endpoint of $`B`$ is zero, by working
strictly inside the overlap away from zero.

In fact choose a prefix with $`F_I(t)=1/2+o(1)`$ and a fixed open
interval $`V`$ with closure strictly inside $`B\cap(C/2)`$ and
bounded away from zero. By (1) the proportion of length-$`M`$ blocks
of $`I`$ containing no prefix element is at most
$`O(M^{-1/2}\log(2M))+o(1)`$. Here and below take $`M`$ fixed first
and arbitrarily large. The list has a fixed interval $`A`$ of $`4M`$
consecutive entries in **value**, since the number of holes in its
runs is sublinear. All members of $`A`$ precede every listed member of
$`NV`$ for all sufficiently large $`N`$, by finiteness of the prefix
ending at the last of these anchors.

For each full block in $`NV`$ containing a prefix element $`y`$, all
listed members of $`2y-A`$ precede $`y`$. Otherwise a progression
from an anchor through $`y`$ occurs in order. More precisely, for a block $`[u,u+M)`$, the entire
integer interval

```math
[2u-\min A-2M,\ 2u-\min A)
```

lies in $`2y-A`$ for every $`y`$ in that block. These test intervals
tile a single interval in $`T`$ of length $`2N|V|+O_A(M+1)`$ as the
blocks range over all full blocks inside $`NV`$. The fraction missed
by the prefix on that interval is at most

```math
O_V(M^{-1/2}\log(2M))+o(1)
```

since the holes in $`T`$ themselves cost $`o(N)`$. By the macroscopic
prefix estimate this bounds $`1-F_T(t)`$ as well. Taking $`M`$ large
gives (2).

In particular $`\limsup a_{k+1}/a_k\le2`$. Otherwise take
$`N=a_{k+1}`$ and a subsequence with $`a_k/N`$ converging to a value
strictly below one half. Taking $`T=I=I_k`$ contradicts (2).

## Arbitrary limits of the runs

We claim that for the actual runs

```math
d(I_k,I_{k+2})=O(n_k^{-\eta/2}\log(2n_k)).
\tag{3}
```

Otherwise choose indices where the quotient tends to infinity.
Pass to a subsequence on which the parity is fixed, and for each
fixed integer $`j`$ take diagonal limits

```math
b_j=\lim a_{k+j}/a_k .
```

All these limits are finite and strictly positive since all late
ratios are bounded above and bounded away from one. The intervals
$`B_j=(b_j,b_{j+1})`$ partition the positive real line up to their
endpoints and inherit the alternating colours.

Form the least equivalence relation on these indices closed under
the same rule as in the [periodic case](PERIODIC-RUNS.md#a-forced-repetition-in-the-real-pattern).
For three indices of the same colour, if $`i\sim j`$ and
$`(2B_i-B_j)\cap B_s\ne\varnothing`$, infer $`i\sim s`$.
Every equivalence has a fixed finite derivation. Thus for each
equivalent pair $`i,j`$ along this subsequence

```math
d(I_{k+i},I_{k+j})=O_{i,j}(n_k^{-\eta/2}\log(2n_k)).
\tag{4}
```

Indeed the finitely many interior witnesses give comparison windows
of lengths comparable to $`a_k`$, also comparable to all the associated
run lengths. Apply the reflection inequality (3) of the periodic case
and the triangle inequality along the derivation. No further shifts
of this limit pattern are needed.

Use unions of the intervals of each class as labels. The reflection
condition of the [doubling rigidity lemma](DOUBLING-RIGIDITY.md)
holds by construction. Moreover no label meets its double in positive
measure. Otherwise there are equivalent $`i,j`$ with $`2B_i`$ meeting
$`B_j`$ in an open interval, contradicting (2) and (4).
Consequently there is just one label per colour. In particular
$`0\sim2`$, contradicting the choice of subsequence by (4).
This proves (3).

The right side of (3) is summable since the run lengths are bounded
below by a geometric sequence. Hence the distribution functions of
the runs of each colour are uniformly Cauchy. But a finite prefix
containing every listed member of any fixed late run misses every
sufficiently distant run. As every late run has listed members, this
makes the distance one, proving the theorem.

All arguments apply in the index coordinates of any infinite arithmetic
progression, since passing to a sublist preserves avoidance and an
increasing affine change preserves progressions. Thus the necessary
lower limit one also holds on every such progression.
