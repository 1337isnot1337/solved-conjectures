# A finite obstruction to passing from prefix density to natural density

[Issue 1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813) · 12 December 2026 · written research result

For a list of positive integers let $P_j$ be the subset sums of the
first $j$ entries, including zero, and $S_j$ their total weight.
The [finite-prefix lemma](../erdos-124/cutoff/prefix-density.md)
shows that under the bounded-gap hypothesis the full-prefix densities
have a limit. [Erdős's question, reported by Ruzsa on p. 169](https://www.impan.pl/shop/publication/transaction/download/product/107061#page=1),
asks about the density of the infinite set of sums.

**Finite theorem.** There are strictly increasing finite lists of positive
integers, with a cut after $r$ entries and another $n$ entries after the
cut, and integers $x$ tending to infinity, for which all of the following
hold as the lists vary.

* Every term after the cut is at most the sum of its predecessors.
* Uniformly for $0\le l\le n$,
  $`|P_{r+l}|/(S_{r+l}+1)=1/2+o(1)`$.
* $`|P_{r+n}\cap[0,x)|/x=1-o(1)`$, although
  $`\max a_i=o(x)`$ and $`x=o(S_{r+n})`$.
* The first $r$ terms can themselves be split at an earlier cut,
  with total weight before that cut arbitrarily small relative to
  $S_r$. From that earlier cut on, every new term is at most the
  preceding total, and all full-prefix densities are $1/2+o(1)$.

Thus even stable full-prefix densities on an arbitrarily long range
of scales, containing the cutoff deep inside it, do not by themselves
give a uniform upper bound on the initial density.
The early construction has no common bound on the overshoot
$`a_{j+1}-S_j`$. These are different lists, leaving the infinite
bounded-gap question open.

The starting observation in the [earlier discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1813)
used a rare tail of a digit sum and translations of prescribed cardinality.
Here the starting set of the translations is **itself a set of subset sums**,
has density asymptotic to one half, and the construction works in the
integers. The main step is to arrange that the rare tail makes a second
choice available for a parity coordinate.

## 1. Translations of a rare set

Take large even squares $m$, set $n=m^8$, $`\delta=m^{-1/2}`$,
and work in $`H=(\mathbb Z/m\mathbb Z)^n`$. Write $u(v)$ for the
sum of least nonnegative representatives of the coordinates,
$`\mu=n(m-1)/2`$, and $Z(v)$ for their number of zeros.
For $I\subseteq[1,n]$ let $e_I$ be the indicator vector.
Define
```math
 B=\{v:u(v)\ge\mu+(1-\delta)n\}\ \cup\ U\ \cup\ V ,
```
where $U,V$ are the coordinate subgroups supported on the first
and last halves respectively. In particular $B+B=H$ and $0\in B$.

For uniform $v$ the following properties hold outside probability
$`o(1/m)`$.

1. For every $`2n/m\le h\le\delta n/4`$ there is an $I$ of size
   $h$ with $`v-e_I\in B`$.
2. No $I$ of size $`2\delta n\le h\le(1-2\delta)n`$ has
   $`v-e_I\in B\cup(-B)`$.
3. No $`I\subseteq[1,n/2]`$ of any size, including zero, has
   $`v-e_I\in B\cup(-B)`$.

Indeed require $`|u(\pm v)-\mu|\le\delta n/8`$,
$`|mZ(v)-n|\le\delta n/8`$ and at most $`3n/(5m)`$ zeros
in the first half. The variances of the digit sums are at most
$nm^2$ and those of zero counts at most $n/m$. Chebyshev's inequality
gives total failure probability $`O(m^2/(\delta^2 n))=o(1/m)`$.
Avoid also the event that either half consists only of zeros and ones,
of probability at most $`2(2/m)^{n/2}`$. This excludes reaching
either coordinate subgroup with any $I$.

The exact change is
```math
 u(v-e_I)-u(v)=m\,|\{i\in I:v_i=0\}|-h .
```
For property 1 choose all zeros, then pad to $h$. The gain is at least
$`(1-3\delta/8)n`$. For property 2 the gain is at most
$`(1+\delta/8)n-h`$, and that from $-v$ to $-v+e_I$ is at most $h$.
For property 3 the corresponding bounds are $3n/5$ and $n/2$.
These prove the assertions for large $m$.

## 2. Making the starting set from two-choice labels

Take a list of two copies of every member of $B$, followed by
$`2|B|+4`$ additional zeros. Its length is $`N=4|B|+4`$ and
let $w$ be its sum. The sums of exactly $k$ labels equal $H$
for $2\le k\le N-2$. In the lower half choose two labels by
$B+B=H$ and pad by zeros. In the upper half take complements.

Set $T=N-3$, which is odd, and $K=mT$. Use the group
```math
 G=\mathbb Z/2\mathbb Z\ \times
   \prod_{j=1}^K\bigl((\mathbb Z/T\mathbb Z)\times H\bigr).
```
For each of the $K$ factors place a copy of the list in it.
Each label contributes one to the shared parity and one to its
own count modulo $T$, together with its value in that copy of $H$.
Its other entries vanish. Write $A$ for all subset sums of these labels.

For prescribed count $0\le t\lt T$ and vector $v$ in one factor,
at least one parity is possible. In fact the only candidates for
the actual label count are $t$ and $t+T$ when the latter is at most
$N$. One candidate in $[2,N-2]$ always works. The other gives the
opposite parity and is possible precisely in the following cases.

| Count $t$ | Condition for the second parity |
|---|---|
| 0 | $v=0$ |
| 1 | $v\in B$ |
| 2 | $v\in w-B$ |
| 3 | $v=w$ |

In a product position, one factor admitting both parities suffices.
Otherwise the parity is determined by the counts alone.

Now take $n$ further labels $g_i$ with zero parity and counts,
and the same $i$-th unit vector in each copy of $H$. Let
$`A_{l,h}=A+\{\sum_{i\in I}g_i:I\subseteq[1,l],\ |I|=h\}`$.
Write $d$ for normalized counting measure on $G$. We obtain
```math
 \begin{aligned}
 d(A_{n,h})&=1-o(1) &&(2n/m\le h\le\delta n/4),
 \\ d(A_{l,h})&=1/2+o(1) &&(0\le h\le l\le n/2),
 \\ d(A_{l,h})&=1/2+o(1) &&(2\delta n\le h\le (1-2\delta)n,\ h\le l\le n).
 \end{aligned}                                                    \tag{1}
```

For the first line, a given factor has count 1 and satisfies property
1 with probability $`(1-o(1))/T`$. The probability of no such factor
is at most $`\exp(-(1-o(1))m)`$. Choose the common mask using that
one factor. All other factors admit their baseline parity regardless
of the mask. For the other lines, a factor has to have one of the four
exceptional counts and fail the corresponding exclusion in Section 1,
using $v$ or $v-w$. The union bound over $K$ costs
$`(4K/T)o(1/m)=o(1)`$. The baseline parity depends only on the
counts, even as the mask varies. Thus (1) is uniform.

In particular
```math
 \frac1{l+1}\sum_{h=0}^l d(A_{l,h})=\frac12+o(1)
 \qquad(0\le l\le n).
 \tag{2}
```
When $l>n/2$ only $`O(\delta n+1)`$ terms need the trivial bound.

## 3. Passing to one cyclic group

Here is a general device for transferring all these support counts.
List the cyclic coordinates of $G$ with moduli $q_j$, putting the
parity first. Let $J$ be their number and $b$ the total number of
labels, including the $g_i$. Pick a power of two $R$ so large that
$`Jb/R\le 1/m`$. Use mixed radices $q_j R$, place values
$`D_j=\prod_{i\lt j}q_iR`$, and modulus $`D=\prod_j q_jR`$.
Encode each label using its least nonnegative coordinate representatives
as digits at those place values. Add to the starting labels the fillers
```math
 q_jD_j\,2^a\qquad(0\le a\lt\log_2 R)
```
for each $j$. Thus the filler contribution in a digit is $q_j$ times
any integer from 0 to $R-1$.

Consider a target in $`[0,D)`$ whose digits $z_j$ all have
$`\lfloor z_j/q_j\rfloor\ge b`$. Its membership in the cyclic
version of any $A_{l,h}$ is equivalent to membership of
$`(z_j\bmod q_j)_j`$ in the original $A_{l,h}$.
Indeed the raw selected digit sum $p_j$ before fillers satisfies
$`0\le p_j\lt bq_j`$. When the residues match we can fill to $z_j$
exactly. Conversely work upwards from the lowest place. With no
incoming carry, an outgoing carry would force
$`p_j+q_j(R-1)\ge z_j+q_jR`$, which is impossible. This argument
also excludes a wrap at the very top. The omitted targets occupy
at most $Jb/R$ of the modulus, and projection to the original
coordinate residues is uniform on all targets. Thus every density
changes by at most $1/m$. Denote the resulting cyclic sets by
$`C_{l,h}`$ and their densities by $d_D$.

## 4. Integer weights and the two scales

Lift the starting labels to distinct positive integers in their
residue classes modulo $D$. They have nonzero residues. Let $F$
be the sum of these lifts and take them large enough that $F\ge D$.
Write $c_i\in[0,D)$ for the encodings of $g_i$, which are distinct.

Add the weights $`D,2D,\ldots,2^{p-1}D`$ to the starting list,
and put $`L=(2^p-1)D`$. Take $p$ so large that
$`(F+nD)/L\le 1/m`$. This finishes the first $r$ weights.
Use $`L+c_1,\ldots,L+c_n`$ as the last weights, in increasing
order. The unit vectors can be numbered in increasing order of
their encodings, with the coordinate order the same in every copy.
Sort the starting list as well. There are no ties. Every last
weight is at most $L+F$, the starting total.

For the prefix with $l$ last weights included, the sums using exactly
$h$ of those weights lie in
$`[hL,(h+1)L+F+nD]`$. Inside
```math
 [hL+F+nD,(h+1)L)
```
they are precisely the integers with residues in $C_{l,h}$.
A witnessing choice of the original lifts and $h$ last weights
leaves a multiple of $D$ between 0 and $L$ to be filled by the
binary weights. No other layer can enter this interval.
Therefore the density through the whole prefix is the left side
of (2) with $d_D$ in place of $d$, up to an error
$`O((F+nD+1)/L)`$ uniformly in $l$. For the initial interval take
```math
 x=\lfloor\delta n/4\rfloor L .
```
All but an $`O(1/(m\delta))`$ proportion of its layers satisfy the
first line of (1). This proves the asserted initial density and
the two scale comparisons.

Finally take an earlier cut after all original lifts and sufficiently
many binary weights that their combined binary sum $L_0$ exceeds
$mF$. Increase $p$ at will to make $L_0/L$ arbitrarily small.
Each further binary weight equals the preceding binary sum plus
$D$, at most the preceding total. The same layer estimate with
$l=0$ and the current binary sum in place of $L$ proves the
additional prefix assertion.

## Limits and checks

The arbitrary positive lifts in Section 4 can create large early
gaps. The argument does not produce nested lists with a uniform
bound on those gaps. In particular it does not contradict the
[quadratic](README.md) or [product](product.md) sufficient conditions.
[Hegyvári's density realization theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa69/aa6923.pdf)
allows an unrestricted sequence. Here the point is the uniform
control on the full-prefix densities throughout the long final range.

The [finite check](check_finite.py) tests the count and parity choices,
the digit estimates, and the passage through carries and integer
layers on small models. A run on 12 December 2026 checked 36,744 digit
and mask cases, 4,176 parity cases, 912 guarded cyclic positions and
1,597,220 integer positions. No independent review or Lean verification
is claimed.
