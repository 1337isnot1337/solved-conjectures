# Binary orders on profinite residues

Here $`K=\widehat{\mathbb Z}`$ is the profinite group and $`\omega=1`$.
The [selection argument](../../SELECTION.md#4-rigidity-and-passage-to-orders)
gives a score $`f_C`$ on this group for each colour with positive
integrated weight at almost every residue and with the strict
progression prohibition. The part of this proof from a uniform
score to a binary order applies also to the uniform rank in
[the index order lemma](../../ORDERS.md), independently of selection.

## 4. The group order

The distribution of $`f_C`$ for Haar probability is equivalent,
in the sense of mutual absolute continuity, to Lebesgue measure on
$`[0,m_C]`$. Indeed each group point has a positive integrated
weight of this colour almost everywhere and the weighted law was
computed in [the limit model](../../MODEL.md#1-coordinates-and-scores). Change scores by the Haar distribution
function separately for each colour. It is continuous and strictly
increasing on that interval. Extend strictly increasingly beyond
it if needed, so finite comparisons still hold. Write $`S_N(n)`$
for the changed finite scores and $`F_C`$ for the changed limiting
function. Thus $`F_C`$ has uniform law on $`[0,1]`$.

We show that $`F_C`$ is a binary order. It assigns the two halves of
$`[0,1]`$ in some order to the two parity classes. Within each class
it assigns the two halves of its interval in some order to the two
child classes, and so on. In particular it has a continuous version
depending only on the 2-adic residue.

Fix a coset of $`J=2^jK`$ and a rational threshold for $`F_C`$.
Let $`b_0,b_1`$ be the two proportions below threshold in its
two children. Start a row of $`2M`$ terms at a random Haar point
in the coset, with independent Haar step $`v`$ in $`J`$. For almost
every such sample there are no score ties and the score order avoids
three-term progressions of indices. Indeed any two distinct positions
have joint law absolutely continuous with respect to product Haar
since the difference multiplier has finite-index image. The group
triple prohibition therefore applies also to all subprogressions,
and ties are null by atomlessness.

We may choose a generic step so that the proportions below threshold
on the even and odd indices of a sufficiently long row are arbitrarily
close to the two child proportions in some order, for some start.
Here is a justification allowing all the odd residue factors of $`K`$.
Approximate the threshold indicator on the coset in $`L^2`$ by a finite
character polynomial on $`J`$ after translation. For the step choose
$`v`$ in the nonzero class modulo $`2J`$ such that every character
in the polynomial nontrivial on $`2J`$ has nonzero value modulo one
on $`2v`$. These restrictions have positive measure. For infinite
order characters the exclusions are Haar-null. For the finite ones
take $`v`$ congruent to the generator $`2^j\omega`$ modulo $`dJ`$
for a common multiple $`d`$ of two and their orders. Also require
the almost-sure row properties for almost every start for all lengths.

The means of the polynomial along either half-row converge uniformly
to its corresponding child average by geometric summation. For the
error the $`L^2`$ norm over starts of a row average is at most
the original approximation error, by translation invariance. The
same bound holds for the child-averaging projection. Arbitrarily
small approximation error and then large $`M`$ give the desired
rows. But [Sharma's parity bound](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v16i1r63/pdf#page=12)
puts the first $`M-6`$ entries of any such order in one parity of
indices. Hence every prefix has one parity of proportion at most
$`6/M`$ or at least $`1-6/M`$. For a self-contained alternative, take
the central $`2M`$ positions of a row three times as long. The
odd ladder argument of [real atomicity](../BOUNDED-LAG.md) compares
any two central indices at odd distance by the same sign as the
first index and its right neighbor. Indeed there is room for the
whole reflected ladder on both sides of that first index. Signs
alternate on the row, so one parity precedes the other on the
central indices. Their averages admit exactly the same approximation
since moving the initial point preserves Haar measure. Either
argument gives

```math
\min(b_0,1-b_0,b_1,1-b_1)=0 .
```

The two child laws are atomless. Their closed intervals from
essential infimum to essential supremum cannot overlap in positive
length, by applying the last conclusion to a rational threshold.
The uniform parent law therefore splits into two uniform half
intervals. Starting at the root and iterating proves the binary order
assertion. Use the continuous versions given by nested intervals
in what follows.

In particular on every compact rescaled window and for every
$`\varepsilon>0`$, all but $`o(N)`$ integers satisfy

```math
|S_N(n)-F_{C(n)}(n)|\lt\varepsilon .
\tag{1}
```

Here and below integer arguments refer to the ordinary residues.
To see (1), the dyadic coordinates of the marked limit are the
actual residue coordinates and its scores are on the graphs of
the continuous versions. Test the complementary closed event,
or first approximate the functions by finite residue levels.
This gives no uniform estimate over the exceptional integers.
