# Reduction to long alternating intervals

By [selection](SELECTION.md), a positive measure of residues give
complementary waves throughout the positive real axis. Since the
character set is countable, on a positive-measure set $`Z`$ one
fixed oriented character $`\chi`$ describes red. The set may be
taken measurable. It suffices to test the two wave conditions and
the modulus of the first coefficient for almost every position,
and the interval result then gives the affine descriptions.

## 1. The frequency must tend to zero

In the notation of [the limit model](MODEL.md), $`\chi`$ vanishes
on $`S_1`$. Suppose otherwise. The restriction of the entire rational
line $`\mathbb Q\chi`$ to $`S_1`$ is injective, since the dual of
$`S_1`$ is torsion-free. Thus Haar measure on $`S_1`$ projects onto
Haar measure on the dual of $`\mathbb Q\chi`$. These are exactly the
coordinates $`(\chi/m)_{m\ge1}`$ determining the arc position and
index in [the index description](ORDERS.md).

In (1) of [the anchor inequality](MODEL.md#3-the-anchor-inequality),
integrate $`v`$ over $`S_1`$ and restrict the independent residues
$`z,z'`$ to $`Z`$. Given the $`S_0`$ coordinate, the two $`S_1`$
coordinates of $`u,2u-v`$ are independent uniform. Hence their
arc and index coordinates are independent uniform also, independently
of the given coordinate. Both positions have colour red with
probability $`1/4`$ and there both conditional colour probabilities
are one. The second red score must be at most the first.
Yet conditional on this event the two scores are independent with
the **same atomless law**. Indeed for each residue the red score law
is independent of real position by the affine wave description with
fixed index scores. A change of lift just translates the uniform
index. The residues have the same distribution, and atomlessness
holds at almost every fixed position by the limit model. This is a
contradiction.

The representative frequency $`\tau_{\chi,N}`$ therefore has a
choice of real lift tending to zero, while
$`N|\tau_{\chi,N}|\to\infty`$.

## 2. Passing to arithmetic progressions

For each integer $`i\ge2`$ choose a rational affine function
$`b+dx`$ such that for a positive measure of residues in $`Z`$ the
red indicator on $`[1,4]\times S`$ differs in integrated absolute
value by less than $`1/i`$ from

```math
1_{\{\chi(u)-b-dx\bmod1\,\in(0,1/2)\}} .
\tag{1}
```

Such a choice exists by the countable cover by rational approximations
of the affine starts. All the sets being tested are measurable by
integration. By differentiation along the increasing finite residue
partitions modulo factorials, choose one fixed class $`r\bmod q`$
where the relative measure of this good set exceeds $`1-1/i`$.
Take $`0\le r\lt q`$. The conditional average error there is at
most $`4/i`$.

For these fixed choices let $`N`$ tend to infinity along the extracted
subsequence. In the original colouring on this residue in
$`[N,4N]`$, all but at most $`(4/i+o(1))N/q`$ integers agree with
the red test

```math
n(\tau_{\chi,N}-d/N)-b\bmod 1\ \in(0,1/2).
\tag{2}
```

This is just convergence of the marked limit on a continuity set.
The class is clopen and the two arc boundaries have measure zero.

Restrict the lists to $`n=qm+r`$, $`m\ge1`$, then relabel by $`m`$.
This gives two lists with the required avoidance on the positive
integers again. Put

```math
M=\lfloor N/q\rfloor,\qquad P=1/(q|\tau_{\chi,N}-d/N|).
```

For fixed $`i`$ we have $`P\to\infty`$ and $`P/M\to0`$. Up to a
shift of the arc caused by $`r`$ and a reversal if the frequency is
negative, (2) tests $`m/P`$ modulo one. Rounding changes the window
at only a bounded number of positions.

Every colour in the relabelled lists meets each fixed arithmetic
progression infinitely often. Otherwise the other contains an entire
infinite progression, which cannot be enumerated in this way. Restrict
to that progression, take its first listed term as anchor and a
larger term as middle, and reflect the anchor about the middle.
The new term is larger but must occur earlier. Iterate with the same
anchor for an infinite descent of ranks.

For this $`i`$ mark one entry of each colour in each residue modulo
$`i!`$. These are fixed before taking $`N`$ large. Take $`N=N_i`$
so late that all the following hold.

* The error in the relabelled window is at most $`6M/i`$.
* $`P>i`$ and $`M>iP`$.
* All marked entries and all entries listed up to them in their
  respective lists have values less than $`P/i`$.

This diagonal choice gives a sequence of pairs of lists, allowed to
vary with $`i`$, with parameters $`M_i,P_i`$ and starts $`b_i`$
such that on $`[M_i,4M_i]`$, off $`o(M_i)`$ exceptions,

```math
C(m)=R\quad\Longleftrightarrow\quad
m/P_i-b_i\bmod1\ \in(0,1/2).
\tag{3}
```

The early entries in the last bullet will allow independent residue
choices without assuming that ranks in different lists or at different
scales can be compared.
