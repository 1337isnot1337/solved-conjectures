# A seven-adic restriction on the first rooted shell

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Overlapping exteriors](OVERLAP.md) · [Sources and verification](cut_sources.md) · [Finite checks](check_cut_theta.py)

**Partial result, 12 December 2026.** In any one fixed maximal seven-extension, there is at most one compatible checkerboard direction at a vertex. A compatible signed Fano configuration excludes checkerboards at all fourteen of its sites and at all 28 tips of its edges. Applied to [Yongxian Zhang's rooted lattice before dyadic saturation](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/rooted-unsaturated-dyadic.md), the bound for the first possible nonzero shell becomes
```math
F_3(o)\le \max(2,f_o),\qquad
\sum_o F_3(o)\le198.
```
Here $f_o$ is the number of oriented compatible norm-14 fields nonzero at $o$. With one compatible Fano direction the sum is at most 142, and with two at most 170. No assumption on the shortest vector of a translated lattice is required. These inequalities alone do not decide existence.

## Setup and the cuts

Let $A$ be the adjacency matrix of a hypothetical graph with parameters $`(99,14,1,2)`$. Take the root $o$ and the [usual labels](OVERLAP.md#three-exteriors). Write $Y$ for the fourteen neighbors, paired into seven axes, and $X$ for the other 84 sites, labelled by unordered nonmate pairs of $Y$. For each anchor $i\in Y$, write $`\bar i`$ for its mate. Signs $`\sigma_i=\pm1`$ on $Y$ must be opposite on mates. Define
```math
C_\sigma(o)=0,\qquad C_\sigma(i)=0\quad (i\in Y),\qquad
C_\sigma(ij)=\sigma_i\sigma_j\quad (ij\in X).
```
A checkerboard direction is the pair of opposite fields $`\pm C_\sigma`$ when $`AC_\sigma=-4C_\sigma`$.

The compatibility assumption can be formulated without a choice of lattice coordinates. Set $d_i=(3I-A)e_i$ for any site $i$. Fix a totally isotropic subspace $H$ for the dot product over the field of seven elements, containing all $d_i-d_j$ reduced modulo seven. An integral field $t$ with $At=-4t$ is compatible if its reduction belongs to $H$. In particular compatible fields have mutual dot products divisible by seven. The span required in $H$ is itself totally isotropic, since
```math
(3I-A)^2=7(3I-A)+2J.
```
Every integral field is orthogonal to this span modulo seven. The usual integral seven-extension uses exactly this condition on the preimage of its isotropic subgroup. Equivalently, in the graph evaluation coordinates the unscaled lattice pairing of two such fields is their ordinary dot product divided by seven. The factor eight in the rooted construction is a unit at seven. We use the **same** compatibility condition for all roots.

For two orientations, let $D$ be the set of axes on which they differ. Changing all signs preserves the product, so take $d=|D|\le3$. Their products disagree precisely on the labels crossing from $D$ to its complement. This is the symmetric difference of two triangle exteriors for $d=2$, and the 48 single-axis sites of three exteriors for $d=3$. There are $4d(7-d)$ such sites. The two fields therefore have dot product
```math
84-8d(7-d)\in\{36,4,-12\}\quad(1\le d\le3).
```
None is divisible by seven. This proves the stated uniqueness. Directly in Zhang's notation the evaluations are $`2C_\sigma,2C_\tau`$, whose dot product must be divisible by 56 by integrality of the chosen rooted lattice and the frame identity. This gives the same exclusion.

## Interaction with signed Fano fields

By the [norm-14 description](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/shortest_vectors.md), a norm-14 integral field is $b=1_P-1_N$ on two independent seven-sets with four opposite neighbors per site. Any two sites on one side have both common neighbors on the other. A vertex outside sees at most one of each, and the counts are equal. Suppose $b$ is compatible.

First let $o\in N$, reversing $b$ if necessary. Four neighbors of $o$ are in $P$ and are on four different axes. Their six unordered pairs label the other six sites of $N$, since each such site shares exactly two positive neighbors with $o$. Each remaining anchor sees $o$ and exactly one member of $P$. The four mates of the positive anchors already see their corresponding positives. The last three members of $P$ thus have labels partitioning the six anchors on the three unused axes into pairs.

The sum of sign products of the six labels in $N$ is $`(s^2-4)/2`$, where $s$ is the sum of the four positive anchors' signs. This gives $6,0$ or $-2$. The three labels in $P$ have sign products multiplying to $-1$, since the six anchors comprise three mate pairs. Their sum is one or minus three. Thus
```math
C_\sigma\cdot b\ \in\ \{-6,0,2\}+\{1,-3\}
```
and cannot be divisible by seven.

Now take a root outside the support seeing a positive anchor $i$ and a negative anchor $j$. Six positive and six negative entries remain in $X$. Compatibility requires $C_\sigma\cdot b$ to be zero, because it is even of absolute value at most twelve. The positive and negative six-sets therefore have equal numbers of each product sign. The product of all twelve signs is one. On the other hand the anchor equations, with $B$ the anchor-by-label incidence matrix and $M$ the mate permutation, give
```math
B b_X=-(4I+M)b_Y.
```
Thus modulo two the twelve labels use precisely $`\bar i,\bar j`$ an odd number of times. The product of all twelve signs is $`\sigma_{\bar i}\sigma_{\bar j}=\sigma_i\sigma_j`$. This forces equal signs on $i,j$.

In particular $i,j$ cannot be mates. The third site on a triangle through a Fano edge, its tip, has precisely this forbidden mate pair. Each of the 28 Fano edges has a distinct tip outside the support, by the outside-neighbor bound. This proves the exclusion on 42 sites. At each of the 42 further roots seeing a nonadjacent positive-negative pair, the equal-sign condition still applies.


## The first possible rooted shell

Here are details connecting the compatibility test to $F_3$. We use Zhang's [rank-30 projected frame](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/rooted-rank32.md) and the [dyadic residue calculation](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/rooted-unsaturated-dyadic.md). The latter's checker and the new finite checks are identified in the [receipt](cut_sources.md). The count is in the lattice before any dyadic enlargement.

Write $Q$ for the Gram matrix of the 84 projected marks scaled as in that calculation. With the present incidence convention and $A_X=A[X]$,
```math
Q=24I-8A_X+2J-3B^{\mathsf T}B-B^{\mathsf T}MB,\qquad Q^2=56Q.
```
Extend the mark lattice at seven by a maximal isotropic subgroup and leave it unchanged elsewhere. Its shell of squared length six evaluates injectively to compatible integral fields $y$ of squared length 336 vanishing on the closed root neighborhood. The local condition at two is that $y_X$ belongs to the image of $Q$ modulo eight. Equivalently,
```math
y_{ij}\equiv l_i+l_j\pmod 8,\qquad
l_i=\lambda-3t_i-t_{\bar i},\qquad 2\lambda=\sum_i t_i
```
for some integral $t$ on $Y$ of even sum. Indeed the image of $B$ over the integers consists of all such $t$. Taking differences of two labels with an endpoint in common gives all coordinate differences, and any label gives a vector of sum two. The displayed residue condition follows from the formula for $Q$. For sufficiency at two, if $y_X-Qc=8b'$ then $Qb'=56b'$ and $8b'=Q(b'/7)$. All primes other than two and seven are unimodular since $Q^2=56Q$.

The residue calculation gives just two possible shapes at length 336 up to axis and mate names, sign and adding four to every $l_i$ modulo eight.

1. Every mate pair has residues $`(1,5)`$. Minimal absolute values already cost 336, giving exactly twice a checkerboard up to sign.
2. Four pairs have residues $`(0,2)`$ and three $`(7,7)`$. Use $-1$ for residue seven. Equality in the row bounds gives $-4$ on the six labels joining two anchors of value two and $+6$ on a matching of the six anchors of value minus one. Other entries are $l_i+l_j$. Consequently
```math
b=\frac{y+\sum_{i\in Y}l_i d_i-2d_o}{8}
```
is a signed Fano field with value $-1$ at $o$. Indeed its signs and support are precisely the ones described above, and $`(A+4I)d_i=-2\mathbf1`$ with $`\sum l_i=2`$ gives the eigen-equation. Compatibility follows since $H$ contains all differences of the $d_i$.

For the second shape, $b$ determines the sign-normalized $y$ uniquely. The four positive anchors determine the anchor values two, their mates get zero, and all other anchors get minus one. Thus each compatible Fano direction through $o$ contributes at most one antipodal pair. Conversely each such $b$ gives $y$ by the same formula in reverse. The required residue representation is realized by $`\lambda=-1`$, with $t$-pairs $`(-2,3)`$ once and $`(-1,0)`$ three times on the four active pairs, positive anchor first, and zero elsewhere. The reverse checkerboard construction takes six $t$-pairs $`(-1,1)`$ and one $`(0,-2)`$, positive sign first, again with $`\lambda=-1`$. These reverse constructions are in the chosen extension when the corresponding field is compatible. The local criterion above applies at two, and the choice of $H$ is exactly the remaining test at seven.

If $c_o$ counts compatible checkerboard directions, we have therefore
```math
F_3(o)=2c_o+f_o,\qquad c_o\le1,\qquad c_o f_o=0.
```

Compatible Fano directions are mutually orthogonal. For example any three sites of a sign side determine the two sides by closing under common neighbors of same-side pairs, as in the [level-seven argument](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/level_seven.md). Distinct directions thus have dot product of absolute value at most four, which must be divisible by seven. By the [four-root exclusion](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/four-root-exclusion/README.md), also [Rannou, Theorem 1.1](https://doi.org/10.83249/drp3-ga44), the number $r$ of compatible directions is at most three. They contribute $28r$ oriented site incidences in all. If $r=0$, the sum of the $F_3(o)$ is at most $2\cdot99$. Otherwise just one compatible direction already excludes checkerboards at 42 sites, giving the upper bound $`2(99-42)+28r`$. This proves the assertions. The same bounds hold for the reciprocal coefficient at index 21 by [Zhang's seven-duality identity](https://github.com/mxym/math/blob/08aa76b1bf8930a5745eb02af9cf49525ec1d5f9/research/conway-99/unpublished-neighbor-sieve/rooted-dyadic-reciprocal-gap.md).

## Linear tests from other integral labelings

There is also an orientation test using any integral $b$ with $`Ab=-4b-2a\mathbf1`$ and $`b\bmod7\in H^\perp`$. Write $`\sigma_i=(-1)^{u_i}`$. Since $`\sum b=-11a`$, the equations at the root and its neighbors give
```math
\sum_{x\in X} b_x=-9a+3b_o,\qquad
Bb_X=-(4I+M)b_Y-(2a+b_o)\mathbf1 .
```
Reducing the product signs modulo four and using $`\sum u_i=7`$ gives
```math
C_\sigma\cdot b\equiv -a+b_o+2u^{\mathsf T}M b_Y\pmod4.
```
If $a$ and $b_o$ have the same parity and $`\sum_{x\in X}|b_x|\lt14`$, compatibility forces the dot product to vanish. Thus every such labeling supplies a linear equation
```math
u^{\mathsf T}M b_Y\equiv (a-b_o)/2\pmod2
```
on the seven orientation choices. Inconsistent equations would exclude a checkerboard at that root in that extension. No checkerboard is assumed to exist.
