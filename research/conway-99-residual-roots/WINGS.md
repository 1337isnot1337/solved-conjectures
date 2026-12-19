# Deleting two more sites at an intersecting triangle

**Partial theorem, 12 December 2026.** This is a restriction on any solution of [Conway's problem](https://github.com/1337isnot1337/solved-conjectures/issues/1352). No connectivity, symmetry, lattice minimum or rank hypothesis is imposed. The existence question remains open.

Let $A$ be the adjacency matrix of an $`\mathrm{srg}(99,14,1,2)`$. Choose distinct triangles $\Delta=opq$ and $\Delta'=ouv$ meeting at $o$. Start with $L=N[p]\cup N[q]$. Let $F$ be adjacency on the 72 sites outside $L$ and let $Z$ be adjacency on the 70 remaining after also removing $u,v$. Write $g=1$ if the two triangles belong to a common induced three-by-three rook grid, and $g=0$ otherwise. Put $S=I+2A-J$ and $r=\mathop{\mathrm{rank}}_{\mathbb F_7} S$.

1. Project the integral $3$ and $-4$ eigenvectors of $A$ vanishing on $L$ onto $u,v$. Modulo seven the first projection is onto. The second is onto unless $g=1$, when its image is the line of pairs with sum zero. The corresponding integral indices in the plane or sum-zero line are prime to seven.
2. The 70-site principal submatrix of $S$ has rank $r-1$ over $`\mathbb F_7`$, unchanged from the 72 sites. The multiplicities of $3,-4$ in $Z$ over the reals are $27,17+g$.
3. Write $\delta$ for the product of the nonzero Smith factors. With $j_+,j_-$ the respective projection indices from part 1,
```math
\begin{aligned}
\delta(3I-Z)&=\delta(3I-F)\,j_+^2,
\\ \delta(4I+Z)&=(36/35)^g\,\delta(4I+F)\,j_-^2 .
\end{aligned}
```
Their valuations at seven are $44-r$ and $54-r-g$ respectively.

[Reconstruction from the 70 sites](SEVENTY.md) is separate and works also for two nonmates. The modular assertions here use the mate hypothesis.

## Reduction to short restrictions of wing words

Use the three 12-point wings $X,Y,Z_0$ of $\Delta$, the private neighbors of $o,p,q$ respectively. Each is internally matched and there is a perfect matching between any two by [the edge calculation](EDGE.md). The remaining 60 sites form the triangle exterior $U$. Each point of $U$ meets each wing in a nonmate pair. Each such pair occurs once since it has one parent in common and needs one more common neighbor. Each wing site occurs in ten exterior contacts. In particular $F$ lives on $X\cup U$ and $u,v$ are mates in $X$. Write $D$ for adjacency on all 36 wing sites. It is cubic.

Write $\mathcal F_\pm$ for the full integral eigenlattices, with $+$ for $3$ and $-$ for $-4$. Use bars for their reductions at seven. Both are primitive. Since $99$ is a unit, taking orthogonals for the ordinary dot product gives
```math
\overline{\mathcal F}_\pm^\perp
=\langle\mathbf1\rangle\oplus\overline{\mathcal F}_\mp.
```
Indeed the integral orthogonality persists and the dimensions add up. The image $C$ of $S$ lies in both reductions. On the centered subspace $S$ equals both $2(A-3I)$ and $2(A+4I)$ modulo seven, and these integral operators take centered integral vectors to the two eigenlattices. Conversely each reduction is contained in $\ker S$.

By [the 27-column theorem](EDGE.md), restriction to $L$ has rank at least 25 on each reduction since $C$ already attains that rank. Both real ranks are 25 by [the residual spectrum](README.md#5-the-residual-spectrum-at-two-roots). Hence the integral eigenfields vanishing on $L$ reduce onto the corresponding shortened spaces. To test surjectivity onto $u,v$, it suffices to find all linear functionals on those two sites vanishing on the shortening. By taking the orthogonal of an intersection they are exactly the restrictions to $u,v$ of the opposite reduction plus constants supported on
```math
L'=L\cup\{u,v\}.
```

Put $s_i=(4I+A)e_i$. The stars belong to either reduction plus constants by subtracting the constant part of $e_i$ and using the preceding centered operators. From any kernel word supported on $L'$, clear its three triangle coordinates with $s_o,s_p,s_q$. Their triangle matrix $3I+J$ is invertible modulo seven. The resulting word $f$ is supported on the wings, and is constant, say $h$, on $`X\setminus\{u,v\}`$. The triangle equations of $Sf=0$ imply that each wing sum is four times the total sum. Thus the total and all three wing sums vanish. In particular if the starting word belonged to either reduction plus constants then $f$ is in the same reduction. If it belonged to $C$ then the clearing used coefficient sum zero since each star has sum 18, and star differences belong to $C$. In that case $f$ is still in $C$.

If $f$ is zero on $X$ it is zero everywhere by the 27-column theorem since it vanishes at $p,q$. If it is constant on all of $X$ then that constant is zero. Otherwise interchange $u,v$ if necessary and rescale. On $X$ we have
```math
f_X=h\mathbf1+e_u+\beta e_v,\qquad h=-3(1+\beta)\pmod7 .
```
The two deviations are the original coefficients at $u,v$ after the same normalization.

There is an explicit possibility when $g=1$. Each point outside a grid $H$ has at most one neighbor in it since all common-neighbor counts inside are full, hence exactly one by counting the 90 leaving edges. Therefore
```math
f_H=\mathbf1_H-\tfrac16(s_o+s_p+s_q)
```
is a $3$-eigenvector over the rationals, using $(A-3I)s_i=2\mathbf1$. It vanishes at $\Delta$ and off the wings. It has six entries $5/6$ and thirty $-1/6$, so squared norm five. It reduces into the plus reduction with $\beta=h=1$. Here a grid through the given triangles has forced corners, the four second common neighbors of the nonmate pairs between $p,q$ and $u,v$.

We prove that the only possible nonzero normalized $f$ in the plus reduction is this grid vector, and that none occurs in the minus reduction.

## Two cycle equations and two integral tests

Subtract $h$ on all 36 wing sites. Denote the shifted coefficients on $Y,Z_0$ by $y,z$, numbering along their cross edges so that $Y_i$ meets $Z_i$. Write $M,N$ for the respective mate involutions. The matches of $u,v$ are $Y_a,Y_b$ and $Z_c,Z_d$. Let $\sigma$ be the permutation pairing the two matches of each $X$ site, so $\sigma(a)=c,\sigma(b)=d$.

Since $Df=3f$ on the wings and $D$ is cubic, subtraction of the constant there preserves the equation. Thus
```math
\begin{aligned}
(3I-M)y-z&=e_a+\beta e_b,
\\ (3I-N)z-y&=e_c+\beta e_d,
\\ y_a+z_c&=3-\beta,
\\ y_b+z_d&=3\beta-1.
\end{aligned}
```
On the other ten positions $y_i+z_{\sigma(i)}=0$. In particular the two remaining multisets of $y$ and $-z$ match.

Lift the entries of $f$ arbitrarily to integers, using the same letter. Put
```math
n=f^{\mathsf T}f,\qquad q=f^{\mathsf T}(3I-A)f .
```
Membership in the plus reduction requires $q=0\bmod49$. Membership in the minus reduction requires $7n-q=0\bmod49$. Indeed for either condition the chosen lift differs from a genuine null vector for the corresponding symmetric operator by a multiple of seven. The quadratic value is then divisible by 49. To compute $q$ one can omit $h$ since $3I-D$ kills constants. In particular $q$ needs no further information about $\sigma$, as the shifted $X$ entries outside $u,v$ are zero.

The first [enumerator](wing_words.cpp) traverses the eleven partitions of six, which describe the alternating cycles of $M,N$ just as in [the edge proof](EDGE.md#1-the-edge-incidence-problem). On each component of the graph on $Y,Z_0$ the first two equations are a cyclic recurrence
```math
w_{i+1}=3w_i-w_{i-1}-\mathop{\mathrm{source}}_i .
```
Try all 49 initial pairs and test closure after one lap. Take all products of the component solution sets. For each $\beta$ and all $a\ne b,c\ne d$, impose both marked equations and the multiset test. The [driver](wing_rank.py) rechecks the equations on every output. It gets 14,840 words including marker choices, 2,956 passing the plus test and 1,152 passing the minus test, with no intersection.

### Single-row exclusions

A pair $Y_i,Z_j$ has to share exactly
```math
2-[j=i]-[j=M(i)]-[j=N(i)]-[j=\sigma(i)]
```
contacts in $U$. Negative counts are impossible. In particular check the two prescribed matches. The ten exterior points seeing $Y_i$ meet $u$ and $v$ respectively
```math
l_i=2-[i=a]-[i=b]-[i=M(a)]-[i=c],\qquad
m_i=2-[i=b]-[i=a]-[i=M(b)]-[i=d]
```
times. These are again the demands after accounting for known adjacencies and common neighbors. As $u,v$ are mates these two sets are disjoint.

The multiset of twenty shifted $Z_0$ coefficients on those ten points is two copies of $z$ with one each of $z_i,z_{M(i)},z_{N(i)},z_{\sigma(i)}$ deleted. The last value is known from the equations on $X$. For each nonmate partner $Y_j$ of $Y_i$, the two $Z_0$ coefficients must sum to $-6h-y_i-y_j$ unless the point sees $u$ or $v$, by the exterior equations of $Sf=0$. For each required sum, reduce its multiplicity by $l_i+m_i$ to get a lower bound. Compare with the maximum number of disjoint pairs with that sum. This is the sum of the smaller frequencies over the distinct complementary residue pairs plus half the self-complementary frequency rounded down. Interchange the wings and do the same test.

For example one rejected row has seven demands for four, at most one of which is affected by the markers. Its available residues consist of thirteen zeros, two twos, two threes and three fours. Only four disjoint pairs can sum to four.

After these tests the 38 surviving plus cases and 256 of the minus cases have $a=c,b=d,M(a)=N(a)=b$. This forces a triangular prism on the six matched wing sites. Together with $\Delta$ this is a rook grid containing $\Delta'$. Subtract the corresponding $f_H$ from the normalized word. Indeed $\beta=1$ in all these cases, so the difference is zero on $X$ and hence zero by the 27-column theorem. This gives the asserted plus word and rules out the minus cases since $f_H^{\mathsf T}f_H=5$ and the two reductions are orthogonal.

The remaining 128 cases are all in the minus test. They are precisely the relabelings of
```math
\begin{aligned}
\beta&=-1,\qquad (a,b,c,d)=(0,4,1,5),\qquad (m_1,m_2)=(4,2),
\\ y&=(-2,-1,-1,0,1,1,2,0,-1,-3,1,3),
\\ z&=(1,-1,-3,1,3,2,-1,-2,0,-1,0,1).
\end{aligned}
```
Number the cross edges from zero. Within each consecutive block of $2m_i$ indices, $M$ pairs positions $0,1$ then $2,3$ and so on, while $N$ pairs $1,2$ then $3,4$ and so on cyclically. The driver compares the entire list with relabelings preserving the mate structure, allowing interchange of $Y,Z_0$ and interchange of $u,v$ with negation. Each permutation used is checked. No graph automorphism is needed.

## Excluding the last word by signed counts

Use the displayed signed representatives, and $e_u-e_v$ on $X$, zero elsewhere. This integer $f$ is centered. Put
```math
b=(3I-A)f/7.
```
It is integral by the kernel equations, satisfies $Ab=-4b$ and is centered. On the triangle it is zero. On the ten unmarked $X$ sites it is zero because the two signed coefficients there sum to zero modulo seven and have absolute sum at most six. Direct evaluation on $Y,Z_0,u,v$ gives
```math
\begin{aligned}
b_Y&=(-1,0,0,0,0,0,1,0,0,-1,0,1),
\\ b_{Z_0}&=(1,0,-1,0,1,1,-1,-1,0,0,0,0),
\\ (b_u,b_v)&=(1,-1).
\end{aligned}
```
The squared norm of $b$ is $f^{\mathsf T}b=24$ by the eigenvalue equation. Twelve units of squared norm are on the wings, where the sum is zero. On an exterior point the six contacts sum in absolute value to at most $1+4\cdot3=13$ in the original field $f$, since the mates cannot appear together. Thus the only possible exterior values of $b$ are $0,1,-1$, with precisely six of each nonzero sign.

At a wing site $i$ the number of its positive exterior contacts minus its negative ones must be
```math
d_i=-4b_i-(Db)_i .
```
The resulting lists are
```math
\begin{aligned}
d_Y&=(2,1,1,0,0,-1,-3,0,1,4,-1,-4),
\\ d_{Z_0}&=(-2,0,4,-1,-4,-2,2,3,0,1,0,-1),
\\ (d_u,d_v)&=(-2,2).
\end{aligned}
```

The sets of positive exterior contacts of $Y_9,Z_2,Z_7$ have sizes at least $4,4,3$. Their pairwise overlaps are at most $2,2,1$ in that order because the two $Z_0$ sites already have a common parent. The union has size at most six. Inclusion-exclusion forces equality in every bound and empty triple intersection. Consequently these three sites have no negative contacts. The six positive points occupy the three pair classes and the singleton of the second site with multiplicities $2,2,1,1$. For negative contacts the identical argument applies to $Z_4,Y_{11},Y_6$.

### Final enumeration

The remaining search uses the following necessary constraints. A failure to find a cover suffices, without constructing any edges inside $U$.

* The ten ordinary matches of $\sigma$ pair opposite signed values, since each coefficient has absolute value at most three. Enumerate the permutations within those value groups and retain nonnegative cross demands. This gives 24 permutations.
* For each wing $Y,Z_0$ the positive and negative counts at a site are $\max(d_i,0)+t_i$ and $\max(-d_i,0)+t_i$. In each wing each sign has twelve incidences, so the $t_i$ sum to three on $Y$ and two on $Z_0$. The three saturated sites on each wing have $t_i=0$. Enumerating the remaining weak compositions gives $165\cdot45=7425$ shapes.
* One choice for a point of $U$ uses one nonmate pair on each of $Y,Z_0$, and either $u$, $v$ or neither. The sign $b$ there is determined by minus the sum of the chosen $f$ values divided by seven. Reject a noninteger. At every site of the 26-point graph on $Y,Z_0,u,v$, its own membership plus its number of neighbors in this choice is at most two. This follows from the common-neighbor equations, ignoring the ten other $X$ sites.
* For a sign $s=\pm1$ require its prescribed pattern at the two triples above. Also the sum of the selected wing $b$ values, multiplied by $s$, is at most two. Otherwise $Ab=-4b$ would require more than six opposite signs on the exterior.
* Use each of the 120 nonmate labels exactly once. Meet every one of the 144 cross demands and the 48 demands between $u,v$ and the opposite wings. The known common neighbors of a cross pair include its possible ordinary matched $X$ site, in addition to those among the 26. Enforce the 48 positive and negative counts of the shape, the eight triple-class multiplicities and both signed counts at $u,v$. To use only nonnegative demands at a marker, count positives meeting it plus negatives missing it. The demand is $6+d_i$.

There are 370 simultaneous counting equations. The [checker](signed_cover.cpp) uses [binary choice propagation](contact_cover.hpp) as in [the nonedge search](NONEDGE.md#exhaustion-at-a-nonedge), now with some larger demands. Every choice still uses two labels of demand one, so no repetition is allowed. Branching by the first selected member of a remaining equation works for every positive demand. None of the $24\cdot7425=178200$ cases admits a cover. This finishes the exclusion.

Run `python3 -B wing_rank.py` in this directory with Python 3.12 and a C++20 compiler named `c++`. The run includes both enumeration stages. See [the checks and related work](SOURCES.md).

## Returning to the exterior matrices

The cleared words now give the projection claims. A word of the opposite sign plus constants induces the two coefficients of a functional on the projection. The only nonzero possibility is the sum functional from the plus grid vector for the minus projection. The grid vector is an actual rational eigenvector, so the corresponding real constraint also holds. The ranks modulo seven are therefore equal to the rational ranks. This proves the indices in the theorem are prime to seven. By extension and restriction of centered eigenvectors as in [the residual spectrum](README.md#5-the-residual-spectrum-at-two-roots), the multiplicities on the 70 sites drop from $29,19$ by $2,2-g$. The extremal argument still applies since the minimum degree in the 70-site graph is at least nine.

For $C=\mathop{\mathrm{im}} S$ the cleared word must pass both tests, hence vanish. This gives no new word of $C$ supported on $L'$. Thus the 70-site columns of $S$ still span the same space as the 72-site columns by symmetry and restriction. In the quotient by $\ker S$ with form $S$, their orthogonal complement is the nonisotropic line of $e_p-e_q$ as in [the pair transfer](NONEDGE.md#uniform-transfer-for-all-pairs). The principal rank is still $r-1$.

### The indices and the grid factor

Use the free quotient $\mathcal L_\pm=\mathbb Z^{99}/\mathcal F_\pm$ with form $3I-A$ or $4I+A$ respectively. These lattices have absolute determinants $7^{44-r}$ and $2\cdot7^{54-r}$. This follows by dividing the absolute nonzero eigenvalue products $11\cdot7^{44}$ and $18\cdot7^{54}$ by the ordinary determinants of the two kernel lattices. See the [plus](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md) and [minus](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/square_certificate.md) calculations and [the quotient rule](https://github.com/1337isnot1337/solved-conjectures/blob/ace6a50b1ad87cce022f73ba5ccd1652ac9fde1f/research/conway-99-triangle/OVERLAP.md).

Let $V$ denote the span of the 72 coordinate classes and $V'$ the span of the 70, in either quotient. The absolute determinants on these spans equal the stated products of nonzero Smith factors. Indeed their relations are exactly the full integral fields supported on the specified sites, by the extremal argument. In both cases $V$ has full rank in the lattice perpendicular to $p,q$ and its index there is prime to seven. For the plus sign this was [proved for either pair type](NONEDGE.md#consequence-for-overlapping-triangles). For the minus sign, the two vertex classes have Gram determinant 15. The same argument works since both signs have restriction rank 25 onto the 27 labels modulo seven. Equivalently the quotient by the 72 classes is the free group on the 27 omitted coordinates modulo the restricted fields, and it has no seven-torsion. Thus the two valuations for $V$ are $44-r$ and $54-r$.

Now $V/V'$ is the free group on $u,v$ modulo the respective projection of the relations on 72 sites. In the full-rank cases it has order $j_\pm$, giving the stated square factors. If $g=1$ and the sign is minus, take the integral functional on $V$ adding the two coefficients at $u,v$. It is well defined and onto. Its kernel contains $V'$ with index $j_-$. In the rational quadratic space its representing vector is
```math
w=\frac{6}{35} f_H .
```
Indeed $(4I+A)w=(6/5)f_H$ gives value one at $u,v$ and zero elsewhere on the 72 sites. The vector lies in the rational span of $V$ because it is perpendicular to the classes of $p,q$. Its squared norm in this form is $36/35$. The determinant of the functional's kernel is $\det(V)$ times this squared norm, by projecting a last basis vector of functional value one onto $w$. This proves the extra factor, the valuation drop and the theorem.

In particular the 70 classes in either quotient span a sublattice with index prime to seven in its saturation, in the notation of [the joint-index formula](https://github.com/1337isnot1337/solved-conjectures/blob/ea08aa48e7fea502ce2e61f41ba12390df201ca4/research/conway-99-triangle/joint_indices.md). No assertion about saturation after removing the remaining ten $X$ sites follows.
