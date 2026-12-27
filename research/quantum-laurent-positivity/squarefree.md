# Squarefree coefficients and divisibility along a tree

Consider [quantum Laurent positivity](https://github.com/1337isnot1337/solved-conjectures/issues/3042) with principal coefficients at the seed $S$ of the monomial being expanded. Take any integral principal matrix $B$ with positive integral symmetrizer $D=\mathop{\mathrm{diag}}(d_i)$ and put $\Omega=DB$. Start with a normalized monomial of mutable exponent $h\ge0$ and zero frozen exponent. At any seed $T$ write $a_T(r)$ for its coefficient at frozen exponent $r$ in the normalized basis. This determines the mutable exponent by the principal grading. Put $v=q^{1/2}$.

**Theorem.** Let $R$ be a set of mutable labels. For each $i\in R$ suppose we can choose a positive integer $w_i$ with
```math
 d_i\mid w_i,\qquad w_i\mid d_i h_i,\qquad
 w_i\mid \Omega_{il}\quad(l\in R).
```
If the $w_i$ form a chain under divisibility, then $a_T(\mathbf1_R)$ belongs to $\mathbb N[v^{\pm1}]$ for every $T$.

In particular all squarefree coefficients of every cluster monomial are positive when the $d_i$ form such a chain. The entries can include $1,2,6,30$ together. The full exponents outside $R$ in this statement are zero. No claim about an exponent two or larger follows. We use classical cluster scattering, with no assumption of quantum scattering positivity or of quantum positivity in lower rank.

The proof also gives a finite test by matching leaves to internal vertices. Its factors are quantum integers of signed sums of exchange entries. We give the details of the passage from this calculation to cluster chambers, since a sign in a general scattering factor need not occur in a cluster variable.

## An arrangement calculation

For a finite set of labels with an integral alternating matrix $`\Omega`$, write $`K(A,B)=\sum_{i\in A,l\in B}\Omega_{il}`$. Use $`[m]=(v^m-v^{-m})/(v-v^{-1})`$ for signed integers $`m`$. For every nonempty subset $`I`$ we define $`P_I`$ on generic real vectors $`\theta`$ with $`\theta(I)=0`$, writing $`\theta(A)=\sum_{i\in A}\theta_i`$. Generic means that no proper nonempty subset has sum zero. Give each label a positive integer $`d_i`$. For $`I=\{i\}`$ put $`P_I=1/[d_i]`$.

For larger $I$, take $P_I$ constant on the chambers of this arrangement. At a generic crossing of $\theta(A)=0$ for $I=A\sqcup B$ with both sets nonempty, impose the jump
```math
 P_I(\theta(A)\lt0)-P_I(\theta(A)>0)
 =[K(A,B)]P_A P_B.
 \tag{1}
```
The right side uses restrictions at the crossing. Set the value to zero on chambers adjacent to the incoming direction $`\theta_i=K(\{i\},I)`$. This includes all chambers if that vector is zero.

These prescriptions are consistent. For the jump conditions it suffices to check small circuits around codimension-two intersections, by contracting a loop in the ambient hyperplane and perturbing its filling disc into general position. Two cuts with all four intersections nonempty give only two hyperplanes through a generic point of that intersection. Neither jump changes across the other. Indeed the span of the two indicators and the constant vector contains no other indicators except complements and constants, as is seen on the four regions.

In the other case the two cuts partition $I$ into three nonempty sets $A,B,C$. The three hyperplanes through a generic point are the zero sums of these sets. For instance the jump $[K(A,B\cup C)]P_A P_{B\cup C}$ changes by $[K(A,B\cup C)][K(B,C)]P_A P_B P_C$ as the sum on $B$ goes from positive to negative on the first hyperplane. Going around the intersection gives the sum of these expressions in cyclic order, up to an overall sign. This vanishes by
```math
 [x][y-z]+[y][z-x]+[z][x-y]=0,
```
with $x=K(A,B)$, $y=K(B,C)$, $z=K(C,A)$. Finally, every cut through the incoming direction has $K(A,B)=0$. Thus the prescribed initial value is consistent. This proves existence and uniqueness inductively.

Start just off the incoming direction and go to a given chamber along a generic segment. Every nonzero jump encountered adds $[|K(A,B)|]P_A P_B$, since the initial sign of $\theta(A)$ is the sign of $K(A,B)$. Iterating gives a finite sum over binary trees, possibly empty. In each tree the leaves are the labels of $I$, each used once. The contribution is
```math
 \frac{\prod_t [|K(A_t,B_t)|]}{\prod_{i\in I}[d_i]},
 \tag{2}
```
where $A_t,B_t$ are the two child sets of an internal vertex $t$. All cuts used have nonzero sum $K$. In particular $P_I$ is invariant under $v\mapsto v^{-1}$, and if $P_I(1)=0$ at a point then $P_I$ vanishes there identically. Here $P_I(1)$ means evaluation at $v=1$ with the chamber fixed.

## What the classical diagram supplies

Now use $\Omega=DB$. For a point $m$ of the classical cluster scattering space take $\theta=Dm$. Write $g_I=\gcd_{i\in I} d_i$ and $u=\mathbf1_I$. We use the classical diagram in the conventions of [Cao and Li, Section 4.1](https://arxiv.org/pdf/1803.05281). In particular the elementary transformation on a squarefree normal $u$ is
```math
 x^a\longmapsto x^a(1+x^{Bu}y^u)^{u^T D a/g_I}
```
from the positive to the negative side. A common rescaling of the symmetrizer on a connected component cancels in this formula. Disconnected subsets involving more than one component give zero in (2).

At a generic point on $\theta(I)=0$ the coefficient of the infinitesimal operator
```math
 E_I(x^a y^b)=(u^T D a)x^{a+Bu}y^{b+u}
```
in the logarithm of the classical crossing is exactly $P_I(1)$. Here one works modulo all $y_i^2$. To see this, the commutator of $E_A,E_B$ for disjoint sets is $K(A,B)E_{A\cup B}$, and overlapping brackets vanish. At a generic joint for a cut $A,B$, the only nonempty squarefree charges in the plane of their indicators are those two and their sum. All other labels may be discarded for this calculation. The commutator is central there. Comparing the path crossing the two parent walls in opposite orders gives (1) at $v=1$. For example, in coordinates $s=\theta(A),t=\theta(B)$ the two paths from $(+,+)$ to $(-,-)$ cross the sum wall on $s\lt0$ and $s>0$, respectively. The products in action order are $\exp(E_B P_B)\exp(E_I P_I^-)\exp(E_A P_A)$ and $\exp(E_A P_A)\exp(E_I P_I^+)\exp(E_B P_B)$ at $v=1$. Equality gives the stated sign. The initial walls have coefficient $1/d_i$, and outgoing walls of normal $u$ avoid the incoming direction $Bu$. These are the initial conditions above. Equivalently one can compute $P_I$ in the induced submatrix on $I$ by the restriction theorem in Cao and Li, Theorem 4.3. This proves the identification.

In this argument only joints allowing a disjoint decomposition of the charge can change its coefficient. Indeed a nonzero iterated bracket at squarefree degree must have disjoint inputs at its last bracket. Other joints therefore give zero change.

We need two consequences of classical cluster scattering. See [Gross, Hacking, Keel and Kontsevich, Theorem 1.24, the chamber construction (1.31) and Section 5](https://arxiv.org/pdf/1411.1394). Use the principal-coefficients extension here, so the exponent map $u\mapsto (Bu,u)$ is injective even for singular $B$. Use $C,G$ for the principal coefficient and mutable $g$-matrices relative to $S$, so $G^T D C=D$ by [tropical duality](https://arxiv.org/pdf/1101.3736).

1. There is no nontrivial crossing inside a cluster chamber $G\mathbb R_{>0}^n$. At a generic point of the facet for mutation $k$, the normal is $|C e_k|$ and the crossing is one elementary transformation. Indeed mutation carries the current chamber and its facet to the initial chamber and an initial wall, where the function is a single binomial. Thus if the normal is $u=\mathbf1_I$, then $g_I P_I(1)=1$. The primitive column has $g_I=d_k$ by $DC=G^{-T}D$.
2. For such a facet, $g_I$ is equal to some $d_i$ with $i\in I$. In fact by [Cao and Li, Theorem 4.8](https://arxiv.org/pdf/1803.05281), the projection of the chamber onto $I$ is contained in the closure of a cluster chamber for the principal submatrix on $I$. The facet projects to a set of dimension $|I|-1$, since its spanning hyperplane involves only $I$. Its generic image cannot lie inside that smaller chamber, by the nonzero value of $P_I(1)$, which only uses indices in $I$. It therefore spans a facet of the smaller chamber. Primitivity identifies the unsigned normal there with $u$ restricted to $I$. Apply the first assertion in the smaller pattern.

## Adding one label

Adjoin a label $f$ of width one and put
```math
 \Omega_{if}=d_i h_i,\qquad \Omega_{fi}=-d_i h_i.
```
For each $`I\subseteq R`$ let $`H_I(m)`$ be $`P_{I\cup\{f\}}`$ using $`\theta_i=d_i m_i`$ for $`i\in I`$ and $`\theta_f=-\theta(I)`$. We have $`H_\varnothing=1`$. In the positive chamber all other $`H_I`$ vanish. More generally a tree with $`f`$ and at least one other leaf cannot contribute when $`\theta_f\lt0`$. Indeed, trace a contributing split backwards from the endpoint to the incoming direction along the segment above. The $`f`$ coordinate stays strictly negative until that split, since its incoming value is nonpositive. Repeat on the child containing $`f`$. The final split into a singleton $`f`$ requires its coordinate to vanish, an impossibility. One may use the segment from the incoming direction itself, with a generic endpoint to avoid coincident crossings. Cuts through the initial point have zero jump.

As $m$ changes, the jumps in $H_I$ across $\theta(A)=0$ for $\varnothing\ne A\subseteq I$, from positive to negative, are
```math
 [\mathbf1_A^T D(h+B\mathbf1_{I\setminus A})] P_A H_{I\setminus A}.
 \tag{3}
```
All zero classical crossings give zero here by (2). It remains to evaluate $P_A$ at the nonzero classical crossings.

## Matching leaves and reading off the coefficient

In any tree (2) on a subset of $R$ give each leaf its chosen $w_i$. For trees with $f$ give that leaf weight one. At a split, every interaction crossing the split is divisible by the minimum weight on each of the two sides, because the weights form a divisibility chain. Hence the larger of the two minima divides the nonzero cut sum in absolute value.

Pass a minimum-weight leaf up from each child. Assign the leaf with the larger weight to the split and pass the other up. This matches each internal vertex with one distinct leaf whose original $d_i$ divides the cut sum. Exactly one leaf remains unmatched, of minimum weight. With $f$ present leave $f$ unmatched by breaking ties in its favour. Therefore every term in $H_I$ belongs to $\mathbb N[v^{\pm1}]$, since $[a]/[b]=[a/b]_{v^b}$ for $b\mid a$ and $a,b>0$.

For an unframed tree on the support $A$ of a crossed cluster facet, leave a leaf of original width $g_A$ unmatched. Such a leaf exists by the second classical consequence above. If the minimum-weight survivor is a different leaf, it can replace the desired leaf at its assigned split, since its weight divides that leaf's weight. Thus $[g_A]P_A$ is also a positive Laurent polynomial. It is symmetric and specializes to one, so it is identically one.

Finally take a path through the cluster chambers from $S$ to $T$. At a facet with $C e_k=\sigma\mathbf1_A$ for $\sigma=\pm1$, the path goes from the side of sign $\sigma$ to the opposite side. Hence (3) gives the change
```math
 H_I\longmapsto H_I+[m_k']_{v^{d_k}} H_{I\setminus A},\qquad
 m_k'=\frac{\sigma\mathbf1_A^T D(h+B\mathbf1_{I\setminus A})}{d_k}
```
when $A\subseteq I$. This is precisely the normalized quantum mutation formula on squarefree frozen indices. The active mutable exponent at $\mathbf1_{I\setminus A}$ is $m_k'$ by the principal grading, and only the constant and linear terms of the binomial string can contribute. See [the coefficient recurrence (2)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/quantum-laurent-positivity/first-layer.md), whose derivation uses $e_j$ in place of $h$. Other mutations give no change at this index. Thus $a_T(\mathbf1_I)=H_I(m)$ for generic $m$ in the target chamber, by induction from the positive chamber. Taking $I=R$ proves the theorem.

In fact the matching argument suffices on its own as a finite test. For the chosen path one only needs the unframed matchings at squarefree crossed normals contained in $`R`$, leaving a leaf of width $`g_A`$ unmatched. For the final sign one only needs the matching on trees with leaves $`R\cup\{f\}`$ leaving $`f`$ unmatched. In both tests the condition on each match is divisibility of the absolute cut sum by the original width of the leaf. No matching is needed for a tree with a zero cut. Without such a test the rational expressions (2) can have negative Laurent coefficients, so this does not prove general positivity.
