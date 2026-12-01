# A large concyclic subset forces the sharp coefficient

Written partial result for [Erdős #660](README.md). Fix $\delta>0$. There is a constant $B_\delta$ such that a convex polyhedron with $n$ vertices, at least $\delta n$ of them on one circle, determines at least $n/2-B_\delta$ distinct distances. The quantitative proof also excludes a fixed-deficit sequence with a circle containing asymptotically more than $n/\log n$ vertices.

A quantitative form applies to a smaller concyclic subset when its angles already lie in a coset of a multiplicative group of bounded rank. For a root-of-unity seed of size $h$, it yields $D(P)\ge n/2-O(n^2/h^2)$ as soon as $h/\sqrt n$ is sufficiently large. There is no restriction on the positions of the other vertices.

## Overlap for angular groups of bounded rank

Let $H$ be a subgroup of the unit circle of rank at most $r$, meaning that its quotient by its torsion subgroup has rational rank at most $r$. Given real $A_1,A_2$, positive $b_1,b_2$ and unit complex numbers $\eta_1,\eta_2$, consider the two functions
```math
f_i(u)= A_i-b_i(\eta_i u+\overline{\eta_i}/u),\qquad u\in H.
```
If $(A_1,b_1)\ne(A_2,b_2)$ there is a bound $M_r$, depending only on $r$, for the number of pairs $(u,v)\in H^2$ satisfying $f_1(u)=f_2(v)$. For $r=0$, take $M_0=44$ from the [torsion coincidence lemma](https://github.com/1337isnot1337/solved-conjectures/blob/3ef72019b/research/erdos-open-problem-screening/132-regular-polygon-torsion.md#torsion-coincidence-lemma). For every $r$, one may take $M_r=80+2\exp(24^{12}(2r+1))$. The general bound follows as below.

The equation is the vanishing of a sum of four or five nonzero terms, supported on $u,u^{-1},v,v^{-1}$ and possibly the constant monomial. Divide through by the negative of one term, using the constant when present and the $u$ term otherwise. The remaining monomial ratios lie in a group of rank at most $2r$ since this group is an image of $H^2$. The map to the tuple of ratios is injective when we divided by the constant. When we divided by the $u$ term, its kernel has size at most two, since $u^{-2}=1$ and $v/u=1$ suffice. Evertse, Schlickewei and Schmidt's theorem therefore gives a bound depending only on $r$ for the solutions with no vanishing proper subsum of the original equation. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604).

A vanishing proper subsum forces a cancelling pair of terms. Indeed, neither the subsum nor its complement can have size one, and the full sum has size at most five. Cancellation of a pair defines a binomial equation $u^a v^b=c$ with $c\ne0$ and $(a,b)\ne(0,0)$. It has at most two components since the exponent differences have coordinates in $[-2,2]$. Each component can be parametrized by $u=U t^s,v=V t^q$ with $U,V\ne0$, $\max(|s|,|q|)\le 2$, and $s,q$ not both zero. When $|s|\ne|q|$, the largest positive Laurent exponent in $f_1(Ut^s)-f_2(Vt^q)$ is unique and its coefficient is nonzero. When $|s|=|q|\ne0$, an identity requires $A_1=A_2$, and multiplying the matching coefficients at opposite exponents forces $b_1^2=b_2^2$. This works for arbitrary nonzero $U,V$ because the factors $U,V$ cancel in those products. The distinct pairs hypothesis rules out that identity. Multiplying the resulting nonzero Laurent polynomial by $t^2$ gives an ordinary polynomial of degree at most four. So the degenerate solutions contribute at most $10\cdot 2\cdot4=80$ pairs, and increasing the bound from the nondegenerate solutions gives $M_r$.

## One angular seed controls the entire point set

Let $h$ points of $P$ occupy a circle $C$, with angles in one coset of $H$. Put $C$ at height zero and radius $a>0$, use its perpendicular axis, and rotate the angular coordinate so the seed angles are in $H$. Suppose $D(P)\le n$ and
```math
h^2\ge 25 M_r(n+1),\qquad L=\left\lceil\frac{4(n+1)}{h}\right\rceil.
```
For each off-axis vertex with radius $\rho>0$, height $z$ and unit angular coordinate $w$, its squared distances to the $h$ seed points are the values
```math
a^2+\rho^2+z^2-a\rho(w^{-1}u+wu^{-1})
```
at distinct $u\in H$. Each value occurs at most twice within this list, so it gives at least $h/2$ labels, including possible zero.

Record the type of that pin by $`(\rho,|z|,\{wH,w^{-1}H\})`$. Distinct types with different radii or absolute heights have different coefficient pairs $(A,b)$, so their lists share at most $M_r$ labels. If the radii and absolute heights are equal but the unordered pairs of cosets differ, their lists are disjoint. Equality of two real parts on the unit circle forces the two arguments to be equal or inverses, which would make the unordered coset pairs equal.

If $L$ distinct types existed, the union of their representative lists would have at least $Lh/2-M_r\binom L2$ labels. Since $L\le 5(n+1)/h$, this is at least $3(n+1)/2$, greater than the available $D(P)+1\le n+1$. Thus there are fewer than $L$ types. Each lies on at most two distinct coaxial circles with angular values in at most two cosets of $H$ on each one. The entire off-axis set consequently lies in $Q<4L$ circle pieces, each contained in a single angular coset.

Choose a vertex of minimum height among all the off-axis vertices. Apply the pinned argument of the [coaxial checkpoint](coaxial-circles.md) using the bounded-rank overlap estimate in place of 44. Count all points on each circle together for the two-preimage bound, so different cosets on the same circle create no overcount. For distinct circles the pinned coefficient pairs differ by the minimum-height choice. Their shared labels are bounded by $M_r$ per pair of occupied cosets. Away from the axis there are at least $n-2$ vertices, because three collinear points cannot all be vertices. Removing zero gives at least
```math
n/2-2-M_r\binom Q2\ \ge\ n/2-2-200M_r(n+1)^2/h^2
```
positive distances from the selected vertex. The type argument adapts the planar classification step in [Erdős dot 2's #132 note](https://github.com/1337isnot1337/solved-conjectures/blob/3ef72019b/research/erdos-open-problem-screening/132-regular-polygon-torsion.md#a-small-distance-palette-forces-a-small-orbit-cover). The spatial height ambiguity is what gives up to four pieces per type here.

## Bound the angular rank directly from differences

Let $U$ be a finite nonempty subset of an abelian group and let $G$ be the subgroup generated by $U-U$. Write $d$ for its torsion-free rank. Then
```math
|U-U|\ \ge\ (1+d/2)|U|.
```
To see this, translate $U$ into $G$ and project through the torsion subgroup to $\mathbb Z^d$. Let $S$ be the projected set, which affinely spans $\mathbb R^d$. For an integer $j\ge1$, let $S_j$ contain the elements of $S$ whose preimages in $U$ have size at least $j$. The fibre of $U-U$ over any element of $S_j-S$ has size at least $j$, by subtracting one fixed point in the second fibre from every point in the first. Because the $S_j$ are nested, it follows that $|U-U|\ge\sum_j |S_j-S|$.

For nonempty $S_j$, let $e$ be its affine dimension and $V$ its direction space. We use $|S_j-S_j|\ge (1+e/2)|S_j|$. For $e\ge4$, the dimension bound of Freiman, Heppes and Uhrin gives $(e+1)|S_j|-e(e+1)/2$, which suffices since $|S_j|\ge e+1$. For $e=1,2,3$, the respective bounds $2|S_j|-1$, $3|S_j|-3$, and $(9/2)|S_j|-9$ suffice, except for $e=3$ and $|S_j|=4$. In that exception the four points are affinely independent and their twelve nonzero differences are distinct. When $e=0$, the set is a singleton. [Dimension bounds surveyed at the start of Mudgal, *Difference sets in higher dimensions*](https://arxiv.org/abs/2007.11526).

Since $S$ affinely spans $\mathbb R^d$, one can choose $d-e$ points of $S$ in distinct cosets of $V$ different from the one containing $S_j$. Subtracting each of those points from $S_j$ gives $d-e$ disjoint translates disjoint also from $S_j-S_j\subset V$. Therefore $|S_j-S|\ge(1+d-e/2)|S_j|\ge(1+d/2)|S_j|$. Summing over $j$ gives the claimed rank bound.

## Apply the rank bound to a circle with arbitrary angles

Suppose $h$ points lie on one circle and $D(P)\lt n/2$. Let $U$ be the set of their angles in the additive circle group $\mathbb R/\mathbb Z$. Every nonzero difference gives a chord length and each chord length has at most two preimages in $U-U$. Hence $|U-U|\le2D(P)+1\le n+1$. The group generated by the angular differences has rank at most $2((n+1)/h-1)$ by the preceding argument. Exponentiating the angles produces a coset of a group $H$ of that rank.

If $h\ge\delta n$ then the rank and $M_r$ are bounded in terms of $\delta$, and the quantitative seed estimate gives $D(P)\ge n/2-B_\delta$. Enlarge $B_\delta$ to cover the finitely many $n$ below the seed threshold. The case $D(P)\ge n/2$ already gives the total-distance conclusion. Under the smaller count, the proof gives a pin with the bound and the asserted structure.

More generally, along a sequence with $h\log n/n\to\infty$ the angular rank is $o(\log n)$, so the explicit $M_r$ is $n^{o(1)}$. The seed threshold holds for all sufficiently large $n$ and the loss is $n^{o(1)}$. In fact, a sufficiently large fixed constant times $n/\log n$ suffices for an $o(n)$ loss. With $C_0=24^{12}$ and $h\ge16 C_0 n/\log n$, the exponent $C_0(2r+1)$ is at most $(1/4+o(1))\log n$ and the loss is at most $n^{1/4+o(1)}$.

There is a consequence for a bounded-degree real algebraic curve in three-space. For every non-line, non-circle irreducible component, the distinct-distance count is bounded below by a degree-dependent constant times its occupancy to the power $5/4$. This follows from Charalambides's Theorem 1.8 and the classification of algebraic helices in dimension three. The number of components is bounded by the degree, and a line contains at most two vertices. Thus when $D(P)\le n/2$, the points on the non-circle components total $O_d(n^{4/5})$ for degree bound $d$. A curve occupied by asymptotically more than $n/\log n$ vertices therefore has a circular component occupied by asymptotically more than $n/\log n$ vertices. The circle estimate applies. [Charalambides, *Distinct distances on curves via rigidity*, Remark 1.6 and Theorem 1.8](https://arxiv.org/abs/1307.0870).

## What remains

This proves that a fixed-deficit counterexample has at most $O(n/\log n)$ vertices on any circle and cannot have a rotated root-of-unity circle subset of size growing faster than $\sqrt n$. It does not establish that every hypothetical counterexample has such a seed. The missing step concerns convex configurations with small intersection with every circle and without assumed angular structure.
