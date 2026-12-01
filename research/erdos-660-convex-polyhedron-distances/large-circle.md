# A large concyclic subset forces the sharp coefficient

Written partial result for [Erdős #660](README.md). Fix $\delta>0$. There is a constant $B_\delta$ such that a convex polyhedron with $n$ vertices, at least $\delta n$ of them on one circle, determines at least $n/2-B_\delta$ distinct distances. In particular a sequence of counterexamples with a fixed relative deficit must have $o(n)$ vertices on every circle, uniformly over all circles.

A quantitative form applies to a smaller concyclic subset when its angles already lie in a coset of a multiplicative group of bounded rank. For a root-of-unity seed of size $h$, it yields $D(P)\ge n/2-O(n^2/h^2)$ as soon as $h/\sqrt n$ is sufficiently large. There is no restriction on the positions of the other vertices.

## Overlap for angular groups of bounded rank

Let $H$ be a subgroup of the unit circle of rank at most $r$, meaning that its quotient by its torsion subgroup has rational rank at most $r$. Given real $A_1,A_2$, positive $b_1,b_2$ and unit complex numbers $\eta_1,\eta_2$, consider the two functions
```math
f_i(u)= A_i-b_i(\eta_i u+\overline{\eta_i}/u),\qquad u\in H.
```
If $(A_1,b_1)\ne(A_2,b_2)$ there is a bound $M_r$, depending only on $r$, for the number of pairs $(u,v)\in H^2$ satisfying $f_1(u)=f_2(v)$. For $r=0$, take $M_0=44$ from the [torsion coincidence lemma](https://github.com/1337isnot1337/solved-conjectures/blob/3ef72019b/research/erdos-open-problem-screening/132-regular-polygon-torsion.md#torsion-coincidence-lemma). The general bound follows as below.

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

## Remove the angular hypothesis for a linear-size seed

Suppose $h\ge\delta n$ points lie on one circle and $D(P)\lt n/2$. Let $U$ be their angles in the additive circle group $\mathbb R/\mathbb Z$. Every nonzero difference of angles determines a chord length and every chord length has at most two preimages in $U-U$. Hence $|U-U|\le2D(P)+1\le n+1$ and $|U-U|/|U|\le2/\delta$. The sumset estimate $|U+U|\le(2/\delta)^2|U|$ follows from Plünnecke's inequality applied to $-U$ and $U$. The Green–Ruzsa theorem then places $U$ in a coset progression of rank bounded in terms of $\delta$ only. The subgroup generated by its progression generators and finite period has rank at most that bound. Thus the angles are contained in a single coset of a group $H$ with bounded rank. [Plünnecke inequality](https://arxiv.org/abs/1101.2532), [Green–Ruzsa, Theorem 1.1](https://arxiv.org/abs/math/0505198).

With $r$ bounded in terms of $\delta$, the hypothesis $h^2\ge25M_r(n+1)$ holds for all sufficiently large $n$ and the loss $2+200M_r(n+1)^2/h^2$ is bounded in terms of $\delta$ only. Increase $B_\delta$ to cover smaller $n$. The case $D(P)\ge n/2$ already gives the total-distance conclusion. In the small-palette case the proof also gives the stated structure and one pin with $n/2-B_\delta$ distances.

## What remains

This proves that a fixed-deficit counterexample cannot have a linear-size concyclic subset or a rotated root-of-unity circle subset of size growing faster than $\sqrt n$. It does not establish that every hypothetical counterexample has such a seed. The missing step concerns convex configurations with small intersection with every circle and without assumed angular structure.
