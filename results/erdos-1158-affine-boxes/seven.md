# Why the rank-seven construction contains a box

[Theorem and initial reductions](paired.md) · [Test over the four-element field](witness.py) · [Proof audit](REVIEW.md)

Assume (P) is box-free in dimension seven. By the [previous steps](paired.md), $k$ has even order $q>2$ and the two arrays have the form
```math
 f(A(u,v))=u+v,\qquad g(B(s,t))=s+t.
```
Here $f:U\to H$ and $g:V\to J$ are bijections fixing zero, and $H,J$ are binary vector spaces of size $q^7$. Their polarizations $P_f,P_g$ satisfy (15). Each nonzero binary functional on either output gives an alternating form of rank six on the corresponding seven-space.

We will choose a rectangle on the left. Its compatible set on the right will be an affine hyperplane partitioned into cosets of a four-space $S$. The key is to force a rank drop on $S$ for a character chosen **before** the rectangle.

## 1. A bound for every compatible coset

Let $C$ be any such coset, and put $D=g(C)\subset J$, so $|D|=q^4$. By the common-column bound in [Step 1](paired.md), for every nonzero $h\in J$,
```math
 m(h)=|D\cap(D+h)|\le q.
```
Indeed, take right rows labeled $0,h$. Their common columns in the support of the graph are exactly the labels in this intersection. Put $m(0)=q^4$. For every nonzero binary functional $\lambda$ on $J$,
```math
 \begin{aligned}
 \left(\sum_{y\in C}(-1)^{\lambda(g(y))}\right)^2
 &=\sum_{h\in J}m(h)(-1)^{\lambda(h)}
 \\ &=q^4-q-\sum_{h\ne0}(q-m(h))(-1)^{\lambda(h)}
 \le 2(q^4-q).
 \end{aligned} \tag{16}
```
The last inequality uses nonnegativity of the deficits and their total $q(q^7-1)-(q^8-q^4)=q^4-q$.

## 2. Choosing a mixed difference and two sides

Fix a nonzero $\lambda$ on $J$. Write $\beta$ for the associated form on $V$ and $k r$ for its radical, with $r\ne0$. The quotient $V/k r$ is symplectic. Its dual
```math
 T=\{u\in U:\langle u,r\rangle=0\}
```
carries the inverse symplectic form $\Omega$. Explicitly, if $a,b\in T$ are represented as $\beta(y,\cdot),\beta(z,\cdot)$, set $\Omega(a,b)=\beta(y,z)$. This is independent of the representatives.

Our aim is to find $c\notin T$ and independent $a,b\in T$ with
```math
 \Omega(a,b)=0,\qquad P_f(a,b)\in f(c)+P_f(c,U). \tag{17}
```
The second requirement will realize $c$ as the mixed difference of a rectangle. The first will force the rank drop.

For each line $kc$ outside $T$ (meaning $c\notin T$), let
```math
 K_c=\{\eta\in \mathrm{Hom}_{\mathbb F_2}(H,\mathbb F_2):\eta(P_f(c,U))=0\}.
```
It has size $q$ by (15). For nonzero $\eta\in K_c$ the form $b_\eta$ has radical exactly $kc$. In particular these sets of nonzero functionals for different lines are disjoint. Each such form restricts nondegenerately to $T$.

The map $\eta\mapsto b_\eta\rvert_T$ is injective on the entire binary dual. Indeed it is additive, and a nonzero character gives a rank-six form. A form vanishing on $T\times T$ would have rank at most two since $T$ is a hyperplane. Only $q-1$ nonzero multiples of $\Omega$ exist. There are $q^6$ lines outside $T$, so we may choose $c$ such that for every nonzero $\eta\in K_c$ the restriction $b_\eta\rvert_T$ is not proportional to $\Omega$.

For these $\eta$ and for $t\in k^\times$, the forms
```math
 b_\eta\rvert_T-t\Omega
```
are nonzero alternating forms on $T$. Each radical has size at most $q^4$. Since $(q-1)^2q^4\lt q^6$, choose $a\in T$ outside all these radicals. In particular $a\ne0$. The functional $b_\eta(a,\cdot)$ on $T$ is nonzero by nondegeneracy, and is never proportional to $\Omega(a,\cdot)$.

Consequently the additive map
```math
 \{b\in T:\Omega(a,b)=0\}\ \longrightarrow\ H/P_f(c,U),
 \qquad b\longmapsto P_f(a,b)+P_f(c,U)
```
is onto. Otherwise some nonzero $\eta\in K_c$ would annihilate its image. Then the field trace of $b_\eta(a,b)$ would vanish on the indicated hyperplane in $T$. That hyperplane is closed under multiplication by $k$, so the form itself would vanish there by nondegeneracy of the trace pairing. This is the excluded proportionality.

Take $b$ mapping to $f(c)+P_f(c,U)$. This coset excludes zero because it is precisely the set of differences $f(z+c)+f(z)$ and $f$ is bijective. Hence $P_f(a,b)\ne0$ and $a,b$ are independent by (15). This proves (17).

## 3. The rectangle and its annihilator

Choose $z$ so that $f(z+c)+f(z)=P_f(a,b)$. The symbols
```math
 A_{00}=z+a+b,\quad A_{10}=z+b,\quad A_{01}=z+a,\quad A_{11}=z+c
```
have $f$-images summing to zero, by the polarization identity. They therefore occur in a rectangle of the left array. Take row label zero, choose the two column labels from the first row, and use the difference in the first column for the second row label. The indices on each side are distinct. The difference space is $\langle a,b,c\rangle_k$ of dimension three and $\Delta A=c$.

Whatever $E$ is, the compatible set is an affine hyperplane $Y=y_0+W$, with
```math
 W=\ker c\subset V,\qquad S=\{y\in W:\langle a,y\rangle=\langle b,y\rangle=0\}.
```
Here $c$ acts on $V$ by the original pairing. As $\langle c,r\rangle\ne0$, projection identifies $W$ symplectically with $V/k r$. In $W$ the two equations defining $S$ correspond under $\beta$ to an independent pair spanning a totally isotropic plane $I$ by (17). Thus $S=I^\perp$ in the symplectic space $W$, $\dim S=4$, and the radical of $\beta|_S$ is $I^\perp\cap I=I$ of dimension two.

## 4. A character sum that is too large

For a coset $C=y+S$ in $Y$ put $Z(C)=\sum_{v\in C}(-1)^{\lambda(g(v))}$. Squaring and grouping by $h\in S$ gives
```math
 Z(C)^2=q^4\sum_{h\in I}(-1)^{\lambda(g(h)+P_g(y,h))}.
```
Indeed the sum over $S$ of the character coming from $P_g(\cdot,h)$ vanishes unless $h\in I$. The exponent on $I$ is additive because $\beta$ vanishes on $I\times I$. Therefore each square is zero or $q^6$.

At least one square is nonzero. Sum over all cosets inside $Y$ before simplifying the differences. Then
```math
 \sum_{C\subset Y} Z(C)^2
 =\sum_{h\in S}(-1)^{\lambda(g(h))}
   \sum_{y\in Y}(-1)^{\lambda(P_g(y,h))}
 =q^6.
```
Only $h=0$ survives because $\beta$ is nondegenerate on $W$ and $S\subset W$. The sum is independent of the translate $y_0$. There is exactly one coset with square $q^6$, in contradiction with (16) since $q^6>2(q^4-q)$.

This proves the [four-part theorem](paired.md). The contradiction allows arbitrary offsets on both sides.
