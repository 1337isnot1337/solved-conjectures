# Two arbitrary triangular grains have subpolynomially many equal-length displacements

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This removes the shared-site hypothesis of the [previous two-grain bound](rotated-grain-diameter-bound.md), including independent translations and arbitrary rotations. The problem of covering the hull of an actual optimizer remains open.

**Arithmetic lemma.** Fix $`C>0`$, $`D\ge1`$, and take two arbitrary translated and rotated copies of the unit triangular lattice, with a reference lattice site chosen separately in each. The number of distinct displacements of length $`D`$ between lattice points within $`CD`$ of their respective reference sites is $`O_{C,\epsilon}(D^\epsilon)`$ for every $`\epsilon>0`$. There is no common-origin, commensurability, or algebraicity hypothesis on the original pose.

## Preserve the repeated length at an auxiliary algebraic pose

Rotate the first grain to the Eisenstein lattice $`\mathcal E=\mathbb Z[(1+\sqrt{-3})/2]`$. Write the relevant displacements
```math
     \beta_j=t+z_j-\zeta w_j,\qquad
     z_j,w_j\in\mathcal E,\quad |z_j|,|w_j|\le CD ,
```
where $`t`$ is a single complex translation parameter and $`|\zeta|=1`$. Choose one pair index for each distinct displacement of length $`D`$. Let their number be $`N_0`$; if $`N_0\le1`$ there is nothing to show. There are only $`O_C(D^4)`$ index pairs to choose from, by unit separation in the two model disks.

Write complex numbers in the basis $`1,\sqrt{-3}`$, so their two real coordinates have quadratic metric $`x^2+3y^2`$, and the coordinates of $`z_j,w_j`$ are half-integers. By replacing $`w_j`$ by $`-w_j`$ for every $`j`$ if needed, parametrize the original orientation as
```math
     \zeta(q_0)=\frac{1-3q_0^2+2q_0\sqrt{-3}}{1+3q_0^2}
```
for a real $`q_0`$. The renaming of $`w_j`$ leaves the physical displacements unchanged. The denominator of $`\zeta(q)`$ is positive at every real $`q`$.

Set $`b_j(q)=z_j-\zeta(q)w_j`$. At fixed $`q`$, asking that all $`t+b_j(q)`$ have the same length is an affine linear system in the two coordinates $`t=(r,s)`$, because the $`\lVert t\rVert^2`$ terms cancel when each squared length is compared with index 0. After clearing denominators we obtain
```math
   H(q)(r,s)^{\mathsf T}=c(q).
```
The entries are integer polynomials in $`q`$ of degree at most four, with coefficients $`O_C(D^2+1)`$: multiply by $`4(1+3q^2)^2`$ to clear the half-integers and the two powers of the pose denominator. Likewise, whether two displacements coincide is independent of $`t`$; the two coordinates of $`b_j(q)-b_\ell(q)`$, after clearing denominators, are integer polynomials of degree at most two and coefficients $`O_C(D+1)`$.

Take the finite list of all nonzero minor polynomials of the two matrices $`H(q)`$ and $`[H(q)\mid c(q)]`$, and all nonzero coordinate polynomials of the pairwise differences. Each polynomial has degree at most twelve and polynomially bounded integer coefficients. The list has size polynomial in $`D`$: there are $`O_C(D^4)`$ rows and at most three columns in either matrix, and $`O_C(D^8)`$ pairwise comparisons.

There exists a real parameter $`q_*`$ of bounded algebraic degree and polynomial height giving exactly the same rank and collision tests as $`q_0`$. In fact, if any polynomial of this list vanishes at $`q_0`$, take $`q_*=q_0`$: it is a root of a bounded-degree integer polynomial of polynomial height. Otherwise choose a nonnegative integer $`q_*`$ avoiding all the roots of the list. There are only polynomially many roots, so one of the first polynomially many integers works. In this second case only the identically zero tests vanish at either parameter. Hence in both cases the affine system is consistent and all differences $`b_j(q_*)`$ are pairwise distinct.

Choose a solution $`t_*`$ by setting free coordinates to zero and using Cramer's rule on a nonzero pivot minor (use $`t_*=0`$ if the rank is zero). Its coordinates, and the coordinates of $`\zeta(q_*)`$, are bounded-degree rational functions in $`q_*`$ with polynomially bounded integer coefficients. The specialized displacements $`t_*+b_j(q_*)`$ are distinct and have equal length, though that length need not be the original $`D`$. They are all nonzero, since a zero displacement and equality of lengths would make them all zero, contrary to $`N_0\ge2`$. No claim that the specialized pose is a packing is used.

## Count the specialized displacements by ideals and bounded logarithms

All specialized displacements belong to the single number field $`L=\mathbb Q(q_*,\sqrt{-3})`$ of bounded degree. There is a common positive integer $`J`$ of size $`D^{O_C(1)}`$ such that
```math
      \gamma_j=J(t_*+b_j(q_*))\in\mathcal O_L,
      \qquad |\sigma(\gamma_j)|\le D^{O_C(1)}
```
for every field embedding $`\sigma:L\longrightarrow\mathbb C`$. An absolute multiplicative constant is permitted in these bounds. Here are the denominator details. The chosen $`q_*`$ is a root of a polynomial of fixed degree and polynomially bounded integer coefficients. Its leading coefficient times $`q_*`$ is an algebraic integer and every conjugate of $`q_*`$ is polynomially bounded by the elementary root bound. Evaluation of each fixed-degree rational function gives a quotient of algebraic integers, after multiplying numerator and denominator by a sufficiently high fixed power of the leading coefficient. All conjugates of those algebraic integer numerators and denominators are polynomially bounded. For a nonzero algebraic integer denominator $`a`$, the integer $`N_{L/\mathbb Q}(a)`$ times $`1/a`$ is integral, and has polynomially bounded conjugates: under each embedding it is a product of the other conjugates, counted with multiplicity. There are only a fixed number of rational functions to clear (two translation and two rotation coordinates). Taking a product of their clearing factors and accounting for the half-integer model coordinates gives a single uniform $`J`$ and the claimed bounds.

Complex conjugation of the given embedding is a field automorphism of $`L`$, because $`q_*`$ is real and $`\sqrt{-3}`$ is purely imaginary. The equality of the specialized squared lengths says that all $`\gamma_j\overline{\gamma_j}`$ are the same field element (the given embedding is injective). Taking field norms and using invariance of the norm under the conjugation automorphism shows that the nonzero $`\gamma_j`$ have the same absolute norm $`N`$, a positive integer of polynomial size. By ideal factorization in degree $`d=[L:\mathbb Q]`$, there are at most $`\tau(N)^d`$ integral ideals of norm $`N`$. This is independent of the number field.

Within one principal ideal of norm $`N`$ the generators under consideration differ by units. Fix an upper bound $`U\ge e`$ for the absolute values of all embeddings of all $`\gamma_j`$, of polynomial size in $`D`$. Since the absolute norm is at least one, each absolute value is also at least $`U^{-(d-1)}`$. Consequently the quotient of any two generators from our list has logarithmic absolute values in $`[-d\log U,d\log U]^d`$.

These logarithms have uniform separation modulo a bounded fiber, even though the field varies. To prove this without a regulator estimate, the set of algebraic integers of degree at most $`d`$ whose conjugates all have absolute value at most $`e`$ is finite: the monic minimal polynomial has integral coefficients bounded in each degree by elementary symmetric expressions. In particular, among nonzero algebraic integers of this type the positive numbers $`\max_\sigma|\log|\sigma(\xi)||`$ have a positive lower bound if the list of positive numbers is nonempty. For any two units, apply this to their quotient whenever their log vectors differ by at most one in sup norm. Distinct log vectors are therefore separated by a positive constant depending only on $`d`$, and every equal-log fiber has bounded size by the same finiteness applied to quotients with all conjugates of modulus one. Packing the log vectors in the displayed box gives $`O_d((1+\log U)^d)`$ generators per ideal. This proves
```math
   N_0 \ll_d \tau(N)^d(1+\log U)^d \ll_{C,\epsilon} D^\epsilon
```
for every $`\epsilon>0`$, by the divisor bound and the polynomial size of $`U,N`$. The construction preserved the $`N_0`$ distinct displacement indices, so the same count applies to the original pose.

## Consequence for Erdős #103

At any finite-multiplicity order, let $`m`$ be the number of vertices of an exact optimizer's hull. Suppose $`m-b`$ are covered by $`k`$ arbitrarily rotated and translated copies of the unit triangular lattice. Then
```math
       m-b\ll_\eta (k^2+kb)D^\eta
       \qquad(\eta>0).
```
Indeed, assign the covered hull vertices to the grains and choose any one assigned vertex as each grain's reference site; the other assigned sites are within $`D`$ of it. The two-grain lemma bounds diameter edges between each grain pair; edges within a single grain follow already from the [uniform circle bound](lattice-boundary-rigidity-obstruction.md). Distinct diameter edges have distinct unoriented directions, so counting distinct displacements suffices. The uniform circle bound centered at each exceptional vertex covers the $`kb`$ term. Every hull vertex participates in a diameter and $`m\gg\sqrt{D}`$, by the [hull packing lemma](hull-endpoint-density.md). Hence, for example, every fixed $`\delta>0`$ permits the bounds $`k\le D^{1/4-\delta}`$ and $`kb\le D^{1/2-\delta}`$ to force infinite multiplicity for sufficiently large optimizing orders. No intersections between the grains are required.

A connected unit-triangle contact patch gives one such grain, so a bounded number of such patches covering all but $`O(D^{1/2-\delta})`$ hull sites would suffice. The needed crystallization statement is at the hull, not the bulk, and has not been proved for arbitrary exact optimizers.
