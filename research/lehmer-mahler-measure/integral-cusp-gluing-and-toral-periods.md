# The integral gluing forced by a short Salem geodesic

Let $`(L,J)`$ be an integral lattice of signature $`(r,1)`$, let $`C`$ be a cone-preserving integral isometry with expanding eigenvalue $`\lambda>1`$, and assume its minimal polynomial $`S`$ at $`\lambda`$ is Salem of degree $`n`$. Write $`h=\log\lambda`$, the translation length for curvature $`-1`$. Given an integral null vector $`b`$ with $`m=-J(b,Cb)>0`$, consider the marked vector $`a=(C-I)b`$. Let $`V_S`$ be the rational Salem summand, $`a_S`$ the projection to it along its orthogonal complement, and $`L_S=L\cap V_S`$. Define the finite group
```math
G_a=\big(\mathbb Z[C]a_S+L_S\big)/L_S,\qquad g_a=|G_a|.
```
It measures the denominators of the projected integral orbit in the original lattice. For every prime $`p`$,
```math
g_a^{1/n}\ \ge\ \frac{p}{4m}
 \exp\!\left(-\left(2-\frac1n\right)(p+1)h\right).
\tag{1}
```
In particular, for $`0<h\le 1/8`$,
```math
g_a^{1/n}\ \ge\ \frac{1}{16 e^{5/4}m h}.
\tag{2}
```
Suppose $`N`$ is any period of the finite-order part on the cyclic span of $`a`$. With $`R_N=|\mathop{\mathrm{Res}}(S,X^N-1)|`$, one has $`g_a\mid R_N`$ and
```math
\frac{Nh}{n}\ \ge\ \log\frac{1}{16 e^{5/4}m h}-\log 2.
\tag{3}
```
Thus for bounded $`m`$ the product $`Nh/n`$ must diverge along any such family with $`h\to0`$. Even $`Nh=O(n)`$ gives a uniform gap, allowing arbitrarily large finite-order complements. An earlier extraction required $`Nh=O(1)`$. The bound also identifies a quotient of the periodic-point module whose order must itself be large. [Earlier compatible-mark extraction](normal-compatible-descent.md#a-bounded-return-period-times-geodesic-length).

## Positive weights from the cusp

On the real boost plane write the two components of $`b`$ as $`b_+,b_-`$ in the eigenlines of $`\lambda,\lambda^{-1}`$. The orthogonal complement of this plane is positive definite, and $`C`$ is orthogonal there. Nullity gives $`2J(b_+,b_-)=-J(b_0,b_0)`$ for the remaining component $`b_0`$. Equality to zero would put $`b`$ on one eigenline and give $`m=0`$. Consequently $`J(b_+,b_-)<0`$. The two real-line components of $`a`$ satisfy
```math
J(a_+,a_-)=(\lambda-1)(\lambda^{-1}-1)J(b_+,b_-)>0 .
```
In the expansion of $`J(a,C^j a)`$ as a sum of eigenvalues to the power $`j`$, both real-line coefficients equal $`J(a_+,a_-)`$. Each coefficient on the compact complement is a nonnegative Hermitian squared length, by orthogonal spectral decomposition. The sum of all coefficients is $`J(a,a)=2m`$.

All the projections onto rational primary summands are rational since $`C`$ is semisimple. Apart from $`S`$, every irreducible factor of $`C`$ is cyclotomic by Kronecker's theorem. The Salem factor occurs once since the expanding eigenline is simple. Put $`E=\mathbb Q(\lambda)`$ and $`O=\mathbb Z[\lambda]`$. For $`f\in E`$ define the rational linear functional on the Salem component by $`\ell(f)=J(a,f(C)a_S)`$, using the identification $`E=\mathbb Q[X]/S`$. The trace pairing gives a unique $`v\in E`$ such that $`\ell(f)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}(vf)`$. By evaluating on the first $`n`$ powers, the embeddings $`w_i=\sigma_i(v)`$ are exactly the spectral coefficients on the Salem conjugates. One expanding coefficient is positive, so $`v\ne0`$, and every embedding is nonzero. This proves
```math
w_i>0,\qquad \sum_{i=1}^n w_i\le 2m .
\tag{4}
```

## An index in the original lattice

The homomorphism $`f\mapsto f(C)a_S+L_S`$ from $`O`$ has image $`G_a`$. Its kernel $`I`$ is an integral ideal of $`O`$ of index $`g_a`$ because $`L_S`$ is $`C`$-stable and $`a_S`$ is rational. For $`f\in I`$ and $`t\in O`$ the vector $`(tf)(C)a_S`$ belongs to $`L_S`$. Hence $`\mathop{\mathrm{Tr}}(vtf)\in\mathbb Z`$. The trace dual of $`O`$ is $`S'(\lambda)^{-1}O`$. Indeed the pairing $`\mathop{\mathrm{Tr}}(u t/S'(\lambda))`$ on the power basis is integral and unimodular: Lagrange interpolation identifies it with the top coefficient of the remainder of $`ut`$ modulo $`S`$. Its matrix has zeros below total degree $`n-1`$ and ones on the opposite diagonal.

Put $`x=S'(\lambda)v`$. The preceding integrality proves $`xI\subseteq O`$. The larger ideal $`I_v=\{f\in O:xf\in O\}`$ contains $`I`$. Its index $`d_v=[O:I_v]`$ divides $`g_a`$. Multiplication by $`x`$ has determinant $`N_{E/\mathbb Q}(x)`$, so its covolume gives
```math
1\ \le\ [O:xI_v]
 =d_v |N_{E/\mathbb Q}(x)|
 =d_v\,|\mathop{\mathrm{Disc}}S|\prod_i w_i
 \ \le\ d_v\,|\mathop{\mathrm{Disc}}S|(2m/n)^n .
\tag{5}
```
The final inequality is arithmetic-geometric mean applied to (4). In particular (1) and (2) will hold even with the smaller $`d_v`$ in place of $`g_a`$.

## The determinant and the period

Let $`\alpha_i`$ be the roots of $`S`$ and let $`S_p=\prod_i(X-\alpha_i^p)`$. The $`p`$th powers are pairwise distinct: the embeddings of $`\mathbb Q(\lambda)`$ above an embedding of $`\mathbb Q(\lambda^p)`$ have equal multiplicity, while $`\lambda^p`$ has only one preimage among the conjugates, by absolute value. Also $`S_p`$ and $`S`$ are coprime because $`S_p`$ is irreducible and its largest root in modulus is $`\lambda^p`$. Frobenius gives $`S_p\equiv S\bmod p`$, so $`|\mathop{\mathrm{Res}}(S,S_p)|\ge p^n`$. The ratio of their discriminants is a nonzero integer: the Vandermonde quotient is a product of algebraic integers and its square is rational. The $`2n`$-row Vandermonde determinant on both sets of roots therefore satisfies
```math
|\mathop{\mathrm{Disc}}S|\,p^n\ \le\ |\det V|
 \ \le\ (2n)^n\exp\big((2n-1)(p+1)h\big).
```
The upper bound is Hadamard's inequality on the rows: exactly the two nodes $`\lambda`$ and $`\lambda^p`$ have modulus greater than one. Combining with (5) gives (1) with $`d_v`$. For $`0<h\le1/8`$, Bertrand's postulate gives a prime $`\lfloor1/(4h)\rfloor<p<2\lfloor1/(4h)\rfloor`$. Thus $`p\ge1/(4h)`$ and $`2(p+1)h\le5/4`$. This proves (2). [Vandermonde estimate for compatible marks](bounded-compatible-mark-gap.md#the-determinant-estimate-when-powers-do-not-collide).

Let $`U`$ be the product of the distinct active cyclotomic factors on the span of $`a`$, with $`U=1`$ if none occur. Then $`U(C)a=U(C)a_S\in L_S`$, giving $`U(\lambda)O\subseteq I`$. Consequently there are surjections of additive groups
```math
O/U(\lambda)O\ \longrightarrow\ G_a\ \longrightarrow\ O/I_v .
```
If $`U\mid X^N-1`$, these are quotients of $`O/(\lambda^N-1)O`$. Its order is exactly $`R_N`$. It is the character group of the points fixed by the $`N`$th power on the torus dual to $`O`$ with its $`\lambda`$-action. Bounding each $`|\alpha_i^N-1|`$ by $`2\max(1,|\alpha_i|^N)`$ gives $`R_N\le 2^n e^{Nh}`$. Taking logs and using (2) proves (3). More generally, if $`U`$ divides $`\prod_{j=1}^k(X^{N_j}-1)`$, then
```math
\log\frac{1}{16e^{5/4}m h}
 \ \le\ \frac{\log d_v}{n}
 \ \le\ \frac{\log g_a}{n}
 \ \le\ k\log 2+\frac{h}{n}\sum_{j=1}^k N_j .
\tag{6}
```
In this form separate periods suffice and taking their least common multiple can be avoided.

The argument applies in varying dimension under the stated Lorentz cusp hypothesis. To use (2) for a uniform Salem gap one still needs a uniformly bounded value of $`m g_a^{1/n}`$ in suitable models, or another upper bound contradicting (2) as $`h\to0`$. The signature with two negative directions in the separate realization lacks the positivity used in (4). A Salem gap would itself address only a subclass of Lehmer's problem. For comparison, the fixed-action periodic-point limit concerns $`N\to\infty`$ with the action fixed. [Dimitrov, convergence to Mahler measure and periodic points](https://arxiv.org/abs/1611.04664).

## Distance of integral hyperplanes from the axis

Take any spacelike integral vector $`a`$ of squared norm $`q=J(a,a)>0`$ with $`a_S\ne0`$. Let $`H_a=a^\perp\cap\mathbb H^r`$ and let $`d`$ be its infimum distance from the axis of $`C`$. Use the same definition of $`G_a`$ with this mark. Then for every prime $`p`$,
```math
q\,g_a^{1/n}\cosh(2d)
 \ \ge\ \frac p2\exp\!\left(-\left(2-\frac1n\right)(p+1)h\right).
\tag{7}
```
In particular, whenever the characteristic polynomial is $`S(X)`$ or $`S(X)(X+1)`$, for $`0<h\le1/8`$ every such hyperplane satisfies
```math
q\cosh(2d)\ \ge\ \frac{1}{16 e^{11/8}h}.
\tag{8}
```
For fixed $`q`$ this implies $`d\ge\frac12\log(1/h)-O_q(1)`$. The lattice dimension may vary. The [universal Salem construction](matrix-cusp-completion.md#the-hyperbolic-geometry-retained-by-this-construction) has precisely the second characteristic polynomial on its Lorentz complement. A normal lying entirely on the extra line defines a hyperplane containing the whole axis, explaining the hypothesis $`a_S\ne0`$.

Write $`a_{\rm hyp}`$ for the projection of $`a`$ onto the boost plane and put $`z=J(a_{\rm hyp},a_{\rm hyp})`$. The two real spectral coefficients are each $`z/2`$. The compact coefficients are nonnegative and sum to $`q-z`$. The total absolute mass of all coefficients is therefore $`q+2\max(0,-z)`$. The rational orbit of $`a_S\ne0`$ spans $`V_S`$ by irreducibility, so its projections to both real eigenlines are nonzero. Nondegeneracy of their pairing gives $`z\ne0`$ and hence $`v\ne0`$. Applying arithmetic-geometric mean to the absolute weights in (5) bounds $`|\mathop{\mathrm{Disc}}S|^{-1/n}`$ by $`d_v^{1/n}(q+2\max(0,-z))/n`$. The same Vandermonde determinant now bounds the total absolute mass times $`g_a^{1/n}`$ below by the right side of (7).

For a point $`y`$ on the unit negative hyperboloid the distance to $`H_a`$ is $`\mathop{\mathrm{arsinh}}(|J(y,a)|/\sqrt q)`$. Along the axis this scalar product uses only $`a_{\rm hyp}`$. For spacelike projection its minimum absolute value is zero. For timelike projection it is $`\sqrt{-z}`$, by a Lorentz orthonormal basis of the two-plane. Thus $`q+2\max(0,-z)=q\cosh(2d)`$, proving (7). In the irreducible case $`g_a=1`$. With the additional sign line the projection calculation gives $`g_a\mid |S(-1)|`$, and the root product bounds $`|S(-1)|\le2^n e^h`$. Use the prime in (2) and $`e^{h/n}\le e^{1/8}`$ to obtain (8).

A uniform upper bound on the distance to one such bounded-norm hyperplane would yield a Salem gap for the corresponding family. The universal construction supplies an integral norm-two vector with active Salem component, but its distance to the axis has no established uniform upper bound.

## Exact index-three example

Let $`S=X^4-X^3-X^2-X+1`$, let $`\lambda`$ be its largest root and put $`t=\lambda+\lambda^{-1}`$. Its trace polynomial is $`t^2-t-3`$, with one root above two and the other in $`(-2,2)`$. The quadratic $`X^2-tX+1`$ over $`\mathbb Q(t)`$ is irreducible because its discriminant is negative at the latter real place. Write $`E=\mathbb Q(\lambda)`$ and $`v=1/(2+t)`$. On $`L=\mathbb Z[X]/((X+1)S)`$ take $`C`$ to be multiplication by $`X`$ and define
```math
J(f,g)=\mathop{\mathrm{Tr}}_{E/\mathbb Q}\!\big(vf(\lambda)g(\lambda^{-1})\big)
                +\tfrac23 f(-1)g(-1).
```
The trace involution interchanges $`\lambda`$ and $`\lambda^{-1}`$. Since $`v`$ is positive at both trace places, $`J`$ is symmetric of signature $`(4,1)`$, and $`C`$ preserves a timelike cone. For $`0\le j\le4`$ the five moments $`J(1,C^j1)`$ are $`4,-2,1,3,0`$. They imply integrality for every power by the monic unit recurrence.

For $`a=1`$ the kernel $`I`$ is $`(\lambda+1)O`$: an integral polynomial representing a pair with zero sign-line coordinate vanishes at $`-1`$. Hence $`g_a=|S(-1)|=3`$. Since $`\mathop{\mathrm{Tr}}(v)=10/3`$, also $`d_v=3`$. The discriminant is $`-507`$ and $`N(v)=1/9`$, so $`[O:xI_v]=169`$ in (5). This wall meets the axis. The second mark $`a'=(C-I)a`$ has squared norm $`12`$ and timelike boost projection of norm $`-2(t-2)/(t+2)`$ at the expanding place. It has the same index $`g_{a'}=3`$ because $`\lambda-1`$ is a unit. Its wall has positive distance given by $`\sinh^2 d=(t-2)/(6(t+2))`$.

An independent reader checked the arguments for (1)–(8), including the finite-quotient maps and the hyperplane distance formula. Exact arithmetic in the quartic example gives the Salem-part moments $`10/3,-4/3,1/3,11/3`$ at powers zero through three, the asserted discriminant and the index $`169`$.

## A positive definite lattice along the geodesic

For every point $`y`$ of the unit hyperboloid the positive definite form
```math
K_y(u,u)=J(u,u)+2J(u,y)^2
```
reverses the sign of $`J`$ on the time line through $`y`$. The proof of (7) gives the following statement for every integral vector $`a`$ with $`a_S\ne0`$, including timelike and null vectors:
```math
g_a^{1/n}\min_{y\ {\rm on\ the\ axis}} K_y(a,a)
 \ \ge\ \frac p2\exp\!\left(-\left(2-\frac1n\right)(p+1)h\right).
\tag{9}
```
Indeed with $`q=J(a,a)`$ now arbitrary, the sum of the absolute spectral weights is $`q-z+|z|`$. The minimum of $`J(a,y)^2`$ on the axis is $`\max(0,-z)`$, giving precisely the same expression. The argument proving (7) from the absolute weights applies. For a timelike $`a`$ of squared norm $`-q_0`$ this minimum of $`K_y(a,a)`$ is $`q_0\cosh(2d)`$, where $`d`$ is the distance from the axis to the normalized point $`\pm a/\sqrt{q_0}`$ on the chosen sheet. For future null $`a`$, it is $`2\min_y |J(a,y)|^2`$.

In the irreducible case $`G_a`$ is trivial and every nonzero $`a`$ has a Salem component. For $`0<h\le1/8`$ the squared first lattice minimum at every point of the geodesic is therefore at least $`1/(8e^{5/4}h)`$. For characteristic polynomial $`S(X)(X+1)`$ the bound is $`1/(16e^{11/8}h)`$ on all integral vectors outside the extra line. The second successive minimum squared obeys the same bound, since two independent vectors cannot both lie on that line. Applied to the null case, the estimate excludes the axis from every normalized horoball $`|J(a,y)|\le1`$ with active integral normal $`a`$ at sufficiently small $`h`$ in these two models. The quadratic form $`K_y`$ has determinant $`|\det J|`$ in any lattice basis, by the sign reversal on one line. A uniform upper bound for the length of one vector outside the extra line somewhere along a suitable closed geodesic would prove a Salem gap.
