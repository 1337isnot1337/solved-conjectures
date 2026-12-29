# When a second parity relation lifts inside an original binary return

Let $`W`$ be the difference of two independent fair binary words on $`n=2m`$ consecutive sites. Write $`W(T)=U(T^2)+TV(T^2)`$. For a monic integral polynomial $`D`$ with $`D(0)=\pm1`$, put $`E_n(D)=-\ln\Pr(D\mid W)`$ and write $`D(T)=D_0(T^2)+TD_1(T^2)`$.

Assume that the two half-word evaluation maps have the same integer kernel $`\Lambda\subseteq\mathbb Z^m`$ and that $`D\mid W`$ implies $`U,V\in\Lambda`$. For example, one can evaluate both halves in any quotient of $`\mathbb Z[Y]/(D_0,D_1)`$ at the class of $`Y`$. For evaluation at $`y=x^2`$ in the original prime field, vanishing of both $`D_0(y)`$ and $`D_1(y)`$ gives the required condition. [The complete parity ring](how-much-entropy-the-complete-parity-rings-can-supply.md).

Let $`J:\mathbb R^m\to\mathbb R^t`$ insert a common shift and pad with zeros. Take $`J=I`$ when no padding is needed. In the target coefficient space let $`\Pi`$ project orthogonally off a rational low subspace. Suppose $`\Pi J\Lambda`$ lies in a lattice $`\Gamma`$ of rank $`b'`$ whose rank-$`i`$ sublattices have determinant at least $`e^{iw'}`$ for every $`i\ge1`$. Assume that projected output zero implies divisibility by a fixed monic integral unit polynomial $`F(Y)`$ on each physical half-window. Set

```math
 \psi(w')=-\ln\!\left(1-\exp\left[-\frac{e^{2w'}}{4\pi\mathrm e}\right]\right),
 \qquad C=\mathrm{lcm}\big(D(T),F(T^2)\big).
```

At every target threshold $`w'`$, regardless of the threshold that selected $`D`$,

```math
 \begin{aligned}
 \Pr(\Pi JU=\Pi JV=0\mid D\mid W)&\ge e^{-2b'\psi(w')},
 \\ E_n(C)&\le E_n(D)+2b'\psi(w').
 \end{aligned}                                                        \tag{1}
```

The first probability is conditional on the original return. Individual returning words can have norm larger than the target lattice threshold.

## A joint atom on the original sites

Consider the linear map taking a coefficient vector to its remainder modulo $`D`$ and its two projected half-words. Let $`P`$ project orthogonally onto the row span of this map. The two maps have the same kernel, so every joint atom is an atom of $`PW`$. For a coefficient vector $`v`$ giving outputs $`(0,\gamma_1,\gamma_2)`$ one has $`\|Pv\|^2\ge\|\gamma_1\|^2+\|\gamma_2\|^2`$. Indeed the two parity blocks of $`Pv`$ give the same outputs as those of $`v`$, have disjoint positions and are each mapped by the contraction $`\Pi J`$.

The tilted atom inequality bounds $`\Pr(PW=Pv)`$ by $`e^{-\|Pv\|^2/2}\Pr(PW=0)`$. Summing over both outputs in $`\Gamma`$ bounds the ratio of the original return probability to the all-zero joint atom by $`(\sum_{\gamma\in\Gamma}e^{-\|\gamma\|^2/2})^2`$. Apply the stable lattice Gaussian bound to $`e^{-w'}\Gamma`$ to bound this ratio by $`e^{2b'\psi(w')}`$. At projected zero, $`F`$ divides both halves, so $`F(T^2)`$ divides the full word. This proves (1). The same estimate holds when any original sites are frozen to zero. [Tilted projected atoms](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#bounding-each-projected-atom-relative-to-the-zero-atom) · [Stable lattice Gaussian bound](how-high-lattice-slopes-force-erasures-at-one-prime.md#distance-from-a-random-sign-vector-to-the-projected-lattice).

## The independent degree test at this width

Put $`B=E_n(D)+2b'\psi(w')`$ and $`b(l)=-\ln[4^{-l}\binom{2l}{l}]`$. Suppose $`B\lt n\ln2`$. Let $`K`$ be the largest integer $`1\le l\lt n`$ satisfying $`l b(\lfloor n/l\rfloor)\le B`$, allowing also the choice $`K=0`$ when there is no such integer. Then

```math
 2\deg F-\deg\gcd\big(D,F(T^2)\big)\le K-\deg D.                      \tag{2}
```

For a monic degree-$`l`$ polynomial with unit constant term, each complete block of $`l`$ consecutive powers forms an integral basis. For $`l\le n`$, drop the incomplete block in the character integral and apply Hölder over the $`\lfloor n/l\rfloor`$ complete blocks. The uniform character coordinates on each basis give a lower bound $`l b(\lfloor n/l\rfloor)`$ on collision entropy. For $`l\ge n`$ linear independence gives $`n\ln2`$. Apply these bounds to $`C`$ in (1). If $`F`$ is irreducible and $`K-\deg D\lt\deg F`$, then $`F(T^2)`$ divides $`D`$ in full. Every irreducible factor of $`F(T^2)`$ has degree at least $`\deg F`$, since its root squares to a root of $`F`$, and $`F(T^2)`$ is squarefree. Two distinct factors can account for this divisibility without a degree drop in either factor's field.

At an original slow prime mark with fair collision entropy $`E`$ at width $`N`$, the full comparison gives $`E_n(D)\le E+C_0\min(n,\deg D)\varepsilon(E/N)`$ for such a window with $`n\le N`$. If $`n\asymp N`$, $`h=E/N\to0`$, $`B\le(1+o(1))E`$ and $`\deg D\sim2E/\ln(1/h)`$, then $`K-\deg D=o(\deg D)`$. Indeed the defining inequality first gives $`l\le B/\ln2`$, and then gives $`l\le(2+o(1))E/\ln(1/h)`$. Thus an independently supplied irreducible $`F`$ of degree a fixed positive fraction of $`\deg D`$ lifts at this physical window. This use of (1) requires a nontrivial target at the given width. [Full-mask return comparison, (3)](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial).

## Counting only the new directions

Let $`K_D`$ be the real kernel of the width-$`n`$ remainder map for $`D`$, and let $`L`$ take both projected parity outputs. Put $`s=\mathrm{rank}(L|_{K_D})`$ and $`\Gamma_0=\Gamma^2\cap L(K_D)`$. Then (1) holds with $`\min(s,2b')`$ in place of $`2b'`$. Every possible output pair under the original return belongs to $`\Gamma_0`$, of rank at most $`\min(s,2b')`$. To check its subdeterminants, project any subgroup of $`\Gamma^2`$ onto the first component. Its discrete image has determinant bounded above by that of the orthogonal quotient off the kernel, since this projection is a contraction. The kernel lies in the second copy of $`\Gamma`$. Multiplying its determinant with that of the orthogonal quotient gives the full subgroup determinant. Thus each rank-$`i`$ sublattice of $`\Gamma_0`$ has determinant at least $`e^{iw'}`$. Sum the tilted atom inequality over $`\Gamma_0`$ to get the refinement, also with $`\mathrm{rank}\,\Gamma_0`$ itself.

Suppose now that the projected target kernel on its padded physical window equals the $`F`$-multiples as a rational space, as holds for a principal plateau with its full trimmed generator and sufficient padding. This equality extends to the real spans. In $`K_D`$, the joint kernel consists of all real $`C`$-multiples of degree below $`n`$, since $`F`$ divides both parity lanes exactly when $`F(T^2)`$ divides the original polynomial. Set $`d_0=\min(\deg D,n)`$ and $`k=\min(\deg C,n)`$. The two remainder maps have ranks $`d_0`$ and $`k`$ by monic division, so $`s=k-d_0`$. The finite test becomes

```math
 k b(\lfloor n/k\rfloor)\le E_n(C)\le E_n(D)+(k-d_0)\psi(w'),
 \qquad 1\le k\le n.                                                  \tag{3}
```

The left bound includes $`k=n`$. The largest integer in $`[\max(1,d_0),n]`$ satisfying the outside inequalities bounds $`k`$ through jumps of the integer block length.

Suppose $`\psi(w')\le\ln2-\eta`$ for a fixed $`\eta>0`$, $`n\asymp N`$, $`h=E/N\to0`$ and $`E_n(D)\le(1+o(1))E`$. First (3) gives $`k\eta\le E_n(D)`$, so $`k\lt n`$ for large $`N`$, $`k=\deg C`$, $`d_0=\deg D`$ and $`n/k\gg1/h`$. Substituting $`b(l)=\tfrac12\ln l+O(1)`$ in (3) gives $`k\le(2+o(1))E/\ln(1/h)`$. At $`\deg D\sim2E/\ln(1/h)`$ the new degree $`\deg C-\deg D`$ is therefore $`o(\deg D)`$. Every irreducible factor $`f`$ of $`F`$ with $`\deg f>\deg C-\deg D`$ satisfies $`f(T^2)\mid D`$ by the argument after (2). All $`w'\ge2`$ satisfy the margin condition with an absolute $`\eta`$. The conclusion requires the specified principal kernel at the actual half-width. The possible size of a coprime resultant remains an independent issue. [The common-factor and resultant alternatives](which-part-of-a-parity-ring-can-hide-in-a-slow-binary-word.md).

## A full orbit of the original marked root

Let $`x\in\mathbb F_p^\times`$ and let $`\Lambda_t`$ be the coefficient lattice of integer polynomials of degree below $`t`$ vanishing at $`x`$ modulo $`p`$. Among primitive sublattices choose $`M\subseteq\Lambda_t`$ minimizing $`\ln\det M-w\,\mathrm{rank}\,M`$ in the Euclidean coefficient metric, taking largest rank in a tie. Write $`V=\mathrm{span}_{\mathbb Q}M`$. Suppose this is a principal plateau

```math
 V=T^\ell D(T)\,\mathbb Q[T]_{\lt k},\qquad k\ge1,
```

with its full monic trimmed generator $`D`$, $`D(0)=\pm1`$ and $`D(x)=0`$ modulo $`p`$. For any integer $`s\ge1`$ write $`D(T)=\sum_{a=0}^{s-1}T^aD_a(T^s)`$. Then the following conditions are equivalent:

```math
 T^s-x^s\mid\overline D(T)\text{ in }\mathbb F_p[T]
 \quad\Longleftrightarrow\quad D_a(x^s)=0\text{ in }\mathbb F_p\text{ for every }a
 \quad\Longleftrightarrow\quad D\in\mathbb Z[T^s].                       \tag{4}
```

For $`p\nmid s`$, the first condition says exactly that $`\overline D`$ vanishes at each $`x\zeta`$ in the algebraic closure with $`\zeta^s=1`$. For $`p\mid s`$ the divisibility condition includes multiplicities. In particular, at an odd prime, $`-x`$ is also a root of $`\overline D`$ precisely when the full $`D`$ is even. If this $`D`$ is irreducible of positive degree and (4) holds, then $`[\mathbb Q(\alpha):\mathbb Q(\alpha^s)]=s`$ for a root $`\alpha`$. Indeed $`D(T)=B(T^s)`$ implies $`B`$ is irreducible and has degree $`\deg D/s`$. For reducible $`D`$ the symmetry can permute distinct irreducible factors.

The remainder of $`\overline D`$ modulo $`T^s-x^s`$ is $`\sum_aT^aD_a(x^s)`$. Conversely, $`D(T)=B(T^s)`$ and $`D(x)=0`$ give $`B(x^s)=0`$. To lift the modular condition to the integral polynomial, let $`P_a`$ keep the coefficients at exponents congruent to $`a`$ modulo $`s`$. Each $`P_a`$ is an integral orthogonal projection. Every $`f\in M`$ is an integral multiple of $`D`$ by monic division. Under the first condition in (4), its reduction is divisible by $`T^s-x^s`$, so $`(P_a f)(x)=0`$ for every $`a`$. Hence $`P_a M\subseteq\Lambda_t`$.

Every rational orthogonal quotient of $`M`$ of rank $`i`$ has determinant at most $`e^{wi}`$, by comparison with its primitive kernel. Every nonzero rank-$`i`$ sublattice of the projection of $`\Lambda_t`$ off $`V`$ has determinant strictly greater than $`e^{wi}`$, by comparison with its saturated preimage and the largest-rank tie rule. A nonzero projection of $`P_aM`$ off $`V`$ would be the image of an orthogonal quotient of $`M`$ under a contraction, contradicting these inequalities. Thus $`P_aV\subseteq V`$. [Slope comparison at the observed cutoff](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom).

The polynomials in $`V`$ of degree at most $`\ell+\deg D`$ form the line spanned by $`T^\ell D`$. Each residue-class projection of this generator belongs to the same line. Their disjoint supports allow just one nonzero projection. Since $`D(0)\ne0`$, all exponents of $`D`$ are divisible by $`s`$. This proves (4). Occurrence of the full modular orbit is an additional requirement at a single marked root.
