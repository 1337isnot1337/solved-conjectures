# Where a holomorphic family of compact operators is quasinilpotent

## Questions

A compact operator is called a Volterra operator if its spectrum is $`\{0\}`$. M. C. White proved that an analytic multifunction on a plane domain whose values are sequences in $`\ell^p`$ with locally bounded norms is equal to $`\{0\}`$ on a discrete set or everywhere (a case of his Theorem 5.1). He asked whether this holds for null sequences, and put the question also for operators.

> If a holomorphic function $`f:G\to K(H)`$ has a Volterra operator as its value on a set which accumulates in $`G`$, is every value a Volterra operator?

This is the last question of [*Analytic multivalued functions and spectral trace*](https://gdz.sub.uni-goettingen.de/download/pdf/PPN235181684_0304/LOG_0053.pdf), Mathematische Annalen 304 (1996), p. 682. [Baribeau and Ransford](https://drna.padovauniversitypress.it/system/files/papers/Ransford_DRNA2018.pdf) ask the following as Problem F. Let $`K_1`$ and $`K_2`$ be analytic multifunctions on a plane domain whose values are sequences tending to zero. If $`K_1=K_2`$ on a set with a limit point in the domain, must $`K_1\equiv K_2`$?

Problem G of the same paper concerns Picard’s theorem. Let $`K`$ be a non-constant analytic multifunction on $`\mathbb C`$, and let $`\hat K(\mathbb C)`$ be the union of the polynomial hulls of its values. How large can $`\mathbb C\setminus\hat K(\mathbb C)`$ be? By a theorem of Aupetit and Zraïbi this set is polar if the hulls are not constant. The authors know examples where it is infinite, “however, we know of no example where $`\mathbb C\setminus\hat K(\mathbb C)`$ is uncountable.”

The last question concerns entire functions that depend on a parameter. Julia, Lelong and Tsuji studied the set $`P`$ of parameters $`w`$ for which $`f(\cdot,w)`$ has no zeros. [Eremenko](https://arxiv.org/pdf/math/0503750) proved that every compact set of zero capacity in the unit disc is such a set. He wrote: “It is not clear whether a similar result holds with multidimensional parameter space $`D`$ and arbitrary closed pluripolar set $`P\subset D`$.”

## Results

A plurisubharmonic (psh) function may take the value $`-\infty`$ but is not identically $`-\infty`$.

**Theorem 1.** Let $`D\subset\mathbb C^d`$ be a pseudoconvex domain and let $`P\subset D`$, $`P\ne D`$. The following are equivalent.

- (a) There is a holomorphic function $`F:D\times\mathbb C\to\mathbb C`$ with $`F(z,0)=1`$ for all $`z`$ such that $`P`$ is the set of all $`z`$ for which $`F(z,\cdot)`$ has no zeros.
- (b) There is a holomorphic function $`T:D\to K(\ell^2)`$ such that $`P`$ is the set of all $`z`$ for which $`T(z)`$ is a Volterra operator.
- (c) $`P`$ is closed in $`D`$, and $`P=\{v=-\infty\}`$ for a psh function $`v`$ on $`D`$.

In (a) we can choose $`F`$ so that $`F(z,\cdot)`$ has infinitely many zeros for every $`z\notin P`$. In (b) we can choose $`T`$ so that $`T(z)-S`$ has rank at most one for all $`z`$, where $`S`$ is a fixed compact weighted shift with spectrum $`\{0\}`$.

**Corollary 2.** Let $`D\subset\mathbb C`$ be a domain. A set $`P\subset D`$ is the set of all $`z`$ with $`T(z)`$ Volterra, for some holomorphic $`T:D\to K(\ell^2)`$, if and only if $`P=D`$ or $`P`$ is a polar set that is closed in $`D`$.

So the answer to White’s question is no, for example with $`P=\{0\}\cup\{1/n:n\ge1\}`$. The set of Volterra values can also be uncountable. For the function $`T`$ of Corollary 2 let $`K_1(z)`$ be the spectrum of $`T(z)`$ and let $`K_2(z)=\{0\}`$. These are analytic multifunctions, and their values are finite sets or null sequences together with 0. They agree exactly on $`P`$. So the answer to Problem F is also no.

**Corollary 3.** Let $`D`$ and $`P\ne D`$ be as in Theorem 1. If (c) holds, there is a holomorphic $`f:\mathbb C\times D\to\mathbb C`$ such that $`f(\cdot,w)`$ has no zeros for $`w\in P`$ and has infinitely many isolated zeros for $`w\in D\setminus P`$. For some closed pluripolar sets there is no such function. An example is $`P=\{0\}\times\{|w_2|\le\frac12\}`$ in the unit bidisc.

**Corollary 4.** Let $`Q\subset\mathbb C`$ be a closed polar set. There is a non-constant analytic multifunction $`K`$ on $`\mathbb C`$ with $`\mathbb C\setminus K(\mathbb C)=Q`$ such that every $`K(z)`$ is a finite set or a convergent sequence together with its limit.

Such values are polynomially convex, so $`\hat K=K`$. There are uncountable compact polar sets, for example thin Cantor sets. So the set in Problem G can be uncountable, and it can be any closed set that the theorem of Aupetit and Zraïbi allows.

Eremenko’s theorem and Section 2 already answer White’s question for the unit disc, since the function in his proof has no zeros with first variable 0. His proof uses the universal covering of $`D\setminus P`$. The proof of Theorem 1 is different. Section 6 gives a short elementary proof for one sequence.

## 1. Tools

Let $`\Omega\subset\mathbb C^N`$ be a pseudoconvex open set and let $`E\subset\Omega`$ be compact. We call $`E`$ *convex* in $`\Omega`$ if for every $`x\in\Omega\setminus E`$ there is an $`h\in\mathcal O(\Omega)`$ with $`|h(x)|>\max_E|h|`$. We use four standard facts (L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, Theorem 4.3.4 for the first, Section 4.3 for the second, Chapter 5 for the last).

1. $`E`$ is convex in $`\Omega`$ if for every $`x\in\Omega\setminus E`$ there is a psh function $`\psi`$ on $`\Omega`$ with $`\psi(x)>\sup_E\psi`$.
2. If $`E`$ is convex in $`\Omega`$, then every function that is holomorphic in a neighbourhood of $`E`$ is a uniform limit on $`E`$ of functions in $`\mathcal O(\Omega)`$.
3. If $`E`$ is convex in $`\Omega`$, then every neighbourhood $`\omega`$ of $`E`$ contains a compact set $`N`$ that is convex in $`\Omega`$ and a pseudoconvex open set $`W`$ with $`E\subset W\subset N`$.
4. If a pseudoconvex open set $`W`$ is the union of two open sets $`A`$ and $`B`$, then every $`c\in\mathcal O(A\cap B)`$ is of the form $`c=b-a`$ with $`a\in\mathcal O(A)`$ and $`b\in\mathcal O(B)`$.

Fact 3 follows from the definition. Let $`\omega`$ be relatively compact, let $`\phi`$ be a continuous psh exhaustion function of $`\Omega`$, and let $`\phi<s`$ on the closure of $`\omega`$. The compact set $`\{\phi\le s\}\setminus\omega`$ is covered by finitely many sets $`\{|h_i|>1\}`$ with $`h_i\in\mathcal O(\Omega)`$ and $`\max_E|h_i|<1`$. Let $`N=\{\phi\le s,|h_i|\le1\}`$ and $`W=\{\phi<s,|h_i|<1\}`$.

## 2. From functions to operators

**Proof of (a) ⇒ (b).** Write $`F(z,u)=1+\sum_{l\ge1}c_l(z)u^l`$ with $`c_l\in\mathcal O(D)`$. Let $`L_1\subset L_2\subset\cdots`$ be compact subsets of $`D`$ whose interiors cover $`D`$. If $`|F|\le M`$ on $`L_j\times\{|u|\le\rho\}`$, then $`|c_l|\le M\rho^{-l}`$ on $`L_j`$. Here $`\rho`$ is arbitrary, so $`\max_{L_j}|c_l|^{1/l}\to0`$ as $`l\to\infty`$, for each $`j`$. Hence there are indices $`j(1)\le j(2)\le\cdots`$ with $`j(l)\to\infty`$ and

```math
\gamma_l=\max_{L_{j(l)}}|c_l|^{1/l}\to0 .
```

Put $`\alpha_l=\tfrac1l+2\sup_{k\ge l}\gamma_k`$. This sequence is positive and decreases to 0. Put $`\pi_1=1`$ and $`\pi_l=\alpha_1\alpha_2\cdots\alpha_{l-1}`$. For $`i<l`$ we have $`\alpha_i\ge2\gamma_l`$, so $`\pi_l\ge(2\gamma_l)^{l-1}`$. Let $`b_l=-c_l/\pi_l`$. On $`L_{j(l)}`$ this gives $`|b_l|\le2^{-(l-1)}\gamma_l`$. So $`\sum_l|b_l|^2`$ converges uniformly on compact subsets of $`D`$, and $`\varphi_z(x)=\sum_lb_l(z)x_l`$ is a bounded linear functional on $`\ell^2`$ that depends holomorphically on $`z`$. Let $`e_1,e_2,\dots`$ be the standard basis of $`\ell^2`$, and let

```math
Se_l=\alpha_le_{l+1},\qquad T(z)x=Sx+\varphi_z(x)\,e_1 .
```

Since $`\alpha_l\to0`$, the operator $`S`$ is compact with spectrum $`\{0\}`$. So $`T`$ is holomorphic with compact values. The spectrum of $`T(z)`$ consists of 0 and the nonzero eigenvalues. Let $`\lambda\ne0`$. The equation $`T(z)x=\lambda x`$ means

```math
\lambda x_1=\varphi_z(x),\qquad\lambda x_{l+1}=\alpha_lx_l\quad(l\ge1).
```

The second part is equivalent to $`x_l=\pi_l\lambda^{-(l-1)}x_1`$ for all $`l`$. These sequences are in $`\ell^2`$ because $`\alpha_l\to0`$. So $`\lambda`$ is an eigenvalue if and only if the first equation holds for $`x_1=1`$. With $`u=1/\lambda`$ this is $`1=\sum_lb_l(z)\pi_lu^l=-\sum_lc_l(z)u^l`$, that is, $`F(z,u)=0`$. Therefore

```math
\sigma(T(z))=\{0\}\cup\{1/u:F(z,u)=0\}, \tag{1}
```

and $`T(z)`$ is a Volterra operator if and only if $`F(z,\cdot)`$ has no zeros. ∎

**Proof of (b) ⇒ (c).** Let $`v(z)=\log\rho(T(z))`$, where $`\rho`$ is the spectral radius. The functions $`2^{-k}\log\|T(z)^{2^k}\|`$ are psh or identically $`-\infty`$, and they decrease to $`v`$. So $`v`$ is psh, since $`P\ne D`$. We have $`P=\{v=-\infty\}`$. To see that $`P`$ is closed, let $`z_k\to z_0`$ in $`D`$ with $`z_k\in P`$. Suppose that $`T(z_0)`$ has an eigenvalue $`\lambda\ne0`$. It is an isolated point of the spectrum. The Riesz projections of $`T(z_k)`$ for a small circle about $`\lambda`$ are 0, and they converge to the one of $`T(z_0)`$, which is not 0. This is a contradiction. ∎

## 3. The main step

Let (c) hold. For $`s>0`$ let $`\Delta_s=\{u\in\mathbb C:|u|\le s\}`$.

**Proposition 5.** *For every $`z_*\in D\setminus P`$ there is an $`F\in\mathcal O(D\times\mathbb C)`$ with $`F(z,0)=1`$ for all $`z\in D`$ such that $`F(z,\cdot)`$ has no zeros for $`z\in P`$ and $`F(z_*,\cdot)`$ has a zero.*

*Proof.* Let $`K_0=\{z_*\}`$. Let $`K_1\subset K_2\subset\cdots`$ be compact sets that are convex in $`D`$, with $`z_*\in K_1`$, whose interiors cover $`D`$. Sublevel sets of a continuous psh exhaustion function have these properties. Let $`P_n=P\cap K_n`$. So $`P_0=\varnothing`$. Let $`F_0(z,u)=1-u`$. We construct $`F_n\in\mathcal O(D\times\mathbb C)`$, $`n\ge1`$, such that

- (i) $`F_n(z,0)=1`$ for all $`z\in D`$,
- (ii) $`F_n`$ has no zeros on $`P_n\times\Delta_{n+2}`$, and
- (iii) $`|F_n-F_{n-1}|\le2^{-n-1}`$ on $`K_{n-1}\times\Delta_{n+1}`$.

*This is enough.* By (iii) the functions $`F_n`$ converge uniformly on compact sets to some $`F\in\mathcal O(D\times\mathbb C)`$ with $`F(z,0)=1`$. Let $`z\in P`$. For large $`n`$ the function $`F_n(z,\cdot)`$ has no zeros in $`\Delta_{n+2}`$. So $`F(z,\cdot)`$ has no zeros by Hurwitz’s theorem. By (iii), $`|F(z_*,u)-(1-u)|\le\frac12`$ for $`|u|\le2`$. On the circle $`|u-1|=1`$ this is less than $`|1-u|`$. By Rouché’s theorem $`F(z_*,\cdot)`$ has a zero in $`|u-1|<1`$.

*The construction.* Let $`n\ge1`$ and let $`F_{n-1}`$ satisfy (i) and (ii) with $`n-1`$ in place of $`n`$. This is true for $`n=1`$. Put

```math
X=K_{n-1}\times\Delta_{n+1},\qquad Y=P_n\times\Delta_{n+2},\qquad E=X\cup Y .
```

Then $`X\cap Y=P_{n-1}\times\Delta_{n+1}`$, and $`F_{n-1}`$ has no zeros there.

*Step 1. The sets $`E`$ and $`X\cap Y`$ are convex in $`D\times\mathbb C`$.* We use Fact 1. Let $`(z_0,u_0)\notin E`$.

- Let $`z_0\notin P`$ and $`z_0\notin K_{n-1}`$. Take $`h\in\mathcal O(D)`$ with $`\max_{K_{n-1}}|h|<1<|h(z_0)|`$, and let $`\psi=v(z)+t\log|h(z)|`$ with $`t>0`$. On $`Y`$ we have $`\psi=-\infty`$. On $`X`$ we have $`\psi\le\max_{K_{n-1}}v`$. For large $`t`$ the value $`\psi(z_0,u_0)`$ is larger than this.
- Let $`z_0\in K_{n-1}\setminus P`$. Then $`|u_0|>n+1`$. The same argument works for $`\psi=v(z)+t\log\frac{|u|}{n+1}`$.
- Let $`z_0\in P\cap K_n`$. Then $`|u_0|>n+2`$, and $`\psi=\log|u|`$ works.
- Let $`z_0\in P\setminus K_n`$. A function $`h\in\mathcal O(D)`$ with $`|h(z_0)|>\max_{K_n}|h|`$ works.

Now let $`(z_0,u_0)\notin X\cap Y`$. If $`z_0\notin P`$, then $`\psi=v`$ works. If $`z_0\in P\setminus K_{n-1}`$, take $`h\in\mathcal O(D)`$ with $`|h(z_0)|>\max_{K_{n-1}}|h|`$. If $`z_0\in P_{n-1}`$, then $`|u_0|>n+1`$, and $`\psi=\log|u|`$ works.

*Step 2. A function near $`E`$.* We claim that there are a neighbourhood $`W`$ of $`E`$ and a $`G\in\mathcal O(W)`$ with

```math
G(z,0)=1,\qquad|G-F_{n-1}|\le2^{-n-2}\ \text{on}\ X,\qquad G\ne0\ \text{on}\ Y. \tag{2}
```

If $`P_{n-1}=\varnothing`$, then $`X`$ and $`Y`$ are disjoint. Let $`G=F_{n-1}`$ near $`X`$ and $`G=1`$ near $`Y`$.

Let $`P_{n-1}\ne\varnothing`$. The function $`F_{n-1}`$ has no zeros on $`U\times\{|u|<s\}`$ for some open set $`U\supset P_{n-1}`$ and some $`s>n+1`$. Since $`F_{n-1}(z,0)=1`$, it has a holomorphic logarithm $`\ell`$ on this set with $`\ell(z,0)=0`$. By Fact 3 there is a compact set $`N\subset U\times\{|u|<s\}`$ that is convex in $`D\times\mathbb C`$ and whose interior $`V`$ contains $`X\cap Y`$. The compact sets $`X\setminus V`$ and $`Y\setminus V`$ are disjoint. So there are open sets $`A\supset X`$ and $`B\supset Y`$ with $`A\cap B=V`$. By Fact 3 there is a pseudoconvex open set $`W`$ with $`E\subset W\subset A\cup B`$. Replace $`A`$, $`B`$ and $`V`$ by their intersections with $`W`$. Then $`W=A\cup B`$ and $`A\cap B=V\subset N`$.

For an open set $`Q\subset D\times\mathbb C`$ let $`\mathcal O_0(Q)`$ be the Fréchet space of all functions in $`\mathcal O(Q)`$ that vanish at the points $`(z,0)\in Q`$. If $`c\in\mathcal O_0(V)`$, then $`c/u\in\mathcal O(V)`$. Fact 4 for $`c/u`$ shows that $`c=b-a`$ with $`a\in\mathcal O_0(A)`$ and $`b\in\mathcal O_0(B)`$. So $`(a,b)\mapsto b-a`$ is a continuous linear map from $`\mathcal O_0(A)\oplus\mathcal O_0(B)`$ onto $`\mathcal O_0(V)`$. By the open mapping theorem it is open. Let $`\eta>0`$. Then there are a compact set $`M\subset V`$ and a $`\kappa>0`$ such that every $`c\in\mathcal O_0(V)`$ with $`\max_M|c|<\kappa`$ has the form

```math
c=b-a,\qquad a\in\mathcal O_0(A),\quad b\in\mathcal O_0(B),\quad\max_X|a|<\eta. \tag{3}
```

Choose $`\eta`$ with $`(e^\eta-1)\max_X|F_{n-1}|\le2^{-n-2}`$, and then $`M`$ and $`\kappa`$. By Fact 2 the function $`\ell/u`$ can be approximated uniformly on $`N`$ by functions in $`\mathcal O(D\times\mathbb C)`$. So there is a $`p\in\mathcal O(D\times\mathbb C)`$ with $`p(z,0)=0`$ and $`|\ell-p|<\kappa`$ on $`N`$. Apply (3) to $`c=\ell-p`$. On $`V`$ we get $`\ell+a=p+b`$, so $`F_{n-1}e^a=e^{p+b}`$. Hence

```math
G=F_{n-1}e^a\ \text{on}\ A,\qquad G=e^{p+b}\ \text{on}\ B
```

defines a function $`G\in\mathcal O(W)`$. It has the properties (2).

*Step 3. The function $`F_n`$.* The function $`(G-1)/u`$ is holomorphic on $`W`$. By Step 1 and Fact 2 it can be approximated uniformly on $`E`$ by functions $`H\in\mathcal O(D\times\mathbb C)`$. Put $`F_n=1+uH`$. If the approximation is good enough, then $`|F_n-G|\le2^{-n-2}`$ on $`X`$ and $`|F_n-G|<\min_Y|G|`$ on $`Y`$. So (i), (ii) and (iii) hold. ∎

## 4. Proof of (c) ⇒ (a)

Let $`F`$ and $`z_*`$ be as in Proposition 5. By Hurwitz’s theorem $`F(z,\cdot)`$ has a zero for all $`z`$ near $`z_*`$. The product of two functions as in Proposition 5 has the zeros of both and no zeros for $`z\in P`$. So for every compact set $`L\subset D\setminus P`$ there is a $`G_L\in\mathcal O(D\times\mathbb C)`$ with $`G_L(z,0)=1`$ for all $`z\in D`$ such that $`G_L(z,\cdot)`$ has no zeros for $`z\in P`$ and has a zero for every $`z\in L`$.

Let $`L_1,L_2,\dots`$ be compact subsets of $`D\setminus P`$ such that every point of $`D\setminus P`$ belongs to infinitely many of them. Let $`K_j`$ be as in Section 3. Since $`G_{L_j}(z,0)=1`$, there is a $`\lambda_j\in(0,1)`$ with $`|G_{L_j}(z,\lambda_ju)-1|\le2^{-j}`$ for $`z\in K_j`$ and $`|u|\le j`$. The product

```math
F(z,u)=\prod_{j\ge1}G_{L_j}(z,\lambda_ju)
```

converges uniformly on compact subsets of $`D\times\mathbb C`$. We have $`F(z,0)=1`$, and $`F(z,u)=0`$ if and only if one of the factors is 0. So $`F(z,\cdot)`$ has no zeros for $`z\in P`$. If $`z\notin P`$, then infinitely many factors have a zero. Only finitely many factors vanish at a given point, so $`F(z,\cdot)`$ has infinitely many zeros. ∎

## 5. The corollaries

*Proof of Corollary 2.* Let $`T:D\to K(\ell^2)`$ be holomorphic, and let $`P\ne D`$ be the set of its Volterra points. By Theorem 1 it is closed in $`D`$ and is the set where a subharmonic function is $`-\infty`$. So it is polar. Conversely, for $`P=D`$ take $`T=0`$. Let $`P\ne D`$ be polar and closed in $`D`$. It is a union of compact sets $`Q_1\subset Q_2\subset\cdots`$. By Evans’s theorem there are finite measures $`\mu_j`$ on $`Q_j`$ whose logarithmic potentials $`p_j(z)=\int\log|z-w|\,d\mu_j(w)`$ are equal to $`-\infty`$ exactly on $`Q_j`$. Let $`M_j=\max_{|z|\le j}p_j`$, and let $`L_1\subset L_2\subset\cdots`$ be compact sets whose interiors cover $`D\setminus P`$. Choose $`c_j>0`$ with $`c_j|p_j-M_j|\le2^{-j}`$ on $`L_j`$. Then $`v=\sum_jc_j(p_j-M_j)`$ is subharmonic on $`D`$ and is equal to $`-\infty`$ exactly on $`P`$. So (c) holds. ∎

For Problem F we also need that $`z\mapsto\sigma(T(z))`$ is an analytic multifunction. This is a general property of spectra of holomorphic operator functions (Słodkowski). It also follows from (1). The complement of the graph is the set $`\{(z,w):w\ne0,F(z,1/w)\ne0\}`$. This is the complement of the zero set of a holomorphic function in $`D\times(\mathbb C\setminus\{0\})`$, so it is pseudoconvex.

*Proof of Corollary 3.* The first part is Theorem 1 with $`f(u,z)=F(z,u)`$. Let $`P`$ be the set in the bidisc and suppose that $`f`$ exists. Then $`f(\cdot,(0,\zeta))`$, $`|\zeta|<1`$, is a holomorphic family of entire functions, none of them identically 0. By the theorem of Lelong and Tsuji (Proposition 2 of Eremenko) the set of all $`\zeta`$ for which there are no zeros is polar or the whole disc. But it is $`\{|\zeta|\le\frac12\}`$. ∎

*Proof of Corollary 4.* The set $`Q`$ is polar, so there is a point $`a\notin Q`$. Let $`P=\{0\}\cup\{1/(w-a):w\in Q\}`$. This set is bounded because $`Q`$ is closed and $`a\notin Q`$. It is closed because $`Q`$ is closed and $`0\in P`$. It is polar, since it is the union of a point and the image of a polar set under a Möbius map. By the proof of Corollary 2 it satisfies (c) for $`D=\mathbb C`$. Theorem 1 gives an entire function $`F(u,z)`$ of two variables, in which $`u`$ is now the parameter, such that $`F(u,0)=1`$ for all $`u`$, and $`F(u,\cdot)`$ has no zeros if and only if $`u\in P`$. Put

```math
K(z)=\{a\}\cup\{a+1/u:F(u,z)=0\}\qquad(z\in\mathbb C).
```

Since $`0\in P`$, we have $`F(0,z)\ne0`$ for all $`z`$. So the zeros of the entire function $`F(\cdot,z)`$ are different from 0 and have no limit point in $`\mathbb C`$, and $`K(z)`$ is a finite set or a sequence converging to $`a`$ together with $`a`$. For $`z`$ near $`z_0`$ and $`|u|`$ small we have $`F(u,z)\ne0`$, so $`K`$ is locally bounded. The complement of its graph is $`\{(z,w):w\ne a,F(1/(w-a),z)\ne0\}`$. This set is open and pseudoconvex, being the complement of the zero set of a holomorphic function in $`\mathbb C\times(\mathbb C\setminus\{a\})`$. So $`K`$ is an analytic multifunction. Let $`w\ne a`$ and $`u=1/(w-a)`$. Then $`w\in K(\mathbb C)`$ if and only if $`F(u,\cdot)`$ has a zero, that is, $`u\notin P`$, that is, $`w\notin Q`$. So $`\mathbb C\setminus K(\mathbb C)=Q`$. We have $`K(0)=\{a\}`$, and $`K(z)`$ is different for some $`z`$ because $`Q\ne\mathbb C\setminus\{a\}`$. ∎

## 6. One sequence, by elementary means

For White’s question it is enough to have an entire function $`F(z,u)`$ and distinct $`z_n\ne0`$ with $`z_n\to0`$ such that $`F(z,0)=1`$, $`F(1,u)=1-u`$, and $`F(z_n,\cdot)`$ has no zeros. Here is a direct construction.

Put $`F_0(z,u)=1-zu`$. We construct entire functions $`F_n`$ and points $`z_n`$ such that $`F_n(z,0)=1`$, $`F_n(0,u)=1`$, $`F_n(1,u)=1-u`$, and $`F_n(z_j,\cdot)`$ has no zeros for $`1\le j\le n`$. Let $`F_{n-1}`$ and $`z_1,\dots,z_{n-1}`$ be given. As $`z\to0`$ we have $`F_{n-1}(z,u)\to1`$ uniformly for $`|u|\le n+1`$. So we can choose $`z_n`$ with $`0<|z_n|<1/n`$, different from $`1,z_1,\dots,z_{n-1}`$, such that $`F_{n-1}(z_n,\cdot)`$ has no zeros in $`|u|\le n+1`$. Let $`q_n`$ be a polynomial with $`q_n(z_n)=1`$ that vanishes at $`0,1,z_1,\dots,z_{n-1}`$, and let $`M_n`$ be the maximum of $`|q_n|`$ on $`|z|\le n`$. The Taylor polynomials of $`\log F_{n-1}(z_n,u)`$ at $`u=0`$ converge uniformly on $`|u|\le n`$. So there is a polynomial $`p_n`$ with $`p_n(0)=0`$ and $`|e^{p_n(u)}-F_{n-1}(z_n,u)|\le2^{-n}/(1+M_n)`$ for $`|u|\le n`$. Put

```math
F_n(z,u)=F_{n-1}(z,u)+q_n(z)\,(e^{p_n(u)}-F_{n-1}(z_n,u)).
```

The added term vanishes for $`u=0`$ and for $`z\in\{0,1,z_1,\dots,z_{n-1}\}`$, and $`F_n(z_n,u)=e^{p_n(u)}`$. Moreover $`|F_n-F_{n-1}|\le2^{-n}`$ for $`|z|\le n`$, $`|u|\le n`$. So $`F_n`$ converges uniformly on compact sets to an entire function $`F`$ with the stated properties, and $`F(z_n,u)=e^{p_n(u)}`$. ∎

## Remarks

1. By White’s Theorem 5.1 the eigenvalue sequences of the functions $`T`$ in Corollary 2 cannot have locally bounded $`\ell^p`$ norms, for any $`p<\infty`$, if $`P\ne D`$ has a limit point in $`D`$.
2. If the values are compared only as sets, Problem F has a simpler negative answer. The multifunctions $`\{0\}\cup\{1/n:n\ge1\}\cup\{z\}`$ and $`\{0\}\cup\{1/n:n\ge1\}`$ agree at $`z=1/n`$. Here the point $`1/n`$ has multiplicity two in the first and one in the second. The examples above do not depend on this, because $`\{0\}`$ leaves no nonzero point to count.
3. Theorem 1 and its proof hold for connected Stein manifolds $`D`$.
4. Let $`f:\mathbb C\times D\to\mathbb C`$ be holomorphic with $`f(\cdot,w)\not\equiv0`$ for all $`w`$, without a normalisation at 0. Let $`P`$ be the set of $`w`$ for which $`f(\cdot,w)`$ has no zeros. Around each point of $`D`$ choose an open ball $`U\subset D`$ and a number $`a\in\mathbb C`$ such that $`f(a,w)\ne0`$ on $`U`$. Either $`P\cap U=U`$ or Theorem 1 applied to $`F(w,u)=f(a+u,w)/f(a,w)`$ gives (c) for $`P\cap U`$ in $`U`$. In either case $`P\cap U`$ is closed in $`U`$, so $`P`$ is closed in $`D`$.

## Sources

- M. C. White, *Analytic multivalued functions and spectral trace*, Mathematische Annalen 304 (1996), 669–683.
- L. Baribeau and T. Ransford, *Some open problems in the theory of analytic multifunctions*, Dolomites Research Notes on Approximation 11 (2018), 116–121. Problems F and G, and Theorem 5.2 (Aupetit and Zraïbi, Studia Mathematica 79 (1984), 217–226).
- A. Eremenko, *Exceptional values in holomorphic families of entire functions*, Michigan Mathematical Journal 54 (2006), 687–696, [arXiv:math/0503750](https://arxiv.org/abs/math/0503750). Proposition 2 and Theorem 1. It cites G. Julia (1926), P. Lelong and M. Tsuji.
- Z. Słodkowski, *Analytic set-valued functions and spectra*, Mathematische Annalen 256 (1981), 363–386.
