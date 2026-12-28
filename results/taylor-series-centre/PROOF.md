# Absolutely convergent Taylor series and the choice of the centre

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

Let $`\mathbb D`$ be the open unit disc and $`\mathbb T`$ the unit circle. For $`w\in\mathbb D`$ let $`\varphi_w(z)=\frac{z-w}{1-\bar wz}`$, so that $`\varphi_w^{-1}=\varphi_{-w}`$. For $`f`$ analytic in $`\mathbb D`$ let

```math
f_w(z)=f(\varphi_w(z))=\sum_{n\ge0}a_n^{(w)}z^n,\qquad W_f=\Bigl\{w\in\mathbb D:\ \sum_{n\ge0}|a_n^{(w)}|\lt\infty\Bigr\}.
```

**Theorem 1.** For every nonempty finite set $`E\subset\mathbb D`$ there is an analytic function $`f`$ in $`\mathbb D`$ with $`W_f=\mathbb D\setminus E`$.

**Theorem 2.** There is a bounded univalent function $`f`$ in $`\mathbb D`$ such that $`0\in W_f`$ and $`W_f`$ has area 0.

[Problem 5.21 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=93) asks whether $`W_f`$ is the whole disc if it is dense, or uncountable, or of positive measure, and whether $`W_f`$ is always empty or the whole disc if $`f`$ is univalent. Theorem 1 with one point in $`E`$ answers all three versions of the first question no. Theorem 2 answers the second question no.

The proof of Theorem 1 is in Sections 1 to 3. It is self-contained. The proof of Theorem 2 is in Section 4. It uses the [construction of a univalent function whose boundary curve has positive area](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/PROOF.md). We need the details of this construction and do not claim that it is the first of its kind. An [earlier public draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/e9da3ddef56dfa552ef98c0f8b3be82966282831/research/opus-research/univalent-wiener-osgood/PROOF.md) of 25 December 2026 contains a similar one, also with thin channels in a tree and a product formula for the coefficients. Neither text considers a change of the centre.

## 1. Notation

For a continuous function $`g`$ on $`\mathbb T`$ with Fourier coefficients $`\hat g(n)`$ let $`\|g\|_A=\sum_{n\in\mathbb Z}|\hat g(n)|\le\infty`$. For a power series we use the same notation for the sum of the absolute values of its coefficients. So $`w\in W_f`$ means $`\|f_w\|_A\lt\infty`$. If $`g`$ is analytic in a neighbourhood of $`\overline{\mathbb D}`$, then so is $`g\circ\varphi_w`$, and $`\|g\circ\varphi_w\|_A\lt\infty`$.

For a Schwartz function $`F`$ on $`\mathbb R`$ let $`\hat F(\xi)=\frac1{2\pi}\int F(x)e^{-i\xi x}dx`$, so that $`F(x)=\int\hat F(\xi)e^{i\xi x}d\xi`$. For $`c\in\mathbb R`$ let $`e_c(x)=e^{-icx^2/2}`$ and

```math
\mathcal N_c(F)=\int_{\mathbb R}|\widehat{Fe_c}(\xi)|\,d\xi .
```

For $`\zeta\in\mathbb T`$ and $`w\in\mathbb D`$ let

```math
c_\zeta(w)=\mathop{\mathrm{Im}}\frac{\zeta-w}{\zeta+w}=-\frac{2\mathop{\mathrm{Im}}(w\bar\zeta)}{|1+w\bar\zeta|^2} .
```

This is 0 exactly on the diameter through $`\zeta`$.

## 2. Wave packets

Let $`F`$ be a Schwartz function such that $`\hat F`$ has compact support. For $`\zeta\in\mathbb T`$ and an integer $`N\ge1`$ let

```math
g_N(z)=\frac1{\sqrt N}\sum_{n\in\mathbb Z}\hat F\Bigl(\frac{n-N}{\sqrt N}\Bigr)\bar\zeta^nz^n .
```

The sum is finite, and for large $`N`$ only positive $`n`$ occur. By Poisson’s summation formula

```math
g_N(\zeta e^{it})=e^{iNt}\sum_{k\in\mathbb Z}F\bigl(\sqrt N(t+2\pi k)\bigr). \tag{1}
```

So $`g_N`$ has frequency about $`N`$ and lives on an arc of length about $`N^{-1/2}`$ at $`\zeta`$. On this scale $`\varphi_w`$ acts like a quadratic change of the phase.

**Lemma 1.** $`\|g_N\circ\varphi_w\|_A\to\mathcal N_{c_\zeta(w)}(F)`$ as $`N\to\infty`$, uniformly for $`w`$ in compact subsets of $`\mathbb D`$.

*Proof.* Let $`w`$ be in a compact set $`K`$. The constants $`C`$ and the rates of convergence below depend only on $`F`$ and $`K`$. For $`h\in C^1(\mathbb T)`$ as a function of the angle $`s`$, and integers $`M`$ and $`N\ge1`$, the Cauchy–Schwarz inequality with the weights $`1+N^{-1/2}|n-M|`$ gives

```math
\|h\|_A\le2N^{1/4}\bigl(\|h\|_2+N^{-1/2}\|h'-iMh\|_2\bigr),\qquad\|h\|_2^2=\frac1{2\pi}\int_0^{2\pi}|h|^2ds, \tag{2}
```

because $`\sum_n(1+N^{-1/2}|n-M|)^{-2}\le1+2\sqrt N\le3\sqrt N`$.

Write $`\varphi_w(e^{is})=\zeta e^{i\Phi(s)}`$ with $`\Phi`$ real analytic and increasing, $`\Phi(s+2\pi)=\Phi(s)+2\pi`$, and choose $`s_0`$ with $`\Phi(s_0)=0`$. The inverse function $`\Psi`$ of $`\Phi`$ satisfies $`e^{i\Psi(t)}=\varphi_{-w}(\zeta e^{it})`$, so

```math
\Psi'(t)=\frac{1-|w|^2}{|1+w\bar\zeta e^{-it}|^2},\qquad\frac{\Psi''(0)}{\Psi'(0)}=-\frac{2\mathop{\mathrm{Im}}(w\bar\zeta)}{|1+w\bar\zeta|^2}=c_\zeta(w)=:c .
```

Let $`p=\Phi'(s_0)=1/\Psi'(0)`$. Then $`\Phi''(s_0)=-\Psi''(0)/\Psi'(0)^3=-cp^2`$.

We use the variable $`\sigma`$ with $`s=s_0+\sigma/\sqrt N`$ and $`|\sigma|\le\pi\sqrt N`$. Let $`M`$ be an integer with $`|M-Np|\le\frac12`$. By (1), $`g_N(\varphi_w(e^{is}))=e^{iM(s-s_0)}X_N(\sigma)`$ with

```math
X_N(\sigma)=\exp\Bigl(iN\Phi(s)-\frac{iM\sigma}{\sqrt N}\Bigr)F\bigl(\sqrt N\Phi(s)\bigr)+r_N(\sigma).
```

Here $`r_N`$ collects the terms with $`k\ne0`$. For these $`|\Phi(s)+2\pi k|`$ is bounded from below, since $`|\Phi(s_0\pm\pi)|\lt2\pi`$. So $`r_N`$ and $`r_N'`$ are $`O(N^{-5})`$. Let $`Y(\sigma)=F(p\sigma)e^{-icp^2\sigma^2/2}`$, and let $`h_N`$ be the function on $`\mathbb T`$ that we get from $`e^{iNp(s-s_0)}Y(\sqrt N(s-s_0))`$, $`s\in\mathbb R`$, by summation over the translates by $`2\pi k`$. In the same way $`h_N=e^{iM(s-s_0)}Y_N(\sigma)`$ with

```math
Y_N(\sigma)=\exp\Bigl(i\sqrt Np\sigma-\frac{iM\sigma}{\sqrt N}\Bigr)Y(\sigma)+O(N^{-5}),
```

also for the derivative. Taylor’s formula gives $`N\Phi(s)=\sqrt Np\sigma-\frac12cp^2\sigma^2+O(N^{-1/2}|\sigma|^3)`$ and $`\sqrt N\Phi(s)=p\sigma+O(N^{-1/2}\sigma^2)`$. The derivative of the phase of $`X_N`$ with respect to $`\sigma`$ is

```math
\sqrt N\Phi'(s)-\frac M{\sqrt N}=-cp^2\sigma+O(N^{-1/2}(1+\sigma^2)).
```

Also $`|\sqrt N\Phi(s)|\ge|\sigma|/C`$. So $`X_N-Y_N`$ and its derivative tend to 0 uniformly on bounded sets of $`\sigma`$, and they are bounded by $`C(1+|\sigma|)^{-5}+CN^{-5}`$. Therefore their norms in $`L^2(|\sigma|\le\pi\sqrt N)`$ tend to 0. We apply (2) to $`h=g_N\circ\varphi_w-h_N`$. Here $`h'-iMh=e^{iM(s-s_0)}\sqrt N(X_N-Y_N)'(\sigma)`$ and $`ds=N^{-1/2}d\sigma`$, so the powers of $`N`$ cancel and $`\|g_N\circ\varphi_w-h_N\|_A\to0`$.

The Fourier coefficients of $`h_N`$ satisfy $`|\hat h_N(n)|=N^{-1/2}|\hat Y((n-Np)/\sqrt N)|`$. So $`\|h_N\|_A`$ is a Riemann sum of $`\int|\hat Y|`$ with step $`N^{-1/2}`$. The functions $`\hat Y`$ and $`\hat Y'`$ are bounded by $`C(1+\xi^2)^{-1}`$, so the sums converge uniformly in $`w`$. Finally $`Y(\sigma)=(Fe_c)(p\sigma)`$, and hence $`\int|\hat Y|=\mathcal N_c(F)`$. ∎

**Lemma 2.** Let $`0\lt\eta\lt1\le B`$ and $`\varepsilon\gt0`$. There is a Schwartz function $`F`$ such that $`\hat F`$ has compact support, $`\mathcal N_0(F)=1`$, and $`\mathcal N_c(F)\le\varepsilon`$ for all real $`c`$ with $`\eta\le|c|\le B`$.

*Proof.* Let $`0\lt\delta\le\frac12`$. We choose $`\delta`$ at the end in terms of $`B`$ and $`\varepsilon`$. There are finitely many numbers $`\gamma_1,\dots,\gamma_n`$ with $`\eta\le|\gamma_i|\le B`$ such that every $`c`$ with $`\eta\le|c|\le B`$ satisfies $`|1-c/\gamma_i|\le\delta`$ for some $`i`$. Let $`C_0=1+B/\eta`$. Then $`|1-c/\gamma_i|\le C_0`$ for $`|c|\le B`$ and all $`i`$. Let $`Q\ge C_0/\delta`$ be an integer and $`J=Q^n`$. We write the numbers $`b\in\{0,\dots,J-1\}`$ in base $`Q`$, that is $`b=\sum_{i=1}^nu_i`$ with $`u_i=d_iQ^{n-i}`$ and $`d_i\in\{0,\dots,Q-1\}`$. Let

```math
a(b)=\sum_{i=1}^n\frac{u_i}{\gamma_i},\qquad y_c(b)=b-c\,a(b)=\sum_{i=1}^nu_i\Bigl(1-\frac c{\gamma_i}\Bigr).
```

*Compression.* Let $`\eta\le|c|\le B`$. We claim that the numbers $`y_c(b)`$, $`0\le b\lt J`$, lie in at most $`6\delta J`$ of the intervals $`I_m=[m,m+1)`$, $`m\in\mathbb Z`$. Choose $`i`$ with $`|1-c/\gamma_i|\le\delta`$. There are $`Q^{i-1}`$ possibilities for $`(d_1,\dots,d_{i-1})`$. If these digits are fixed, then $`y_c(b)`$ differs from a fixed number by at most

```math
\delta u_i+C_0\sum_{l>i}u_l\le\delta Q^{n-i+1}+C_0Q^{n-i}\le2\delta Q^{n-i+1}.
```

So these $`y_c(b)`$ lie in at most $`4\delta Q^{n-i+1}+2`$ of the intervals $`I_m`$. Together this gives at most $`4\delta J+2Q^{i-1}\le4\delta J+2J/Q\le6\delta J`$ intervals.

*The function.* Let $`G`$ be a Schwartz function such that $`\hat G`$ is nonnegative and smooth, has compact support in $`(0,1)`$ and integral 1. Let

```math
F=\frac1J\sum_{b=0}^{J-1}T_b,\qquad T_b(x)=e^{ibx}G(x-a(b)).
```

Let $`\kappa_c=\widehat{Ge_c}`$. The substitution $`x=a(b)+u`$ shows that

```math
\widehat{T_be_c}(\xi)=\omega\,e^{-ia(b)\xi}\kappa_c(\xi-y_c(b))\qquad\text{with }|\omega|=1,\ \omega\text{ independent of }\xi . \tag{3}
```

For $`c=0`$ the function (3) has its support in $`(b,b+1)`$. These intervals are disjoint. So $`\hat F`$ is smooth with compact support and $`\mathcal N_0(F)=1`$.

*The bound.* Let $`\eta\le|c|\le B`$. Now $`C`$ stands for constants that depend only on $`G`$ and $`B`$. Let $`S_m`$ be the set of all $`b`$ with $`y_c(b)\in I_m`$, and $`\Theta_m=\sum_{b\in S_m}\widehat{T_be_c}`$. We claim that

```math
\int_{I_j}|\Theta_m|^2d\xi\le\frac{C\,\#S_m}{(1+|j-m|)^4}\qquad(j,m\in\mathbb Z). \tag{4}
```

Let $`\chi\ge0`$ be smooth with compact support and $`\chi\ge1`$ on $`[0,1]`$. The integral in (4) is at most $`\int\chi(\xi-j)|\Theta_m|^2d\xi`$. We expand the square. By (3) the term of $`b,b'\in S_m`$ has the absolute value

```math
\Bigl|\int\chi(\xi-j)\,\kappa_c(\xi-y_c(b))\,\overline{\kappa_c(\xi-y_c(b'))}\,e^{-i(a(b)-a(b'))\xi}d\xi\Bigr|\le\frac C{(1+|j-m|)^4(1+|a(b)-a(b')|)^2} .
```

This follows from two integrations by parts, since $`\kappa_c,\kappa_c',\kappa_c''`$ are bounded by $`C(1+|\xi|)^{-2}`$ for $`|c|\le B`$. For $`b,b'\in S_m`$ we have $`|b-b'|\le|c||a(b)-a(b')|+1`$, so $`|a(b)-a(b')|\ge(|b-b'|-1)/B`$. Hence the sum over $`b'`$ of the factors $`(1+|a(b)-a(b')|)^{-2}`$ is at most $`C`$. This proves (4).

By (4), the Cauchy–Schwarz inequality on the intervals $`I_j`$, and again the Cauchy–Schwarz inequality,

```math
J\,\mathcal N_c(F)\le\sum_{m}\sum_j\int_{I_j}|\Theta_m|\le C\sum_m(\#S_m)^{1/2}\le C\bigl(\#\{m:S_m\ne\emptyset\}\bigr)^{1/2}J^{1/2}\le C\sqrt{6\delta}\,J .
```

We choose $`\delta`$ so small that $`C\sqrt{6\delta}\le\varepsilon`$. ∎

*Remark.* The lines $`c\mapsto y_c(b)`$ are disjoint at $`c=0`$ on the scale 1, but they overlap strongly for $`\eta\le|c|\le B`$. This is an arrangement as in the construction of Besicovitch sets.

## 3. Proof of Theorem 1

*One point.* We first construct $`f`$ with $`W_f=\mathbb D\setminus\{0\}`$. For $`k\ge1`$ let $`\zeta_k=e^{i/k}`$ and

```math
K_k=\Bigl\{w:\ |w|\le1-\frac1{k+1},\ |\mathop{\mathrm{Im}}(w\bar\zeta_k)|\ge\frac1{k^2}\Bigr\}.
```

Every $`w\in\mathbb D\setminus\{0\}`$ is in $`K_k`$ for all large $`k`$. To see this let $`w=\rho e^{i\beta}`$. Then $`|\mathop{\mathrm{Im}}(w\bar\zeta_k)|=\rho|\sin(\beta-\frac1k)|`$. If $`\sin\beta\ne0`$, this tends to $`\rho|\sin\beta|\gt0`$. If $`\sin\beta=0`$, it equals $`\rho\sin\frac1k\ge\frac\rho{2k}`$, which is at least $`k^{-2}`$ for $`k\ge2/\rho`$.

For $`w\in K_k`$ we have $`\frac1{2k^2}\le|c_{\zeta_k}(w)|\le2(k+1)^2`$, because $`\frac1{k+1}\le|1+w\bar\zeta_k|\le2`$. Let $`F_k`$ be the function from Lemma 2 for $`\eta=\frac1{2k^2}`$, $`B=2(k+1)^2`$ and $`\varepsilon=2^{-k-1}`$. Let $`g_k`$ be the function $`g_N`$ of Section 2 for $`F=F_k`$, $`\zeta=\zeta_k`$ and $`N=N_k`$. By Lemma 1, and since $`c_{\zeta_k}(0)=0`$, we can choose $`N_1,N_2,\dots`$ in turn so large that the following holds.

- $`g_k`$ is a polynomial whose coefficients have absolute value at most 1, and all its terms have larger degrees than those of $`g_{k-1}`$.
- $`\|g_k\circ\varphi_w\|_A\le2^{-k}`$ for all $`w\in K_k`$.
- $`\|g_k\|_A\ge\frac12`$.

Let $`f=\sum_kg_k`$. The Taylor coefficients of $`f`$ are at most 1 in absolute value, so $`f`$ is analytic in $`\mathbb D`$. The $`g_k`$ have no common degrees, so $`\|f\|_A=\sum_k\|g_k\|_A=\infty`$ and $`0\notin W_f`$. Let $`w\in\mathbb D\setminus\{0\}`$. Then $`f\circ\varphi_w=\sum_kg_k\circ\varphi_w`$ locally uniformly in $`\mathbb D`$. All terms have finite norm, and $`\|g_k\circ\varphi_w\|_A\le2^{-k}`$ for all large $`k`$. So $`\|f\circ\varphi_w\|_A\le\sum_k\|g_k\circ\varphi_w\|_A\lt\infty`$ and $`w\in W_f`$.

*Another point.* Let $`a,w\in\mathbb D`$. The map $`\varphi_a\circ\varphi_w`$ is an automorphism of $`\mathbb D`$, so it is $`z\mapsto\varphi_b(\tau z)`$ with $`|\tau|=1`$ and $`b=-\varphi_a(\varphi_w(0))=-\varphi_a(-w)=\varphi_{-a}(w)`$. So $`(f\circ\varphi_a)_w(z)=f_b(\tau z)`$, and the two series have the same norm. This gives

```math
W_{f\circ\varphi_a}=\{w:\varphi_{-a}(w)\in W_f\}=\varphi_a(W_f). \tag{5}
```

For the function $`f`$ above, $`W_{f\circ\varphi_a}=\mathbb D\setminus\{\varphi_a(0)\}=\mathbb D\setminus\{-a\}`$.

*Finite sets.* Let $`E=\{v_1,\dots,v_m\}`$, and let $`f_i`$ be a function with $`W_{f_i}=\mathbb D\setminus\{v_i\}`$. Let $`f=f_1+\dots+f_m`$. If $`w\notin E`$, then $`w`$ is in all $`W_{f_i}`$ and so in $`W_f`$. If $`w=v_i`$, then $`w`$ is in $`W_{f_l}`$ for $`l\ne i`$ and not in $`W_{f_i}`$, so it is not in $`W_f`$. ∎

## 4. Proof of Theorem 2

### 4.1 The construction that we use

We use Section 4 of the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/PROOF.md) that there is a univalent power series with summable coefficients and a boundary curve of positive area. We recall what we need. For $`\zeta\in\mathbb T`$, $`v:[0,1]\to\mathbb C`$, $`s\ge0`$ and $`\omega\gt0`$ let

```math
G[\zeta,v,s,\omega](z)=\omega\int_s^{s+1/\omega}\frac{v(\omega(\sigma-s))}{1+e^\sigma(1-z\bar\zeta)}\,d\sigma .
```

An address of length $`j`$ is a word $`\varepsilon=\varepsilon_1\dots\varepsilon_j`$ with letters $`\pm1`$. The construction gives positive numbers $`\lambda_1,\lambda_2,\dots`$ and functions $`f_0,f_1,\dots`$ that are analytic and univalent in neighbourhoods of $`\overline{\mathbb D}`$, such that for $`j\ge1`$

```math
f_j=f_{j-1}+h_j,\qquad h_j=\sum_{|\varepsilon|=j}G[\zeta_\varepsilon,\gamma_\varepsilon',s_j,\omega_j],\qquad\zeta_\varepsilon=\exp\Bigl(i\sum_{l\le j}\varepsilon_l\lambda_l\Bigr).
```

- The numbers $`\lambda_1,\dots,\lambda_j,\pi`$ are linearly independent over $`\mathbb Q`$. So the points $`\zeta_\varepsilon`$ with $`|\varepsilon|=j`$ are different.
- The functions $`\gamma_\varepsilon':[0,1]\to\mathbb C`$ are Lipschitz, and $`0.99L_j\le|\gamma_\varepsilon'|\le1.01L_j`$ with a number $`L_j\ge0.8\cdot2^{-j/2}`$.
- In step $`j`$ one first chooses $`\lambda_j`$ and the $`\gamma_\varepsilon`$, then $`s_j`$ and then $`\omega_j`$. Every sufficiently large $`s_j`$ is allowed, and after that every sufficiently small $`\omega_j\gt0`$.
- For all choices of this kind $`\sum_j\|h_j\|_A\lt\infty`$, and $`f=\lim f_j`$ is univalent and bounded.

The bound for $`L_j`$ follows from $`L_j\ge0.9\cdot\frac12b_{j-1}`$ there, where $`b_{j-1}=\sqrt2\,a_{j-1}`$ and $`a_{j-1}\ge0.99\cdot2^{-(j-1)/2}`$. In particular $`\|f\|_A\lt\infty`$, that is $`0\in W_f`$, for every choice of the $`s_j`$ and $`\omega_j`$. We now choose them such that $`W_f`$ has area 0.

The reason is this. The norm of $`h_j`$ is small because the points $`\zeta_\varepsilon`$ have a product structure. After a change of the centre this structure is lost, and the $`2^j`$ terms of $`h_j`$ add up like random numbers. Their norm is then at least a constant.

### 4.2 The points after a change of the centre

For $`a\in\mathbb D`$ let $`\xi_\varepsilon=\xi_\varepsilon(a)=\varphi_{-a}(\zeta_\varepsilon)\in\mathbb T`$, so that $`\varphi_a(\xi_\varepsilon)=\zeta_\varepsilon`$.

**Lemma 3.** Let $`j\ge1`$. There is a set $`Z_j\subset\mathbb D`$ of area 0, depending only on $`\lambda_1,\dots,\lambda_j`$, such that the following holds for $`a\in\mathbb D\setminus Z_j`$. If $`\varepsilon^1,\dots,\varepsilon^4`$ are addresses of length $`j`$ and $`\xi_{\varepsilon^1}\xi_{\varepsilon^2}=\xi_{\varepsilon^3}\xi_{\varepsilon^4}`$, then $`\{\varepsilon^1,\varepsilon^2\}=\{\varepsilon^3,\varepsilon^4\}`$ as multisets.

*Proof.* There are finitely many quadruples. So we fix one for which the multisets are different, and we show that the relation holds only on a set of area 0. For $`\zeta\in\mathbb T`$

```math
\varphi_{-a}(\zeta)=\frac{\zeta+a}{1+\bar a\zeta}=\zeta\,\frac{1+a\bar\zeta}{\overline{1+a\bar\zeta}}=\zeta\exp\bigl(2i\mathop{\mathrm{Im}}\log(1+a\bar\zeta)\bigr).
```

Let $`\zeta_i=\zeta_{\varepsilon^i}`$ and $`H(a)=\log(1+a\bar\zeta_1)+\log(1+a\bar\zeta_2)-\log(1+a\bar\zeta_3)-\log(1+a\bar\zeta_4)`$. This is analytic in $`\mathbb D`$. The relation says that $`2\mathop{\mathrm{Im}}H(a)`$ belongs to a fixed coset of $`2\pi\mathbb Z`$. If $`H`$ is not constant, then the level sets of $`\mathop{\mathrm{Im}}H`$ have area 0, and the claim follows. If $`H`$ is constant, then the coefficients of $`a`$ and $`a^2`$ vanish, so $`\bar\zeta_1^m+\bar\zeta_2^m=\bar\zeta_3^m+\bar\zeta_4^m`$ for $`m=1,2`$. Then $`\{\zeta_1,\zeta_2\}=\{\zeta_3,\zeta_4\}`$, and the multisets of addresses are equal. This was excluded. ∎

### 4.3 The norm of one stage

**Lemma 4.** Let $`j\ge1`$ and $`a\in\mathbb D\setminus Z_j`$. Let $`f_{j-1}`$, $`\lambda_j`$, the $`\gamma_\varepsilon`$ and $`s_j`$ be fixed. Then $`\liminf_{\omega_j\to0}\|h_j\circ\varphi_a\|_A\ge0.55`$.

*Proof.* We write $`s=s_j`$ and $`\omega=\omega_j`$. The letter $`C`$ stands for constants that do not depend on $`\omega`$, $`\sigma`$ and $`n`$. Let $`p_\sigma(n)=\frac1{1+e^\sigma}\bigl(\frac{e^\sigma}{1+e^\sigma}\bigr)^n`$ for real $`\sigma`$. These are the Taylor coefficients of $`1/(1+e^\sigma(1-z))`$, and $`\sum_{n\ge0}p_\sigma(n)=1`$.

*The kernel.* Let $`\zeta=\zeta_\varepsilon`$, $`\xi=\xi_\varepsilon`$ and $`P=P_\varepsilon=\frac{1-|a|^2}{|1-\bar a\xi|^2}`$. We claim that for $`\sigma\ge0`$

```math
\left\|\frac1{1+e^\sigma(1-\varphi_a(z)\bar\zeta)}-\frac1{1+e^\sigma P(1-z\bar\xi)}\right\|_A\le Ce^{-\sigma}. \tag{6}
```

Let $`E=e^\sigma`$ and $`\kappa=\frac{1-|a|^2}{1-a\bar\xi}`$. Then $`\mathop{\mathrm{Re}}\kappa\gt0`$ and $`\frac{1-\bar a\xi}\kappa=\frac1P`$. From the identity

```math
1-\varphi_a(z)\overline{\varphi_a(\xi)}=\frac{(1-|a|^2)(1-z\bar\xi)}{(1-\bar az)(1-a\bar\xi)}
```

we get

```math
\frac1{1+E(1-\varphi_a(z)\bar\zeta)}=\frac{1-\bar az}{1-\bar az+E\kappa(1-z\bar\xi)}=\frac{1-\bar az}{(1+E\kappa)(1-\theta z)},\qquad\theta=\frac{\bar a+E\kappa\bar\xi}{1+E\kappa}=\bar\xi\Bigl(1-\frac{1-\bar a\xi}{1+E\kappa}\Bigr).
```

So for large $`E`$ (then $`\theta\ne0`$) the Taylor coefficients of the first function in (6) are $`g\theta^n`$ for $`n\ge1`$ with $`g=\frac{\theta-\bar a}{\theta(1+E\kappa)}`$. Those of the second function are $`g_*\theta_*^n`$ with $`g_*=\frac1{1+EP}`$ and $`\theta_*=\bar\xi(1-\frac1{1+EP})`$. As $`E\to\infty`$, both $`g`$ and $`g_*`$ are $`\frac1{EP}+O(E^{-2})`$, and both $`\theta`$ and $`\theta_*`$ are $`\bar\xi(1-\frac1{EP})+O(E^{-2})`$. For large $`E`$ the numbers $`|\theta|`$ and $`|\theta_*|`$ are at most $`1-\frac1{2EP}`$, and therefore

```math
\sum_{n\ge1}|g\theta^n-g_*\theta_*^n|\le2EP|g-g_*|+(2EP)^2|g_*||\theta-\theta_*|\le\frac CE .
```

The coefficients for $`n=0`$ are $`O(1/E)`$ too. For bounded $`\sigma\ge0`$ the left side of (6) is bounded, because both functions are analytic in a neighbourhood of $`\overline{\mathbb D}`$ and depend continuously on $`\sigma`$. This proves (6).

*The coefficients.* The second function in (6) has the coefficients $`p_{\sigma+\log P_\varepsilon}(n)\bar\xi_\varepsilon^{\,n}`$. So up to an error with norm at most $`C\omega\int_0^\infty e^{-\sigma}d\sigma=C\omega`$, the $`n`$-th coefficient of $`h_j\circ\varphi_a`$ is

```math
\sum_{|\varepsilon|=j}\omega\int_s^{s+1/\omega}\gamma_\varepsilon'(\omega(\sigma-s))\,p_{\sigma+\log P_\varepsilon}(n)\,\bar\xi_\varepsilon^{\,n}\,d\sigma .
```

We replace $`\sigma+\log P_\varepsilon`$ by $`\sigma`$ in each integral. This moves the interval by $`O(1)`$ and the argument of $`\gamma_\varepsilon'`$ by $`O(\omega)`$. Since $`\gamma_\varepsilon'`$ is Lipschitz and $`\sum_np_\sigma(n)=1`$, the error has again norm at most $`C\omega`$. So

```math
\left\|h_j\circ\varphi_a-\sum_{n\ge0}c_nz^n\right\|_A\le C\omega,\qquad c_n=\omega\int_s^{s+1/\omega}p_\sigma(n)\,Q(n,\omega(\sigma-s))\,d\sigma,\qquad Q(n,t)=\sum_{|\varepsilon|=j}\bar\xi_\varepsilon^{\,n}\gamma_\varepsilon'(t).
```

*Absolute values.* The function $`Q`$ is bounded, and $`Q(n,\cdot)`$ is Lipschitz with a constant that does not depend on $`n`$. For $`n\ge1`$ let $`\sigma_n`$ be the point of $`[s,s+1/\omega]`$ next to $`\log n`$. For $`\sigma`$ in this interval $`|\sigma-\sigma_n|\le|\sigma-\log n|`$, so $`Q(n,\omega(\sigma-s))`$ and $`Q(n,\omega(\sigma_n-s))`$ differ by at most $`C\omega|\sigma-\log n|`$. Hence

```math
|c_n|\ge\omega\int_s^{s+1/\omega}p_\sigma(n)\,|Q(n,\omega(\sigma-s))|\,d\sigma-C\omega^2\int_s^{s+1/\omega}p_\sigma(n)\,|\sigma-\log n|\,d\sigma .
```

For $`\sigma\ge0`$ we have $`p_\sigma(n)\le e^{-\sigma}\exp(-\frac12ne^{-\sigma})`$, and so $`\sum_{n\ge1}p_\sigma(n)|\sigma-\log n|\le C`$. Also $`p_\sigma(0)\le e^{-\sigma}`$. We sum over $`n`$ and get

```math
\|h_j\circ\varphi_a\|_A\ge\omega\int_s^{s+1/\omega}\sum_{n\ge0}p_\sigma(n)\,|Q(n,\omega(\sigma-s))|\,d\sigma-C\omega=\int_0^1\sum_{n\ge0}p_{s+t/\omega}(n)\,|Q(n,t)|\,dt-C\omega . \tag{7}
```

*Mean values.* For fixed $`t`$ the sequence $`|Q(n,t)|`$ is almost periodic. So it has a mean value $`M(t)`$, and the means $`\sum_np_\sigma(n)|Q(n,t)|`$ tend to $`M(t)`$ as $`\sigma\to\infty`$. By (7) and bounded convergence

```math
\liminf_{\omega\to0}\|h_j\circ\varphi_a\|_A\ge\int_0^1M(t)\,dt .
```

Let $`V=\sum_{|\varepsilon|=j}|\gamma_\varepsilon'(t)|^2`$. The points $`\xi_\varepsilon`$ are different, because $`\varphi_{-a}`$ is injective. So the mean value of $`|Q(n,t)|^2`$ is $`V`$. The mean value of $`|Q(n,t)|^4`$ is the sum of $`\gamma_{\varepsilon^1}'\gamma_{\varepsilon^2}'\overline{\gamma_{\varepsilon^3}'\gamma_{\varepsilon^4}'}`$ over all quadruples with $`\xi_{\varepsilon^1}\xi_{\varepsilon^2}=\xi_{\varepsilon^3}\xi_{\varepsilon^4}`$. By Lemma 3 it is at most $`2V^2`$. Hölder’s inequality gives $`V\le M(t)^{2/3}(2V^2)^{1/3}`$, that is

```math
M(t)\ge\sqrt{V/2}\ge\sqrt{\tfrac12\cdot2^j}\cdot0.99L_j\ge\frac{0.99\cdot0.8}{\sqrt2}>0.55 .
```

∎

### 4.4 The choice of the parameters

For $`g`$ analytic in a neighbourhood of $`\overline{\mathbb D}`$ let $`\beta_n(g,a)`$ be the coefficient of $`z^n`$ in $`g\circ\varphi_a`$. In step $`j`$ of the construction we choose an integer $`M_j`$ after $`f_{j-1}`$ is known, then $`\lambda_j`$ and the $`\gamma_\varepsilon`$, then $`s_j`$ and then $`\omega_j`$, such that $`M_1\le M_2\le\cdots`$ and the following holds.

- **(a)** $`\sum_{n>M_j}|\beta_n(f_{j-1},a)|\le2^{-j}`$ for $`|a|\le1-\frac1j`$.
- **(b)** $`\sum_{n\le M_j}|\beta_n(h_j,a)|\le2^{-j}`$ for $`|a|\le1-\frac1j`$.
- **(c)** There is a Borel set $`A_j\subset\mathbb D`$ such that the area of $`\mathbb D\setminus A_j`$ is at most $`2^{-j}`$ and $`\|h_j\circ\varphi_a\|_A\ge\frac12`$ for $`a\in A_j`$.

This is possible. For (a), the functions $`f_{j-1}\circ\varphi_a`$ with $`|a|\le1-\frac1j`$ are analytic and uniformly bounded in a common disc with centre 0 and radius greater than 1.

For (b), the real part of $`1-\varphi_a(z)\bar\zeta`$ has a positive lower bound for $`|z|\le\frac12`$, $`|a|\le1-\frac1j`$ and $`\zeta\in\mathbb T`$. So $`|h_j\circ\varphi_a|\le Ce^{-s_j}`$ on $`|z|\le\frac12`$, where $`C`$ does not depend on $`s_j`$ and $`\omega_j`$. By Cauchy’s estimate the sum in (b) is at most $`2^{M_j+1}Ce^{-s_j}`$. So (b) holds for all large $`s_j`$ and every $`\omega_j`$.

For (c), let $`A(\omega)`$ be the set of all $`a\in\mathbb D`$ with $`\|h_j\circ\varphi_a\|_A\ge\frac12`$ for $`\omega_j=\omega`$. It is a Borel set, because the norm is a sum of continuous functions of $`a`$. By Lemma 4 almost every $`a`$ belongs to $`A(1/m)`$ for all large integers $`m`$. So the area of $`\mathbb D\setminus A(1/m)`$ tends to 0 as $`m\to\infty`$, and we can take $`\omega_j=1/m`$ with a large $`m`$.

### 4.5 The end of the proof

By (c) and the Borel–Cantelli lemma almost every $`a\in\mathbb D`$ belongs to $`A_j`$ for all large $`j`$. We fix such an $`a`$ and show that $`a\notin W_f`$. Let $`j`$ be so large that $`a\in A_j`$ and $`|a|\le1-\frac1j`$. Since $`f_i\to f`$ uniformly in $`\mathbb D`$,

```math
\beta_n(f,a)=\beta_n(f_{j-1},a)+\beta_n(h_j,a)+\sum_{i>j}\beta_n(h_i,a).
```

We sum over $`M_j\lt n\le M_{j+1}`$. By (a) the first term contributes at most $`2^{-j}`$. By (b), and since $`M_{j+1}\le M_i`$ for $`i>j`$, the last term contributes at most $`\sum_{i>j}2^{-i}=2^{-j}`$. For the middle term we use (c) and

```math
\sum_{n\le M_j}|\beta_n(h_j,a)|\le2^{-j},\qquad\sum_{n>M_{j+1}}|\beta_n(h_j,a)|\le\sum_{n>M_{j+1}}|\beta_n(f_j,a)|+\sum_{n>M_j}|\beta_n(f_{j-1},a)|\le2^{-j-1}+2^{-j}.
```

Together

```math
\sum_{M_j\lt n\le M_{j+1}}|\beta_n(f,a)|\ge\tfrac12-5\cdot2^{-j}.
```

This is at least $`\frac14`$ for all large $`j`$. So $`\sum_n|\beta_n(f,a)|=\infty`$ and $`a\notin W_f`$. Hence $`W_f`$ has area 0, while $`0\in W_f`$. ∎

## 5. Remarks

- *Continuity.* If $`W_f`$ is not empty, then $`f=f_w\circ\varphi_{-w}`$ extends continuously to $`\overline{\mathbb D}`$. So the functions in Theorem 1 are in the disc algebra.
- *Earlier results.* Alpár showed in 1960 that $`0\in W_f`$ does not imply $`w\in W_f`$ for a given $`w\ne0`$, and Halász gave sharp forms in [1967](https://publi.math.unideb.hu/paper/3029) and [1968](https://publi.math.unideb.hu/paper/3067). [Charpentier, Espoullier and Zarouf (2026)](https://arxiv.org/abs/2611.38611) showed that $`W_f=\{0\}`$ for a generic $`f`$ with $`\|f\|_A\lt\infty`$. The functions in Theorem 1 are at the other extreme.
- *What stays open.* The set $`W_f`$ is always of type $`F_\sigma`$. We do not know which sets of this type occur.
