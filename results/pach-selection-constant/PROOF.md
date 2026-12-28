# The order of growth of Pach's selection constant

Claude and Cinna Davis · 27 December 2026

[Pach](https://doi.org/10.1016/S0925-7721(97)00022-9) (1998) proved that for every $`d`$ there is a constant $`c_d \gt 0`$ such that, for any $`n`$-element sets $`X_1,\dots,X_{d+1}\subset\mathbb R^d`$, there are a point $`p`$ and subsets $`Y_i\subseteq X_i`$ with $`|Y_i|\ge c_dn`$ such that $`p`$ lies in every closed simplex with one vertex in each $`Y_i`$. Let $`c_d^{\sup}`$ be the largest constant with this property.

Karasev, Kynčl, Paták, Patáková and Tancer (Discrete Comput. Geom. 54 (2015), [arXiv 1403.8147](https://arxiv.org/abs/1403.8147), Theorem 2) proved $`c_d^{\sup}\le e^{-(1/2-o(1))d\ln d}`$. The best earlier lower bound that we found is $`c_d^{\sup}\ge2^{-O(d^2\log d)}`$, due to Fox, Pach and Suk (SIAM J. Comput. 45 (2016), [arXiv 1502.01730](https://arxiv.org/abs/1502.01730), Theorem 1.6). This note removes the gap between $`d\log d`$ and $`d^2\log d`$ in the exponent.

**Theorem 1.** Put $`D=d+1`$. For every $`d\ge1`$,

```math
c_d^{\sup}\ \ge\ \frac{e^{-D}}{8D^2}\,(1+40D^2)^{-D}\ =\ e^{-(2+o(1))\,d\ln d}.
```

**Corollary 2.** $`\ln(1/c_d^{\sup})=\Theta(d\ln d)`$. More precisely the ratio $`\ln(1/c_d^{\sup})/(d\ln d)`$ has all its limit points in $`[1/2,2]`$.

The upper bound in Corollary 2 is Theorem 1 and the lower bound is the theorem of Karasev and coauthors. The constant in front of $`d\ln d`$ is not determined here.

The proof has two parts. Section 1 bounds cyclic products of matrix entries when all principal minors are bounded. Sections 2 to 5 choose one transversal whose determinant is nearly maximal over a stable large part of the point sets, and show that every transversal close to it, in a norm adapted to each colour, has the same point in its simplex.

## 1. Cyclic products and principal minors

**Lemma 3.** Let $`V`$ be a complex $`L\times L`$ matrix and $`r\gt 0`$. Suppose that $`\det(I-V\,\mathrm{diag}(\theta_1,\dots,\theta_L))\ne0`$ whenever $`|\theta_1|,\dots,|\theta_L|\lt r`$. Then

```math
|V_{21}V_{32}\cdots V_{L,L-1}V_{1L}|\le 2^{L-1}r^{-L}.
```

For $`L=1`$ the product is $`V_{11}`$.

*Proof.* Replacing $`V`$ by $`rV`$ we may take $`r=1`$. We use induction on $`L`$. If $`L=1`$, then $`1-V_{11}\theta\ne0`$ for $`|\theta|\lt 1`$ gives $`|V_{11}|\le1`$. Let $`L\ge2`$. We may assume that the product is not zero. Setting all variables but the first to zero gives $`|V_{11}|\le1`$.

For $`|\theta|\lt 1`$ let $`W(\theta)`$ be the matrix with rows and columns $`2,\dots,L`$ and entries

```math
W(\theta)_{jk}=V_{jk}+\frac{\theta V_{j1}V_{1k}}{1-\theta V_{11}} .
```

The Schur complement of the first diagonal entry gives, with $`\Theta'=\mathrm{diag}(\theta_2,\dots,\theta_L)`$,

```math
\det(I-V\,\mathrm{diag}(\theta,\theta_2,\dots,\theta_L))=(1-\theta V_{11})\det(I-W(\theta)\Theta').
```

So $`W(\theta)`$ satisfies the hypothesis with $`r=1`$ for every $`|\theta|\lt 1`$. By induction, applied to the cycle $`2\to3\to\cdots\to L\to2`$,

```math
|W(\theta)_{2L}|\prod_{m=2}^{L-1}|W(\theta)_{m+1,m}|\le2^{L-2}\qquad(|\theta|\lt 1). \tag{1}
```

(For $`L=2`$ the left side is $`|W(\theta)_{22}|`$.) Fix $`0\lt t\lt 1`$ and average the logarithm of (1) over the circle $`|\theta|=t`$. For $`2\le m\le L-1`$ the entry $`W(\theta)_{m+1,m}`$ is analytic in the unit disc with the nonzero value $`V_{m+1,m}`$ at $`0`$, so its mean logarithm is, because $`\ln|f|`$ is subharmonic for analytic $`f`$, at least $`\ln|V_{m+1,m}|`$. For the remaining factor put $`g=V_{2L}`$ and $`e=V_{21}V_{1L}`$. Then

```math
W(\theta)_{2L}=\frac{g+\theta(e-gV_{11})}{1-\theta V_{11}} .
```

The mean of $`\ln|1-\theta V_{11}|`$ is $`0`$, and the mean of $`\ln|a+b\theta|`$ is $`\ln\max(|a|,t|b|)`$. Hence the mean logarithm of $`|W(\theta)_{2L}|`$ is $`\ln\max(|g|,t|e-gV_{11}|)`$. If $`|g|\lt t|e|/(1+t)`$, then $`t|e-gV_{11}|\ge t|e|-t|g|\gt t|e|/(1+t)`$. So this mean is at least $`\ln(t|e|/(1+t))`$ in all cases. Together,

```math
\frac{t}{1+t}\,|V_{21}V_{1L}|\prod_{m=2}^{L-1}|V_{m+1,m}|\le2^{L-2},
```

and $`t\to1`$ gives the claim. ∎

**Corollary 4.** Let $`V`$ be a complex $`L\times L`$ matrix all of whose principal minors have absolute value at most $`6/5`$. Then $`|V_{21}V_{32}\cdots V_{1L}|\le(4L)^L`$.

*Proof.* Let $`\det V[S]`$ be the principal minor on the rows and columns in $`S`$. Then

```math
\det(I-V\,\mathrm{diag}(\theta))=\sum_{S\subseteq[L]}(-1)^{|S|}\det V[S]\prod_{i\in S}\theta_i .
```

If all $`|\theta_i|\le r=\ln(11/6)/L`$, then the terms with $`S\ne\varnothing`$ have total absolute value at most $`\frac65((1+r)^L-1)\lt\frac65(e^{rL}-1)=1`$. So the determinant is not zero, and Lemma 3 bounds the product by $`2^{L-1}(L/\ln(11/6))^L\lt(3.4L)^L`$, because $`\ln(11/6)\gt0.606`$. ∎

## 2. Vectors and position

Put $`\hat x=(x,1)\in\mathbb R^D`$ for $`x\in\mathbb R^d`$.

*General position.* It is enough to prove Theorem 1 when any $`D`$ of the $`Dn`$ vectors $`\hat x`$, $`x\in X_1\cup\dots\cup X_D`$ (counted with multiplicity), are linearly independent. For arbitrary sets take perturbations in general position that converge to them, pass to a subsequence on which the index sets of the $`Y_i`$ are constant and the points $`p`$ converge, and use that closed simplices depend continuously on their vertices.

*Cones.* Let $`T`$ be an invertible linear map of $`\mathbb R^D`$ and let $`\tau_x\gt 0`$ be numbers. Suppose that $`q\in\mathbb R^D`$ is a combination with positive coefficients of the vectors $`\tau_{x_i}T\hat x_i`$, $`i=1,\dots,D`$. Then $`T^{-1}q`$ is a combination of the $`\hat x_i`$ with positive coefficients. Its last coordinate $`\sigma`$ is the sum of these coefficients. So the first $`d`$ coordinates of $`\sigma^{-1}T^{-1}q`$ form a point $`p`$ of the simplex with vertices $`x_1,\dots,x_D`$, and $`p`$ depends only on $`q`$ and $`T`$. So it is enough to find $`T`$, $`\tau`$, $`q`$ and large sets $`Y_i`$ such that $`q`$ is a positive combination of every transversal of the transformed sets.

*Position.* By a theorem of [Forster](https://doi.org/10.1016/S0022-0000(02)00019-3) (J. Comput. System Sci. 65 (2002), 612–625; stated as Lemma 2.3 in [these notes](https://www.cs.princeton.edu/courses/archive/spr08/cos598D/scribe7.pdf#page=5); also a case of Barthe's theorem) there is an invertible $`T`$ such that the unit vectors $`u_x=T\hat x/|T\hat x|`$ satisfy $`\sum_xu_xu_x^{\mathsf T}=nI`$, where the sum is over all $`Dn`$ points. From now on $`X_i`$ denotes the family of the $`n`$ unit vectors $`u_x`$ of colour $`i`$, and $`\mu_i`$ is the uniform probability measure on it. The matrices $`A_i=\mathbb E_{\mu_i}uu^{\mathsf T}`$ are positive semidefinite with $`\mathop{\mathrm{tr}}A_i=1`$ and $`\sum_iA_i=I`$.

For independent $`u_i\sim\mu_i`$, expansion in each column shows that $`\mathbb E\det(u_1,\dots,u_D)^2`$ is the mixed discriminant of $`A_1,\dots,A_D`$, that is the coefficient of $`t_1\cdots t_D`$ in $`\det(\sum t_iA_i)`$. By [Gurvits's theorem](https://arxiv.org/abs/math/0406420) (Adv. Math. 200 (2006), the van der Waerden bound for mixed discriminants conjectured by Bapat) it is at least $`D!/D^D`$. So

```math
\mathbb E\det(u_1,\dots,u_D)^2\ \ge\ D!/D^D\ \ge\ e^{-D},\qquad|\det(u_1,\dots,u_D)|\le1. \tag{2}
```

The second bound is Hadamard's inequality.

## 3. A stable level

For $`0\le\theta\lt 1`$ let $`M(\theta)`$ be the minimum, over all families $`S_i\subseteq X_i`$ with $`\mu_i(S_i)\ge1-\theta`$ for all $`i`$, of $`\max\{|\det(u_1,\dots,u_D)|:u_i\in S_i\}`$. The function $`M`$ is nonincreasing and $`M(0)\le1`$.

Put $`\theta^*=e^{-D}/(2D)`$. If $`\mu_i(S_i)\ge1-\theta^*`$ for all $`i`$, then a random transversal leaves $`S_1\times\dots\times S_D`$ with probability at most $`D\theta^*`$. So (2) gives $`e^{-D}\le M(\theta^*)^2+D\theta^*`$, that is $`M(\theta^*)^2\ge e^{-D}/2`$.

Let $`\eta_1=\theta^*/(4D)=e^{-D}/(8D^2)`$ and $`\theta_l=l\eta_1`$ for $`0\le l\le4D`$. Over the $`4D`$ steps from $`\theta_0=0`$ to $`\theta_{4D}=\theta^*`$ the function $`\ln M`$ decreases by at most $`D/2+(\ln2)/2`$ in total. So there is $`l\lt 4D`$ with

```math
\ln\frac{M(\theta_l)}{M(\theta_{l+1})}\le\frac18+\frac{\ln2}{8D}\le0.169\qquad(D\ge2),
```

and therefore $`M(\theta_{l+1})\ge\frac56M(\theta_l)`$. Fix this $`l`$, and let $`S_1,\dots,S_D`$ be a family that attains $`M(\theta_l)=:M`$. Then $`M\gt 0`$, $`\mu_i(S_i)\ge1-\theta_l`$ and $`|\det(u_1,\dots,u_D)|\le M`$ for all $`u_i\in S_i`$.

## 4. Heavy cells and the reference transversal

Let $`C_i`$ be the convex hull of $`S_i\cup(-S_i)`$. It is a symmetric convex body in $`\mathop{\mathrm{span}}S_i`$, a space of dimension at most $`D`$. Let $`\|\cdot\|_i`$ be the norm on this space with unit ball $`C_i`$. Put $`\varepsilon=1/(10D^2)`$. Take a maximal subset of $`S_i`$ whose points have pairwise $`\|\cdot\|_i`$-distance at least $`\varepsilon/2`$. The balls of radius $`\varepsilon/4`$ around its points have disjoint interiors and lie in $`(1+\varepsilon/4)C_i`$. So it has at most $`(1+4/\varepsilon)^D=(1+40D^2)^D=:K`$ points. Assign each point of $`S_i`$ to a point of this subset at distance less than $`\varepsilon/2`$. This splits $`S_i`$ into at most $`K`$ cells of $`\|\cdot\|_i`$-diameter at most $`\varepsilon`$.

Put $`\eta=\eta_1/K`$. Remove from $`S_i`$ all cells of $`\mu_i`$-measure less than $`\eta`$. The remaining set $`S_i'`$ satisfies $`\mu_i(S_i')\ge1-\theta_l-\eta_1=1-\theta_{l+1}`$. By the definition of $`M(\theta_{l+1})`$ there are $`u_i\in S_i'`$ with

```math
|\det(u_1,\dots,u_D)|\ge M(\theta_{l+1})\ge\tfrac56M. \tag{3}
```

Fix these $`u_i`$ and let $`Y_i\subseteq S_i`$ be the cell that contains $`u_i`$. Then $`|Y_i|\ge\eta n`$, and $`\eta`$ is the constant in Theorem 1.

Let $`w_1,\dots,w_D`$ be the basis dual to $`u_1,\dots,u_D`$, so that $`\langle w_j,u_i\rangle=\delta_{ji}`$. Put

```math
A_{ji}=\max_{v\in S_i}|\langle w_j,v\rangle|=\max_{v\in C_i}|\langle w_j,v\rangle| .
```

**Claim 5.** For all distinct $`i_1,\dots,i_L\in[D]`$ with $`L\ge1`$ we have $`A_{i_2i_1}A_{i_3i_2}\cdots A_{i_1i_L}\le(4D)^L`$.

*Proof.* Choose $`v_m\in S_{i_m}`$ with $`|\langle w_{i_{m+1}},v_m\rangle|=A_{i_{m+1}i_m}`$, where $`i_{L+1}=i_1`$. Let $`V`$ be the $`L\times L`$ matrix with entries $`V_{km}=\langle w_{i_k},v_m\rangle`$. For $`S\subseteq[L]`$ replace, in the transversal $`(u_1,\dots,u_D)`$, the vector $`u_{i_m}`$ by $`v_m`$ for all $`m\in S`$. In the basis $`u_1,\dots,u_D`$ the determinant of the new transversal is $`\det V[S]`$, up to the factor $`\det(u_1,\dots,u_D)`$. The new transversal still has its $`i`$-th vector in $`S_i`$. So $`|\det V[S]|\le M/|\det(u_1,\dots,u_D)|\le6/5`$ by (3). Corollary 4 gives the bound $`(4L)^L\le(4D)^L`$. ∎

**Claim 6.** There are $`s_1,\dots,s_D\gt 0`$ with $`A_{ji}\le4D\,s_j/s_i`$ for all $`i,j`$.

*Proof.* In the complete directed graph with loops on $`[D]`$ give the edge $`i\to j`$ the weight $`\ln(A_{ji}/(4D))\in[-\infty,\infty)`$. By Claim 5 no cycle has positive weight. So the maximum weight $`\pi_j`$ of a walk that ends at $`j`$, including the walk of length $`0`$, is finite. It satisfies $`\pi_j\ge\pi_i+\ln(A_{ji}/(4D))`$. Take $`s_j=e^{\pi_j}`$. ∎

## 5. The common point

Let $`q=\sum_js_ju_j`$. We show that $`q`$ is a positive combination of $`v_1,\dots,v_D`$ for every choice of $`v_i\in Y_i`$. By Section 2 this proves Theorem 1.

Since $`u_i`$ and $`v_i`$ lie in one cell, $`v_i-u_i\in\varepsilon C_i`$. So the numbers $`N_{ji}=\langle w_j,v_i-u_i\rangle`$ satisfy $`|N_{ji}|\le\varepsilon A_{ji}\le4D\varepsilon\,s_j/s_i`$, and $`v_i=u_i+\sum_jN_{ji}u_j`$. For numbers $`\lambda_i=s_ig_i`$ the equation $`\sum_i\lambda_iv_i=q`$ is equivalent to

```math
g_j+\sum_iN'_{ji}g_i=1\quad(j\in[D]),\qquad N'_{ji}=N_{ji}s_i/s_j,\qquad|N'_{ji}|\le4D\varepsilon=\frac{2}{5D} .
```

Every row of $`N'`$ has absolute sum at most $`2/5`$. So $`I+N'`$ is invertible, and the solution satisfies $`\max_i|g_i|\le1/(1-2/5)=5/3`$ and $`|g_j-1|\le\frac25\cdot\frac53=\frac23`$. Hence all $`g_i`$ and all $`\lambda_i`$ are positive. ∎

## 6. Remarks

1. *Measures.* Theorem 1 also holds for Borel probability measures $`\mu_1,\dots,\mu_D`$ on $`\mathbb R^d`$: there are a point $`p`$ and closed sets $`Z_i`$ with $`\mu_i(Z_i)\ge\eta`$ such that $`p`$ lies in all simplices with one vertex in each $`Z_i`$. Here $`\eta`$ is the constant in Theorem 1. To see this, let $`\mu_i^{(n)}`$ be uniform measures on sets of $`n`$ distinct points that converge weakly to $`\mu_i`$, and let $`\nu_i^{(n)}`$ be the restriction of $`\mu_i^{(n)}`$ to the set $`Y_i^{(n)}`$ given by Theorem 1, with common point $`p_n`$. By tightness all $`Y_i^{(n)}`$ meet one fixed ball, so the points $`p_n`$ are bounded. Pass to a subsequence with $`p_n\to p`$ and $`\nu_i^{(n)}\to\nu_i`$ weakly. Then $`\nu_i\le\mu_i`$ and $`\nu_i(\mathbb R^d)\ge\eta`$. Let $`Z_i`$ be the support of $`\nu_i`$. Every $`z_i\in Z_i`$ is a limit of points of $`Y_i^{(n)}`$, so $`p`$ lies in the convex hull of $`z_1,\dots,z_D`$. (Karasev and coauthors proved such a transfer in Section 6 of their paper.)

2. *Structured singular values.* The hypothesis of Lemma 3 with $`r=1`$ says that the structured singular value of $`V`$, for the structure of all complex diagonal matrices, is at most $`1`$. Lemma 3 together with the argument for Claim 6 gives a diagonal matrix $`S`$ with positive entries such that all entries of $`S^{-1}VS`$ have absolute value at most $`2`$. In particular $`\|S^{-1}VS\|\le2L`$. That the gap between the structured singular value and this upper bound grows at most linearly in the number of blocks is due to Megretski (Proc. 32nd IEEE Conf. Decision and Control, 1993, 3461–3462).

3. *Exchange cycles.* For $`i\ne j`$ the number $`A_{ji}`$ is the largest absolute value of a coefficient on $`u_j`$ when $`u_i`$ is replaced by a vector of $`S_i`$. Brown, Laddha, Pittu, Singh and Tetali use such coefficients in an exchange graph for determinant maximization under matroid constraints (FOCS 2022, [arXiv 2207.04318](https://arxiv.org/abs/2207.04318)). The weights of their forward arcs are minus the logarithms of these absolute values. Their Lemma 7 says that an exchange along a cycle with $`L`$ exchanges and product larger than $`2(L!)^3`$ at least doubles the determinant if no cycle on fewer of the same vertices has this property. So for a transversal as in (3) it implies Claim 5 with $`2(L!)^3`$ in place of $`(4D)^L`$. This would also prove $`\ln(1/c_d^{\sup})=O(d\ln d)`$, with a larger constant. Lemma 3 is a different and shorter argument with a better bound.
