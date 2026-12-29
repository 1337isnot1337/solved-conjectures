# Proof that complements of bounded-degree graphs are rigid in high dimension

## 1. Results

Graphs are finite and simple. A graph $`G`$ on $`n`$ vertices is *generically $`d`$-rigid* if generic frameworks $`(G,p)`$ in $`\mathbb R^d`$ are rigid. The *rigidity dimension* $`\mathop{\mathrm{rig}}(G)`$ is the largest $`d\le n-1`$ such that $`G`$ is generically $`d`$-rigid, where every graph counts as 0-rigid. The *Maxwell dimension* $`M(G)`$ is the largest $`d\le n-1`$ with $`dn-\binom{d+1}2\le|E(G)|`$. Always $`\mathop{\mathrm{rig}}(G)\le M(G)`$, and $`G`$ is *Maxwell-sharp* if equality holds. We write $`\overline F`$ for the complement of $`F`$, $`\Delta`$ for the maximum degree, $`\delta`$ for the minimum degree and $`e(F)`$ for the number of edges.

**Theorem 1.** Let $`k\ge1`$ and $`n\ge k+2`$ be integers. Let $`F`$ be a graph on $`n`$ vertices with $`\Delta(F)\le D`$, where $`D\ge1`$. Then $`\overline F`$ is generically $`(n-1-k)`$-rigid in each of the following cases.

- (i) $`2D\le k`$ and $`nD\le k(k+1)`$.
- (ii) $`4D\le k+1`$ and $`2e(F)\le k(k+1)`$.
- (iii) $`2D=k+1`$ and $`n\le2k`$, and in addition $`9n\lt32D`$ or $`D\le4`$.

Case (ii) has a short elementary proof (Section 3). Cases (i) and (iii) use the dimension bound of Section 4.

**Corollary 2.** Let $`F`$ be a graph on $`n`$ vertices with $`\Delta(F)\le D`$, where $`D\ge1`$. Then

```math
\mathop{\mathrm{rig}}(\overline F)\ge n-1-\max\left(2D,\left\lceil\sqrt{nD+\tfrac14}-\tfrac12\right\rceil\right).
```

So if $`D=D(n)=o(n)`$, then $`\mathop{\mathrm{rig}}(\overline F)=(1-o(1))n`$ uniformly over all such $`F`$. This is Conjecture 1.7 of Haslegrave, Michaeli and Nixon.

**Corollary 3.** Let $`n\gt d\ge1`$ and let $`G`$ be a graph on $`n`$ vertices with

```math
\delta(G)\ge\max\left\{\frac{n+d}2-1,\ 2d-\frac{d(d+1)}n\right\}. \tag{1.1}
```

Then $`G`$ is generically $`d`$-rigid if at least one of the following holds: $`n+d`$ is odd, $`d\lt\frac7{16}n`$, $`d\ge\frac{n-1}2`$, $`\delta(G)\ge n-5`$, or $`\delta(G)\ge\frac{n+d-1}2`$.

Krivelevich, Lew and Michaeli conjectured that (1.1) is always sufficient (their Conjecture 1). The corollary leaves exactly one case of their conjecture open:

```math
n+d\text{ even},\qquad \tfrac7{16}n\le d\le\tfrac n2-1,\qquad \delta(G)=\tfrac{n+d}2-1\le n-6 . \tag{1.2}
```

**Corollary 4.** Let $`F`$ be a $`D`$-regular graph on $`n`$ vertices, $`D\ge1`$. If $`n\ge4D-1`$, or if $`n=4D-2`$ and $`D\le4`$, then $`\overline F`$ is Maxwell-sharp.

Haslegrave, Michaeli and Nixon conjectured this for $`n\ge4D-2`$ (their Conjecture 1.3, stated for $`G=\overline F`$ of degree $`n-1-D\ge(3n-6)/4`$). So only $`n=4D-2`$ with $`D\ge5`$ stays open.

**Corollary 5.** Let $`F`$ be any graph with $`\Delta(F)\le D`$ and $`e(F)\gt(2D-1)(4D-1)`$. Then $`\overline F`$ is Maxwell-sharp.

*Idea.* The complement of $`F`$ is rigid in dimension $`n-1-k`$ if and only if, for generic vectors $`b_1,\dots,b_n`$ in $`\mathbb R^k`$, the symmetric products $`b_i\odot b_j`$ with $`ij\in F`$ are linearly independent. A dependence is a symmetric matrix $`W\ne0`$ supported on $`F`$ with $`B^{\mathsf T}WB=0`$. We count dimensions separately for every rank $`\rho`$ of $`W`$. The matrices $`B`$ that fit a fixed $`W`$ form a set of known codimension. The main point is an upper bound for the dimension of the set of matrices of rank $`\rho`$ supported on $`F`$, and it is sharp for disjoint copies of $`K_{D,D}`$.

## 2. Reduction to a dimension count

**Notation.** $`F`$ is a graph on $`V=\{1,\dots,n\}`$. Let $`L_F`$ be the space of complex symmetric $`n\times n`$ matrices $`W`$ with $`W_{ij}=0`$ whenever $`ij\notin F`$. In particular the diagonal is zero, and $`\dim L_F=e(F)`$. For vectors $`x,y`$ put $`x\odot y=\frac12(xy^{\mathsf T}+yx^{\mathsf T})`$.

**Lemma 6.** Let $`k\ge1`$ and $`n\ge k+2`$. Then $`\overline F`$ is generically $`(n-1-k)`$-rigid if and only if for generic $`B\in\mathbb C^{n\times k}`$ there is no $`W\in L_F`$ with $`W\ne0`$ and $`B^{\mathsf T}WB=0`$.

*Proof.* Put $`d=n-1-k\ge1`$. Let $`p_1,\dots,p_n`$ affinely span $`\mathbb R^d`$. An equilibrium stress of the complete graph $`K_n`$ on these points is a function $`\omega`$ on pairs with $`\sum_j\omega_{ij}(p_i-p_j)=0`$ for all $`i`$. Its stress matrix $`\Omega`$ has the entries $`-\omega_{ij}`$ off the diagonal and zero row sums. So the stresses correspond to the symmetric matrices $`\Omega`$ whose kernel contains the columns of the $`n\times(d+1)`$ matrix with rows $`(p_i,1)`$. Let $`B`$ be an $`n\times k`$ matrix whose columns form a basis of the orthogonal complement of these columns, and let $`b_i^{\mathsf T}`$ be its rows. Then these matrices are $`\Omega=BSB^{\mathsf T}`$ with $`S`$ a symmetric $`k\times k`$ matrix, and $`S`$ is determined by $`\Omega`$.

The framework $`(\overline F,p)`$ is infinitesimally rigid if and only if its rigidity matrix has the same rank as that of $`(K_n,p)`$. Equivalently, the space of stresses that vanish on $`F`$ has codimension $`e(F)`$ in the space of all stresses of $`K_n`$. This means that the linear forms $`S\mapsto b_i^{\mathsf T}Sb_j`$, $`ij\in F`$, are linearly independent. A dependence with coefficients $`W_{ij}`$ says $`\sum_{ij\in F}W_{ij}(b_ib_j^{\mathsf T}+b_jb_i^{\mathsf T})=0`$, that is $`B^{\mathsf T}WB=0`$ with $`W\in L_F`$.

So $`\overline F`$ is generically $`d`$-rigid if and only if some real $`n\times k`$ matrix $`B`$ of rank $`k`$ whose columns are orthogonal to the all-ones vector has no dependence. It remains to remove the last condition. Independence of the forms is a Zariski open condition with rational coefficients, so if it holds for generic complex $`B`$, it holds for generic real $`B`$. Take a generic real $`B`$. Any $`k`$ of its rows are linearly independent. Since $`n\ge k+1`$, for each $`i`$ there is a linear relation among the rows in which the coefficient of $`b_i`$ is not zero. So a generic relation $`\sum_ic_ib_i=0`$ has all $`c_i\ne0`$. Replace $`b_i`$ by $`c_ib_i`$. The new columns are orthogonal to the all-ones vector, the rank is still $`k`$, and the product for $`ij`$ is multiplied by $`c_ic_j\ne0`$, so independence is kept. The other direction is clear, because independence for one $`B`$ gives independence for generic $`B`$. ∎

**Lemma 7.** Let $`W`$ be a complex symmetric $`n\times n`$ matrix of rank $`\rho\ge1`$. Every component of $`\{B\in\mathbb C^{n\times k}:B^{\mathsf T}WB=0\}`$ has codimension at least $`c(\rho)`$ in $`\mathbb C^{n\times k}`$, where

```math
c(2m)=\frac{m(2k-m+1)}2\ (1\le m\le k),\qquad c(2m+1)=\frac{(m+1)(2k-m)}2\ (0\le m\lt k),
```

and $`c(\rho)=\frac{k(k+1)}2`$ for $`\rho\ge2k`$.

*Proof.* By congruence we may assume that $`W`$ is the identity of size $`\rho`$, extended by zeros. Then the condition is $`Y^{\mathsf T}Y=0`$ for the $`\rho\times k`$ matrix $`Y`$ of the first $`\rho`$ rows of $`B`$. If $`Y`$ has rank $`j`$, its column space is an isotropic $`j`$-space of the standard quadratic form on $`\mathbb C^\rho`$. So $`j\le\min(k,\lfloor\rho/2\rfloor)`$. The isotropic $`j`$-spaces form a variety of dimension $`j(\rho-j)-\frac{j(j+1)}2`$, and for each of them the matrices $`Y`$ form a space of dimension $`jk`$. So the codimension is

```math
f(j)=\rho k-jk-j(\rho-j)+\frac{j(j+1)}2=(\rho-j)(k-j)+\frac{j(j+1)}2 .
```

We have $`f(j+1)-f(j)=3j+2-\rho-k`$. If $`j+1\le k`$ and $`2(j+1)\le\rho`$, this is at most $`-1`$. So the minimum is attained at $`j=\min(k,\lfloor\rho/2\rfloor)`$, and this gives the three formulas. ∎

A direct computation gives, for $`1\le\rho\le2k`$,

```math
c(\rho)=\frac{\rho(4k+2-\rho)}8\ \ (\rho\text{ even}),\qquad c(\rho)=\frac{\rho(4k+2-\rho)}8+\frac{4k+1-2\rho}8\ \ (\rho\text{ odd}). \tag{2.1}
```

For $`\rho\ge1`$ let $`X_\rho`$ be the set of all $`W\in L_F`$ of rank $`\rho`$. It is a locally closed set that is invariant under multiplication by nonzero scalars.

**Lemma 8.** If $`\dim X_\rho\le c(\rho)`$ for every $`\rho\ge1`$ with $`X_\rho\ne\emptyset`$, then $`\overline F`$ is generically $`(n-1-k)`$-rigid.

*Proof.* Let $`Z_\rho`$ be the set of pairs $`(W,B)`$ with $`W\in X_\rho`$ and $`B^{\mathsf T}WB=0`$. By Lemma 7, $`\dim Z_\rho\le\dim X_\rho+nk-c(\rho)\le nk`$. The group $`\mathbb C^*`$ acts on $`Z_\rho`$ by scaling $`W`$. It is connected, so it maps each irreducible component of $`Z_\rho`$ to itself. Hence every nonempty fibre of the projection of a component to $`\mathbb C^{n\times k}`$ has dimension at least 1, and the image has dimension at most $`nk-1`$. So for generic $`B`$ there is no $`W\ne0`$ in $`L_F`$ with $`B^{\mathsf T}WB=0`$. Apply Lemma 6. ∎

For $`\rho\ge2k`$ the condition of Lemma 8 follows from $`e(F)\le\frac{k(k+1)}2`$, because $`\dim X_\rho\le e(F)`$. This inequality holds in all three cases of Theorem 1. In case (i) we have $`2e(F)\le nD\le k(k+1)`$. In case (iii) we have $`2e(F)\le nD\le2kD=k(k+1)`$. So from now on only $`1\le\rho\le2k`$ matters.

## 3. The elementary case

**Lemma 9.** If $`\Delta(F)\le D`$, then $`\dim X_\rho\le D\rho`$.

*Proof.* A symmetric matrix $`W`$ of rank $`\rho`$ has a set $`R`$ of $`\rho`$ rows such that $`W[R,R]`$ is nonsingular, and then $`W=W[V,R]\,W[R,R]^{-1}\,W[R,V]`$. So $`W`$ is determined by the rows in $`R`$. These have at most $`D\rho`$ entries that are not forced to be zero. There are finitely many choices of $`R`$. ∎

*Proof of Theorem 1(ii).* For $`1\le\rho\le2k`$ we have $`\frac{4k+2-\rho}8\ge\frac{k+1}4\ge D`$. So $`\dim X_\rho\le D\rho\le c(\rho)`$ by (2.1). Lemma 8 gives the claim. ∎

This case alone already proves Conjecture 1.7 of Haslegrave, Michaeli and Nixon, with $`k=\max(4D-1,\lceil\sqrt{nD}\,\rceil)`$. The sharper results need a better bound for $`\dim X_\rho`$.

## 4. The main dimension bound

**Proposition 10.** Let $`\Delta(F)\le D`$ and let $`X_\rho\ne\emptyset`$. Then

```math
\dim X_\rho\le D\rho\left(1-\frac\rho{2n}\right).
```

The bound is sharp. If $`F`$ consists of $`q`$ disjoint copies of $`K_{D,D}`$, then $`n=2Dq`$. For $`\rho=2rq`$ the matrices that have rank $`r`$ in each of the $`q`$ blocks of size $`D\times D`$ form a set of dimension $`q(2Dr-r^2)=D\rho(1-\frac\rho{2n})`$.

We prove the proposition in five steps. Put $`\kappa=n-\rho`$. Then the bound reads $`\dim X_\rho\le\frac D2\left(n-\frac{\kappa^2}n\right)`$.

### Step 1: tangent vectors

For a subset $`S`$ of $`V`$ let $`\mathbb C^S`$ be the space of vectors supported on $`S`$, and write $`W[S,T]`$ for the submatrix with rows $`S`$ and columns $`T`$. Let $`X`$ be an irreducible component of $`X_\rho`$ of maximal dimension. For all pairs $`(S,T)`$ the rank of $`W[S,T]`$ takes its maximal value on a nonempty open subset of $`X`$. We fix a smooth point $`W`$ of $`X`$ that lies in all these open sets. Then all these ranks are constant on $`X`$ near $`W`$.

Let $`M\in L_F`$ be a tangent vector of $`X`$ at $`W`$. It is the velocity at $`t=0`$ of an analytic curve $`W(t)`$ in $`X`$ with $`W(0)=W`$. Suppose that $`x\in\mathbb C^S`$ and $`y\in\mathbb C^T`$ satisfy $`x^{\mathsf T}W[S,T]=0`$ and $`W[S,T]y=0`$. Since $`W(t)[S,T]`$ has constant rank, there is an analytic curve $`y(t)`$ in $`\mathbb C^T`$ with $`y(0)=y`$ and $`W(t)[S,T]y(t)=0`$. We differentiate, multiply by $`x^{\mathsf T}`$ from the left, and obtain

```math
x^{\mathsf T}My=0 . \tag{4.1}
```

Let $`\mathcal C`$ be a linear space spanned by products $`x\odot y`$ of such pairs. Let $`P_F`$ be the map that sends a symmetric matrix to its entries at the positions $`ij\in F`$. For $`M\in L_F`$ the condition (4.1) reads $`2\sum_{ij\in F}M_{ij}(x\odot y)_{ij}=0`$. So

```math
\dim X_\rho\le e(F)-\dim P_F(\mathcal C). \tag{4.2}
```

We use only $`T=V`$ and $`T=S`$. Let $`K=\ker W`$, so $`\dim K=\kappa`$, and for $`S\subseteq V`$ let

```math
K^S=\{y\in\mathbb C^V:(Wy)_i=0\text{ for all }i\in S\}\supseteq K .
```

The pair $`(S,V)`$ allows $`x\in K\cap\mathbb C^S`$ and $`y\in K^S`$. The pair $`(S,S)`$ allows $`x,y\in K^S\cap\mathbb C^S`$.

### Step 2: a chain of vertex sets

Put $`g(S)=\dim(K\cap\mathbb C^S)`$. We define a chain $`\emptyset=S_0\subset S_1\subset\dots\subset S_m=V`$ as follows. Given $`S_{a-1}\ne V`$, among all $`S\supsetneq S_{a-1}`$ with the largest value of $`\frac{g(S)-g(S_{a-1})}{|S\setminus S_{a-1}|}`$ let $`S_a`$ be one of maximal size. Let $`\mu_a`$ be this largest value, $`B_a=S_a\setminus S_{a-1}`$, $`n_a=|B_a|`$ and $`\kappa_a=g(S_a)-g(S_{a-1})=\mu_an_a`$. Then

```math
\mu_1\gt\mu_2\gt\dots\gt\mu_m,\qquad\sum_an_a=n,\qquad\sum_a\kappa_a=\kappa . \tag{4.3}
```

Indeed, if $`\mu_{a+1}\ge\mu_a`$, then $`S_{a+1}`$ would have a quotient of at least $`\mu_a`$ over $`S_{a-1}`$ and would be larger than $`S_a`$. For $`i\in B_a`$ we write $`a(i)=a`$.

Write $`K_a=K\cap\mathbb C^{S_a}`$ and $`K^a=K^{S_a}`$. So $`0=K_0\subseteq K_1\subseteq\dots\subseteq K_m=K=K^m\subseteq K^{m-1}\subseteq\dots\subseteq K^0=\mathbb C^V`$. Let $`\mathcal C`$ be spanned by all $`x\odot y`$ with $`x\in K_a`$, $`y\in K^a`$, and all $`x\odot y`$ with $`x,y\in K^a\cap\mathbb C^{S_a}`$, for $`a=1,\dots,m`$.

For a subspace $`U`$ of $`\mathbb C^V`$ let $`U_b\subseteq\mathbb C^{B_b}`$ be the image of $`U\cap\mathbb C^{S_b}`$ under the restriction to the coordinates in $`B_b`$. The kernel of this restriction is $`U\cap\mathbb C^{S_{b-1}}`$, so $`\sum_b\dim U_b=\dim U`$. Put $`\overline K_b=(K)_b`$ and $`\overline K{}^a_b=(K^a)_b`$. Then $`\dim\overline K_b=\kappa_b`$ and

```math
\mathbb C^{B_b}=\overline K{}^0_b\supseteq\overline K{}^1_b\supseteq\dots\supseteq\overline K{}^m_b=\overline K_b . \tag{4.4}
```

**Claim.** Let $`\overline{\mathcal C}`$ be the span of the following products, for $`1\le a\lt b\le m`$ in the first two items and $`1\le a\le m`$ in the third:

- $`x\odot y`$ with $`x\in\overline K_a`$ and $`y\in\overline K{}^a_b`$,
- $`x\odot y`$ with $`x\in\overline K{}^b_a`$ and $`y\in\overline K_b`$,
- $`x\odot y`$ with $`x,y\in\overline K{}^a_a`$.

Then $`\dim P_F(\mathcal C)\ge\dim P_F(\overline{\mathcal C})`$.

*Proof.* Each of these products $`\overline x\odot\overline y`$ is the leading part of an element $`x\odot y`$ of $`\mathcal C`$ in the following sense. Give the position $`(i,j)`$ the weight $`a(i)+a(j)`$. For the first item choose $`x\in K_a`$ and $`y\in K^a\cap\mathbb C^{S_b}`$ with restrictions $`\overline x`$ and $`\overline y`$ to $`B_a`$ and $`B_b`$. Then $`x\odot y`$ has only positions of weight at most $`a+b`$, and its part of weight $`a+b`$ is $`\overline x\odot\overline y`$. For the second item choose $`x\in K^b\cap\mathbb C^{S_a}`$ and $`y\in K_b`$, and for the third $`x,y\in K^a\cap\mathbb C^{S_a}`$. Now choose elements $`z_1,\dots,z_N`$ of $`\mathcal C`$ of this form, with leading parts $`\overline z_\nu`$ of weight $`w_\nu`$, such that the vectors $`P_F(\overline z_\nu)`$ form a basis of $`P_F(\overline{\mathcal C})`$. For $`t\gt0`$ let $`\lambda_t`$ multiply the entry at $`(i,j)`$ by $`t^{a(i)+a(j)}`$. Then $`t^{-w_\nu}P_F(\lambda_tz_\nu)`$ tends to $`P_F(\overline z_\nu)`$ for $`t\to\infty`$. So for large $`t`$ the vectors $`P_F(\lambda_tz_\nu)`$ are linearly independent. The map $`\lambda_t`$ is invertible and commutes with $`P_F`$. So the vectors $`P_F(z_\nu)`$ are linearly independent. ∎

### Step 3: balancing the diagonals

**Lemma 11.** Let $`U\subseteq\mathbb C^N`$ be a subspace of dimension $`\mu N`$ such that $`\dim(U\cap\mathbb C^S)\le\mu|S|`$ for all $`S\subseteq\{1,\dots,N\}`$. For every $`\varepsilon\gt0`$ there is a diagonal matrix $`\Theta`$ with positive entries such that all diagonal entries of the orthogonal projection onto $`\Theta U`$ differ from $`\mu`$ by at most $`\varepsilon`$.

*Proof.* Let $`r=\mu N`$. If $`r=0`$, there is nothing to prove. Let $`A`$ be an $`N\times r`$ matrix with column space $`U`$. For $`s\in\mathbb R^N`$ let $`e^s`$ be the diagonal matrix with entries $`e^{s_i}`$ and put

```math
\varphi(s)=\log\det(A^*e^sA)=\log\sum_{|I|=r}|\det A_I|^2e^{s(I)},\qquad s(I)=\sum_{i\in I}s_i,
```

where $`A_I`$ consists of the rows in $`I`$. The gradient of $`\varphi`$ at $`s`$ is the diagonal of the orthogonal projection onto $`e^{s/2}U`$.

The sets $`I`$ with $`\det A_I\ne0`$ are the bases of a matroid. The rank of a set $`T`$ in it is the rank of the rows of $`A`$ in $`T`$, which is $`r-\dim(U\cap\mathbb C^{T^c})\ge\mu N-\mu(N-|T|)=\mu|T|`$. So the vector $`(\mu,\dots,\mu)`$, whose coordinate sum is $`r`$, lies in the base polytope. By Edmonds' theorem it is a convex combination $`\sum_I\lambda_I1_I`$ of indicator vectors of bases. By the concavity of the logarithm,

```math
\varphi(s)\ge\sum_{\lambda_I\gt0}\lambda_I\log\frac{|\det A_I|^2e^{s(I)}}{\lambda_I}=\mu\sum_is_i+\text{const}.
```

So $`\psi(s)=\varphi(s)-\mu\sum_is_i`$ is bounded below. For $`\eta\gt0`$ let $`s_\eta`$ be a minimum point of $`\psi(s)+\frac\eta2|s|^2`$. Then $`|\nabla\psi(s_\eta)|=\eta|s_\eta|`$ and $`\frac\eta2|s_\eta|^2\le\psi(0)-\inf\psi`$. So $`\nabla\psi(s_\eta)\to0`$ for $`\eta\to0`$. Take $`\Theta=e^{s_\eta/2}`$. ∎

The space $`\overline K_a\subseteq\mathbb C^{B_a}`$ satisfies the assumption of Lemma 11 with $`\mu=\mu_a`$. Indeed, for $`S\subseteq B_a`$ the space $`\overline K_a\cap\mathbb C^S`$ is the image of $`K\cap\mathbb C^{S_{a-1}\cup S}`$, so its dimension is $`g(S_{a-1}\cup S)-g(S_{a-1})\le\mu_a|S|`$ by the choice of $`\mu_a`$.

Let $`\Theta`$ be a diagonal matrix with positive entries. If all spaces $`\overline K_b`$ and $`\overline K{}^a_b`$ are replaced by their images under $`\Theta`$, then $`\overline{\mathcal C}`$ is replaced by $`\Theta\overline{\mathcal C}\,\Theta`$, and $`\dim P_F(\overline{\mathcal C})`$ does not change. The inclusions (4.4) and all dimensions are also kept. So by Lemma 11 we may assume the following for any given $`\varepsilon\gt0`$. For every $`i\in V`$ the $`i`$th diagonal entry $`u_i`$ of the orthogonal projection onto $`\overline K_{a(i)}`$ satisfies $`|u_i-\mu_{a(i)}|\le\varepsilon`$.

### Step 4: a trace bound

For $`l\in B_b`$ and $`0\le c\le m`$ let $`w_l^c`$ be the $`l`$th diagonal entry of the orthogonal projection of $`\mathbb C^{B_b}`$ onto $`\overline K{}^c_b`$. By (4.4)

```math
1=w_l^0\ge w_l^1\ge\dots\ge w_l^m=u_l .
```

On the space of symmetric matrices use the Hermitian inner product $`\langle M,N\rangle=\sum_{i,j}\overline{M_{ij}}N_{ij}`$. The matrices $`e_{il}=\sqrt2\,e_i\odot e_l`$ for $`il\in F`$ are orthonormal, and $`P_F`$ is the orthogonal projection onto their span, up to a change of scale. Let $`\Pi`$ be the orthogonal projection onto $`\overline{\mathcal C}`$. The operator $`\Pi P_F\Pi`$ has eigenvalues between 0 and 1. So its rank is at least its trace, and

```math
\dim P_F(\overline{\mathcal C})\ge\sum_{il\in F}\langle e_{il},\Pi e_{il}\rangle . \tag{4.5}
```

**Claim.** For every edge $`il\in F`$ with $`a=a(i)\le b=a(l)`$ we have

```math
\langle e_{il},\Pi e_{il}\rangle\ge u_iw_l^a+u_lw_i^b-u_iu_l . \tag{4.6}
```

*Proof.* Let $`a\lt b`$. The map $`x\otimes y\mapsto\sqrt2\,x\odot y`$ is an isometry from $`\mathbb C^{B_a}\otimes\mathbb C^{B_b}`$ into the symmetric matrices, and it sends $`e_i\otimes e_l`$ to $`e_{il}`$. The space $`\overline{\mathcal C}`$ contains the image of $`\overline K_a\otimes\overline K{}^a_b+\overline K{}^b_a\otimes\overline K_b`$. Let $`P,P',Q,Q'`$ be the orthogonal projections onto $`\overline K_a\subseteq\overline K{}^b_a`$ and $`\overline K_b\subseteq\overline K{}^a_b`$. The projections $`P\otimes Q'`$ and $`P'\otimes Q`$ commute, and their product is $`P\otimes Q`$. So the projection onto the sum of the two spaces is $`P\otimes Q'+P'\otimes Q-P\otimes Q`$. Its diagonal entry at $`e_i\otimes e_l`$ is the right-hand side of (4.6).

Let $`a=b`$. Then $`\overline{\mathcal C}`$ contains all $`x\odot y`$ with $`x,y\in\overline K{}^a_a`$. Let $`P'`$ be the orthogonal projection onto $`\overline K{}^a_a`$. The projection onto the span of these products is $`M\mapsto P'MP'^{\mathsf T}`$, and its diagonal entry at $`e_{il}`$ is $`P'_{ii}P'_{ll}+|P'_{il}|^2\ge w_i^aw_l^a`$. Since $`w_i^a\ge u_i`$ and $`w_l^a\ge u_l`$, we have $`(w_i^a-u_i)(w_l^a-u_l)\ge0`$, and this gives (4.6). ∎

We let $`\varepsilon`$ tend to 0 along a sequence for which all numbers $`w_l^c`$ converge. We use the same letters for the limits. Then $`u_l=\mu_{a(l)}`$, and (4.2), the claim in Step 2, (4.5) and (4.6) give

```math
\dim X_\rho\le\sum_{il\in F}\left(1-\mu_{a(i)}w_l^{a(i)}-\mu_{a(l)}w_i^{a(l)}+\mu_{a(i)}\mu_{a(l)}\right). \tag{4.7}
```

### Step 5: summation

Put $`\delta_l^c=w_l^{c-1}-w_l^c\ge0`$ for $`1\le c\le m`$. Then $`\sum_c\delta_l^c=1-\mu_{a(l)}`$ and $`w_l^a=1-\sum_{c\le a}\delta_l^c`$. Moreover

```math
\sum_{l\in V}\delta_l^c=\dim K^{c-1}-\dim K^c=n_c-\kappa_c=n_c(1-\mu_c). \tag{4.8}
```

Indeed $`\dim K^c=n-\mathop{\mathrm{rank}}W[S_c,V]=n-|S_c|+g(S_c)`$.

Consider an edge $`il`$ with $`a=a(i)`$ and $`b=a(l)`$. Its term in (4.7) is

```math
(1-\mu_a)(1-\mu_b)+\mu_a\sum_{c\le a}\delta_l^c+\mu_b\sum_{c\le b}\delta_i^c .
```

We write $`(1-\mu_a)(1-\mu_b)=\frac{1-\mu_a}2\sum_c\delta_l^c+\frac{1-\mu_b}2\sum_c\delta_i^c`$. So the term equals

```math
\sum_c\delta_l^c\,\theta(a,c)+\sum_c\delta_i^c\,\theta(b,c),\qquad\theta(a,c)=\begin{cases}\frac{1+\mu_a}2&(c\le a),\\[2pt]\frac{1-\mu_a}2&(c\gt a).\end{cases}
```

In both cases $`\theta(a,c)\le\frac{1+\mu_c}2`$. For $`c\le a`$ this holds because $`\mu_a\le\mu_c`$ by (4.3), and for $`c\gt a`$ it is clear. Each vertex $`l`$ has at most $`D`$ neighbours $`i`$. So the sum of all terms is at most

```math
D\sum_{l\in V}\sum_c\delta_l^c\,\frac{1+\mu_c}2=\frac D2\sum_cn_c(1-\mu_c)(1+\mu_c)=\frac D2\left(n-\sum_cn_c\mu_c^2\right)\le\frac D2\left(n-\frac{\kappa^2}n\right).
```

The last step is the Cauchy–Schwarz inequality for $`\sum_cn_c\mu_c=\kappa`$. This proves Proposition 10. ∎

## 5. Proof of Theorem 1

Case (ii) was proved in Section 3. By Lemma 8 and the remark after it, we have to show $`\dim X_\rho\le c(\rho)`$ for $`1\le\rho\le2k`$ with $`X_\rho\ne\emptyset`$. Note that $`\rho\le n`$.

**Case (i).** By Proposition 10 and (2.1) it is enough that

```math
D\left(1-\frac\rho{2n}\right)\le\frac{4k+2-\rho}8\qquad(0\le\rho\le2k).
```

Both sides are linear in $`\rho`$, so it is enough to check the ends. For $`\rho=0`$ the inequality is $`4D\le2k+1`$, which follows from $`2D\le k`$. For $`\rho=2k`$ it is $`D-\frac{Dk}n\le\frac{k+1}4`$. From $`nD\le k(k+1)`$ we get $`\frac{Dk}n\ge\frac{D^2}{k+1}`$, and $`D-\frac{D^2}{k+1}\le\frac{k+1}4`$ holds for all real $`D`$.

**Case (iii).** Now $`k=2D-1`$ and $`n\le2k=4D-2`$. Put $`s=4D-n\ge2`$. From Proposition 10,

```math
\dim X_\rho-\frac{\rho(4k+2-\rho)}8\le D\rho\left(1-\frac\rho{2n}\right)-\frac{\rho(8D-2-\rho)}8=\frac\rho4\left(1-\frac{s\rho}{2n}\right). \tag{5.1}
```

Let $`\rho`$ be odd. Since $`s\ge2`$ and $`n\le2k`$, the right-hand side of (5.1) is at most $`\frac{\rho(2k-\rho)}{8k}`$. We have

```math
\frac{4k+1-2\rho}8-\frac{\rho(2k-\rho)}{8k}=\frac{(2k-\rho)^2+k}{8k}\gt0,
```

so $`\dim X_\rho\lt c(\rho)`$ by (2.1).

Let $`\rho`$ be even. The right-hand side of (5.1) is at most $`\frac n{8s}`$, the value at $`\rho=n/s`$. If $`9n\lt32D`$, then $`n\lt8(4D-n)=8s`$. If $`D\le4`$, then $`n\le4D-2\lt16\le8s`$. So $`\dim X_\rho\lt c(\rho)+1`$. Both numbers are integers, so $`\dim X_\rho\le c(\rho)`$. ∎

## 6. Proofs of the corollaries

*Corollary 2.* Let $`k`$ be the maximum in the formula. If $`k\ge n-1`$, the bound is at most 0 and holds trivially. Otherwise $`n\ge k+2`$, $`2D\le k`$ and $`k(k+1)\ge nD`$, and Theorem 1(i) applies. If $`D=o(n)`$, then $`k\le\max(2D,\sqrt{nD}+1)=o(n)`$, uniformly in $`F`$. If $`D=0`$, then $`\overline F=K_n`$. ∎

*Corollary 3.* If $`d=n-1`$, then (1.1) gives $`\delta(G)\ge n-1`$ and $`G`$ is complete. Let $`d\le n-2`$. Put $`k=n-1-d\ge1`$, $`F=\overline G`$ and $`D=\Delta(F)=n-1-\delta(G)`$. We may assume $`D\ge1`$. The two parts of (1.1) are equivalent to

```math
2D\le k+1,\qquad nD\le k(k+1).
```

The second equivalence holds because $`k(k+1)=(n-1-d)(n-d)=n(n-1)-2dn+d(d+1)`$. If $`2D\le k`$, which is the same as $`\delta(G)\ge\frac{n+d-1}2`$, then Theorem 1(i) applies. Otherwise $`2D=k+1`$. Then $`n+d=2n-1-k=2(n-D)`$ is even, $`n\le2k`$, which is the same as $`d\le\frac n2-1`$, and $`\delta(G)=\frac{n+d}2-1`$. In this case $`32D=16(k+1)=16(n-d)`$, so $`9n\lt32D`$ is the same as $`d\lt\frac7{16}n`$, and $`D\le4`$ is the same as $`\delta(G)\ge n-5`$. Theorem 1(iii) applies if one of these two conditions holds. This proves the corollary, and what is left is (1.2). ∎

*Corollary 4.* We have $`2e(F)=nD`$. With $`k=n-1-d`$, the Maxwell count $`dn-\binom{d+1}2\le|E(\overline F)|`$ is equivalent to $`e(F)\le\frac{k(k+1)}2`$. So $`M(\overline F)=n-1-k`$ for the smallest integer $`k\ge0`$ with $`k(k+1)\ge nD`$. Here $`k\ge1`$. If $`k=n-1`$, then $`M(\overline F)=0`$ and there is nothing to prove. Let $`n\ge k+2`$. If $`n\ge4D-1`$, then $`(2D-1)2D\lt nD`$, so $`k\ge2D`$ and Theorem 1(i) applies. If $`n=4D-2`$, then $`(2D-1)2D=nD`$, so $`k=2D-1`$ and $`n=2k`$. Theorem 1(iii) applies for $`D\le4`$. ∎

*Corollary 5.* As before, $`M(\overline F)=n-1-k`$ for the smallest integer $`k\ge0`$ with $`k(k+1)\ge2e(F)`$. Since $`2e(F)\gt(4D-2)(4D-1)`$, we have $`k\ge4D-1`$. If $`k=n-1`$, then $`M(\overline F)=0`$. Otherwise Theorem 1(ii) applies. ∎

## 7. Remarks

- For $`D=1`$ Corollary 4 is the conjecture of Lew on complete graphs without a perfect matching, which Haslegrave, Michaeli and Nixon proved. For $`D=2`$ and $`e(F)\ge22`$ Corollary 5 removes the condition in their Theorem 1.4 that $`F`$ has no component $`C_3`$ or $`C_4`$.
- The smallest open case of (1.1) is $`n=18`$, $`d=8`$, $`\delta(G)=12`$. Here (5.1) proves $`\dim X_\rho\le c(\rho)`$ for all $`\rho`$ except $`\rho\in\{6,8,10,12\}`$, where it gives $`\dim X_\rho\le c(\rho)+1`$.
- [Xiaojian Zeng’s earlier argument](https://github.com/ArtificialZeng/AI-Has-Taste/blob/f3ae144b74f238f22c2b84b5283cb14ce912fd33/reproducible_source_code/BigWIN2/BW2-B65-P04/source/manuscript/main.tex#L91-L101) gives the exact value when $`F`$ consists of triangles and four-cycles. It also uses linear independence of symmetric products and a dimension bound at fixed rank. For $`D=2`$, Corollary 4 includes mixtures with longer cycles.
- The method gives the result for generic frameworks only. It gives no explicit rigid framework.

## Sources

- J. Haslegrave, P. Michaeli and A. Nixon, *Rigidity of complements of bounded-degree graphs*, [arXiv:2609.05058v1](https://arxiv.org/abs/2609.05058v1), 4 September 2026.
- M. Krivelevich, A. Lew and P. Michaeli, *Minimum degree conditions for graph rigidity*, [arXiv:2412.14364v1](https://arxiv.org/abs/2412.14364v1), 18 December 2024.
- T. Jordán, X. Liu and S. Villányi, *Degree sum conditions for graph rigidity*, [arXiv:2510.25689v1](https://arxiv.org/abs/2510.25689v1), 29 October 2025. They prove the conjecture of Krivelevich, Lew and Michaeli for $`n\ge29d`$ and for $`d\in\{2,3\}`$.
