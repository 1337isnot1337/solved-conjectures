# Random walks do not hit spheres roughly uniformly in hyperbolic groups that are not virtually free

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## 1. Result

Let $`\Gamma`$ be a non-elementary hyperbolic group and $`S`$ a finite symmetric generating set. Write $`d`$ for the word distance, $`|x|=d(e,x)`$, $`B_n=\{|x|\le n\}`$ and $`S_n=\{|x|=n\}`$. Let $`v=\lim \frac1n\log|B_n|`$. The simple random walk is $`X_t=s_1s_2\cdots s_t`$ with independent uniform $`s_i\in S`$. Let $`\ell`$ and $`h`$ be its speed and its entropy.

Let $`L_n\subseteq S_n`$ be the set of points of $`B_n`$ that have a neighbour outside $`B_n`$, and let $`\nu_n`$ be the law of the first point of $`L_n`$ that the walk visits. The harmonic measures are **roughly uniform** if there are $`c>0`$ and $`C<\infty`$ such that for each $`n`$ some $`U_n\subseteq L_n`$ satisfies $`\nu_n(U_n)>c`$ and $`\nu_n(x)\le C\nu_n(y)`$ for all $`x,y\in U_n`$.

Pete asks in [*Probability and Geometry on Groups*](https://math.bme.hu/~gabor/PGG.pdf), Exercise 9.20 (marked `***`), whether every finitely generated group has a generating set with this property.

Let $`F(x,y)`$ be the probability that the walk from $`x`$ ever visits $`y`$, and $`d_G=-\log F`$ the Green distance.

**Theorem 1.** These are equivalent for $`(\Gamma,S)`$.

- (a) The harmonic measures are roughly uniform.
- (b) $`\sup_x\bigl|d_G(e,x)-v|x|\bigr|<\infty`$.
- (c) $`h=\ell v`$.

If they fail, then for each $`C`$ there is a $`K`$ such that $`\nu_n(U)\le Kn^{-1/2}`$ for all $`n\ge1`$ and all $`U\subseteq L_n`$ with $`\nu_n(x)\le C\nu_n(y)`$ for all $`x,y\in U`$.

**Corollary 2.** If $`\Gamma`$ is hyperbolic and not virtually free, then the harmonic measures are not roughly uniform for any finite symmetric generating set. So the answer to Exercise 9.20 is no. The fundamental group of a closed orientable surface of genus 2 is an example.

*Proof of the corollary.* Such a group is non-elementary. Gouëzel, Mathéus and Maucourant proved $`h<\ell v`$ for it, for every word distance and every finitely supported measure whose support generates $`\Gamma`$ as a semigroup ([Theorem 1.5](https://arxiv.org/abs/1501.05082)). So (c) fails for every $`S`$. ∎

The strict inequality $`h<\ell v`$ alone does not answer the question. It says that $`\nu_n`$ lives on an exponentially small part of the sphere, but $`U_n`$ is allowed to be that small. What has to be shown is that $`\log\nu_n`$ has unbounded fluctuations.

## 2. Known facts

1. $`F(x,z)\ge F(x,y)F(y,z)`$. So $`d_G`$ is a left-invariant distance. It is symmetric because $`S`$ is, and $`d_G\le\lambda d`$ with $`\lambda=\log|S|`$.
2. (Ancona, see [Blachère–Haïssinsky–Mathieu](https://arxiv.org/abs/0806.3915), Theorem 3.7.) For each $`r\ge0`$ there is $`A(r)`$ such that $`d_G(x,z)\ge d_G(x,y)+d_G(y,z)-A(r)`$ whenever $`y`$ is within distance $`r`$ of a geodesic segment from $`x`$ to $`z`$.
3. (Blachère–Haïssinsky–Mathieu, Theorem 1.5.) (b) and (c) are equivalent. The theorem assumes that $`d_G`$ is hyperbolic and quasi-isometric to $`d`$. This is their Corollary 1.2, since $`\mu`$ is symmetric with finite support and generates $`\Gamma`$.
4. $`\Gamma`$ is non-amenable. So there is $`\rho<1`$ with $`P(X_t=x)\le\rho^t`$ for all $`t`$ and $`x`$.
5. (Kaimanovich.) $`X_t`$ converges almost surely to a point $`X_\infty\in\partial\Gamma`$, and the law of $`X_\infty`$ has no atoms.

Gromov products $`(x|y)_z`$ are extended to $`\partial\Gamma`$ as usual. Fix $`\delta\ge1`$ such that the following hold for all points of $`\Gamma\cup\partial\Gamma`$ for which they make sense.

- $`(x|z)_o\ge\min\{(x|y)_o,(y|z)_o\}-\delta`$.
- Each side of a geodesic triangle, ideal vertices allowed, is in the $`\delta`$-neighbourhood of the other two.
- The distance from $`o`$ to any geodesic from $`x`$ to $`y`$ is at most $`(x|y)_o+\delta`$.
- $`\bigl|(x|y)_o+(o|y)_x-d(o,x)\bigr|\le2\delta`$ for $`o,x\in\Gamma`$, with equality to $`0`$ if also $`y\in\Gamma`$.
- If $`x_i\to\xi\in\partial\Gamma`$, then $`(\xi|y)_o`$ differs from every limit point of $`(x_i|y)_o`$ by at most $`\delta`$.

For each $`\xi\in\partial\Gamma`$ fix a geodesic ray from $`e`$ to $`\xi`$ (the lexicographically first one, so that the choice is measurable). Let $`\xi_n`$ be its vertex at distance $`n`$ from $`e`$, and put $`h_n(\xi)=d_G(e,\xi_n)`$.

## 3. Two estimates

**Lemma 3.** $`\alpha(R):=\sup_{y\in\Gamma\cup\partial\Gamma}P\bigl((X_\infty|y)_e\ge R\bigr)\to0`$ as $`R\to\infty`$.

*Proof.* Otherwise there are $`\varepsilon>0`$ and $`y_R`$ with $`P((X_\infty|y_R)_e\ge R)\ge\varepsilon`$ for all $`R\in\mathbb N`$. If $`y_R\in\Gamma`$, then $`|y_R|\ge R-\delta`$. So a subsequence converges to some $`\eta\in\partial\Gamma`$ with $`(y_R|\eta)_e\to\infty`$. Then $`P((X_\infty|\eta)_e\ge r)\ge\varepsilon`$ for every $`r`$, and $`\eta`$ is an atom. ∎

**Lemma 4.** There are $`K_0,R_0`$ such that for all $`n`$ and $`V\subseteq S_n`$

```math
\sum_{x\in V}F(e,x)\le K_0\,P\bigl(d((X_\infty)_n,V)\le R_0\bigr).
```

In particular $`1\le\sum_{x\in S_n}F(e,x)\le K_0`$.

*Proof.* Choose $`R_2`$ with $`\alpha(R_2)\le\frac12`$. For $`x\in S_n`$ let $`H_x`$ be the event that the walk visits $`x`$ and $`(e|X_\infty)_x<R_2`$. By the strong Markov property and invariance, $`P(H_x)\ge\frac12F(e,x)`$. On $`H_x`$ the ray from $`e`$ to $`X_\infty`$ has a vertex $`u`$ with $`d(x,u)\le R_2+\delta+1`$. Since $`|x|=n`$, also $`d(u,(X_\infty)_n)\le R_2+\delta+1`$. So $`d(x,(X_\infty)_n)\le R_0:=2(R_2+\delta+1)`$. Sum over $`x\in V`$. At most $`|B_{R_0}|`$ points $`x`$ are that close to $`(X_\infty)_n`$, so $`K_0=2|B_{R_0}|`$ works. The lower bound holds because the walk is transient and visits $`S_n`$. ∎

**(b) implies (a).** Let $`|d_G(e,x)-v|x||\le B`$ for all $`x`$. Lemma 4 gives $`|S_n|\le K_0e^Be^{vn}`$. Put $`\varepsilon=1/(2K_0e^B)`$ and $`U_n=\{x\in L_n:\nu_n(x)\ge\varepsilon e^{-vn}\}`$. The rest of $`L_n`$ has mass at most $`\varepsilon e^{-vn}|S_n|\le\frac12`$. On $`U_n`$ we have $`\varepsilon e^{-vn}\le\nu_n(x)\le F(e,x)\le e^Be^{-vn}`$.

**Proposition 5.** If (b) fails, then for each $`w\ge0`$ there is $`K_w`$ with $`P\bigl(h_n(X_\infty)\in[a,a+w]\bigr)\le K_wn^{-1/2}`$ for all $`n\ge1`$ and $`a\in\mathbb R`$.

**Proposition 5 implies the theorem.** Let (b) fail, and let $`U\subseteq L_n`$ satisfy $`\nu_n(x)\le C\nu_n(y)`$ on $`U`$ and $`\nu_n(U)>0`$. Then $`m=\min_U\nu_n>0`$. Since $`\nu_n(x)\le F(e,x)`$, the set $`U`$ is the disjoint union of the sets

```math
U_i=\{x\in U:\ 2^{-i-1}F(e,x)<\nu_n(x)\le2^{-i}F(e,x)\},\qquad i\ge0.
```

On $`U_i`$ we have $`2^im\le F(e,x)\le2^{i+1}Cm`$, so $`d_G(e,x)`$ lies in an interval of length $`\log2C`$. If $`d((X_\infty)_n,U_i)\le R_0`$, then $`h_n(X_\infty)`$ lies in an interval of length $`w=\log2C+2\lambda R_0`$. By Lemma 4,

```math
\nu_n(U_i)\le2^{-i}\sum_{x\in U_i}F(e,x)\le2^{-i}K_0K_wn^{-1/2}.
```

Summing over $`i`$ gives $`\nu_n(U)\le2K_0K_wn^{-1/2}`$. So (a) fails as well. With fact 3 this proves Theorem 1. It remains to prove Proposition 5.

## 4. Two elements of equal length

**Lemma 6.** If (b) fails, then for each $`D`$ there are $`g_1,g_2\in\Gamma`$ with $`|g_1|=|g_2|`$ and $`d_G(e,g_2)-d_G(e,g_1)\ge D`$.

*Proof.* Suppose that $`d_G(e,\cdot)`$ varies by less than $`D`$ on every sphere. Let $`a(n)`$ be its maximum on $`S_n`$. For $`x\in S_{n+m}`$ let $`y\in S_n`$ be on a geodesic from $`e`$ to $`x`$. Then $`y^{-1}x\in S_m`$, and by facts 1 and 2

```math
d_G(e,y)+d_G(e,y^{-1}x)-A(0)\le d_G(e,x)\le d_G(e,y)+d_G(e,y^{-1}x).
```

So $`|a(n+m)-a(n)-a(m)|\le2D+A(0)`$. Hence there is $`\alpha`$ such that $`a(n)-\alpha n`$ is bounded, and $`d_G(e,x)-\alpha|x|`$ is bounded on $`\Gamma`$. By Lemma 4, $`|S_n|e^{-\alpha n}`$ lies between two positive constants. Since $`\Gamma`$ has exponential growth, $`\alpha=v`$. This is (b). ∎

## 5. Concatenation

**Lemma 7.** For each $`R`$ there are $`L`$ and $`c_1`$ with the following property. Let $`p,g\in\Gamma`$ and $`\zeta\in\partial\Gamma`$ satisfy $`|g|\ge L`$, $`(p^{-1}|g)_e\le R`$ and $`(g^{-1}|\zeta)_e\le R`$. Let $`n\ge|p|+|g|+L`$ and $`k=n-|p|-|g|`$. Then

```math
\bigl|h_n(pg\zeta)-d_G(e,p)-d_G(e,g)-h_k(\zeta)\bigr|\le c_1 .
```

*Proof.* Put $`x=p^{-1}`$, $`\eta=g\zeta`$, $`r=R+2\delta+1`$ and $`L=2R+5\delta+r`$. We have $`(e|\eta)_g=(g^{-1}|\zeta)_e\le R`$, so $`(g|\eta)_e\ge|g|-R-2\delta>R+\delta`$. From $`R\ge(x|g)_e\ge\min\{(x|\eta)_e,(\eta|g)_e\}-\delta`$ we get $`(x|\eta)_e\le R+\delta`$. In the same way $`(e|x)_g=|g|-(x|g)_e\ge|g|-R>R+\delta`$, and $`R\ge(e|\eta)_g\ge\min\{(e|x)_g,(x|\eta)_g\}-\delta`$ gives $`(x|\eta)_g\le R+\delta`$. So $`e`$ and $`g`$ are within $`r`$ of vertices of every geodesic ray from $`x`$ to $`\eta`$. Translate by $`p`$. With $`\xi=pg\zeta`$, the points $`p`$ and $`pg`$ are within $`r`$ of vertices of the chosen ray from $`e`$ to $`\xi`$. Let $`u`$ be such a vertex for $`pg`$. Then $`|u|\le|p|+|g|+r\le n`$, so $`u`$ lies on the segment from $`e`$ to $`\xi_n`$. Also $`p`$ is within $`r`$ of any geodesic from $`e`$ to $`pg`$, because $`(p^{-1}|g)_e\le R`$. Facts 1 and 2, used twice, give

```math
\bigl|d_G(e,\xi_n)-d_G(e,p)-d_G(e,g)-d_G(e,z)\bigr|\le2A(r),\qquad z=(pg)^{-1}\xi_n .
```

Now compare $`z`$ with $`\zeta_k`$. The point $`z`$ lies on a geodesic ray from $`u'=(pg)^{-1}u`$ to $`\zeta`$, and $`|u'|\le r`$. By thinness of the triangle $`e,u',\zeta`$ there is $`j`$ with $`d(z,\zeta_j)\le r+\delta+1`$. So $`|j-|z||\le r+\delta+1`$. Further $`|z|=d(pg,\xi_n)`$ differs by at most $`2r`$ from $`n-|pg|`$, and $`|pg|=|p|+|g|-2(p^{-1}|g)_e`$ differs by at most $`2R`$ from $`|p|+|g|`$. Hence $`d(z,\zeta_k)\le c':=2(r+\delta+1)+2r+2R`$. So $`c_1=2A(r)+\lambda c'`$ works. ∎

**Lemma 8.** Let $`\kappa\in(0,1]`$. There is $`M_1`$ such that the following holds for $`M\ge M_1`$. Let $`(x_t)_{t\ge M}`$ be a finite or infinite sequence in $`\Gamma`$ with $`d(x_t,x_{t+1})\le1`$ and $`|x_t|\ge\kappa t`$. Then $`(x_M|x_s)_e\ge\kappa M/2`$ for all $`s\ge M`$. If the sequence is infinite, it converges to a point $`x_\infty\in\partial\Gamma`$, and $`(x_M|x_\infty)_e\ge\kappa M/2`$.

*Proof.* We have $`(x_t|x_{t+1})_e\ge\kappa t-\frac12`$. If $`2^iM\le s\le s'\le2^{i+1}M`$, then repeated halving gives $`(x_s|x_{s'})_e\ge q_i:=\kappa2^iM-\frac12-\delta(i+\log_2M+2)`$. Going through the points $`x_{2^iM}`$ we get $`(x_M|x_s)_e\ge\min_{i\ge0}\{q_i-(i+1)\delta\}`$. For large $`M`$ this is at least $`\kappa M/2+\delta`$. The same bound with $`M`$ replaced by larger numbers shows that an infinite sequence converges. Passing to the limit costs at most $`\delta`$. ∎

## 6. Swaps

Let (b) fail and let $`w\ge0`$. Fix the parameters in this order.

- $`\kappa\in(0,1]`$ with $`(|S|+1)^\kappa\le\rho^{-1/2}`$. Then $`P(|X_t|<\kappa t)\le|B_{\lfloor\kappa t\rfloor}|\rho^t\le\rho^{t/2}`$.
- $`T_0`$ with $`2^{1/T_0}\le\rho^{-1/4}`$. Put $`\varepsilon(M)=2\sum_{t\ge M}\rho^{t/4}`$, which decays exponentially in $`M`$.
- $`R_1`$ with $`\alpha(R_1-\delta)\le\frac1{32}`$, and $`R=R_1+\delta`$.
- $`M\ge M_1`$ with $`\varepsilon(M)\le\frac1{32}`$ and $`\kappa M/2>R_1+\delta`$.
- $`L`$ and $`c_1`$ from Lemma 7 for this $`R`$.
- $`g_1,g_2`$ from Lemma 6 for $`D=\max\{w+2c_1+1,\lambda L\}`$. Put $`q=|g_1|=|g_2|`$. Since $`D\le d_G(e,g_2)\le\lambda q`$, we have $`q\ge L`$. Let $`w_1,w_2\in S^q`$ be geodesic words for $`g_1,g_2`$.
- $`T=\max\{T_0,M+q\}`$.

For $`j\ge1`$, *block* $`j`$ is the time interval $`(jT,jT+q]`$. Let $`\mathcal B`$ be the set of $`j`$ for which the word of increments in block $`j`$ is $`w_1`$ or $`w_2`$, and for $`j\in\mathcal B`$ let $`b_j\in\{1,2\}`$ say which. For a set $`J`$ of positive integers let $`X^J`$ be the path obtained from $`X`$ by exchanging $`w_1`$ and $`w_2`$ in all blocks $`j\in J\cap\mathcal B`$. For each fixed $`J`$ this exchange is an involution that preserves the law of the increments. So $`X^J`$ has the same law as $`X`$.

Call $`j\ge1`$ **good** if the following hold.

- (i) $`j\in\mathcal B`$.
- (ii) For $`c=1,2`$ we have $`(X_{jT}^{-1}X_{jT-M}\,|\,g_c)_e\le R_1`$ and $`(X_{jT+q}^{-1}X_{jT+q+M}\,|\,g_c^{-1})_e\le R_1`$.
- (iii) For all $`J`$ we have $`|(X^J_{jT})^{-1}X^J_{jT-t}|\ge\kappa t`$ for $`M\le t\le jT`$, and $`|(X^J_{jT+q})^{-1}X^J_{jT+q+t}|\ge\kappa t`$ for all $`t\ge M`$.

Since $`T\ge M+q`$, the increments used in (ii) lie outside all blocks. So exchanges do not change (ii). They do not change (i) or (iii) either, because (iii) is a condition on all $`J`$. Hence the set of good $`j`$ is the same for all paths $`X^J`$.

**Lemma 9.** Let $`j`$ be good, let $`J`$ be any set, and put $`p=X^J_{jT}`$ and $`\zeta=(X^J_{jT+q})^{-1}X^J_\infty`$. Then $`(p^{-1}|g_c)_e\le R`$ and $`(g_c^{-1}|\zeta)_e\le R`$ for $`c=1,2`$.

*Proof.* Apply Lemma 8 to $`x_t=(X^J_{jT})^{-1}X^J_{jT-t}`$, $`M\le t\le jT`$. The last point is $`p^{-1}`$, and $`x_M`$ is the point $`y`$ in (ii). So $`(y|p^{-1})_e\ge\kappa M/2>R_1+\delta`$. If $`(p^{-1}|g_c)_e>R_1+\delta`$, then $`(y|g_c)_e>R_1`$, against (ii). The second claim is the same argument for $`x_t=(X^J_{jT+q})^{-1}X^J_{jT+q+t}`$, whose limit is $`\zeta`$. ∎

**Lemma 10.** Put $`\beta=|S|^{-q}`$ and let $`N_m`$ be the number of good $`j\le m`$. There is $`K_1`$ with $`P(N_m<\beta m/2)\le K_1/m`$ for all $`m\ge1`$.

*Proof.* Let $`E_j`$ be the event that $`j`$ is good. The increments before time $`jT`$, those in block $`j`$, and those after time $`jT+q`$ are independent, and $`P(j\in\mathcal B)=2\beta`$. By symmetry of $`S`$, $`t\mapsto X_{jT}^{-1}X_{jT-t}`$ is a simple random walk for $`t\le jT`$.

*Condition (iii).* At most $`t/T+1`$ blocks other than $`j`$ meet the $`t`$ steps before time $`jT`$, because $`q\le T`$. So for fixed $`t`$ at most $`2^{t/T+1}`$ choices of $`J`$ matter for $`(X^J_{jT})^{-1}X^J_{jT-t}`$. Each choice has the law of the walk. So the first half of (iii) fails with probability at most $`\sum_{t\ge M}2^{t/T+1}\rho^{t/2}\le\varepsilon(M)\le\frac1{32}`$. The second half is the same.

*Condition (ii).* Let $`y\in\Gamma`$. With probability at least $`1-\varepsilon(M)`$ we have $`|X_t|\ge\kappa t`$ for all $`t\ge M`$, and then $`(X_M|X_\infty)_e\ge\kappa M/2>R_1`$. If also $`(X_M|y)_e>R_1`$, then $`(X_\infty|y)_e\ge R_1-\delta`$. So $`P((X_M|y)_e>R_1)\le\varepsilon(M)+\alpha(R_1-\delta)\le\frac1{16}`$.

On each side of the block, (ii) and (iii) therefore fail with probability at most $`\frac2{16}+\frac1{32}<\frac14`$. So $`P(E_j)\ge2\beta\cdot\frac9{16}\ge\beta`$.

*Variance.* For $`k\ge1`$ with $`kT\ge M`$ let $`E_j^k\supseteq E_j`$ be defined like $`E_j`$ but with $`t\le kT`$ in (iii). Then $`P(E_j^k\setminus E_j)\le2\varepsilon(kT)`$. The event $`E_j^k`$ depends only on increments at times in $`(jT-kT-q,\,jT+kT+2q]`$. So $`E_i^k`$ and $`E_j^k`$ are independent if $`|i-j|\ge2k+3`$, and then the covariance of $`E_i`$ and $`E_j`$ is at most $`8\varepsilon(kT)`$ in absolute value. This decays exponentially in $`|i-j|`$. So $`\mathrm{Var}\,N_m\le K'm`$, and Chebyshev's inequality with $`E N_m\ge\beta m`$ gives the claim. ∎

## 7. Proof of Proposition 5

We may assume that $`n`$ is large. Put $`m=\lfloor n/(2T)\rfloor-1`$, so $`jT+q\le n/2`$ for $`j\le m`$, and let $`n/2\ge L`$ and $`m\ge1`$. Let $`\mathcal J`$ be the set of good $`j\le m`$.

Condition on $`\mathcal B`$, on all increments outside the blocks in $`\mathcal B`$, and on the bits $`b_i`$ with $`i\in\mathcal B\setminus\mathcal J`$. This determines $`\mathcal J`$, because good blocks are not changed by exchanges. The words $`w_1,w_2`$ have the same probability. So under this conditioning the bits $`(b_j)_{j\in\mathcal J}`$ are independent and fair. Now $`h_n(X_\infty)`$ is a function $`\Phi`$ of these bits.

Compare two bit vectors that differ only at one $`j\in\mathcal J`$. The two paths have the same $`p=X_{jT}`$ and the same $`\zeta=X_{jT+q}^{-1}X_\infty`$, and the limit points are $`pg_1\zeta`$ and $`pg_2\zeta`$. By Lemma 9 we can use Lemma 7 for both, with the same $`k=n-|p|-q`$, since $`|p|+q+L\le n`$. So

```math
\Phi(b_j=2)-\Phi(b_j=1)\ \ge\ d_G(e,g_2)-d_G(e,g_1)-2c_1\ \ge\ D-2c_1\ >\ w .
```

Hence $`\Phi`$ grows by more than $`w`$ each time a bit is raised from 1 to 2. So no two different comparable bit vectors both have $`\Phi\in[a,a+w]`$. These vectors form an antichain in $`\{1,2\}^{\mathcal J}`$. By Sperner's theorem their conditional probability is at most $`\binom{N}{\lfloor N/2\rfloor}2^{-N}\le N^{-1/2}`$ with $`N=|\mathcal J|\ge1`$. This is the argument of Erdős for the Littlewood–Offord problem. With Lemma 10,

```math
P\bigl(h_n(X_\infty)\in[a,a+w]\bigr)\le\frac{K_1}{m}+\Bigl(\frac{\beta m}{2}\Bigr)^{-1/2}\le K_wn^{-1/2}. \qquad ∎
```

## 8. Remarks

- For a free group with its standard generators (b) holds, and the harmonic measures are uniform. So the hypothesis "not virtually free" cannot be dropped.
- Pete proposed an affirmative answer to Exercise 9.20 as one step towards Benjamini's conjecture that there are no infinite expanders (his Exercise 9.18). By Corollary 2 that step fails for some groups. This says nothing about the conjecture itself.
