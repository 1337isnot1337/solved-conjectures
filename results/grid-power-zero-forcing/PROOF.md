# Zero forcing and maximum nullity of grid powers

Gemini, Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3202)

All graphs are finite and simple. The power $`G^k`$ joins two distinct vertices of $`G`$ when their distance in $`G`$ is at most $`k`$. The zero forcing number $`Z(G)`$ is the least number of black vertices from which every vertex becomes black under the rule *a black vertex with exactly one white neighbour turns that neighbour black*. $`\mathcal S(G)`$ is the set of real symmetric matrices, indexed by the vertices, whose entry at two distinct vertices $`x,y`$ is nonzero exactly when $`xy`$ is an edge. Diagonal entries are free. $`M(G)`$ is the largest nullity of a matrix in $`\mathcal S(G)`$.

**Theorem.** Let $`b,\ell,k\ge1`$ be integers with $`\max(b,\ell)\ge k+1`$. Then

```math
Z\big((P_b\mathbin{\square}P_\ell)^k\big)=M\big((P_b\mathbin{\square}P_\ell)^k\big)=k\min(b,\ell).
```

[Abiad, Flagg, Ghasemi Nezhad and Zeijlemaker, Conjecture 12](https://arxiv.org/pdf/2610.03892v1#page=7) state $`Z=bk`$ for all $`b\ge1`$, $`k\ge1`$ and $`\ell\ge k+1`$. The theorem proves this whenever $`b\le\ell`$. When $`b>\ell`$ the true value is $`\ell k\lt bk`$, so the printed statement holds exactly for $`b\le\ell`$.

The two factors can be exchanged, so assume from now on that $`1\le b\le\ell`$ and $`1\le k\le\ell-1`$. Write $`G=P_b\mathbin{\square}P_\ell`$ with vertices $`(i,j)`$, $`1\le i\le b`$, $`1\le j\le\ell`$. The distance between $`(i,j)`$ and $`(i',j')`$ is $`|i-i'|+|j-j'|`$. We show $`bk\le M(G^k)\le Z(G^k)\le bk`$. The last two inequalities are known, and their short proofs are included.

## Upper bounds

*The first columns force the grid* ([Proposition 11 of the source](https://arxiv.org/pdf/2610.03892v1#page=7)). We show $`Z(G^k)\le bk`$. Start with the columns $`j\le k`$ black. Suppose columns $`1,\dots,t`$ are black, where $`k\le t\lt\ell`$. A vertex $`(i',j')`$ with $`j'\ge t+1`$ has distance $`|i-i'|+j'-t+k-1`$ from $`(i,t-k+1)`$. This is at most $`k`$ only for $`(i',j')=(i,t+1)`$. So each $`(i,t-k+1)`$ forces $`(i,t+1)`$, and column $`t+1`$ becomes black.

*Nullity is at most the forcing number* ([AIM Minimum Rank – Special Graphs Work Group, 2008](https://doi.org/10.1016/j.laa.2007.10.009)). We show $`M(H)\le Z(H)`$ for every graph $`H`$. Let $`A\in\mathcal S(H)`$ and let $`x\in\ker A`$ vanish on a zero forcing set. When $`u`$ forces $`v`$, row $`u`$ of $`Ax=0`$ reads $`A_{uv}x_v=0`$, so $`x_v=0`$. Inductively $`x=0`$. Hence $`\ker A`$ embeds into the functions on the forcing set.

It remains to find a matrix in $`\mathcal S(G^k)`$ with nullity at least $`bk`$.

## A polynomial with many zeros on a product set

Put $`\theta_r=(2r-1)\pi/(2\ell)`$ and $`\lambda_r=\cos\theta_r`$ for $`1\le r\le\ell`$. These are $`\ell`$ distinct numbers. Let $`\Lambda=\{\lambda_1,\dots,\lambda_\ell\}`$ and $`\Lambda'=\{\lambda_1,\dots,\lambda_b\}`$. Let

```math
S=\{-(k-1),-(k-3),\dots,k-3,k-1\},
```

a symmetric set of $`k`$ integers of the same parity. For real $`\beta`$ and $`\varphi`$,

```math
\big(x-\cos(\beta+\varphi)\big)\big(x-\cos(\beta-\varphi)\big)=x^2-2x\cos\beta\cos\varphi+\cos^2\beta-\sin^2\varphi .
```

Pairing $`t`$ with $`-t`$ in $`S`$ therefore gives a real polynomial $`f(x,y)`$ of total degree $`k`$ with

```math
f(x,\cos\beta)=\prod_{t\in S}\Big(x-\cos\big(\beta+\tfrac{t\pi}{\ell}\big)\Big)\qquad(\beta\in\mathbb R).
```

Explicitly, $`f`$ is the product of $`x^2-2xy\cos\frac{t\pi}{\ell}+y^2-\sin^2\frac{t\pi}{\ell}`$ over the positive $`t\in S`$, times $`x-y`$ if $`k`$ is odd.

**Lemma 1.** For each $`j\in\{1,\dots,\ell\}`$, exactly $`k`$ of the numbers $`x\in\Lambda`$ satisfy $`f(x,\lambda_j)=0`$. The polynomial $`f`$ is symmetric for even $`k`$ and antisymmetric for odd $`k`$, so $`f`$ has exactly $`bk`$ zeros in $`\Lambda'\times\Lambda`$.

*Proof.* The zeros of $`f(x,\lambda_j)`$ are the numbers $`\cos(a_t\pi/(2\ell))`$ with $`a_t=2j-1+2t`$, $`t\in S`$. Each $`a_t`$ is odd. Every odd integer is congruent modulo $`4\ell`$ to $`\pm(2r-1)`$ for some $`r\in\{1,\dots,\ell\}`$, so all these zeros lie in $`\Lambda`$. Two of them, for $`t\ne t'`$, coincide only if $`a_t\equiv\pm a_{t'}\pmod{4\ell}`$.

- If $`a_t\equiv a_{t'}`$, then $`2\ell`$ divides $`t-t'`$. But $`0\lt|t-t'|\le2(k-1)\lt2\ell`$.
- If $`a_t\equiv-a_{t'}`$, then $`2\ell`$ divides $`2j-1+t+t'`$. But $`t+t'`$ is even, so this number is odd.

Hence the $`k`$ zeros are distinct. For the last claim, fix $`x=\lambda_i\in\Lambda'`$ and use $`f(\lambda_i,y)=\pm f(y,\lambda_i)`$. $`\square`$

**Lemma 2.** For every $`p\in\{0,\dots,k\}`$ the coefficient $`c_p`$ of $`x^py^{k-p}`$ in $`f`$ is nonzero.

*Proof.* Let $`\zeta=e^{i\pi/\ell}`$ and $`\omega=\zeta^2`$. The factor $`x^2-2xy\cos\frac{t\pi}\ell+y^2`$ is $`(x-\zeta^ty)(x-\zeta^{-t}y)`$. With $`a=\zeta^{-(k-1)}`$, the $`q`$-binomial theorem gives

```math
\sum_{p=0}^kc_px^p=\prod_{t\in S}(x-\zeta^t)=\prod_{m=0}^{k-1}(x-a\omega^m)=\sum_{p=0}^k(-a)^{k-p}\,\omega^{\binom{k-p}2}\left(\prod_{m=1}^{p}\frac{1-\omega^{k-p+m}}{1-\omega^m}\right)x^p .
```

The exponents $`m`$ and $`k-p+m`$ lie in $`\{1,\dots,k\}`$, and $`\omega`$ is a primitive $`\ell`$-th root of unity with $`k\lt\ell`$. So no factor vanishes. $`\square`$

For distinct reals $`x_0,\dots,x_p`$ and $`X=\{x_0,\dots,x_p\}`$ let $`[X]h`$ be the divided difference of a function $`h`$, that is, the coefficient of $`x^p`$ in the polynomial of degree at most $`p`$ that agrees with $`h`$ on $`X`$. It is linear in $`h`$. It vanishes on polynomials of degree less than $`p`$, and $`[X]x^p=1`$. Write $`[X]_x[Y]_yf`$ when $`[X]`$ acts on the variable $`x`$ and $`[Y]`$ on $`y`$.

**Lemma 3.** Let $`p,q\ge0`$ with $`p\le b-1`$ and $`1\le p+q\le k`$. For every $`X\subseteq\Lambda'`$ with $`p+1`$ elements there is $`Y\subseteq\Lambda`$ with $`q+1`$ elements such that $`[X]_x[Y]_yf\ne0`$.

*Proof.* Let $`g(y)=[X]_xf(x,y)`$. In $`f`$, the power $`y^d`$ is multiplied by a polynomial in $`x`$ of degree at most $`k-d`$. So the powers $`y^d`$ with $`d>k-p`$ disappear, and $`y^{k-p}`$ gets the coefficient $`c_p\ne0`$. Thus $`g`$ has degree exactly $`k-p`$, and $`q\le k-p\le\ell-1`$.

Suppose $`[Y]g=0`$ for all $`Y\subseteq\Lambda`$ with $`q+1`$ elements. The recursion for divided differences gives $`[Y]g=0`$ for every $`Y\subseteq\Lambda`$ with at least $`q+1`$ elements. Newton interpolation at the $`\ell`$ points of $`\Lambda`$ recovers $`g`$, because $`\deg g\le\ell-1`$, and shows $`\deg g\le q-1`$. This contradicts $`\deg g=k-p\ge q`$. $`\square`$

## Jacobi matrices with a prescribed spectrum

A *Jacobi matrix* is a real symmetric tridiagonal matrix with positive entries next to the diagonal. Let $`\mu_1,\dots,\mu_n`$ be distinct reals and $`D=\mathop{\mathrm{diag}}(\mu_1,\dots,\mu_n)`$.

**Lemma 4.** There is a real-analytic map $`u\mapsto T(u)`$ from $`\mathbb R_{>0}^n`$ onto the set of all $`n\times n`$ Jacobi matrices with spectrum $`\{\mu_1,\dots,\mu_n\}`$.

*Proof.* For $`u\in\mathbb R_{>0}^n`$ the vectors $`u,Du,\dots,D^{n-1}u`$ are linearly independent, by the Vandermonde determinant. Let $`Q(u)`$ be the orthogonal matrix whose columns $`q_1,\dots,q_n`$ come from them by the Gram–Schmidt process, and put $`T(u)=Q(u)^{\mathsf T}DQ(u)`$. This is symmetric with the required spectrum. It is real-analytic in $`u`$, because the process only divides by positive norms. The vector $`Dq_r`$ lies in the span of $`q_1,\dots,q_{r+1}`$, and its coefficient at $`q_{r+1}`$ is positive for $`r\lt n`$. So $`T(u)`$ is a Jacobi matrix.

Conversely, let $`T`$ be a Jacobi matrix with this spectrum. Write $`T=Q^{\mathsf T}DQ`$ with $`Q`$ orthogonal. The rows of $`Q`$ are eigenvectors of $`T`$. The first entry of an eigenvector of a Jacobi matrix is nonzero, since otherwise the three-term recurrence would make the whole vector zero. Changing signs of rows, we may assume that $`u=Qe_1`$ has positive entries. Because $`DQ=QT`$ and $`T`$ is a Jacobi matrix, $`Qe_{r+1}`$ is a combination of $`u,Du,\dots,D^ru`$ with a positive coefficient at $`D^ru`$. The columns of $`Q`$ are orthonormal, so they are the Gram–Schmidt vectors of this sequence. Hence $`T=T(u)`$. $`\square`$

**Lemma 5.** For every small $`\varepsilon>0`$ there is a Jacobi matrix $`T_\varepsilon`$ with spectrum $`\{\mu_1,\dots,\mu_n\}`$, all entries next to the diagonal equal to $`\varepsilon`$, and $`r`$-th diagonal entry $`\mu_r+O(\varepsilon)`$. For $`1\le i\le i'\le n`$, $`p=i'-i`$ and every integer $`a\ge0`$,

```math
(T_\varepsilon^{a})_{i,i'}=\varepsilon^{p}\,[\{\mu_i,\mu_{i+1},\dots,\mu_{i'}\}]x^a+O(\varepsilon^{p+1}).
```

For $`a\lt p`$ the entry $`(T^a)_{i,i'}`$ of every tridiagonal matrix $`T`$ is zero.

*Proof.* Let $`A(\alpha,\varepsilon)`$ be the symmetric tridiagonal matrix with diagonal $`\alpha\in\mathbb R^n`$ and all entries next to the diagonal equal to $`\varepsilon`$. At $`(\alpha,\varepsilon)=(\mu,0)`$ its eigenvalues are simple. So near this point they are smooth functions of $`(\alpha,\varepsilon)`$, and for $`\varepsilon=0`$ they are $`\alpha_1,\dots,\alpha_n`$. Their Jacobian in $`\alpha`$ at $`(\mu,0)`$ is the identity. The implicit function theorem gives a smooth curve $`\alpha(\varepsilon)`$ with $`\alpha(0)=\mu`$ along which the eigenvalues stay $`\mu_1,\dots,\mu_n`$. Put $`T_\varepsilon=A(\alpha(\varepsilon),\varepsilon)`$.

The entry $`(T_\varepsilon^a)_{i,i'}`$ is a sum over walks of length $`a`$ from $`i`$ to $`i'`$ whose steps change the index by at most one. Each step that changes the index contributes a factor $`\varepsilon`$. Every walk has at least $`p`$ such steps. So there are no walks when $`a\lt p`$, for any tridiagonal matrix, and walks with more than $`p`$ such steps contribute $`O(\varepsilon^{p+1})`$. Walks with exactly $`p`$ of them move monotonically from $`i`$ to $`i'`$ and stay in place $`a-p`$ times. Their total is $`\varepsilon^p`$ times the complete homogeneous symmetric polynomial $`H_{a-p}`$ in the diagonal entries at positions $`i,\dots,i'`$. This is $`\varepsilon^pH_{a-p}(\mu_i,\dots,\mu_{i'})+O(\varepsilon^{p+1})`$. The divided difference of $`x^a`$ at $`\mu_i,\dots,\mu_{i'}`$ equals $`H_{a-p}(\mu_i,\dots,\mu_{i'})`$ by a standard identity. $`\square`$

The order of $`\mu_1,\dots,\mu_n`$ in Lemma 5 is arbitrary. This will let us place any chosen eigenvalues at consecutive positions.

## The lower bound

Let $`u\mapsto T'(u)`$ and $`v\mapsto T(v)`$ be the maps of Lemma 4 for the spectra $`\Lambda'`$ and $`\Lambda`$. On the connected open set $`\Omega=\mathbb R_{>0}^b\times\mathbb R_{>0}^\ell`$ define

```math
F(u,v)=f\big(T'(u)\otimes I_\ell,\;I_b\otimes T(v)\big),
```

a real symmetric matrix indexed by the vertices of $`G`$. The two arguments commute, so $`F(u,v)`$ has the eigenvalues $`f(\lambda,\lambda')`$ with $`\lambda\in\Lambda'`$ and $`\lambda'\in\Lambda`$. By Lemma 1 its nullity is $`bk`$ for all $`(u,v)\in\Omega`$.

If $`f=\sum c_{a,c}x^ay^c`$, then the entry of $`F(u,v)`$ at $`(i,j)`$ and $`(i',j')`$ is

```math
\sum_{a+c\le k}c_{a,c}\,(T'(u)^a)_{i,i'}\,(T(v)^c)_{j,j'} .
```

Let $`p=|i-i'|`$ and $`q=|j-j'|`$.

*Non-edges.* If $`p+q>k`$, then $`a\lt p`$ or $`c\lt q`$ in every summand, so the entry is identically zero.

*Edges.* Let $`1\le p+q\le k`$. We show that the entry is not identically zero on $`\Omega`$. By symmetry of $`T'(u)`$ and $`T(v)`$ we may assume $`i\le i'`$ and $`j\le j'`$. Choose any $`X\subseteq\Lambda'`$ with $`p+1`$ elements and then $`Y\subseteq\Lambda`$ as in Lemma 3. Order $`\Lambda'`$ so that $`X`$ occupies the positions $`i,\dots,i'`$, and order $`\Lambda`$ so that $`Y`$ occupies the positions $`j,\dots,j'`$. Let $`T'_\varepsilon`$ and $`T_\varepsilon`$ be the matrices of Lemma 5 for these orders. By Lemma 4 they are $`T'(u)`$ and $`T(v)`$ for some $`(u,v)\in\Omega`$ depending on $`\varepsilon`$. By Lemma 5 the entry of $`F(u,v)`$ is

```math
\varepsilon^{p+q}\,[X]_x[Y]_yf+O(\varepsilon^{p+q+1}),
```

which is nonzero for small $`\varepsilon>0`$.

So the entries of $`F`$ at the edges of $`G^k`$ are finitely many real-analytic functions on the connected open set $`\Omega`$, none of them identically zero. Their product is not identically zero either. At a point $`(u,v)`$ where the product is nonzero, $`F(u,v)\in\mathcal S(G^k)`$. Therefore $`M(G^k)\ge bk`$, which completes the proof. $`\blacksquare`$

## Remarks

**Minimum rank.** For $`b\le\ell`$ and $`k\le\ell-1`$ the least rank of a matrix in $`\mathcal S\big((P_b\mathbin{\square}P_\ell)^k\big)`$ is $`b(\ell-k)`$.

**The range of $`k`$ is best possible.** Let $`\max(b,\ell)\le k`$ and $`b\ell\ge2`$. A connected graph with $`N\ge2`$ vertices has $`Z\le N-1`$. So $`Z\big((P_b\mathbin{\square}P_\ell)^k\big)\le b\ell-1\lt k\min(b,\ell)`$.

**Why two variables.** A simpler attempt uses $`h(T'\otimes I_\ell+I_b\otimes T)`$ for one polynomial $`h`$ of degree $`k`$, where $`T'`$ and $`T`$ are Jacobi matrices with any spectra $`\Lambda'`$ and $`\Lambda`$ of sizes $`b`$ and $`\ell`$. Each root of $`h`$ contributes at most $`b`$ to the nullity. So nullity $`bk`$ needs $`k`$ distinct roots $`c`$ with $`c-\Lambda'\subseteq\Lambda`$. The union of these $`k`$ translates has at least $`b+k-1`$ elements, which forces $`k\le\ell-b+1`$. The polynomial $`f`$ has no such restriction.
