# Tilings of weakly compactly generated Banach spaces: proof

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

All spaces are real. A **convex body** is a closed convex set with nonempty interior. It may be unbounded. A **tiling** of a Banach space $`X`$ is a covering of $`X`$ by at least two convex bodies, the *tiles*, whose interiors are pairwise disjoint. It is a **disjoint tiling** if the tiles themselves are pairwise disjoint. A body is **rotund** if its boundary contains no segment of positive length. A Banach space is **weakly compactly generated** (WCG) if it is the closed linear span of a weakly compact set. All reflexive and all separable Banach spaces are WCG, and so is $`c_0(\Gamma)`$ for every $`\Gamma`$.

For a tiling $`\mathcal T`$ let $`S`$ be the union of the boundaries of all tiles. A point $`x\in S`$ is **regular** if some neighbourhood of $`x`$ meets only finitely many tiles, and **singular** otherwise.

**Theorem 1.** For every tiling of a WCG Banach space the regular points are dense in $`S`$.

**Corollary 2.** For every tiling of a WCG Banach space there is a dense, relatively open subset $`G`$ of $`S`$ with the following property. Every $`x\in G`$ has a neighbourhood $`W`$ that meets exactly two tiles, and $`S\cap W=L\cap W`$ for a closed hyperplane $`L`$.

**Corollary 3.** No WCG Banach space has a disjoint tiling.

**Corollary 4.** No WCG Banach space of dimension at least 2 has a tiling by rotund bodies.

**Corollary 5 (Klee).** A Chebyshev set in a Hilbert space all of whose points are isolated consists of one point.

Corollary 3 for $`\ell_2(\mathfrak c)`$ answers Problem 6.2 of De Bernardi, Russo and Somaglia and the second part of Question 3.4 of Klee. Corollary 5 is not new. Klee proved it in 1981 for all uniformly rotund Banach spaces (Remark 3.7 of the same paper) from a theorem of Vlasov. We include it because it follows quickly from Corollary 3.

**Idea.** Suppose that all points of $`S`$ in some open set are singular. We build tiles $`C_1,C_2,\dots`$ and smooth boundary points $`k_j\in\partial C_j`$ with outer normals $`\nu_j`$ that converge very fast to a point $`k_\infty`$. A tile that contains $`k_\infty`$ has an interior point $`k_\infty+u`$, and it can avoid the interior of $`C_j`$ only if $`\nu_j(u)`$ is bounded below by a positive constant, for all large $`j`$. On the other hand, the construction can be steered so that for each $`w`$ in a prescribed countable set $`D`$ we have $`\nu_j(w)\le0`$ infinitely often. Weak compactness provides a point of the closed span of $`D`$ at which all $`\nu_j`$ have the same values as at $`u`$. This is a contradiction.

## 1. Preparations

Let $`X`$ be a WCG Banach space with closed unit ball $`B`$. By the factorization theorem of Davis, Figiel, Johnson and Pełczyński there are a reflexive Banach space $`R`$ and a bounded linear operator $`T:R\to X`$ with dense range. (If $`X`$ is reflexive, take the identity of $`X`$.) Let $`B_R`$ be the closed unit ball of $`R`$ and $`K=T(B_R)`$. The set $`K`$ is convex, symmetric and weakly compact, $`T(R)=\bigcup_{n\ge1}nK`$ is dense in $`X`$, and $`mK\subset nK`$ for $`m\le n`$.

**Lemma 6 (smooth points).** Let $`C\ne X`$ be a convex body and let $`O`$ be an open set that meets $`\partial C`$. There are $`k\in\partial C\cap O`$ and $`\nu\in X^*`$ with $`\|\nu\|=1`$ and $`\nu(k)=\max_C\nu`$ such that the following holds.

- $`(\ast)`$ For all $`n\in\mathbb N`$ and $`\eta\gt0`$ there is $`\tau\in(0,1]`$ such that for every $`t\in(0,\tau]`$ there is $`r\gt0`$ with $`k+th+rB\subset C`$ for all $`h\in nK`$ with $`\nu(h)\le-\eta`$.

*Proof.* By a translation we may assume $`0\in\mathop{\mathrm{int}}C`$. Let $`f`$ be the gauge of $`C`$. It is sublinear and nonnegative, $`f\le\lambda\|\cdot\|`$ for some $`\lambda\gt0`$, $`C=\{f\le1\}`$ and $`\partial C=\{f=1\}`$. Take $`z\in\partial C\cap O`$. The function $`g(s)=f(z+Ts)`$ is convex and continuous on the reflexive space $`R`$. Reflexive spaces are Asplund spaces, so $`g`$ is Fréchet differentiable at points $`s`$ arbitrarily close to $`0`$. Choose such an $`s`$ so close to $`0`$ that $`z'=z+Ts`$ satisfies $`f(z')\gt0`$ and $`k=z'/f(z')\in O`$. Then $`k\in\partial C`$.

Let $`\varphi\in X^*`$ be a subgradient of $`f`$ at $`z'`$. Since $`f`$ is sublinear, $`\varphi(z')=f(z')`$ and $`\varphi\le f`$ on $`X`$. So $`\varphi(k)=1\ge\varphi`$ on $`C`$ and $`\varphi\ne0`$. Put $`\nu=\varphi/\|\varphi\|`$. The functional $`\varphi\circ T`$ is a subgradient of $`g`$ at $`s`$, so it is the Fréchet derivative of $`g`$ at $`s`$. Hence for each $`n`$

```math
f(z'+th)\le f(z')+t\varphi(h)+t\,\varepsilon_n(t)\qquad(h\in nK,\ t\gt0),\qquad \varepsilon_n(t)\to0\text{ as }t\to0,
```

because every $`h\in nK`$ is $`Tq`$ with $`\|q\|\le n`$. Put $`c=f(z')`$. Dividing by $`c`$ and replacing $`t`$ by $`ct`$ we get $`f(k+th)\le1+t\varphi(h)+t\,\varepsilon_n(ct)`$. If $`\nu(h)\le-\eta`$, then $`\varphi(h)\le-\eta\|\varphi\|`$. Choose $`\tau\le1`$ such that $`\varepsilon_n(ct)\le\eta\|\varphi\|/2`$ for $`0\lt t\le\tau`$. Then $`f(k+th)\le1-t\eta\|\varphi\|/2`$, and $`(\ast)`$ holds with $`r=t\eta\|\varphi\|/(2\lambda)`$. ∎

We call $`(k,\nu)`$ as in Lemma 6 a **smooth pair** of $`C`$.

**Lemma 7 (representation).** Let $`F\subset X^*`$ be a countable linear space over $`\mathbb Q`$, and let $`D\subset X`$ be such that every $`\varphi\in F`$ attains its maximum over $`K`$ at a point of $`D\cap K`$. Then for all $`n\in\mathbb N`$ and $`u\in nK`$ there is a $`y\in nK`$ in the closed linear span of $`D`$ with $`\varphi(y)=\varphi(u)`$ for all $`\varphi\in F`$.

*Proof.* Let $`Q`$ be the closed convex hull of $`D\cap K`$. It is a weakly closed subset of $`K`$, so it is weakly compact. Let $`F=\{\varphi_1,\varphi_2,\dots\}`$ and $`Q_l=\{q\in Q:\varphi_i(q)=\varphi_i(u/n)\text{ for }i\le l\}`$. We show $`Q_l\ne\emptyset`$. The set $`A=\{(\varphi_1(q),\dots,\varphi_l(q)):q\in Q\}\subset\mathbb R^l`$ is compact and convex. If it does not contain $`p=(\varphi_1(u/n),\dots,\varphi_l(u/n))`$, there is $`a\in\mathbb R^l`$ with $`a\cdot p\gt\max_{A}a\cdot(\,\cdot\,)`$. As $`A`$ is bounded, we can take $`a\in\mathbb Q^l`$. Then $`\varphi=\sum a_i\varphi_i\in F`$ satisfies $`\varphi(u/n)\gt\max_Q\varphi\ge\max_{D\cap K}\varphi=\max_K\varphi`$, which contradicts $`u/n\in K`$. So the sets $`Q_l`$ are nonempty, weakly compact and decreasing. Take $`y_0\in\bigcap_lQ_l`$ and $`y=ny_0`$. ∎

**Facts about tilings.** Let $`\mathcal T`$ be a tiling of $`X`$. A convex body is the closure of its interior. So for two different tiles $`C,C'`$ we have $`C\cap\mathop{\mathrm{int}}C'=\emptyset`$. Consequently every point outside $`S`$ is an interior point of one tile and lies in no other tile, and $`S`$ is closed.

- (1) Let $`k\in S`$ be singular, let $`W`$ be an open ball with centre $`k`$ and let $`\mathcal T_0\subset\mathcal T`$ be finite. Then $`W\cap\partial C\ne\emptyset`$ for some $`C\in\mathcal T\setminus\mathcal T_0`$.

To see this, let $`k\in\partial C'`$ with $`C'\in\mathcal T`$. Infinitely many tiles meet $`W`$. Let $`C`$ be one of them that is neither in $`\mathcal T_0`$ nor equal to $`C'`$. The set $`W\cap\mathop{\mathrm{int}}C'`$ is nonempty and disjoint from $`C`$. So the connected set $`W`$ meets $`C`$ but is not contained in $`C`$, and therefore it meets $`\partial C`$.

## 2. Proof of Theorem 1

Suppose that the theorem fails for a tiling $`\mathcal T`$ of $`X`$. Then there is an open set $`V`$ with $`S\cap V\ne\emptyset`$ such that all points of $`S\cap V`$ are singular. Tiles are different from $`X`$, since there are at least two.

**The construction.** Fix a sequence of pairs $`(a_j,b_j)\in\mathbb N^2`$ with $`a_j\le j`$ that takes every value in $`\mathbb N^2`$ infinitely often. (Take a sequence in $`\mathbb N^2`$ that takes every value infinitely often, and replace each term whose first entry exceeds its index by $`(1,1)`$.) We construct, for $`j=1,2,\dots`$,

- pairwise different tiles $`C_j`$ with smooth pairs $`(k_j,\nu_j)`$,
- open sets $`V=U_1\supset U_2\supset\cdots`$ with $`k_j\in U_j`$,
- numbers $`r_j\gt0`$ and countable $`\mathbb Q`$-linear subspaces $`D_1\subset D_2\subset\cdots`$ of $`T(R)`$, each with a fixed enumeration $`D_j=\{d_{j,1},d_{j,2},\dots\}`$, repetitions allowed.

*Start.* Some tile $`C_1`$ satisfies $`\partial C_1\cap V\ne\emptyset`$. Let $`(k_1,\nu_1)`$ be a smooth pair of $`C_1`$ with $`k_1\in V=U_1`$.

*Step $`j`$.* Let $`C_i,k_i,\nu_i,U_i`$ for $`i\le j`$ and $`r_i,D_i`$ for $`i\lt j`$ be given.

(a) *The number $`r_j`$.* As $`T(R)`$ is dense and $`\|\nu_j\|=1`$, there is $`e_j\in T(R)`$ with $`\|e_j\|\le1`$ and $`\nu_j(e_j)\lt-\tfrac34`$. There is $`m_j`$ such that $`u+\tfrac1ne_j\in m_jK`$ for all $`n\le j`$ and $`u\in nK`$. By $`(\ast)`$ for $`m_j`$ and $`\eta=\tfrac1{4j}`$ there are $`t_j\in(0,1]`$ and $`r_j\gt0`$ with

```math
k_j+t_jh+r_jB\subset C_j\qquad\text{for all }h\in m_jK\text{ with }\nu_j(h)\le-\tfrac1{4j}.\tag{2}
```

(b) *The space $`D_j`$.* Let $`F_j`$ be the $`\mathbb Q`$-linear span of $`\nu_1,\dots,\nu_j`$. It is countable, and every $`\varphi\in F_j`$ attains its maximum over the weakly compact set $`K`$. Let $`D_j\subset T(R)`$ be a countable $`\mathbb Q`$-linear space that contains $`D_{j-1}`$ (if $`j\gt1`$) and, for every $`\varphi\in F_j`$, a point of $`K`$ where $`\varphi`$ attains this maximum.

(c) *The next tile.* Put $`w_j=d_{a_j,b_j}\in D_{a_j}\subset D_j`$. Choose $`s_j\in(0,2^{-j})`$ with $`s_j\lt r_j`$ and $`k_j+s_jB\subset U_j`$, and let $`U_{j+1}`$ be the open ball with centre $`k_j`$ and radius $`s_j`$. We choose a tile $`C_{j+1}\notin\{C_1,\dots,C_j\}`$ and a smooth pair $`(k_{j+1},\nu_{j+1})`$ of $`C_{j+1}`$ with $`k_{j+1}\in U_{j+1}`$ such that

```math
\nu_j(w_j)\le0\qquad\text{or}\qquad\nu_{j+1}(w_j)\lt0.\tag{3}
```

If $`\nu_j(w_j)\le0`$, this is possible by (1) and Lemma 6, because $`k_j\in S\cap V`$ is singular. Now let $`\nu_j(w_j)\gt0`$. We have $`-w_j\in nK`$ for some $`n`$. By $`(\ast)`$ for $`C_j`$, applied to $`h=-w_j`$, there are $`t\gt0`$ with $`t\|w_j\|\lt s_j/4`$ and $`r\in(0,s_j/4)`$ with

```math
k_j-tw_j+rB\subset C_j .
```

By (1) there is a tile $`C\notin\{C_1,\dots,C_j\}`$ whose boundary meets the open ball with centre $`k_j`$ and radius $`r`$. So this ball contains a point $`y\in\mathop{\mathrm{int}}C`$. Then $`y-tw_j\in\mathop{\mathrm{int}}C_j`$, and hence $`y-tw_j\notin C`$. Let $`t^*`$ be the largest number in $`[0,t]`$ with $`z:=y-t^*w_j\in C`$. Then $`0\lt t^*\lt t`$, $`z\in\partial C`$ and $`\|z-k_j\|\lt r+t\|w_j\|\lt s_j/2`$. Let $`\delta\gt0`$ with $`y+\delta B\subset C`$. By Lemma 6 there is a smooth pair $`(k,\nu)`$ of $`C`$ with $`\|k-z\|\lt\min(\delta/2,s_j/2)`$. Then $`k\in U_{j+1}`$ and

```math
\nu(y)+\delta\le\max_C\nu=\nu(k)\le\nu(z)+\tfrac\delta2=\nu(y)-t^*\nu(w_j)+\tfrac\delta2 ,
```

so $`\nu(w_j)\lt0`$. Put $`C_{j+1}=C`$, $`k_{j+1}=k`$, $`\nu_{j+1}=\nu`$. This gives (3) and completes the construction.

**The limit point.** For $`i\gt j`$ we have $`k_i\in U_{j+1}`$, so $`\|k_i-k_j\|\lt s_j\lt2^{-j}`$. Hence $`k_j`$ converges to a point $`k_\infty`$, and $`\|k_\infty-k_j\|\le s_j\lt r_j`$ for all $`j`$. Let $`C_\infty`$ be a tile that contains $`k_\infty`$. It is equal to $`C_j`$ for at most one $`j`$.

Since $`C_\infty`$ has interior points and $`T(R)`$ is dense, there are $`u\in T(R)`$ and $`\sigma\gt0`$ with $`k_\infty+u+\sigma B\subset C_\infty`$. Choose $`n\ge1/\sigma`$ with $`u\in nK`$. We claim:

- (4) If $`j\ge n`$ and $`C_j\ne C_\infty`$, then $`\nu_j(u)\ge\frac1{2n}`$.

Suppose that $`\nu_j(u)\lt\frac1{2n}`$ for such a $`j`$. Put $`h=u+\frac1ne_j`$. Then $`h\in m_jK`$ and $`\nu_j(h)\lt\frac1{2n}-\frac3{4n}=-\frac1{4n}\le-\frac1{4j}`$. By (2) and $`\|k_\infty-k_j\|\lt r_j`$ the point $`k_\infty+t_jh`$ lies in the interior of $`C_j`$. It also lies in $`C_\infty`$, because $`k_\infty\in C_\infty`$, $`k_\infty+h\in C_\infty`$ and $`0\lt t_j\le1`$. This is impossible, since $`C_\infty\ne C_j`$.

**The contradiction.** Let $`D=\bigcup_jD_j`$ and $`F=\bigcup_jF_j`$. These are countable $`\mathbb Q`$-linear spaces, and by (b) Lemma 7 applies to them. So there is $`y`$ in the closed linear span of $`D`$ with $`\nu_j(y)=\nu_j(u)`$ for all $`j`$. The $`\mathbb Q`$-linear space $`D`$ is dense in its closed linear span. Choose $`w\in D`$ with $`\|w-y\|\le\frac1{4n}`$. By (4),

```math
\nu_j(w)\ge\nu_j(u)-\tfrac1{4n}\ge\tfrac1{4n}\gt0\qquad\text{for all }j\ge n\text{ with at most one exception.}
```

But $`w=d_{a,b}`$ for some $`a,b`$, so $`w=w_j`$ for infinitely many $`j`$. By (3) each of these $`j`$ satisfies $`\nu_j(w)\le0`$ or $`\nu_{j+1}(w)\lt0`$. Hence $`\nu_i(w)\le0`$ for infinitely many $`i`$. This contradiction proves Theorem 1. ∎

## 3. Proofs of the corollaries

**Corollary 2.** Let $`G`$ be the set of all $`x\in S`$ that have an open neighbourhood $`W`$ and a closed hyperplane $`L`$ with the stated property. It is relatively open in $`S`$. Let $`V`$ be open with $`S\cap V\ne\emptyset`$. We show $`G\cap V\ne\emptyset`$. By Theorem 1 there is an open ball $`W\subset V`$ whose centre lies in $`S`$ and which meets only finitely many tiles $`E_1,\dots,E_m`$. Let $`x\in S\cap W`$, say $`x\in\partial E_i`$. Points of $`W\setminus E_i`$ arbitrarily close to $`x`$ lie in the closed sets $`E_l`$ with $`l\ne i`$, so $`x\in E_l`$ for some $`l\ne i`$. Two different tiles $`E_i,E_l`$ are separated by a closed hyperplane, which contains $`E_i\cap E_l`$. So $`S\cap W`$ is contained in the union of finitely many closed hyperplanes.

Among all open balls $`W'\subset W`$ with centre in $`S`$ choose one for which $`S\cap W'`$ is covered by the least possible number $`q`$ of closed hyperplanes $`L_1,\dots,L_q`$. If $`q\ge2`$, then $`S\cap W'\not\subset L_1`$, and a small ball with centre in $`(S\cap W')\setminus L_1`$ that misses $`L_1`$ contradicts the choice of $`q`$. So $`q=1`$. Write $`L=L_1`$ and let $`x\in L`$ be the centre of $`W'`$.

The set $`W'\setminus L`$ is the union of two open half-balls. They are connected and disjoint from $`S`$, so each of them lies in the interior of a tile, say $`E`$ and $`E'`$. If $`E=E'`$, then $`W'\subset E`$ because $`E`$ is closed, and $`x\in\mathop{\mathrm{int}}E`$, which contradicts $`x\in S`$. So $`E\ne E'`$. Then $`L\cap W'\subset E\cap E'\subset S`$, and thus $`S\cap W'=L\cap W'`$. A tile that meets $`W'`$ has interior points in $`W'\setminus L`$, so it is $`E`$ or $`E'`$. Hence $`x\in G`$. ∎

**Corollary 3.** Let $`\mathcal T`$ be a disjoint tiling of a WCG Banach space. The set $`S`$ is not empty, because $`X`$ is connected and tiles are closed sets different from $`X`$. By Corollary 2 there are a point $`x\in S`$ and a neighbourhood $`W`$ of $`x`$ that meets exactly two tiles $`E,E'`$, with $`S\cap W=L\cap W`$. By the last paragraph of the previous proof $`x\in E\cap E'`$. This contradicts disjointness. ∎

**Corollary 4.** The set $`S`$ is not empty, as before. By Corollary 2 and its proof there is a nonempty relatively open part $`L\cap W'`$ of a hyperplane $`L`$ that lies in $`E\cap E'\subset\partial E`$ for some tiles $`E\ne E'`$. As $`\dim L\ge1`$, it contains a segment of positive length. ∎

**Corollary 5.** Let $`H`$ be a Hilbert space and let $`A\subset H`$ be a Chebyshev set, that is, every $`x\in H`$ has exactly one nearest point in $`A`$. Suppose that all points of $`A`$ are isolated in $`A`$ and that $`A`$ has at least two points. For $`a\in A`$ let $`C_a=\{x\in H:\|x-a\|\le\|x-a'\|\text{ for all }a'\in A\}`$. This is an intersection of closed half-spaces and contains the ball with centre $`a`$ and radius $`\frac12\mathop{\mathrm{dist}}(a,A\setminus\{a\})\gt0`$. So the sets $`C_a`$ are convex bodies. They cover $`H`$ and are pairwise disjoint, because nearest points exist and are unique. This contradicts Corollary 3, since $`H`$ is reflexive. ∎

## 4. Remarks

1. **The hypothesis on $`X`$ cannot be dropped.** If $`\Gamma^\omega=\Gamma`$, then $`\ell_1(\Gamma)`$ has a disjoint tiling by balls of radius 1 (Klee) and a disjoint tiling by bounded locally uniformly rotund bodies (De Bernardi and Veselý). So Theorem 1 and Corollaries 2 to 4 all fail for $`\ell_1(\mathfrak c)`$.
2. **Renormings.** Convex bodies do not depend on the choice of an equivalent norm. So no WCG Banach space has a disjoint tiling by balls in any equivalent norm.
3. **Regular points need not lie on every tile.** Theorem 1 says that $`S`$ has many regular points. It does not say that each single tile has a regular point on its boundary.
4. **Where the hypotheses are used.** Completeness gives the limit point $`k_\infty`$. The operator $`T`$ gives boundary points at which the tiles are smooth uniformly in the directions of $`K`$, and the weak compactness of $`K`$ gives Lemma 7.
