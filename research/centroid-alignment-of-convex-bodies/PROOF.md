# Aligning convex bodies at their centroids: proofs

These proofs answer Questions 19–22 of Feldman's paper [F] and the question at the end of its Remark 17.

Throughout, $`n\ge2`$. A convex body is a compact convex set with nonempty interior in $`\mathbb R^n`$, and $`c(K)`$ is the centroid of $`K`$. For a vector $`v`$, let $`h_K(v)=\max_{z\in K}z\cdot v`$ and $`w_K(v)=h_K(v)+h_K(-v)`$. Put

```math
\kappa=\Bigl(\frac2{n+1}\Bigr)^n .
```

For a finite family $`\mathcal C=(C_1,\dots,C_m)`$ of convex bodies, let $`\mathrm{Max}(\mathcal C)`$ be the largest volume of $`\bigcap_i(C_i-v_i)`$ over all $`v_1,\dots,v_m\in\mathbb R^n`$. The maximum exists. Let $`\mathrm{Lazy}(\mathcal C)`$ be the volume of $`\bigcap_i(C_i-c(C_i))`$. The efficiency of $`\mathcal C`$ is $`\mathrm{Lazy}(\mathcal C)/\mathrm{Max}(\mathcal C)`$. Theorem 1 of [F] says that the efficiency is always greater than $`\kappa`$ and that $`\kappa`$ is the infimum over all finite families. Let $`c_{n,m}`$ be the infimum over families of exactly $`m`$ bodies.

## 1. Results

**Theorem A (Question 19).** $`c_{n,m}=\kappa`$ if and only if $`m\ge n`$. In particular two bodies do not suffice in any dimension $`n\ge3`$. Moreover, for all integers $`a_1,\dots,a_m\ge0`$ with sum $`n`$,

```math
\Bigl(\frac{n+1}{mn+1}\Bigr)^n\le c_{n,m}\le\prod_{i=1}^m\Bigl(\frac{a_i+1}{n+1}\Bigr)^{a_i}.
```

A selector $`p`$ assigns to each convex body $`K`$ a point $`p(K)`$ such that $`p(gK)=g\,p(K)`$ for every orientation-preserving isometry $`g`$ of $`\mathbb R^n`$. Its worst case is the infimum, over all finite families, of $`\mathrm{vol}\bigl(\bigcap_i(C_i-p(C_i))\bigr)/\mathrm{Max}(\mathcal C)`$.

**Theorem B (Question 20).** The worst case of every selector is at most $`\kappa`$. So the centroid is a selector with the best possible worst case. The worst case of the Steiner point is at most $`2^{1-n(n+1)/2}`$, which is less than $`\kappa`$.

**Theorem C (Question 21).** Let $`0\lt\varepsilon\le1`$ and let $`\mathcal C`$ have efficiency at most $`(1+\varepsilon)\kappa`$. Translate the bodies so that $`I=\bigcap_iC_i`$ has the largest possible volume and centroid $`0`$. Put $`J=\frac1{n+1}(I-I)`$ and $`L=\bigcap_i(C_i-c(C_i))`$.

1. There is $`x`$ such that the symmetric difference of $`I`$ and $`x-I`$ has volume at most $`\beta_n\sqrt\varepsilon\,\mathrm{vol}(I)`$, where $`\beta_n`$ depends only on $`n`$.
2. $`J\subseteq L`$ and $`\mathrm{vol}(L\setminus J)\le\varepsilon\,\mathrm{vol}(J)`$.
3. Let $`0\lt\eta\le1`$. The boundary points $`x`$ of $`J`$ that fail the following condition span, together with $`0`$, a subset of $`J`$ of volume at most $`\frac{\varepsilon}{n\eta}\mathrm{vol}(J)`$. The condition is that some body $`K=C_i`$ and some unit vector $`v`$ satisfy
   - $`h_J(v)\le(1+\eta)\,x\cdot v`$, so $`v`$ is almost a normal vector of $`J`$ at $`x`$;
   - $`w_I(v)\le w_K(v)\le(1+\eta)w_I(v)`$, so $`I`$ almost spans $`K`$ in the direction $`v`$;
   - $`K`$ is almost a cone in the direction $`v`$: there is a point $`a\in K`$ with $`a\cdot v=-h_K(-v)`$ such that all but the fraction $`\sqrt{\eta/n}`$ of the volume of $`K`$ lies on segments from $`a`$ to points $`y\in K`$ with $`h_K(v)-y\cdot v\le\sqrt{\eta/n}\;w_K(v)`$.

With $`\eta=\sqrt\varepsilon`$ all errors in Theorem C tend to zero like powers of $`\varepsilon`$.

**Theorem D (Question 22).** Let $`f_1,\dots,f_m:\mathbb R^n\to[0,\infty)`$ be log-concave with finite positive integrals and barycentres $`b_1,\dots,b_m`$. Then

```math
\int\prod_{i=1}^mf_i(x+b_i)\,dx\;\ge\;e^{-n(m-1)}\,\sup_{v_1,\dots,v_m}\int\prod_{i=1}^mf_i(x-v_i)\,dx .
```

The constant $`e^{-n(m-1)}`$ is the largest possible one for each $`m`$ and $`n`$, and for $`m\ge2`$ equality never holds. In particular no positive constant works for all $`m`$.

For convex bodies $`A\subseteq B`$, Feldman says that $`A`$ sits offcenter in $`B`$ if $`(n+1)c(B)-n\,c(A)\in B`$. The offcenter core of $`A`$ is the intersection of the sets $`B-c(B)+c(A)`$ over all convex bodies $`B\supseteq A`$ in which $`A`$ sits offcenter. He shows that it contains the copy of $`A`$ scaled by $`\frac n{n+1}`$ about $`c(A)`$, and asks whether the two are always equal.

**Theorem E (Remark 17).** Let $`A`$ be a convex body with centroid $`c`$ and put $`A_0=A-c`$. The offcenter core of $`A`$ is

```math
c+\frac1{n+1}\,\mathrm{conv}\bigl(nA_0\cup(A_0-A_0)\bigr).
```

It equals $`c+\frac n{n+1}A_0`$ if and only if $`-A_0\subseteq(n-1)A_0`$. This fails for every simplex, and in the plane it holds only for centrally symmetric $`A`$. The constant $`\bigl(\frac n{n+1}\bigr)^n`$ in Theorem 15 of [F] is sharp for every $`n\ge2`$.

## 2. Cones

**Lemma 1.** Let $`K`$ be a convex body and $`v`$ a unit vector. For $`z\in K`$ put $`s(z)=(h_K(v)-z\cdot v)/w_K(v)\in[0,1]`$. Let $`a\in K`$ be a point with $`s(a)=1`$. For $`z\in K\setminus\{a\}`$ let $`t(z)`$ be the value of $`s`$ at the last point of $`K`$ on the ray from $`a`$ through $`z`$. Write $`\bar s`$ and $`\bar t`$ for the means of $`s`$ and $`t`$ over $`K`$. Then

```math
\bar s=\frac{1+n\,\bar t}{n+1}.
```

In particular $`\bar s\ge\frac1{n+1}`$, and equality holds only if $`K=\mathrm{conv}(\{a\}\cup F)`$ with $`F=\{z\in K:s(z)=0\}`$. If $`\bar s\le\frac{1+\eta}{n+1}`$, then for each $`\tau\gt0`$ the set $`\{z\in K:t(z)\gt\tau\}`$ has volume at most $`\frac{\eta}{n\tau}\mathrm{vol}(K)`$.

*Proof.* Use polar coordinates around $`a`$. In the direction $`\omega`$ let $`r(\omega)`$ be the length of the segment in $`K`$. On this segment $`t`$ is constant, and $`s=1-(1-t)\,r/r(\omega)`$ at distance $`r`$ from $`a`$. With respect to $`r^{n-1}dr`$ on $`[0,r(\omega)]`$ the mean of $`r/r(\omega)`$ is $`\frac n{n+1}`$. So the mean of $`s`$ on the segment is $`1-(1-t)\frac n{n+1}=\frac{1+nt}{n+1}`$. Averaging over $`\omega`$ with the weight $`r(\omega)^n`$ gives the identity.

If $`\bar t=0`$, then almost every point of $`K`$ lies on a segment from $`a`$ to a point of $`F`$. So the closed set $`\mathrm{conv}(\{a\}\cup F)\subseteq K`$ has full volume and equals $`K`$. The last statement is Markov's inequality for $`t`$, because $`\bar t\le\eta/n`$. $`\square`$

Since $`h_{K-c(K)}(v)=w_K(v)\,\bar s`$, Lemma 1 contains the Minkowski–Radon inequality

```math
h_{K-c(K)}(v)\ge\frac{w_K(v)}{n+1}.\tag{1}
```

If $`I\subseteq K`$ is a convex body, then $`w_K\ge w_I=h_{I-I}`$. So (1) gives

```math
K-c(K)\supseteq\frac1{n+1}(I-I).\tag{2}
```

By the Brunn–Minkowski inequality the right side has volume at least $`\kappa\,\mathrm{vol}(I)`$. This is how [F] obtains the bound $`\kappa`$.

**Lemma 2.** Let $`K_k`$ be convex bodies and $`v_k,v_k'`$ unit vectors. Let $`s_k,s_k'`$ be the functions of Lemma 1 for $`(K_k,v_k)`$ and $`(K_k,v'_k)`$, and suppose that their means over $`K_k`$ tend to $`\frac1{n+1}`$. Then, after passing to a subsequence, $`\max_{K_k}|s_k-s_k'|\to0`$ or $`\limsup_k\max_{K_k}(s_k+s_k')\le1`$.

*Proof.* Volume means are invariant under affine maps. By John's theorem there are affine maps $`T_k`$ such that $`T_kK_k`$ contains the unit ball $`\mathbb B`$ and lies in $`n\mathbb B`$. Pass to a subsequence with $`T_kK_k\to\hat K`$. The affine functions $`s_k\circ T_k^{-1}`$ take values in $`[0,1]`$ on $`\mathbb B`$, so a further subsequence converges, uniformly on bounded sets, to an affine function $`\hat s`$. Its range on $`\hat K`$ is $`[0,1]`$ and its mean is $`\frac1{n+1}`$. Define $`\hat s'`$ in the same way. By Lemma 1, $`\hat K=\mathrm{conv}(\{a\}\cup F)=\mathrm{conv}(\{a'\}\cup F')`$, where $`\hat s(a)=1`$, $`\hat s=0`$ on $`F`$, and similarly for $`a',F',\hat s'`$. So $`a`$ is the only point of $`\hat K`$ with $`\hat s=1`$, and every extreme point of $`\hat K`$ other than $`a`$ lies in $`F`$. The same holds for $`a'`$ and $`F'`$.

Let $`a\ne a'`$. Both are extreme points, so $`a'\in F`$ and $`a\in F'`$. Hence $`\hat s+\hat s'=1`$ at $`a`$ and at $`a'`$. All other extreme points lie in $`F\cap F'`$, where the sum is $`0`$. So $`\hat s+\hat s'\le1`$ on $`\hat K`$.

Let $`a=a'`$. Then $`F`$ and $`F'`$ are both the convex hull of the extreme points other than $`a`$. So $`\hat s=\hat s'`$ at all extreme points, and therefore on $`\hat K`$. The uniform convergence gives the claim. $`\square`$

## 3. The number of bodies: proof of Theorem A

**Upper bound.** Let $`a_1+\dots+a_m=n`$ with integers $`a_i\ge0`$. Split the coordinates $`1,\dots,n`$ into blocks $`A_1,\dots,A_m`$ with $`|A_i|=a_i`$. For $`M\ge2n`$ let

```math
K_i=\Bigl\{x:\ x_l\ge0\ (l\notin A_i),\quad \mu_i(x):=\frac1M\sum_{l\notin A_i}x_l\le1,\quad |x_l|\le1-\mu_i(x)\ (l\in A_i)\Bigr\}.
```

This is a convex body. The fibre over given coordinates outside $`A_i`$ has volume $`(2-2\mu_i)^{a_i}`$. Under the uniform distribution on $`K_i`$ the variable $`\mu_i`$ therefore has a density proportional to $`\mu^{n-a_i-1}(1-\mu)^{a_i}`$ if $`a_i\lt n`$, and $`\mu_i=0`$ if $`a_i=n`$. In both cases $`1-\mu_i`$ has the mean $`t_i=\frac{a_i+1}{n+1}`$. By symmetry the centroid of $`K_i`$ has the coordinates $`0`$ in the block $`A_i`$.

The box given by $`|x_l|\le1-\frac{2n}M`$ for $`l\in A_i`$ and $`0\le x_l\le2-\frac{4n}M`$ for $`l\notin A_i`$ lies in $`K_i`$. So all $`K_i`$ contain translates of one cube with side $`2-\frac{4n}M`$, and $`\mathrm{Max}\ge(2-\frac{4n}M)^n`$.

Let $`z\in\bigcap_i(K_i-c(K_i))`$ and $`Z=\max_l|z_l|`$. For $`l\in A_i`$ we get $`|z_l|\le1-\mu_i(z+c(K_i))=t_i-\frac1M\sum_{j\notin A_i}z_j\le t_i+\frac{nZ}M`$. Every $`l`$ lies in some block, so $`Z\le1+\frac Z2`$ and $`Z\le2`$. Hence $`|z_l|\le t_i+\frac{2n}M`$ for $`l\in A_i`$, and $`\mathrm{Lazy}\le\prod_i(2t_i+\frac{4n}M)^{a_i}`$. Letting $`M\to\infty`$ gives $`c_{n,m}\le\prod_it_i^{a_i}`$.

For $`m\ge n`$ choose $`n`$ of the $`a_i`$ equal to $`1`$ and the others equal to $`0`$. This gives $`c_{n,m}\le\kappa`$, and $`c_{n,m}\ge\kappa`$ by [F, Theorem 1].

**The explicit lower bound.** The volume of $`\bigcap_i(C_i-u_i)`$ is, up to a fixed factor, the volume of the section of $`C_1\times\dots\times C_m\subset\mathbb R^{mn}`$ by the $`n`$-dimensional plane $`\{(x+u_1,\dots,x+u_m):x\in\mathbb R^n\}`$. The centroid of the product is $`(c(C_1),\dots,c(C_m))`$. Fradelizi's theorem [Fr] says that a $`k`$-dimensional section through the centroid of a convex body in $`\mathbb R^N`$ has at least $`\bigl(\frac{k+1}{N+1}\bigr)^k`$ times the volume of any parallel section. With $`k=n`$ and $`N=mn`$ this is the lower bound. For $`m=2`$ and $`n\ge3`$ it already exceeds $`\kappa`$, because $`(n+1)^2\gt2(2n+1)`$. For larger $`m\lt n`$ the following argument is needed.

**Fewer than $`n`$ bodies.** Let $`m\lt n`$ and suppose that families $`\mathcal C^k=(C_1^k,\dots,C_m^k)`$ have efficiencies tending to $`\kappa`$. Translate the bodies so that $`I_k=\bigcap_iC_i^k`$ has the volume $`\mathrm{Max}(\mathcal C^k)`$ and the centroid $`0`$. Applying one invertible linear map to all bodies of a family does not change its efficiency. So we may assume that

```math
\tfrac2{n+1}\mathbb B\subseteq I_k\subseteq2n\,\mathbb B .
```

Indeed, John's theorem gives a point $`x`$ and an ellipsoid, which we may take to be $`\mathbb B`$, with $`x+\mathbb B\subseteq I_k\subseteq x+n\mathbb B`$. By (1), $`-I_k\subseteq nI_k`$. So $`I_k`$ contains $`\frac1{n+1}(x+\mathbb B)+\frac n{n+1}\bigl(-\frac1n(x+\mathbb B)\bigr)=\frac2{n+1}\mathbb B`$. Also $`I_k\subseteq I_k-I_k\subseteq2n\mathbb B`$ because $`0\in I_k`$.

Pass to a subsequence with $`I_k\to I`$. Put $`J_k=\frac1{n+1}(I_k-I_k)`$, $`J=\frac1{n+1}(I-I)`$ and $`L_k=\bigcap_i(C_i^k-c(C_i^k))`$. By (2), $`J_k\subseteq L_k`$. Hence

```math
\kappa\,\mathrm{vol}(I)\le\mathrm{vol}(J)=\lim\mathrm{vol}(J_k)\le\lim\mathrm{vol}(L_k)=\kappa\,\mathrm{vol}(I).
```

Equality in the Brunn–Minkowski inequality shows that $`I`$ and $`-I`$ are homothetic. They have the same volume and the same centroid $`0`$, so $`I=-I`$ and $`J=\frac2{n+1}I`$. Moreover $`\mathrm{vol}(L_k\setminus J_k)\to0`$. A point of $`L_k`$ at distance at least $`\delta`$ from $`J_k`$ would add to $`J_k`$ a volume bounded below in terms of $`\delta`$ and $`n`$. So $`L_k\to J`$.

A convex body is the intersection of its supporting half-spaces at regular boundary points [S, Theorem 2.2.6], and these are the boundary points with only one unit normal vector. The normal vectors at regular points of $`J`$ therefore span $`\mathbb R^n`$, since $`J`$ is bounded. Choose regular boundary points $`x^1,\dots,x^n`$ of $`J`$ with linearly independent unit normals $`u^1,\dots,u^n`$.

For every $`k`$ and $`q\le n`$ let $`\rho_{k,q}x^q`$ be the boundary point of $`L_k`$ on the ray through $`x^q`$. It lies on the boundary of $`C_i^k-c(C_i^k)`$ for some $`i`$. Since $`m\lt n`$, two different $`q`$ have the same $`i`$. Pass to a subsequence for which these two indices and $`i`$ do not depend on $`k`$. Write $`x,x'`$ for the two points, $`u,u'`$ for their normals and $`K_k=C_i^k\supseteq I_k`$. Let $`v_k`$ be a unit normal vector of $`K_k-c(K_k)`$ at $`\rho_kx`$, and $`v'_k`$ one at $`\rho'_kx'`$. Here $`\rho_k,\rho'_k\to1`$ because $`L_k\to J`$.

The vector $`v_k`$ is also a normal vector of $`L_k`$ at $`\rho_kx`$. Every limit point of $`(v_k)`$ is a normal vector of $`J`$ at $`x`$, so $`v_k\to u`$. Consequently

```math
\frac{w_{I_k}(v_k)}{n+1}\le\frac{w_{K_k}(v_k)}{n+1}\le h_{K_k-c(K_k)}(v_k)=\rho_kx\cdot v_k\longrightarrow x\cdot u=h_J(u)=\frac{w_I(u)}{n+1}.
```

The left side has the same limit. So $`w_{K_k}(v_k)\to w_I(u)`$, and the mean over $`K_k`$ of the function $`s_k`$ of Lemma 1 for $`(K_k,v_k)`$ tends to $`\frac1{n+1}`$. Since $`I_k\subseteq K_k`$ and the widths of $`I_k`$ and $`K_k`$ in the direction $`v_k`$ have the same limit, also $`h_{K_k}(v_k)\to h_I(u)`$. Because $`w_I(u)=2h_I(u)`$, uniformly on bounded sets

```math
s_k(z)\longrightarrow\frac12-\frac{z\cdot u}{2h_I(u)}.
```

The same holds for $`s'_k`$, $`v'_k`$ and $`u'`$. Apply Lemma 2 and restrict its conclusion to $`I_k\subseteq K_k`$. In the limit one of two statements holds for all $`z\in I`$:

```math
\frac{z\cdot u}{h_I(u)}=\frac{z\cdot u'}{h_I(u')}\qquad\text{or}\qquad \frac{z\cdot u}{h_I(u)}+\frac{z\cdot u'}{h_I(u')}\ge0 .
```

Since $`I=-I`$, equality holds in the second case. Both cases contradict the linear independence of $`u`$ and $`u'`$. This proves Theorem A. $`\square`$

## 4. Selectors: proof of Theorem B

For integers $`R=\{R_1\lt\dots\lt R_n\}\subset\mathbb N`$ and $`T\gt1`$ put $`r_k=T^{R_k}`$ and

```math
K_R=\mathrm{conv}(0,r_1e_1,\dots,r_ne_n),\qquad \lambda_k(x)=\frac{x_k}{r_k}\ (1\le k\le n),\qquad \lambda_0(x)=1-\sum_{k=1}^n\frac{x_k}{r_k}.
```

So $`\lambda_0,\dots,\lambda_n`$ are the barycentric coordinates of $`K_R`$.

**Proposition 3.** Let $`p`$ be a selector, $`0\lt\varepsilon\le\frac1{4n}`$ and $`T\ge1/\varepsilon`$. Let $`S\subseteq\mathbb N`$ be infinite and let $`\lambda^*_0,\dots,\lambda^*_n\ge0`$ have sum $`1`$. Suppose that $`|\lambda_k(p(K_R))-\lambda_k^*|\le\varepsilon`$ for all $`k`$ and all $`n`$-element sets $`R\subset S`$. Then for each $`j\in\{0,\dots,n\}`$ some family of $`2n`$ convex bodies satisfies

```math
\frac{\mathrm{vol}\bigl(\bigcap_i(C_i-p(C_i))\bigr)}{\mathrm{Max}(\mathcal C)}\le(1-n\varepsilon)^{-n}\prod_{k\ne j}\bigl(2\lambda_k^*+(4n+2)\varepsilon\bigr).
```

*Proof.* Let $`k_1\gt k_2\gt\dots\gt k_n`$ be the elements of $`\{0,\dots,n\}\setminus\{j\}`$ and put $`m_i=\max(k_i,1)`$. There are $`i-1`$ larger elements than $`k_i`$, so $`k_i\le n-i+1`$ and $`1\le m_i\le n-i+1`$.

*The scales.* Choose blocks $`D_n\lt D_{n-1}\lt\dots\lt D_1\lt U`$ of elements of $`S`$, where each element of a block is smaller than each element of the next one, $`|D_i|=n-i+1`$ and $`|U|=n-1`$. Let $`R^i`$ consist of $`D_i`$ and $`i-1`$ elements of $`U`$. Let $`\sigma_i`$ be the $`m_i`$-th smallest element of $`D_i`$, which is also the $`m_i`$-th smallest element of $`R^i`$. Put $`s_i=T^{\sigma_i}`$.

*The bodies.* For each $`i`$ choose a bijection $`\beta_i`$ of $`\{1,\dots,n\}`$ with $`\beta_i(i)=m_i`$ that maps the $`i-1`$ indices $`l\lt i`$ to the positions of the elements of $`U`$ in $`R^i`$ and the $`n-i`$ indices $`l\gt i`$ to the other positions of elements of $`D_i`$. For $`l\ne i`$ the element of $`R^i`$ at position $`\beta_i(l)`$ is then larger than $`\sigma_l`$. Hence, with $`r_1,\dots,r_n`$ belonging to $`R^i`$,

```math
r_{m_i}=s_i,\qquad \frac{s_l}{r_{\beta_i(l)}}\le\frac1T\le\varepsilon\quad(l\ne i).\tag{3}
```

For each $`i`$ and each sign $`\tau=\pm1`$ let $`g_{i,\tau}`$ be a rotation with $`g_{i,\tau}e_{\beta_i(l)}=\pm e_l`$ for all $`l`$. The sign for $`l=i`$ is chosen below, and since $`n\ge2`$ another sign can be used to make the determinant $`1`$. Let $`C_{i,\tau}=g_{i,\tau}K_{R^i}`$. These are the $`2n`$ bodies. Use the coordinates $`y_l=x_l/s_l`$ on $`\mathbb R^n`$. By (3) the linear part of $`\lambda_{k_i}\circ g_{i,\tau}^{-1}`$ is $`\pm y_i`$ if $`k_i\ge1`$, and it is $`\pm y_i`$ plus a combination of the $`y_l`$, $`l\ne i`$, with coefficients of absolute value at most $`\varepsilon`$ if $`k_i=0`$. Choose the sign for $`l=i`$ so that this linear part is

```math
-\tau y_i+\sum_{l\ne i}\varepsilon_ly_l,\qquad|\varepsilon_l|\le\varepsilon.\tag{4}
```

*The best intersection.* The simplex $`K_{R^i}`$ contains the box $`0\le x_{m_i}\le(1-n\varepsilon)s_i`$, $`0\le x_{\beta_i(l)}\le s_l`$ for $`l\ne i`$, because there $`\sum_k x_k/r_k\le1-n\varepsilon+(n-1)\varepsilon\le1`$. So every $`C_{i,\tau}`$ contains a translate of the box with the side lengths $`(1-n\varepsilon)s_l`$ parallel to $`e_l`$, and $`\mathrm{Max}(\mathcal C)\ge(1-n\varepsilon)^n\prod_ls_l`$.

*The selected intersection.* Let $`x\in\bigcap_{i,\tau}(C_{i,\tau}-p(C_{i,\tau}))`$ and $`Y=\max_l|y_l|`$. Here $`p(C_{i,\tau})=g_{i,\tau}\,p(K_{R^i})`$. The point $`x+p(C_{i,\tau})`$ lies in $`C_{i,\tau}`$, so $`\lambda_{k_i}\circ g_{i,\tau}^{-1}`$ is not negative there. By (4) and the assumption on $`p`$,

```math
\tau y_i\le\lambda_{k_i}^*+\varepsilon+n\varepsilon Y\qquad(\tau=\pm1,\ 1\le i\le n).
```

Hence $`Y\le1+\varepsilon+n\varepsilon Y`$, and $`Y\le2`$ because $`n\varepsilon\le\frac14`$ and $`\varepsilon\le\frac18`$. So $`|y_i|\le\lambda^*_{k_i}+(2n+1)\varepsilon`$. The volume of the intersection is therefore at most $`\prod_is_i\bigl(2\lambda^*_{k_i}+(4n+2)\varepsilon\bigr)`$. The indices $`k_1,\dots,k_n`$ are all indices except $`j`$. $`\square`$

**Every selector.** Let $`p`$ be a selector. Suppose first that $`p(K)\notin K`$ for some convex body $`K`$. A ball $`\rho\mathbb B`$ is invariant under all rotations about $`0`$, so $`p(\rho\mathbb B)=0`$. For small $`\rho`$ the sets $`K-p(K)`$ and $`\rho\mathbb B`$ are disjoint, while some translates of $`K`$ and $`\rho\mathbb B`$ meet in a set of positive volume. So the worst case of $`p`$ is $`0`$.

Suppose now that $`p(K)\in K`$ for all $`K`$. Let $`0\lt\varepsilon\le\frac1{4n}`$ and $`T=1/\varepsilon`$. The points $`\bigl(\lambda_0,\dots,\lambda_n\bigr)(p(K_R))`$ lie in the simplex $`\{\lambda_k\ge0,\ \sum\lambda_k=1\}`$. Cut this simplex into finitely many pieces such that two points of one piece differ by at most $`\varepsilon`$ in every coordinate. This colours the $`n`$-element subsets $`R`$ of $`\mathbb N`$ with finitely many colours. By Ramsey's theorem there is an infinite set $`S\subseteq\mathbb N`$ all of whose $`n`$-element subsets have the same colour. Let $`\lambda^*`$ be a point of the corresponding piece. The assumptions of Proposition 3 hold.

By the inequality of arithmetic and geometric means,

```math
\prod_{j=0}^n\ \prod_{k\ne j}\lambda_k^*=\Bigl(\prod_{k=0}^n\lambda_k^*\Bigr)^n\le(n+1)^{-n(n+1)} .
```

So $`\prod_{k\ne j}2\lambda^*_k\le\kappa`$ for some $`j`$. Use this $`j`$ in Proposition 3. All factors are at most $`2+(4n+2)\varepsilon`$, so the bound is at most $`\kappa+\alpha_n\varepsilon`$ with a constant $`\alpha_n`$ that depends only on $`n`$. As $`\varepsilon\to0`$, the worst case of $`p`$ is at most $`\kappa`$. The centroid has the worst case $`\kappa`$ by [F, Theorem 1].

**The Steiner point.** For a polytope $`P`$ the Steiner point is the sum of $`\psi(x)x`$ over the vertices $`x`$, where $`\psi(x)`$ is the probability that $`x`$ maximises $`u\cdot x`$ over $`P`$ for a random unit vector $`u`$ [S, Section 5.4]. For $`P=K_R`$ the values of $`u\cdot x`$ at the vertices are $`0,r_1u_1,\dots,r_nu_n`$. Let $`k`$ be the largest index with $`u_k\gt0`$. If $`u_k\gt1/T`$, then $`r_ku_k\gt r_k/T\ge r_j\ge r_ju_j`$ for all $`j\lt k`$, so $`r_ke_k`$ is the maximising vertex. If all $`u_k`$ are negative, then it is $`0`$. So the barycentric coordinates of the Steiner point of $`K_R`$ tend to

```math
\lambda^*=(2^{-n},2^{-n},2^{-n+1},\dots,2^{-2},2^{-1})
```

as $`T\to\infty`$, uniformly in $`R`$. Proposition 3 applies with $`S=\mathbb N`$, arbitrary $`\varepsilon`$ and large $`T`$. With $`j=n`$ it shows that the worst case is at most

```math
\prod_{k=0}^{n-1}2\lambda_k^*=2^n\cdot2^{-n}\cdot2^{-(2+3+\dots+n)}=2^{1-n(n+1)/2}.
```

This is less than $`\kappa`$. Equivalently, $`(n+1)^n\lt2^{n(n+3)/2-1}`$. For $`n=2`$ this is $`9\lt16`$. For $`n\ge3`$ we have $`n+1\le2^{(n+1)/2}`$, and $`\frac{n(n+1)}2\lt\frac{n(n+3)}2-1`$. $`\square`$

**Remark.** The centroid is not the only best selector. Let $`p`$ be a selector with $`-(K-p(K))\subseteq n(K-p(K))`$ for all $`K`$. The centre of the ellipsoid of largest volume in $`K`$ is an example, by John's theorem. If $`I\subseteq K`$ and $`x,y\in I-p(K)`$, then $`-\frac1ny\in K-p(K)`$, so $`\frac1{n+1}(x-y)\in K-p(K)`$. Thus (2) holds with $`p`$ in place of the centroid, and the worst case of $`p`$ is $`\kappa`$ as well.

## 5. Stability: proof of Theorem C

*Part 2.* $`J\subseteq L`$ is (2). By the assumption and the Brunn–Minkowski inequality, $`\mathrm{vol}(L)\le(1+\varepsilon)\kappa\,\mathrm{vol}(I)\le(1+\varepsilon)\mathrm{vol}(J)`$.

*Part 1.* From $`J\subseteq L`$ we get $`\mathrm{vol}(J)\le(1+\varepsilon)\kappa\,\mathrm{vol}(I)`$, that is $`\mathrm{vol}\bigl(\tfrac12(I-I)\bigr)\le(1+\varepsilon)\mathrm{vol}(I)`$. Let $`\delta`$ be the smallest volume of the symmetric difference of $`I`$ and a translate of $`-I`$, divided by $`\mathrm{vol}(I)`$. The sharp stability theorem of Figalli, Maggi and Pratelli [FMP] says that $`\mathrm{vol}\bigl(\tfrac12(I-I)\bigr)^{1/n}\ge(1+\gamma_n\delta^2)\,\mathrm{vol}(I)^{1/n}`$ with a constant $`\gamma_n\gt0`$. So $`\gamma_n\delta^2\le(1+\varepsilon)^{1/n}-1\le\varepsilon`$.

*Part 3.* For a boundary point $`x`$ of $`J`$ let $`\rho(x)\ge1`$ be the largest number with $`\rho(x)x\in L`$. Let $`E`$ be the set of all $`x`$ with $`\rho(x)\gt1+\eta`$, and let $`\nu`$ be the volume of the part of $`J`$ spanned by $`0`$ and $`E`$. Then $`\mathrm{vol}(L\setminus J)\ge((1+\eta)^n-1)\nu\ge n\eta\,\nu`$. So $`\nu\le\frac\varepsilon{n\eta}\mathrm{vol}(J)`$ by part 2.

Let $`x\notin E`$ and $`\rho=\rho(x)\le1+\eta`$. The point $`\rho x`$ is a boundary point of $`K-c(K)`$ for some $`K=C_i`$. Let $`v`$ be a unit normal vector of $`K-c(K)`$ there. Then

```math
h_J(v)\le h_{K-c(K)}(v)=\rho\,x\cdot v\le(1+\eta)\,x\cdot v\le(1+\eta)h_J(v)=(1+\eta)\frac{w_I(v)}{n+1}.
```

This contains the first condition. By (1) it also gives $`w_K(v)\le(1+\eta)w_I(v)`$, and $`w_I\le w_K`$ because $`I\subseteq K`$. Finally the mean $`\bar s`$ of Lemma 1 for $`(K,v)`$ is $`h_{K-c(K)}(v)/w_K(v)\le\frac{1+\eta}{n+1}`$. The last statement of Lemma 1 with $`\tau=\sqrt{\eta/n}`$ is the third condition. $`\square`$

## 6. Log-concave functions: proof of Theorem D

A log-concave function with finite positive integral is bounded and decays exponentially, so it has a barycentre.

**Lemma 4.** Let $`G`$ be a log-concave probability density on $`\mathbb R^d`$ with barycentre $`b`$. Then $`G(b)\ge e^{-d}\sup G`$. Equality forces $`G`$ to be the exponential of an affine function on the set where it is positive, up to a null set.

*Proof.* This is known [Fr], and the following proof is short. The barycentre lies in the interior of the convex set $`\{G\gt0\}`$. By Jensen's inequality for the concave function $`\log G`$,

```math
\log G(b)\ge\int G\log G ,
```

and equality forces $`\log G`$ to be affine almost everywhere on $`\{G\gt0\}`$. Let $`G(y_0)\gt0`$ and $`0\lt t\lt1`$. Then

```math
1=\int G=t^d\int G\bigl((1-t)y_0+ty\bigr)dy\ge t^d\,G(y_0)^{1-t}\int G^t .
```

For each $`y`$ with $`G(y)\gt0`$ the function $`t\mapsto G(y)^t`$ is convex, so $`\frac{G-G^t}{1-t}\le G\log G`$. Therefore

```math
\int G\log G\ge\frac{1-\int G^t}{1-t}\ge\frac{1-t^{-d}G(y_0)^{t-1}}{1-t}\xrightarrow[t\to1]{}\log G(y_0)-d .
```

Take the supremum over $`y_0`$. $`\square`$

**The inequality.** Let $`d=n(m-1)`$. For $`y=(y_1,\dots,y_{m-1})\in\mathbb R^d`$ put

```math
G(y)=\int_{\mathbb R^n}f_m(x)\prod_{i=1}^{m-1}f_i(x+y_i)\,dx .
```

By the Prékopa–Leindler inequality $`G`$ is log-concave. Its integral is $`\prod_i\int f_i`$. The substitution $`x_i=x+y_i`$ shows that the barycentre of $`G`$ is $`(b_1-b_m,\dots,b_{m-1}-b_m)`$. There $`G`$ has the value $`\int\prod_if_i(x+b_i)\,dx`$. The integral $`\int\prod_if_i(x-v_i)dx`$ depends only on the differences $`v_m-v_i`$ and equals $`G(v_m-v_1,\dots,v_m-v_{m-1})`$. So the claim is Lemma 4 for $`G`$ divided by its integral.

**No equality for $`m\ge2`$.** Each $`f_i`$ lies in $`L^m`$, and translations act continuously on $`L^m`$. By Hölder's inequality $`G`$ is continuous. If equality held, then $`G`$ would be $`e^{\ell}`$ with an affine function $`\ell`$ on the open convex set $`\{G\gt0\}`$. This set is not $`\mathbb R^d`$ because $`G`$ is integrable. At a boundary point of the set $`G`$ would be $`0`$ but have a positive limit from inside, a contradiction.

**Sharpness.** Let $`f_1=\dots=f_{m-1}`$ be equal to $`e^{-(x_1+\dots+x_n)}`$ for $`x\in[0,\infty)^n`$ and $`0`$ elsewhere, and let $`f_m`$ be the indicator function of $`[0,\delta]^n`$. All barycentre coordinates are $`1`$ for the first functions and $`\delta/2`$ for the last one. Without any shift the integral is at least $`\delta^ne^{-(m-1)n\delta}`$. For $`\delta\le2`$ the barycentre alignment gives the integral of $`e^{-(m-1)\sum_l(x_l+1)}`$ over the cube $`|x_l|\le\delta/2`$, which is at most $`\delta^ne^{-(m-1)n(1-\delta/2)}`$. The quotient is at most $`e^{-(m-1)n(1-3\delta/2)}`$, which tends to $`e^{-n(m-1)}`$ as $`\delta\to0`$. $`\square`$

## 7. The offcenter core: proof of Theorem E

Translate so that $`c=0`$ and $`A_0=A`$. Write $`h=h_A(v)`$ and $`h'=h_A(-v)`$ for a unit vector $`v`$. Both are positive. The support function of $`\mathrm{conv}(nA\cup(A-A))`$ at $`v`$ is $`\max(nh,h+h')`$. So we have to show that the offcenter core is the set of all $`z`$ with

```math
z\cdot v\le\frac{\max(nh,\,h+h')}{n+1}\qquad\text{for all unit vectors }v .\tag{5}
```

*Points with (5) lie in the core.* Let $`B\supseteq A`$ be a convex body with $`(n+1)c(B)\in B`$. Then $`(n+1)c(B)\cdot v\le h_B(v)`$, so $`h_{B-c(B)}(v)\ge\frac n{n+1}h_B(v)\ge\frac n{n+1}h`$. By (1) also $`h_{B-c(B)}(v)\ge\frac{w_B(v)}{n+1}\ge\frac{h+h'}{n+1}`$. So (5) implies $`z\cdot v\le h_{B-c(B)}(v)`$ for all $`v`$, that is $`z\in B-c(B)`$.

*Points of the core satisfy (5).* Fix $`v`$ and $`\zeta\gt0`$. Put $`H=\max(h',(n-1)h)+\zeta`$. For $`\rho\gt0`$ let $`B`$ be the cone with apex $`-Hv`$ whose base is the $`(n-1)`$-dimensional ball with centre $`hv`$ and radius $`\rho`$ orthogonal to $`v`$. The body $`A`$ lies in the slab $`-h'\le z\cdot v\le h`$. In this slab all sections of $`B`$ orthogonal to $`v`$ have radius at least $`\frac{\rho\zeta}{h+H}`$. So $`A\subseteq B`$ if $`\rho`$ is large enough. The centroid of $`B`$ is $`\frac{nh-H}{n+1}v`$. Since $`-H\le nh-H\le h`$, the point $`(n+1)c(B)=(nh-H)v`$ lies on the axis of $`B`$ and belongs to $`B`$. So $`A`$ sits offcenter in $`B`$, and every point $`z`$ of the core satisfies

```math
z\cdot v\le h-\frac{nh-H}{n+1}=\frac{h+H}{n+1}=\frac{\max(h+h',nh)+\zeta}{n+1}.
```

Let $`\zeta\to0`$.

*Equality.* The core is $`\frac n{n+1}A`$ if and only if $`h_A(-v)\le(n-1)h_A(v)`$ for all $`v`$, that is $`-A\subseteq(n-1)A`$. For a simplex and the outer normal $`v`$ of a facet, $`h'=nh`$. So the inclusion fails. For $`n=2`$ it says $`-A\subseteq A`$, which means $`A=-A`$.

*Sharpness of Theorem 15 of [F].* That theorem says that a family has efficiency at least $`\bigl(\frac n{n+1}\bigr)^n`$ if its best intersection sits offcenter in each body. Let $`I=\mathbb B`$, so $`h=h'=1`$ for all $`v`$. Let $`N`$ be a finite set of unit vectors such that every unit vector is within distance $`\delta\lt1`$ of $`N`$. For $`v\in N`$ let $`B_v\supseteq\mathbb B`$ be a cone as above with $`\zeta=\delta`$. The family consists of $`\mathbb B`$ and the bodies $`B_v`$. Every intersection of translates lies in a translate of $`\mathbb B`$, so $`\mathbb B`$ is a best intersection, and it sits offcenter in each body. A point $`z`$ of the lazy intersection satisfies $`z\cdot v\le\frac{n+\delta}{n+1}`$ for all $`v\in N`$, because $`\max(2,n)=n`$. For $`z\ne0`$ choose $`v\in N`$ within distance $`\delta`$ of $`z/|z|`$. Then $`z\cdot v\ge(1-\delta^2/2)|z|`$. So $`|z|\le\frac{n+\delta}{(n+1)(1-\delta^2/2)}`$, and the efficiency is at most the $`n`$-th power of this number. It tends to $`\bigl(\frac n{n+1}\bigr)^n`$ as $`\delta\to0`$. $`\square`$

## 8. What stays open

The exact value of $`c_{n,m}`$ for $`2\le m\lt n`$ is not determined here. The numerical search in `search.py` over pairs of polytopes with few vertices found no efficiency below the upper bound of Theorem A. It came close to $`\frac9{32}`$ for $`n=3`$, $`m=2`$ and to $`\frac{81}{625}`$ for $`n=4`$, $`m=2`$. This suggests, but does not prove, that the upper bound is the exact value.

## References

- [F] D. V. Feldman, *Arranging convex bodies for maximum intersection volume: the sharp efficiency of centroid alignment*, https://arxiv.org/abs/2608.04516v1.
- [Fr] M. Fradelizi, *Sections of convex bodies through their centroid*, Arch. Math. 69 (1997), 515–522, https://doi.org/10.1007/s000130050154.
- [FMP] A. Figalli, F. Maggi, A. Pratelli, *A refined Brunn–Minkowski inequality for convex sets*, Ann. Inst. H. Poincaré Anal. Non Linéaire 26 (2009), 2511–2519, https://doi.org/10.1016/j.anihpc.2009.07.004.
- [S] R. Schneider, *Convex Bodies: The Brunn–Minkowski Theory*, second edition, Cambridge University Press, 2014.
