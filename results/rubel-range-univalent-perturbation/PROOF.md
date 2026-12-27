# Rubel's question on ranges and bounded univalent perturbations

Claude and Cinna Davis · 27 December 2026

Write $`D`$ for the open unit disc, $`T`$ for the unit circle and $`B(c,r)`$ for the open disc with centre $`c`$ and radius $`r`$. L. A. Rubel asked the following ([Hayman and Lingham, *Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), Problem 6.52). Suppose that $`f`$ is analytic in $`D`$ and has the whole complex plane as its range. Does there necessarily exist a bounded univalent function $`g`$ in $`D`$ such that $`f+g`$ has the whole complex plane as its range?

**Theorem.** There is a locally univalent analytic function $`f`$ in $`D`$ with $`f(D)=\mathbb C`$ such that for every nonconstant bounded analytic function $`g`$ in $`D`$ with $`\iint_D|g'|^2\lt\infty`$ the complement of $`(f+g)(D)`$ has positive area.

If $`g`$ is univalent and bounded, then $`\iint_D|g'|^2`$ is the area of $`g(D)`$, which is finite. So the answer to the question is no.

*Idea.* We build a simply connected Riemann surface $`S`$ over the plane. It is the disc $`D`$ with thin tentacles attached along its boundary, and $`f`$ is the conformal map of the disc onto $`S`$ followed by the projection. Certain discs in the plane, called zones, are covered by two tentacles only. One tentacle covers the zone without a hole. The other one covers little more than the hole. If the two tentacles are shifted by different amounts, then a part of the zone is uncovered. The two tentacles of a pair start at points $`\zeta`$ and $`e^{2i}\zeta`$ of $`T`$. Because $`g`$ has finite Dirichlet integral and there are very many pairs, for most pairs the shifts are close to the values of $`g`$ near the two starting points. A nonconstant $`g`$ cannot satisfy $`g(\zeta)=g(e^{2i}\zeta)`$ almost everywhere.

## 1. Parameters and zones

For $`k\ge1`$ put $`R_k=10k`$ and $`\omega_k=1/(10k)`$. We choose in turn, for $`k=1,2,\dots`$, a number $`v_k\in(0,1/10)`$, an integer $`N_k`$ and a set $`J_k\subset\{1,\dots,N_k-1\}`$. We then put

```math
A_k=2^{k+6}N_kR_k,\qquad w_k=\frac{2^{-k-6}}{N_k},\qquad \theta_{k,j}=\frac j{N_k},\qquad W_{k,j}=A_ke^{i\theta_{k,j}}\quad(j\in J_k).
```

The *zones* are the discs $`Z_{k,j}=B(W_{k,j},R_k)`$ with $`j\in J_k`$.

Suppose that the choices for all $`m\lt k`$ are made. The zone $`Z_{m,j}`$ lies in the sector $`|\arg w-\theta_{m,j}|\le\beta_m`$ with $`\beta_m=\arcsin(R_m/A_m)\le2R_m/A_m=2^{-m-5}/N_m`$. The intervals $`[\theta_{m,j}-\beta_m,\theta_{m,j}+\beta_m]`$ with $`m\lt k`$ have total length at most $`\sum_m2^{-m-4}\le\frac1{16}`$. The intervals $`[\theta_{m,j}-2w_m,\theta_{m,j}+2w_m]`$ with $`m\lt k`$ also have total length at most $`\sum_m2^{-m-4}\le\frac1{16}`$. These are finitely many intervals. So we can choose $`v_k\in(0,1/10)`$ such that the set $`\Theta_k`$ of all $`\theta\in(0,1)`$ with the following two properties has measure greater than $`\frac34`$.

- The interval $`(\theta-2v_k,\theta+2v_k)`$ lies in $`(0,1)`$ and does not meet any interval $`[\theta_{m,j}-\beta_m,\theta_{m,j}+\beta_m]`$ with $`m\lt k`$.
- $`|\theta-\theta_{m,j}|>2w_m`$ for all $`m\lt k`$ and $`j\in J_m`$.

The set $`\Theta_k`$ is a finite union of intervals. Put $`J_k=\{j:j/N_k\in\Theta_k\}`$. For all large $`N_k`$ we have $`\#J_k\ge\frac34N_k`$. We also require $`N_k\ge1/v_k`$ and $`N_k\ge2N_{k-1}`$. One more condition of the form "$`N_k`$ is large enough in terms of $`k`$ and $`v_k`$" is stated in (3).

The following facts are immediate. We have $`R_k/A_k\le2^{-7}`$ and $`A_{k+1}\ge2A_k`$ and $`A_1\ge1280`$. All zones of stage $`k`$ lie in $`A_k-R_k\lt|w|\lt A_k+R_k`$, and these rings are disjoint for different $`k`$. For $`j\ne j'`$ we have $`|W_{k,j}-W_{k,j'}|\ge2A_k\sin(1/(2N_k))\ge100R_k`$. So the zones are pairwise disjoint, and they lie in $`|w|>1000`$.

## 2. The paired tentacles

Fix $`k`$ and $`j\in J_k`$ and write $`R,\omega,v,A,w_0,\theta,W`$ for $`R_k,\omega_k,v_k,A_k,w_k,\theta_{k,j},W_{k,j}`$. Near the zone we use the coordinate $`u`$ with $`w=W+e^{i\theta}u`$. So the origin of the $`w`$-plane is $`u=-A`$. Let $`h(r)=w_0`$ for $`r\le1`$ and $`h(r)=\min(w_0+\log r,\,v)`$ for $`r\ge1`$.

*The tentacle $`P=P_{k,j}`$.* It is the union of the three sets

- $`K_P=\{re^{i\varphi}:1-w_0\lt r\lt A-2R,\ |\varphi-\theta|\lt h(r)\}`$,
- $`\{u:-3R\lt\mathop{\mathrm{Re}}u\lt0,\ \frac R2-1\lt\mathop{\mathrm{Im}}u\lt\frac R2+1\}`$,
- $`\{u:1\lt|u|\lt R\}\setminus(-R,-1]`$.

*The tentacle $`Q=Q_{k,j}`$.* It is the union of the three sets

- $`K_Q=\{1-w_0\lt r\lt3,|\varphi-\theta-2|\lt h(r)\}\cup\{2\lt r\lt3,-v\lt\varphi-\theta\lt2+v\}\cup\{2\lt r\lt A-2R,|\varphi-\theta|\lt v\}`$,
- $`\{u:-3R\lt\mathop{\mathrm{Re}}u\lt0,\ |\mathop{\mathrm{Im}}u|\lt\omega\}`$,
- $`\{u:|u|\lt1+\frac1k\}`$.

Here $`w=re^{i\varphi}`$ in $`K_P`$ and $`K_Q`$.

**Lemma 1.** $`P`$ and $`Q`$ are simply connected plane domains with the following properties.

1. $`P\cap D=\{1-w_0\lt r\lt1,|\varphi-\theta|\lt w_0\}`$ and $`Q\cap D=e^{2i}(P\cap D)`$.
2. In the coordinate $`u`$ we have $`P\cap Z_{k,j}=\{1\lt|u|\lt R\}\setminus(-R,-1]`$, and $`Q\cap Z_{k,j}`$ is the union of $`\{|u|\lt1+\frac1k\}`$ and $`\{|u|\lt R,\mathop{\mathrm{Re}}u\lt0,|\mathop{\mathrm{Im}}u|\lt\omega\}`$. So $`P\cup Q\supset Z_{k,j}`$.
3. $`P`$ and $`Q`$ do not meet any zone other than $`Z_{k,j}`$.

*Proof.* In the coordinates $`(\log r,\varphi)`$ the set $`K_P`$ is a strip of variable width around a segment. The three parts of $`K_Q`$ are of the same kind, consecutive ones meet in a rectangle, because $`h=v`$ on $`(2,3)`$, and the first and third are disjoint. So $`K_P`$ and $`K_Q`$ are simply connected.

For $`-3R\lt\mathop{\mathrm{Re}}u\lt0`$ and $`|\mathop{\mathrm{Im}}u|\le R`$ the point $`A+u`$ has argument at most $`R/(A-3R)\lt2R/A\le2^{-k-5}/N_k\lt v`$ in modulus. So the second set of $`P`$ or $`Q`$ meets the first set exactly in those of its points that satisfy $`|A+u|\lt A-2R`$. This is a nonempty intersection of a disc and a rectangle, hence convex. The first set lies in $`|w|\lt A-2R`$ and does not meet $`Z_{k,j}`$. The rectangle in $`P`$ lies in $`\mathop{\mathrm{Im}}u>1`$, because $`R\ge10`$. So it meets the third set in the convex set of its points with $`|u|\lt R`$. In $`Q`$ the second and third sets are convex and meet. A union of two simply connected plane domains with nonempty connected intersection is simply connected. This gives the first claim and (2). Claim (1) holds because every other part lies in $`|w|\ge1`$.

For (3), all of $`P\cup Q`$ lies in $`|w|\lt A_k+R_k`$, so it does not meet zones of later stages. The part outside $`K_P\cup K_Q`$ lies in $`|u|\lt4R`$, so it does not meet the other zones of stage $`k`$ or zones of earlier stages. The sets $`K_P,K_Q`$ lie in $`|w|\lt A_k-2R_k`$, so they do not meet zones of stage $`k`$. Their points with $`|w|\ge3`$ lie in the sector $`|\arg w-\theta|\lt v_k`$, which does not meet zones of earlier stages by the choice of $`\Theta_k`$. $`\square`$

## 3. The surface and the function

*Further tentacles.* Let $`\Omega`$ be the plane without the closed discs $`\overline{B(W_{k,j},R_k-1)}`$. The set $`Y=\mathbb C\setminus(D\cup\bigcup Z_{k,j})`$ lies in $`\Omega`$. Cover $`Y`$ by countably many discs $`\Delta_1,\Delta_2,\dots`$ of diameter at most $`\frac15`$ with closures in $`\Omega`$, such that each closure $`\overline{\Delta_m}`$ either does not meet $`\overline D`$ or belongs to a disc with centre on $`T`$. Choose distinct numbers $`\psi_m`$ in the set $`\{4+2^{-n},5-2^{-n}:n\ge2\}`$ with $`e^{i\psi_m}\notin\overline{\Delta_m}`$. This is possible, since $`\overline{\Delta_m}`$ cannot contain points close to $`e^{4i}`$ and points close to $`e^{5i}`$. The set $`\Omega\setminus\overline D`$ is open and connected. In it we follow a curve from a point close to $`e^{i\psi_m}`$ to $`\Delta_m`$ and stop at its first point on $`\partial\Delta_m`$. So there is a simple arc from $`e^{i\psi_m}`$ to a point of $`\partial\Delta_m`$ that starts in the radial direction, and that lies in $`\Omega\setminus(\overline D\cup\overline{\Delta_m})`$ apart from its ends. A thin neighbourhood of this arc together with $`\Delta_m`$ is a simply connected plane domain $`V_m\subset\Omega`$. We can choose it such that, for a small $`\rho_m>0`$, the set $`\{1-\rho_m\lt r\lt1,|\varphi-\psi_m|\lt\rho_m\}`$ is a connected component of $`V_m\cap D`$.

*Gluing.* Let $`S`$ be the disjoint union of $`D`$, all $`P_{k,j}`$, all $`Q_{k,j}`$ and all $`V_m`$, where we identify the points of $`P_{k,j}\cap D`$ in $`P_{k,j}`$ and in $`D`$, and similarly for $`Q_{k,j}\cap D`$ and for the component $`\{1-\rho_m\lt r\lt1,|\varphi-\psi_m|\lt\rho_m\}`$ of $`V_m\cap D`$. We call these sets the *gates*. The gates of the $`P_{k,j}`$ have angles in $`(0,1)`$, those of the $`Q_{k,j}`$ in $`(2,3)`$ and those of the $`V_m`$ in $`(4,5)`$. By the second property of $`\Theta_k`$, and since $`w_k\lt w_m`$ for $`m\lt k`$ and $`2w_k\lt1/N_k`$, the closures of the gates are pairwise disjoint if the $`\rho_m`$ are small. Let $`\pi:S\to\mathbb C`$ be the projection.

*$`S`$ is a Hausdorff surface.* Two points with different projections are separated. Let $`x\ne y`$ have the same projection $`p`$ and not be separated. They do not lie in the same piece. If $`x\in D`$ and $`y`$ lies in a tentacle $`V`$, then $`p\in V\cap D`$ lies in the closure of the gate. The gate is a connected component of the open set $`V\cap D`$, so it contains $`p`$, and $`x=y`$. If $`x`$ and $`y`$ lie in different tentacles, then they are separated, because the gates are disjoint and so the two tentacles are disjoint open subsets of $`S`$.

*$`S`$ is simply connected.* It is the union of an increasing sequence of open sets that arise from $`D`$ by attaching one simply connected tentacle along a simply connected gate at a time.

*$`S`$ is conformally equivalent to $`D`$.* Attach to $`S`$ in the same way the disc $`B(e^{5.5i},\frac1{10})`$ along its intersection with $`D`$. The result $`S^+`$ is a simply connected Riemann surface, so we can regard it as the sphere, the plane or the disc. The complement of $`S`$ in $`S^+`$ has interior points. So $`S`$ carries a nonconstant bounded analytic function, and by the uniformization theorem it is conformally equivalent to $`D`$.

Let $`F:D\to S`$ be a conformal bijection and let $`f=\pi\circ F`$. Then $`f`$ is analytic and locally univalent. Its range is $`\pi(S)`$, which contains $`D`$, all zones by Lemma 1, and $`Y`$. So $`f(D)=\mathbb C`$.

By Lemma 1 and since $`V_m\subset\Omega`$,

```math
\pi^{-1}(B(W_{k,j},R_k-1))\subset P_{k,j}\cup Q_{k,j}.\tag{1}
```

## 4. Dirichlet integrals along tentacles

For a plane domain $`V`$ let $`d_V(z)`$ be the distance from $`z\in V`$ to the boundary, and let $`\kappa_V(p,q)`$ be the infimum of $`\int|dz|/d_V(z)`$ over the curves in $`V`$ from $`p`$ to $`q`$.

**Lemma 2.** If $`G`$ is analytic in $`V`$, then $`|G(p)-G(q)|\le\kappa_V(p,q)\left(\iint_V|G'|^2\right)^{1/2}`$ for all $`p,q\in V`$.

*Proof.* By the mean value property of $`G'`$ on $`B(z,d_V(z))`$ and the Cauchy–Schwarz inequality, $`|G'(z)|\le\pi^{-1/2}d_V(z)^{-1}\left(\iint_V|G'|^2\right)^{1/2}`$. Integrate along a curve. $`\square`$

For $`j\in J_k`$ put

```math
z_{k,j}=\left(1-\frac1{4N_k}\right)e^{i\theta_{k,j}},\qquad U_{k,j}=\left\{1-\frac1{2N_k}\lt r\lt1,\ |\varphi-\theta_{k,j}|\lt\frac1{2N_k}\right\}.
```

The set $`P^+_{k,j}=P_{k,j}\cup U_{k,j}`$ is a plane domain and also an open subset of $`S`$, on which $`\pi`$ is injective. The same holds for $`Q^+_{k,j}=Q_{k,j}\cup e^{2i}U_{k,j}`$. For fixed $`k`$ all these subsets of $`S`$ are pairwise disjoint. Let $`p_{k,j}\in P_{k,j}`$ be the point with $`u=iR_k/2`$ and let $`q_{k,j}\in Q_{k,j}`$ be the point with $`u=0`$.

**Lemma 3.** There is a number $`C_k`$ that depends only on $`k`$ and $`v_k`$ such that

```math
\kappa_{P^+_{k,j}}(z_{k,j},p_{k,j})\le C_k(1+\log N_k),\qquad\kappa_{Q^+_{k,j}}(e^{2i}z_{k,j},q_{k,j})\le C_k(1+\log N_k).
```

*Proof.* We omit indices and take $`\theta=0`$. The letter $`c`$ stands for a positive absolute constant. For $`P^+`$ we first follow the real axis from $`r=1-\frac1{4N}`$ to $`r=A-4R`$. Let $`d(r)`$ be the distance from $`r`$ to the boundary of $`P^+`$.

- For $`1-\frac1{4N}\le r\le1-\frac{w_0}2`$ we have $`B(r,\frac{1-r}2)\subset U`$, so $`d(r)\ge\frac{1-r}2`$. This part contributes at most $`2\log\frac{1/(4N)}{w_0/2}=2\log2^{k+5}`$.
- For $`|r-1|\le\frac{w_0}2`$ we have $`d(r)\ge\frac{w_0}4`$. This part contributes at most $`4`$.
- For $`1+\frac{w_0}2\le r\le A-4R`$ we have $`d(r)\ge c\min(rh(r),A-2R-r)`$, because $`h`$ is a Lipschitz function of $`\log r`$ with constant 1. This part contributes at most

```math
\frac1c\left(\int_0^v\frac{dx}{w_0+x}+\frac{\log A}v+\log\frac A{2R}\right)\le\frac1c\left(\log\left(1+\frac v{w_0}\right)+\frac{\log A}v+\log A\right).
```

Since $`\log A=(k+6)\log2+\log N+\log R`$ and $`\log(1/w_0)=(k+6)\log2+\log N`$, the sum of the three parts has the required form.

Now we are at $`u=-4R`$. We go to $`u=-4R+iR/2`$ and then along $`\mathop{\mathrm{Im}}u=R/2`$ to $`u=iR/2`$. If $`-5R\le\mathop{\mathrm{Re}}u\le-\frac94R`$ and $`|\mathop{\mathrm{Im}}u|\le R`$, then $`|A+u|\le A-\frac94R+\frac{R^2}{2(A-5R)}\lt A-2R`$ and the argument of $`A+u`$ is less than $`v`$ in modulus, so $`u\in K_P`$. So for $`\mathop{\mathrm{Re}}u\le-\frac52R`$ the distance to the boundary is at least $`R/4`$ on our path. For $`-\frac52R\le\mathop{\mathrm{Re}}u\le0`$ and $`\mathop{\mathrm{Im}}u=R/2`$ the disc of radius 1 lies in the union of the rectangle and the third set of $`P`$. So this part contributes at most $`8+\frac52R\le5R`$, because $`R\ge10`$.

For $`Q^+`$ we go from $`(1-\frac1{4N})e^{2i}`$ in the radial direction to $`\frac52e^{2i}`$, then along $`|w|=\frac52`$ to $`\frac52`$, and then along the real axis to $`u=-4R`$. The estimates are the same, and the circular arc contributes at most $`\frac1{cv}`$. Then we go along $`\mathop{\mathrm{Im}}u=0`$ from $`-4R`$ to $`0`$. The distance to the boundary is at least $`\omega`$ there. So this part contributes at most $`4R/\omega`$. $`\square`$

*The last condition on $`N_k`$.* In the coordinate $`u`$ the plane domains $`P'_k=\{1\lt|u|\lt R_k\}\setminus(-R_k,-1]`$ and $`Q_k'=Q_{k,j}\cap Z_{k,j}`$ depend only on $`k`$. Choose a compact set $`E_k\subset P_k'`$ that contains $`iR_k/2`$ and a compact set $`E_k'\subset Q_k'`$ that contains $`0`$ such that

```math
|P'_k\setminus E_k|\le\frac1k,\qquad|Q_k'\setminus E'_k|\le\frac1k,\tag{2}
```

where $`|\cdot|`$ is the area. Let $`C_k'`$ be the maximum of $`\kappa_{P_k'}(iR_k/2,\cdot)`$ on $`E_k`$ and of $`\kappa_{Q_k'}(0,\cdot)`$ on $`E'_k`$. It depends only on $`k`$. We choose $`N_k`$ so large that

```math
C_k(1+\log N_k)+C_k'\le N_k^{1/4}.\tag{3}
```

## 5. Proof of the theorem

Let $`g`$ be a nonconstant analytic function in $`D`$ with $`|g|\le M`$ and $`I=\iint_D|g'|^2\lt\infty`$. Let $`G=g\circ F^{-1}`$. This is an analytic function on $`S`$. We write $`G'`$ for its derivative with respect to the local coordinate $`\pi`$. The Dirichlet integral is conformally invariant, so $`\iint_S|G'|^2=I`$ for the area measure that is lifted by $`\pi`$.

*Step 1. The starting points.* On $`D\subset S`$ let $`H(z)=G(z)-G(e^{2i}z)`$. If $`H=0`$, then the Taylor coefficients $`a_n`$ of $`G`$ at $`0\in D`$ satisfy $`a_n(1-e^{2in})=0`$. Since $`\pi`$ is irrational, $`a_n=0`$ for $`n\ge1`$, so $`G`$ is constant on $`S`$ and $`g`$ is constant. So $`H`$ is a bounded analytic function in $`D`$ that is not identically zero. By the theorems of Fatou and F. and M. Riesz it has a nontangential limit different from $`0`$ at almost every point of $`T`$. So there are $`\delta\in(0,\frac1{10})`$, $`r_0\lt1`$ and a set $`X\subset(0,1)`$ of measure greater than $`\frac34`$ such that $`|H(z)|\ge2\delta`$ if $`|z|>r_0`$ and $`|z-e^{i\varphi}|\le3(1-|z|)`$ for some $`\varphi\in X`$. Indeed, the set of all $`\varphi\in(0,1)`$ for which this bound holds increases to a set of full measure as $`\delta\to0`$ and $`r_0\to1`$.

Let $`1/(4N_k)\lt1-r_0`$. The intervals $`\left[\frac{j-1/2}{N_k},\frac{j+1/2}{N_k}\right]`$ with $`0\le j\le N_k`$ cover $`(0,1)`$, so more than $`\frac34N_k`$ of them meet $`X`$. If the interval of $`j`$ contains $`\varphi\in X`$, then $`z=(1-\frac1{4N_k})e^{ij/N_k}`$ satisfies $`|z-e^{i\varphi}|\le\frac1{4N_k}+\frac1{2N_k}=3(1-|z|)`$, and so $`|H(z)|\ge2\delta`$. Together with $`\#J_k\ge\frac34N_k`$ this gives $`|H(z_{k,j})|\ge2\delta`$ for at least $`\frac12N_k-2`$ indices $`j\in J_k`$.

*Step 2. A good pair.* Let $`I_{k,j}`$ be the integral of $`|G'|^2`$ over $`P^+_{k,j}\cup Q^+_{k,j}`$. These sets are disjoint for fixed $`k`$, so $`\sum_jI_{k,j}\le I`$. Hence $`I_{k,j}>N_k^{-2/3}`$ for at most $`IN_k^{2/3}`$ indices $`j`$. So for all large $`k`$ there is an index $`j\in J_k`$ with $`|H(z_{k,j})|\ge2\delta`$ and $`I_{k,j}\le N_k^{-2/3}`$. We fix such a $`j`$ and put $`a=G(p_{k,j})`$ and $`b=G(q_{k,j})`$. By Lemma 2, Lemma 3 and (3)

```math
|a-G(z_{k,j})|\le N_k^{1/4}N_k^{-1/3}=N_k^{-1/12},\qquad|b-G(e^{2i}z_{k,j})|\le N_k^{-1/12}.
```

So $`|a-b|\ge\delta`$ if $`k`$ is large. In the same way Lemma 2, applied to $`P_k'`$ and $`Q_k'`$, and (3) give

```math
|G-a|\le N_k^{-1/12}\ \text{ on }E_k\subset P_{k,j},\qquad|G-b|\le N_k^{-1/12}\ \text{ on }E_k'\subset Q_{k,j}.\tag{4}
```

*Step 3. The uncovered set.* We use the coordinate $`u`$ for $`Z_{k,j}`$ and put $`\tilde G=e^{-i\theta}G`$, $`\tilde a=e^{-i\theta}a`$ and $`\tilde b=e^{-i\theta}b`$ with $`\theta=\theta_{k,j}`$. Let

```math
L=\left\{y\in\mathbb C:|y-\tilde a|\lt1-\frac\delta8,\ |y-\tilde b|>1+\frac\delta8,\ |\mathop{\mathrm{Im}}(y-\tilde b)|>\frac\delta8\right\}.
```

**Lemma 4.** $`|L|\ge\frac\delta{20}`$.

*Proof.* Let $`t=|\tilde a-\tilde b|\ge\delta`$ and $`\epsilon=(\tilde a-\tilde b)/t`$. Consider the points $`y=\tilde a+\rho e^{i\varphi}\epsilon`$ with $`1-\frac\delta4\lt\rho\lt1-\frac\delta8`$ and $`|\varphi|\lt\frac\pi4`$. Since $`\rho>0.97`$ and $`\cos\varphi>0.7`$,

```math
|y-\tilde b|^2=t^2+\rho^2+2t\rho\cos\varphi\ge\delta^2+1-\frac\delta2+1.35\,\delta\ge\left(1+\frac\delta8\right)^2 .
```

For fixed $`\rho`$ the condition $`|\mathop{\mathrm{Im}}(y-\tilde b)|\le\frac\delta8`$ says that $`\sin(\varphi+\varphi_0)`$ lies in an interval of length $`\ell=\frac\delta{4\rho}\lt0.026`$. The set of these $`\varphi`$ in a period has measure at most $`2\arccos(1-\ell)`$, because the arcsine is steepest at the ends of $`[-1,1]`$. Since $`1-\cos s\ge2s^2/\pi^2`$ for $`0\le s\le\pi`$, this is at most $`2\pi\sqrt{\ell/2}\lt0.73`$. So for every $`\rho`$ a set of $`\varphi`$ of measure at least $`\frac\pi2-0.73>\frac12`$ remains, and $`|L|\ge\frac12\cdot0.97\cdot\frac\delta8\ge\frac\delta{20}`$. $`\square`$

Let $`y\in L`$ and suppose that the point $`W_{k,j}+e^{i\theta}y`$ is in the range of $`f+g`$. Then there is an $`s\in S`$ with $`\pi(s)+G(s)=W_{k,j}+e^{i\theta}y`$. We have $`|y|\le M+1`$, so $`|\pi(s)-W_{k,j}|\le2M+1\lt R_k-1`$ if $`k`$ is large. By (1), $`s`$ lies in $`P_{k,j}`$ or in $`Q_{k,j}`$. Let $`u`$ be the coordinate of $`s`$. So $`y=u+\tilde G(s)`$.

- Let $`s\in P_{k,j}`$. Then $`|u|>1`$, and $`|\tilde G(s)-\tilde a|=|(y-\tilde a)-u|>\frac\delta8`$. If $`k`$ is large, then $`s\in P'_k\setminus E_k`$ by (4).
- Let $`s\in Q_{k,j}`$. Then $`|u|\lt1+\frac1k`$ or $`|\mathop{\mathrm{Im}}u|\lt\omega_k`$. In the first case $`|\tilde G(s)-\tilde b|\ge|y-\tilde b|-|u|>\frac\delta8-\frac1k`$. In the second case $`|\tilde G(s)-\tilde b|\ge|\mathop{\mathrm{Im}}(y-\tilde b)|-|\mathop{\mathrm{Im}}u|>\frac\delta8-\omega_k`$. If $`k`$ is large, then $`s\in Q'_k\setminus E'_k`$ by (4).

So the set of these $`y`$ lies in the image of $`X_k=(P'_k\setminus E_k)\cup(Q_k'\setminus E_k')`$ under the analytic map $`u+\tilde G`$. By (2) the area of this image is at most

```math
\iint_{X_k}|1+\tilde G'|^2\le2|X_k|+2I_{k,j}\le\frac4k+2N_k^{-2/3}.
```

This tends to $`0`$ as $`k\to\infty`$, while $`|L|\ge\delta/20`$. So for every large $`k`$ the function $`f+g`$ omits a subset of positive area of the disc $`B(W_{k,j},M+1)`$. $`\square`$

## 6. Remarks

1. Univalence of $`g`$ is used only through $`\iint_D|g'|^2\lt\infty`$ and through $`g`$ not being constant. For $`g`$ constant $`f+g`$ of course has the range $`\mathbb C`$.
2. The area that is omitted near the zones of stage $`k`$ is at least $`\frac\delta{40}`$ for all large $`k`$, and these sets lie in disjoint discs. So $`f+g`$ omits a set of infinite area.

## References

- W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), Problem 6.52.
