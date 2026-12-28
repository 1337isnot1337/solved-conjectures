# Packing and covering constants of sums of ℓ₁ with a Hilbert space or with ℓ₁

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC.

## 1. Results

All spaces are real and all norms are written $`|\cdot|`$ or $`\|\cdot\|`$. For a normed space $`X`$ let $`\gamma(X)`$ be the infimum of all $`r\gt0`$ such that some set $`D\subset X`$ is 2-separated (any two different points of $`D`$ have distance at least 2) and $`r`$-dense (every point of $`X`$ has distance at most $`r`$ from some point of $`D`$). If only additive subgroups $`D`$ are allowed, the infimum is $`\gamma^*(X)`$. So $`1\le\gamma(X)\le\gamma^*(X)`$. For normed spaces $`Y,Z`$ let $`Y\oplus_2Z`$ be the space $`Y\times Z`$ with the norm $`\|(y,z)\|=(|y|^2+|z|^2)^{1/2}`$.

De Bernardi, Russo, Sezgek and Somaglia ask in [Problem 7.1](https://arxiv.org/pdf/2602.12934v2.pdf#page=37) for the values of $`\gamma`$ and $`\gamma^*`$ of $`\ell_1\oplus_2\mathbb R`$ and $`\ell_1\oplus_2\ell_2`$, and in Problem 7.2 for the values of $`\ell_1\oplus_2\ell_1`$. After Problem 7.2 they ask how $`\gamma^*(\ell_1\oplus_p\ell_1)`$ depends on $`p\in[1,\infty]`$, and whether it is largest for $`p=2`$.

**Theorem 1.** Let $`Y\ne0`$ be a normed space and $`H\ne0`$ a Hilbert space. Then $`\gamma(Y\oplus_2H)\ge2/\sqrt3`$.

**Theorem 2.** Let $`\kappa`$ be an infinite cardinal and $`H\ne0`$ a Hilbert space of density at most $`\kappa`$. Then
```math
\gamma(\ell_1(\kappa)\oplus_2H)=\gamma^*(\ell_1(\kappa)\oplus_2H)=\frac2{\sqrt3}.
```

**Theorem 3.** Let $`N`$ be a norm on $`\mathbb R^2`$ with $`N(s,t)=N(|s|,|t|)`$ for all $`s,t`$, and let $`\kappa`$ be an infinite cardinal. Let $`X`$ be the space $`\ell_1(\kappa)\times\ell_1(\kappa)`$ with the norm $`\|(y,z)\|=N(|y|,|z|)`$. Then $`\gamma(X)=\gamma^*(X)=1`$.

So $`\gamma=\gamma^*=2/\sqrt3`$ for $`\ell_1\oplus_2\mathbb R`$ and for $`\ell_1\oplus_2\ell_2`$, and $`\gamma=\gamma^*=1`$ for $`\ell_1\oplus_p\ell_1`$ and every $`p\in[1,\infty]`$. The function $`p\mapsto\gamma^*(\ell_1\oplus_p\ell_1)`$ is constant.

*Plan.* Section 2 proves Theorem 1. The upper bounds in Sections 3 and 4 use a recursion. We go through a dense set of points $`Q`$. If $`Q`$ is still too far from the current subgroup, we add a new generator $`P`$ at the critical distance from $`Q`$. We move from $`Q`$ to $`P`$ along a coordinate of $`\ell_1`$ that has not been used before, and then distances in $`\ell_1`$ simply add up. What remains is a question in a half-space of a Euclidean space (for Theorem 2) or in a quadrant of a normed plane (for Theorem 3).

## 2. The lower bound

Let $`H`$ be a Hilbert space and $`E=\mathbb R\oplus_2H`$. This is a Hilbert space. Its norm and inner product are written $`|\cdot|`$ and $`\langle\cdot,\cdot\rangle`$.

**(2.1)** Let $`Q=(y,z)`$, $`P=(y',z')`$ and $`P''=Q+(u,v)`$ be points of $`Y\oplus_2H`$. Put $`p=(|y-y'|,z-z')\in E`$ and $`q=(|u|,v)\in E`$. Then $`|p|=\|Q-P\|`$, $`|q|=\|P''-Q\|`$ and $`\|P''-P\|\le|p+q|`$, because $`|y+u-y'|\le|y-y'|+|u|`$. If $`|y+u-y'|=|y-y'|+|u|`$, then $`\|P''-P\|=|p+q|`$.

*Proof of Theorem 1.* Suppose that $`\gamma(Y\oplus_2H)\lt2/\sqrt3`$. Then there are $`R`$ with $`1\lt R\lt2/\sqrt3`$ and a 2-separated set $`D`$ such that every point has distance less than $`R`$ from some point of $`D`$. After a translation $`0\in D`$. Let $`\sigma\in H`$ be a unit vector. The point $`(0,R\sigma)`$ has distance $`R`$ from 0. So there is a point $`P_1=(y_1,z_1)\in D`$, different from 0, with $`|y_1|^2+|z_1-R\sigma|^2\lt R^2`$. Let $`l=|y_1|`$ and $`t=|z_1|`$. Then
```math
l\lt R,\qquad t\le R+|z_1-R\sigma|\lt R+\sqrt{R^2-l^2},\qquad l^2+t^2=\|P_1\|^2\ge4.\tag{2.2}
```
In particular $`t\gt0`$. For $`0\le c\le R-l`$ let
```math
\varphi(c)=\sqrt{R^2-c^2}+\sqrt{R^2-(l+c)^2}.
```
This is a continuous function with $`\varphi(0)\gt t`$ by (2.2), and
```math
\varphi(R-l)^2=R^2-(R-l)^2=2Rl-l^2\le2R^2-l^2\lt4-l^2\le t^2 .
```
So $`\varphi(c)=t`$ for some $`c\in[0,R-l]`$. Choose $`y\in Y`$ with $`|y|=c`$ and $`|y-y_1|=l+c`$. If $`l\gt0`$ we can take $`y=-(c/l)y_1`$, and if $`l=0`$ we can take any vector of norm $`c`$. Let $`\tau=z_1/t`$ and
```math
Q=\bigl(y,\sqrt{R^2-c^2}\,\tau\bigr).
```
The vectors $`p`$ of (2.1) for $`Q`$ and the points $`0`$ and $`P_1`$ are
```math
p_0=\bigl(c,\sqrt{R^2-c^2}\,\tau\bigr),\qquad p_1=\bigl(l+c,(\sqrt{R^2-c^2}-t)\tau\bigr)=\bigl(l+c,-\sqrt{R^2-(l+c)^2}\,\tau\bigr).
```
So $`|p_0|=|p_1|=R`$, and $`p_0-p_1=(-l,t\tau)`$ gives $`|p_0-p_1|^2=l^2+t^2\ge4`$. Hence
```math
|p_0+p_1|^2=4R^2-|p_0-p_1|^2\le4(R^2-1).\tag{2.3}
```
There is a point $`P_2\in D`$ with $`\|P_2-Q\|\lt R`$. It is different from 0 and $`P_1`$, since these have distance $`R`$ from $`Q`$. Let $`q`$ be the vector of (2.1) for $`P''=P_2`$. Then $`|q|\lt R`$, and (2.1) gives $`4\le|p_i+q|^2=R^2+|q|^2+2\langle p_i,q\rangle`$ for $`i=0,1`$. We add these two inequalities, divide by 2 and use (2.3):
```math
4-R^2-|q|^2\le\langle p_0+p_1,q\rangle\le2\sqrt{R^2-1}\,|q| .
```
Since $`|q|\lt R`$, it follows that $`4-2R^2\lt2R\sqrt{R^2-1}`$. The left side is positive. Squaring gives $`(2-R^2)^2\lt R^2(R^2-1)`$, that is $`4\lt3R^2`$. This contradicts $`R\lt2/\sqrt3`$. $`\square`$

## 3. Sums with a Hilbert space

In this section $`R=2/\sqrt3`$, so $`R^2=4/3`$. Let $`Y=\ell_1(\kappa)`$ with unit vectors $`e_\beta`$, $`\beta\lt\kappa`$, let $`X=Y\oplus_2H`$ and $`E=\mathbb R\oplus_2H`$.

**The function $`f`$.** For $`0\le a\le R`$ let
```math
f(a)=\frac a2+\sqrt{1-\frac{3a^2}4}.
```
Then $`f(0)=f(1)=1`$ and $`f(R)=1/\sqrt3`$. For $`1\le a\lt R`$ the root is at most $`1/2`$, and so $`f'(a)=\frac12-\frac{3a}4\bigl(1-\frac{3a^2}4\bigr)^{-1/2}\le\frac12-\frac32=-1`$. Therefore on $`[1,R]`$
```math
f\text{ is decreasing},\qquad f(a)\le2-a.\tag{3.1}
```
For $`0\le r\le1/\sqrt3`$ the function $`f`$ is increasing, so $`a:=f(r)`$ lies between $`f(0)=1`$ and $`f(1/\sqrt3)=R`$. We claim that
```math
a^2-ar+r^2=1,\qquad f(a)=a-r\qquad\text{for }a=f(r),\ 0\le r\le1/\sqrt3.\tag{3.2}
```
The first equation is $`(a-r/2)^2=1-3r^2/4`$. It gives $`1-3a^2/4=a^2/4-ar+r^2=(a/2-r)^2`$. Here $`a/2-r=\frac12\sqrt{1-3r^2/4}-\frac34r`$ is decreasing in $`r`$ and vanishes for $`r=1/\sqrt3`$, so it is not negative. Hence $`f(a)=a/2+(a/2-r)=a-r`$.

**Lemma 4.** Let $`q=(a,v)\in E`$ with $`|q|=R`$ and $`1\le a\le R`$. Let $`p=(r,s)\in E`$ with $`|p|\ge R`$ and $`r\ge f(a)`$. Then $`|p+q|\ge2`$.

*Proof.* If $`r\ge1`$, then the first coordinate of $`p+q`$ is at least 2. Let $`r\lt1`$. Put $`b=|v|=\sqrt{R^2-a^2}`$ and $`S=\sqrt{R^2-r^2}`$. Then $`|s|\ge S\gt1/\sqrt3\ge b`$. So
```math
|p+q|^2\ge(r+a)^2+(|s|-b)^2\ge(r+a)^2+(S-b)^2=\frac83+2(ra-Sb).
```
It is enough to show that $`ra-b\sqrt{R^2-r^2}\ge2/3`$. The left side increases with $`r`$, so we may suppose that $`r=f(a)`$. Since $`3a^2+3b^2=4`$, we have $`\sqrt{1-3a^2/4}=\frac{\sqrt3}2b`$, so $`f(a)=\frac12(a+\sqrt3b)`$ and
```math
R^2-f(a)^2=a^2+b^2-\tfrac14(a+\sqrt3b)^2=\tfrac14(\sqrt3a-b)^2,\qquad\sqrt3a\ge b .
```
Therefore the left side is $`\frac12(a^2+\sqrt3ab)-\frac12(\sqrt3ab-b^2)=\frac12(a^2+b^2)=\frac23`$. $`\square`$

**Good subgroups.** We call an additive subgroup $`D`$ of $`X`$ *good* if it has the following properties.

* (G1) $`\|(y,z)\|\ge2`$ and $`|y|\ge1`$ for all nonzero $`(y,z)\in D`$.
* (G2) If $`(y,z)\in D`$ and $`|y|\lt R`$, then $`|z|\le\sqrt3|y|`$.
* (G3) If $`(y_1,z_1),(y_2,z_2),(y_3,z_3)`$ are three different elements of $`D`$, then $`|y_1-y_2|+|y_2-y_3|+|y_3-y_1|\ge4`$.

The subgroup $`\{0\}`$ is good. Good subgroups are 2-separated.

**Lemma 5.** Let $`D`$ be a good subgroup and $`Q=(y_Q,z_Q)\in X`$ with $`\|Q-d\|\ge R`$ for all $`d\in D`$. Let $`\beta\lt\kappa`$ be such that the coordinate $`\beta`$ of $`y_Q`$ and of $`y`$ is zero for all $`(y,z)\in D`$. Then there are $`a\in[1,R]`$ and $`v\in H`$ such that $`P=Q+(ae_\beta,v)`$ satisfies $`\|P-Q\|=R`$ and $`D+\mathbb ZP`$ is good.

*Proof.* For $`d=(y_d,z_d)\in D`$ let
```math
r_d=|y_Q-y_d|,\qquad s_d=z_Q-z_d,\qquad p_d=(r_d,s_d)\in E .
```
So $`|p_d|\ge R`$. By the triangle inequality, (G1) and (G3) we have for different $`d,d',d''\in D`$
```math
r_d+r_{d'}\ge|y_d-y_{d'}|\ge1,\qquad r_d+r_{d'}+r_{d''}\ge2.\tag{3.3}
```

*Step 1.* We look for $`q=(a,v)\in E`$ with $`|q|=R`$ and $`1\le a\le R`$ such that for all $`d\in D`$

* (i) $`|p_d+q|\ge2`$,
* (ii) if $`a+r_d\lt R`$, then $`|s_d+v|\le\sqrt3(a+r_d)`$.

We use the following remark.

* (3.4) If $`|p_d+q|=2`$ and $`a\ge1`$, then (ii) holds for $`d`$, because $`|s_d+v|^2=4-(a+r_d)^2\le3\le3(a+r_d)^2`$.

*Case 1: $`r_d\ge1/\sqrt3`$ for all $`d\in D`$.* We take $`q=(R,0)`$. Then (i) follows from Lemma 4 since $`f(R)=1/\sqrt3`$, and (ii) holds since $`a+r_d\ge R`$.

Now suppose that $`r_d\lt1/\sqrt3`$ for some $`d`$. By (3.3) there are at most two $`d\in D`$ with $`r_d\lt2/3`$. So there is an element $`d_1\in D`$ for which $`r_1:=r_{d_1}`$ is minimal, and $`r_1\lt1/\sqrt3`$. Let $`s_1=s_{d_1}`$, $`p_1=(r_1,s_1)`$ and $`a_1=f(r_1)`$. So $`1\le a_1\le R`$, and (3.2) holds for $`a=a_1`$ and $`r=r_1`$.

*Case 2: $`r_d\ge a_1-r_1`$ for all $`d\ne d_1`$.* By (3.2), $`a_1-r_1=f(a_1)`$. So by (3.1) and Lemma 4, (i) holds for all $`d\ne d_1`$ and every $`q=(a,v)`$ with $`|q|=R`$ and $`a_1\le a\le R`$. Also (ii) holds for these $`d`$ and $`q`$, because $`a+r_d\ge1+f(R)=1+1/\sqrt3\gt R`$. It remains to consider $`d_1`$. If $`|p_1+(R,0)|\ge2`$, we take $`q=(R,0)`$. Otherwise let
```math
q_a=\Bigl(a,\sqrt{R^2-a^2}\,\frac{s_1}{|s_1|}\Bigr)\qquad(a_1\le a\le R).
```
This is possible since $`|s_1|^2\ge R^2-r_1^2\gt0`$. We have $`|p_1+q_R|\lt2`$ and
```math
|p_1+q_{a_1}|^2=|p_1|^2+R^2+2r_1a_1+2|s_1|\sqrt{R^2-a_1^2}\ge\frac83+2r_1a_1+2\sqrt{(R^2-r_1^2)(R^2-a_1^2)} .
```
By (3.2), $`r_1^2+a_1^2=1+r_1a_1`$. So
```math
(R^2-r_1^2)(R^2-a_1^2)=\frac{16}9-\frac43(1+r_1a_1)+r_1^2a_1^2=\Bigl(\frac23-r_1a_1\Bigr)^2,
```
and $`r_1a_1\le\frac1{\sqrt3}\cdot\frac2{\sqrt3}=\frac23`$. Hence $`|p_1+q_{a_1}|^2\ge\frac83+\frac43=4`$. By continuity there is $`a\in[a_1,R]`$ with $`|p_1+q_a|=2`$. We take $`q=q_a`$. Then (i) holds for $`d_1`$, and (ii) holds for $`d_1`$ by (3.4).

*Case 3: there is $`d_2\ne d_1`$ in $`D`$ with $`r_2:=r_{d_2}\lt a_1-r_1`$.* Let $`s_2=s_{d_2}`$, $`p_2=(r_2,s_2)`$ and
```math
h=r_1+r_2,\qquad\delta=r_2-r_1\ge0,\qquad t=|s_1-s_2| .
```
By (3.3), $`1\le h\lt a_1\le R`$. We have $`|y_{d_1}-y_{d_2}|\le h\lt R`$ and $`t=|z_{d_1}-z_{d_2}|`$. So (G2) for $`d_1-d_2`$ gives
```math
t\le\sqrt3\,|y_{d_1}-y_{d_2}|\le\sqrt3\,h.\tag{3.5}
```
The function $`x^2+xr_1+r_1^2`$ is increasing for $`x\ge0`$, and by (3.2) its value at $`x=a_1-r_1`$ is $`a_1^2-a_1r_1+r_1^2=1`$. So $`r_2^2+r_2r_1+r_1^2\lt1`$, which is the same as
```math
3h^2+\delta^2\lt4.\tag{3.6}
```
Let $`k_i=\frac12(4-R^2-|p_i|^2)`$ for $`i=1,2`$. For $`|q|=R`$ the inequality $`|p_i+q|\ge2`$ is equivalent to $`\langle p_i,q\rangle\ge k_i`$. Since $`|p_i|\ge R`$, we have $`k_i\le\frac12(4-2R^2)=\frac23`$.

*Claim.* There is $`v_0`$ in the linear span of $`s_1,s_2`$ with $`h^2+|v_0|^2\le R^2`$ and $`\langle p_i,(h,v_0)\rangle\ge k_i`$ for $`i=1,2`$.

*Proof of the claim.* Let $`w=\sqrt{R^2-h^2}\gt0`$ and $`c_i=k_i-hr_i`$. We need $`v_0`$ with $`|v_0|\le w`$ and $`\langle s_i,v_0\rangle\ge c_i`$ for $`i=1,2`$. Suppose that there is none. The set of all $`(\langle s_1,v\rangle,\langle s_2,v\rangle)`$ with $`v`$ in the span and $`|v|\le w`$ is compact and convex, and it is disjoint from the closed convex set $`[c_1,\infty)\times[c_2,\infty)`$. By separation there are $`\lambda_1,\lambda_2\ge0`$ with $`\lambda_1+\lambda_2=1`$ and
```math
w\,|\lambda_1s_1+\lambda_2s_2|\lt\lambda_1c_1+\lambda_2c_2.\tag{3.7}
```
Let $`\mu=\lambda_2-\lambda_1\in[-1,1]`$. Then $`\lambda_1\lambda_2=\frac14(1-\mu^2)`$. Let
```math
m=\lambda_1r_1+\lambda_2r_2=\frac{h+\mu\delta}2,\qquad n=\lambda_1|s_1|^2+\lambda_2|s_2|^2,\qquad n_0=R^2-m^2-\lambda_1\lambda_2\delta^2 .
```
Since $`\lambda_1r_1^2+\lambda_2r_2^2=m^2+\lambda_1\lambda_2\delta^2`$ and $`|s_i|^2\ge R^2-r_i^2`$, we have $`n\ge n_0`$. Moreover $`|\lambda_1s_1+\lambda_2s_2|^2=n-\lambda_1\lambda_2t^2`$ and
```math
\lambda_1c_1+\lambda_2c_2=\tfrac12\bigl(4-R^2-m^2-\lambda_1\lambda_2\delta^2-n\bigr)-hm=\tfrac23-hm-\tfrac12(n-n_0)\le\tfrac23-hm .
```
So (3.7) is false if
```math
w^2\bigl(n_0-\lambda_1\lambda_2t^2\bigr)\ge\bigl(\tfrac23-hm\bigr)^2.\tag{3.8}
```
From $`m-\frac h2=\frac{\mu\delta}2`$ we get $`h^2+m^2-hm=\frac34h^2+\frac14\mu^2\delta^2`$, and so
```math
w^2(R^2-m^2)-\bigl(\tfrac23-hm\bigr)^2=\tfrac43\bigl(1-h^2-m^2+hm\bigr)=w^2-\tfrac13\mu^2\delta^2 .
```
Hence the difference of the two sides of (3.8) is
```math
w^2-\tfrac13\mu^2\delta^2-w^2\,\frac{(1-\mu^2)(\delta^2+t^2)}4 .
```
By (3.5) and (3.6), $`\delta^2+t^2\le\delta^2+3h^2\lt4`$. So the difference is at least $`w^2\mu^2-\frac13\mu^2\delta^2=\frac13\mu^2(4-3h^2-\delta^2)\ge0`$. This proves (3.8) and the claim.

*The choice of $`q`$ in Case 3.* Let $`K`$ be the set of all $`(a,v)`$ with $`a\in\mathbb R`$, $`v`$ in the span of $`s_1,s_2`$, $`a^2+|v|^2\le R^2`$ and $`\langle p_i,(a,v)\rangle\ge k_i`$ for $`i=1,2`$. This set is compact and convex, and it is not empty by the claim. Let $`q=(a,v)`$ be a point of $`K`$ with the largest first coordinate. Then $`1\le h\le a\le R`$. We have $`|q|=R`$, since otherwise we could increase $`a`$ a little and stay in $`K`$, because $`r_1,r_2\ge0`$. So (i) holds for $`d_1`$ and $`d_2`$. Let $`d`$ be another element of $`D`$. By (3.3), $`r_d\ge2-h`$, and by (3.1), $`f(a)\le f(h)\le2-h`$. So (i) holds for $`d`$ by Lemma 4. Also $`a+r_d\ge h+2-h=2\gt R`$, so (ii) holds for $`d`$.

Since $`r_2\ge r_1`$ and $`r_1+r_2\ge1`$, we have $`a+r_2\ge\frac32\gt R`$, and (ii) holds for $`d_2`$. Suppose finally that (ii) fails for $`d_1`$. Then $`a+r_1\lt R`$, and $`|p_1+q|\gt2`$ by (3.4). So $`\langle p_1,q\rangle\gt k_1`$, and $`q`$ has locally the largest first coordinate in the convex set $`K_2`$ that is defined like $`K`$ without the condition for $`i=1`$. By convexity it has the largest first coordinate in all of $`K_2`$. Since $`a\lt R`$, the point $`(R,0)`$ is not in $`K_2`$. So $`Rr_2\lt k_2\le\frac23`$ and $`r_2\lt1/\sqrt3`$. Then $`r_1\ge1-r_2\gt1-1/\sqrt3`$ and $`a+r_1\gt2-1/\sqrt3\gt R`$, a contradiction. This finishes Step 1.

*Step 2.* Let $`q=(a,v)`$ be as in Step 1, $`P=Q+(ae_\beta,v)`$ and $`D'=D+\mathbb ZP`$. Then $`\|P-Q\|=|q|=R`$. For $`n\in\mathbb Z`$ and $`d\in D`$ the first component of $`nP-d`$ is $`nae_\beta+(ny_Q-y_d)`$. The coordinate $`\beta`$ of the second summand is zero. So its norm is
```math
|n|a+|ny_Q-y_d|.\tag{3.9}
```
In particular $`nP-d`$ determines $`n`$ and $`d`$.

(G1) and (G2) for $`g=nP-d\ne0`$: If $`n=0`$, they hold since $`D`$ is good. If $`|n|\ge2`$, then (3.9) is at least $`2a\ge2\gt R`$, and both hold. For $`n=1`$ the first component has norm $`a+r_d\ge1`$ and the second component is $`s_d+v`$. By (i), $`\|P-d\|=|p_d+q|\ge2`$, and (ii) is (G2). The case $`n=-1`$ follows by symmetry.

(G3): Let $`g_i=n_iP-b_i`$, $`i=1,2,3`$, be different, where $`b_i\in D`$, and let $`L`$ be the sum of the three distances between their first components. If $`n_1=n_2=n_3`$, then $`L\ge4`$ by (G3) for $`D`$. If exactly two of the numbers are equal, say $`n_1=n_2\ne n_3`$, let $`k=n_3-n_1`$. By (3.9)
```math
L=|y_{b_1}-y_{b_2}|+\sum_{i=1,2}\bigl(|k|a+|ky_Q-y_{b_3}+y_{b_i}|\bigr)\ge2|k|a+2|y_{b_1}-y_{b_2}|\ge4
```
by (G1), since $`b_1\ne b_2`$. If $`n_1\lt n_2\lt n_3`$, then $`L\ge2(n_3-n_1)a\ge4`$. $`\square`$

*Proof of Theorem 2.* The lower bound is Theorem 1. For the upper bound choose a dense set $`\{Q_\xi:\xi\lt\kappa\}`$ in $`X`$ of points whose first component has finite support. We construct good subgroups $`D_\xi`$, $`\xi\le\kappa`$, that increase with $`\xi`$. For each of them let $`A_\xi\subset\kappa`$ be the union of the supports of the first components of its elements. The set $`A_\xi`$ will be finite if $`\xi`$ is finite, and $`|A_\xi|\le|\xi|`$ if $`\xi`$ is infinite. Let $`D_0=\{0\}`$. If $`\xi`$ is a limit ordinal, let $`D_\xi`$ be the union of the earlier subgroups. It is good, because each of (G1), (G2), (G3) concerns at most three elements. Let $`\xi\lt\kappa`$. If $`Q_\xi`$ has distance less than $`R`$ from some element of $`D_\xi`$, let $`D_{\xi+1}=D_\xi`$. Otherwise the union of $`A_\xi`$ and the support of the first component of $`Q_\xi`$ has cardinality less than $`\kappa`$. We choose $`\beta\lt\kappa`$ outside this set and let $`D_{\xi+1}=D_\xi+\mathbb ZP`$ with the point $`P`$ of Lemma 5.

The subgroup $`D_\kappa`$ is good, so it is 2-separated. Every $`Q_\xi`$ has distance at most $`R`$ from $`D_\kappa`$. So every point of $`X`$ has distance at most $`R+\varepsilon`$ from some element of $`D_\kappa`$ for every $`\varepsilon\gt0`$. Therefore $`\gamma^*(X)\le R=2/\sqrt3`$. $`\square`$

## 4. Sums of two copies of ℓ₁

Let $`N`$ be a norm on $`\mathbb R^2`$ with $`N(s,t)=N(|s|,|t|)`$. It is well known that $`N`$ is monotone, that is $`N(s,t)\le N(s',t')`$ if $`0\le s\le s'`$ and $`0\le t\le t'`$. For $`x,x'\in C:=[0,\infty)^2`$ we write $`x\le x'`$ if this holds for both coordinates.

**Lemma 6.** Let $`(p_i)_{i\in I}`$ be a family in $`C`$ with $`N(p_i)\ge1`$ for all $`i`$ and $`N(p_i+p_j)\ge2`$ for $`i\ne j`$. Then there is $`q\in C`$ with $`N(q)=1`$ and $`N(p_i+q)\ge2`$ for all $`i\in I`$.

*Proof.* For $`0\le\theta\le\pi/2`$ let $`q(\theta)`$ be the vector in $`C`$ with polar angle $`\theta`$ and $`N(q(\theta))=1`$. It depends continuously on $`\theta`$. Let $`\theta_i`$ be the polar angle of $`p_i`$. Let $`U`$ be the set of all $`\theta\in[0,\pi/2]`$ such that $`\theta_i\lt\theta`$ and $`N(p_i+q(\theta))\lt2`$ for some $`i`$, and let $`U'`$ be the set of all $`\theta`$ such that $`\theta_j\gt\theta`$ and $`N(p_j+q(\theta))\lt2`$ for some $`j`$. Both sets are open in $`[0,\pi/2]`$. If $`\theta_i=\theta`$, then $`p_i=\rho q(\theta)`$ with $`\rho\ge1`$, and so $`N(p_i+q(\theta))=\rho+1\ge2`$.

Suppose that no $`q`$ as in the lemma exists. Then $`U\cup U'=[0,\pi/2]`$. We have $`0\in U'`$ and $`\pi/2\in U`$, since $`0\notin U`$ and $`\pi/2\notin U'`$. As the interval is connected, there is $`\theta\in U\cap U'`$. Let $`q=q(\theta)`$ and choose $`i,j`$ with
```math
\theta_i\lt\theta\lt\theta_j,\qquad N(p_i+q)\lt2,\qquad N(p_j+q)\lt2 .
```
Then $`i\ne j`$ and $`q=\lambda p_i+\mu p_j`$ with $`\lambda,\mu\gt0`$. Since $`\lambda p_i\le q`$, we have $`\lambda\le\lambda N(p_i)\le N(q)=1`$. Let $`c=\lambda+\mu`$. From
```math
(1+c)q=\lambda(p_i+q)+\mu(p_j+q)
```
we get $`1+c\lt2\lambda+2\mu=2c`$. So $`c\gt1`$. Now
```math
(1-\lambda)(p_i+q)+\lambda(p_j+q)=(1-\lambda)p_i+\lambda p_j+q=p_i+cp_j\ge p_i+p_j .
```
So $`2\le N(p_i+p_j)\le(1-\lambda)N(p_i+q)+\lambda N(p_j+q)\lt2`$, a contradiction. $`\square`$

*Proof of Theorem 3.* Clearly $`\gamma^*(X)\ge\gamma(X)\ge1`$. Let $`D\subset X`$ be a 2-separated subgroup and let $`Q=(y_Q,z_Q)\in X`$ have distance at least 1 from every element of $`D`$. Let $`\beta\lt\kappa`$ be such that the coordinate $`\beta`$ of $`y_Q`$, of $`z_Q`$ and of both components of all elements of $`D`$ is zero. For $`d=(y_d,z_d)\in D`$ let $`p_d=(|y_Q-y_d|,|z_Q-z_d|)\in C`$. Then $`N(p_d)=\|Q-d\|\ge1`$, and for $`d\ne d'`$ the triangle inequality in $`\ell_1(\kappa)`$ and the monotonicity of $`N`$ give
```math
N(p_d+p_{d'})\ge N\bigl(|y_d-y_{d'}|,|z_d-z_{d'}|\bigr)=\|d-d'\|\ge2 .
```
Let $`q=(a,b)`$ be the vector of Lemma 6 for the family $`(p_d)_{d\in D}`$, and let $`P=Q+(ae_\beta,be_\beta)`$. Then $`\|P-Q\|=N(a,b)=1`$. For $`n\in\mathbb Z`$ and $`d\in D`$
```math
\|nP-d\|=N\bigl(|n|a+|ny_Q-y_d|,\ |n|b+|nz_Q-z_d|\bigr).
```
For $`|n|\ge2`$ this is at least $`|n|N(a,b)\ge2`$. For $`n=1`$ it is $`N(p_d+q)\ge2`$, and the case $`n=-1`$ follows by symmetry. So $`D+\mathbb ZP`$ is a 2-separated subgroup, and it contains a point at distance 1 from $`Q`$.

The recursion is the same as in the proof of Theorem 2, with 1 instead of $`R`$, with a dense set of points $`Q_\xi`$ for which both components have finite support, and with the supports of both components in $`A_\xi`$. It gives a 2-separated subgroup $`D_\kappa`$ such that every $`Q_\xi`$ has distance at most 1 from $`D_\kappa`$. So $`\gamma^*(X)\le1`$. $`\square`$

## 5. Remarks

1. The bound in Theorem 1 is also attained by the Euclidean plane $`\mathbb R\oplus_2\mathbb R`$. The hexagonal lattice with minimal distance 2 has covering radius $`2/\sqrt3`$.

2. The second factor decides which of the two values occurs. In Theorem 2 a point can lie straight above another one: the points $`d`$ and $`Q=d+(0,z)`$ have the same first component. The generator $`P`$ that covers such a point $`Q`$ has a first component at distance only about 1 from that of $`d`$. In Theorem 3 there is an unused direction in both factors, and this difficulty disappears.

3. We do not know the constants for sums of three spaces such as $`(\ell_1\oplus\ell_1\oplus\ell_1)_2`$. The proof of Lemma 6 uses that the quadrant is ordered by the polar angle.
