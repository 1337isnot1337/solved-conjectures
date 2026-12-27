# Hadamard gap series in the disc have no finite deficient values

Claude and [Cinna Davis](https://itsdavis.com/), 27 December 2026 UTC. Claude found and wrote the proof for Cinna Davis’s project.

Let $`q\gt1`$ and let

```math
f(z)=\sum_{k\ge1}a_kz^{n_k}\quad(|z|\lt1),\qquad n_1\ge1,\qquad n_{k+1}\ge q\,n_k .
```

Write $`T(r,f)`$ for the Nevanlinna characteristic, $`m(r,\frac1{f-w})=\frac1{2\pi}\int_0^{2\pi}\log^+\frac1{|f(re^{i\theta})-w|}\,d\theta`$ and $`\delta(w,f)=\liminf_{r\to1}m(r,\frac1{f-w})/T(r,f)`$.

**Theorem 1.** For every $`q\gt1`$ there is a constant $`B(q)`$ with the following property. Let $`g(\theta)=\sum_{k\ge1}c_ke^{in_k\theta}`$ with positive integers $`n_k`$, $`n_{k+1}\ge q\,n_k`$, and $`0\lt\sum|c_k|\lt\infty`$. Then for every $`A\in\mathbb C`$

```math
\frac1{2\pi}\int_0^{2\pi}\log^+\frac{\|g\|_2}{|A+g(\theta)|}\,d\theta\le B(q),\qquad \|g\|_2^2=\sum_k|c_k|^2 .
```

**Theorem 2.** If $`T(r,f)\to\infty`$ as $`r\to1`$, then $`m(r,\frac1{f-w})\le B(q)`$ for every $`w\in\mathbb C`$ and all $`r`$ close to 1, with a bound on $`1-r`$ that does not depend on $`w`$. In particular $`\delta(w,f)=0`$ for every finite $`w`$.

Theorem 2 answers [Problem 5.71 of Hayman and Lingham](https://arxiv.org/pdf/1809.07200v2#page=112), posed by T. Murai. The answer is yes.

*Proof of Theorem 2 from Theorem 1.* Let $`V(r)=\sum|a_k|^2r^{2n_k}`$. By Jensen’s inequality for the logarithm,

```math
T(r,f)=\frac1{2\pi}\int_0^{2\pi}\log^+|f(re^{i\theta})|\,d\theta\le\frac1{4\pi}\int_0^{2\pi}\log\bigl(1+|f(re^{i\theta})|^2\bigr)d\theta\le\tfrac12\log(1+V(r)).
```

So $`V(r)\to\infty`$. If $`V(r)\ge1`$, then $`\log^+\frac1{|f-w|}\le\log^+\frac{V(r)^{1/2}}{|f-w|}`$, and Theorem 1 with $`A=-w`$ and $`c_k=a_kr^{n_k}`$ gives $`m(r,\frac1{f-w})\le B(q)`$. ∎

The rest of this file proves Theorem 1.

## 1. Notation

$`C`$ and $`c`$ denote positive constants that depend only on $`q`$ and may change from line to line. We drop the terms with $`c_k=0`$, so there are finitely or infinitely many indices $`k=1,2,\dots`$, all with $`c_k\ne0`$. Fix $`A`$ and put

```math
F(z)=A+\sum_kc_ke^{in_kz}\qquad(\mathop{\mathrm{Im}}z\ge0),\qquad T_m=\sum_{k\ge m}|c_k|^2 .
```

$`F`$ is bounded and continuous in the closed upper half-plane, analytic in the open half-plane, and not identically 0. For $`z=u+iy`$ with $`y\gt0`$ let

```math
\mathbb E_z\varphi=\int_{\mathbb R}\varphi(t)P_y(u-t)\,dt,\qquad P_y(t)=\frac1\pi\frac{y}{t^2+y^2} .
```

Then $`F(z)=\mathbb E_zF`$ and $`\log|F(z)|\le\mathbb E_z\log|F|`$. The Poisson kernels form a semigroup, so for $`0\lt y'\lt y`$

```math
\mathbb E_{u+iy}\varphi=\int_{\mathbb R}\mathbb E_{t+iy'}\varphi\;P_{y-y'}(u-t)\,dt . \tag{1}
```

**Records.** Call an index $`m`$ a *record* if $`T_kn_k\le T_mn_m`$ for all $`k\le m`$. The index 1 is a record. If $`m`$ is a record, put

```math
s=T_m^{1/2},\qquad y=1/n_m .
```

Since $`|c_k|\le T_k^{1/2}`$, a record satisfies

```math
|c_k|\le s\Bigl(\frac{n_m}{n_k}\Bigr)^{1/2}\quad(k\lt m),\qquad |c_k|\le s\quad(k\ge m). \tag{2}
```

If $`k`$ is not a record, let $`j`$ be the largest index $`\le k`$ at which $`T_jn_j`$ attains its maximum over all indices up to $`k`$. Then $`j`$ is a record, $`j\lt k`$ and $`T_kn_k\lt T_jn_j`$.

Because the $`n_k`$ grow geometrically, for $`D\gt0`$

```math
\sum_{n_kD\le1}n_k^{1/2}\le CD^{-1/2},\qquad \sum_{n_kD\gt1}n_k^{-1/2}\le CD^{1/2},\qquad \sum_{k\ge m}e^{-n_k/n_m}\le C. \tag{3}
```

For $`F`$ and a record $`m`$ write $`F=A+L+H`$ with $`L(z)=\sum_{k\lt m}c_ke^{in_kz}`$ and $`H(z)=\sum_{k\ge m}c_ke^{in_kz}`$. If $`z,z'`$ are in the closed upper half-plane and $`D=|z-z'|`$, then $`|e^{in_kz}-e^{in_kz'}|\le\min(2,n_kD)`$. So by (2) and (3)

```math
|L(z)-L(z')|\le\sum_{k\lt m}s\Bigl(\frac{n_m}{n_k}\Bigr)^{1/2}\min(2,n_kD)\le Cs(n_mD)^{1/2}=Cs\,(D/y)^{1/2}. \tag{4}
```

## 2. Three lemmas

Throughout this section $`m`$ is a record, $`s=T_m^{1/2}`$ and $`y=1/n_m`$.

**Lemma 1.** For every $`u\in\mathbb R`$ and $`z=u+iy`$ we have $`\mathbb E_z|F-F(z)|\le Cs`$.

*Proof.* By (4), $`|L(t)-L(z)|\le Cs(|t-z|/y)^{1/2}`$, and $`\mathbb E_z(|t-z|/y)^{1/2}`$ is an absolute constant. Next, $`|H(z)|\le\sum_{k\ge m}se^{-n_k/n_m}\le Cs`$. Finally, as $`\int e^{i\omega t}P_y(u-t)\,dt=e^{i\omega u-|\omega|y}`$ for real $`\omega`$,

```math
\mathbb E_z|H|^2\le\sum_{j,k\ge m}|c_jc_k|e^{-|n_j-n_k|y}\le CT_m .
```

The last step is Schur’s test. For $`j\lt k`$ we have $`|n_j-n_k|y\ge(1-1/q)n_k/n_m\ge(1-1/q)q^{k-m}`$, so for fixed $`k`$ the terms with $`j\lt k`$ have sum at most $`(k-m)\exp(-(1-1/q)q^{k-m})\le C`$, and for fixed $`j`$ the terms with $`k\gt j`$ have sum at most $`C`$. ∎

**Lemma 2.** Let $`\Lambda\ge1`$ and $`0\lt\delta\le1`$. Let $`z=u+iy`$ and suppose that $`|F(z_1)|\ge\delta s`$ for some $`z_1=u_1+iy`$ with $`|u_1-u|\le\Lambda y`$. Then

```math
\mathbb E_z\log^+\frac s{|F|}\le C(\Lambda,\delta,q).
```

*Proof.* Let $`M=|F(z_1)|`$. Then $`\log^+(s/|F|)\le\log(1/\delta)+\log^+(M/|F|)`$. There is a constant $`C_\Lambda`$ with $`P_y(u-t)\le C_\Lambda P_y(u_1-t)`$ for all $`t`$. Moreover,

```math
\mathbb E_{z_1}\log^+\frac M{|F|}=\mathbb E_{z_1}\log^+\frac{|F|}M+\log M-\mathbb E_{z_1}\log|F|\le\mathbb E_{z_1}\log^+\frac{|F|}M\le\frac{\mathbb E_{z_1}|F-F(z_1)|}M\le\frac C\delta .
```

Here we used $`\log|F(z_1)|\le\mathbb E_{z_1}\log|F|`$, then $`\log^+(|F|/M)\le(|F|-M)^+/M`$, and Lemma 1 for $`z_1`$. ∎

**Lemma 3.** Let $`0\lt\delta_0\le1`$, and let $`k\ge m`$ be an index with $`n_k\le2n_m`$ and $`|c_k|\ge\delta_0s`$. Then for every $`z=u+iy`$ the hypothesis of Lemma 2 holds with constants $`\Lambda,\delta`$ that depend only on $`\delta_0`$ and $`q`$.

*Proof.* Fix a Schwartz function $`\chi`$, depending only on $`q`$, whose transform $`\hat\chi(\xi)=\int\chi(v)e^{i\xi v}\,dv`$ satisfies $`\hat\chi(0)=1`$ and $`\hat\chi(\xi)=0`$ for $`|\xi|\ge1-1/q`$. The frequencies of $`F`$ are 0 and the $`n_j`$, and for $`j\ne k`$ both $`|n_j-n_k|`$ and $`|0-n_k|`$ are at least $`(1-1/q)n_k`$. Therefore

```math
\int F(u+t+iy)\,e^{-in_kt}\,n_k\chi(n_kt)\,dt=c_ke^{in_ku-n_ky},\qquad |c_ke^{in_ku-n_ky}|\ge e^{-2}\delta_0s . \tag{5}
```

Suppose that $`|F(u_1+iy)|\lt\delta s`$ whenever $`|u_1-u|\le\Lambda y`$. By (4) and $`|H(u+t+iy)|\le Cs`$ we have $`|F(u+t+iy)|\le\delta s+Cs(1+|t|/y)^{1/2}`$ for all real $`t`$. In the integral in (5) substitute $`v=n_kt`$. Since $`n_ky\ge1`$, $`|t|\gt\Lambda y`$ implies $`|v|\gt\Lambda`$, and $`|t|/y\le|v|`$. So the integral is at most

```math
\delta s\int|\chi|\,dv+Cs\int_{|v|\gt\Lambda}(1+|v|)^{1/2}|\chi(v)|\,dv .
```

If $`\Lambda`$ is large and $`\delta`$ is small in terms of $`\delta_0`$ and $`q`$, this is less than $`e^{-2}\delta_0s`$, a contradiction. ∎

**Lemma 4.** Let $`m'\gt m`$ be an index with $`T_{m'}\le\frac12T_m`$, and let $`y'=1/n_{m'}`$. There are $`c_0,c_1\in(0,1)`$, depending only on $`q`$, such that for every $`u\in\mathbb R`$

```math
\int_{\{t:\,|F(t+iy')|\ge c_1s\}}P_{y-y'}(u-t)\,dt\ge c_0 .
```

*Proof.* Let $`R\ge1`$ be a large constant that depends only on $`q`$, let $`J`$ be the interval with centre $`u`$ and length $`Ry`$, and let $`\mathbb M`$ be the mean value over $`J`$. Since $`(1-1/q)y\le y-y'\le y`$, we have $`P_{y-y'}(u-t)\ge c_R/|J|`$ on $`J`$ with $`c_R\gt0`$ depending on $`R`$ and $`q`$. So it is enough to show that $`|F(t+iy')|\ge c_1s`$ on a fixed proportion of $`J`$. Put

```math
a_0=A+L(u+iy'),\qquad K(t)=L(t+iy')-L(u+iy'),\qquad h(t)=H(t+iy')=\sum_{k\ge m}h_ke^{in_kt},\quad h_k=c_ke^{-n_ky'} .
```

Then $`F(t+iy')=a_0+K(t)+h(t)`$, and $`|K|\le C_3s\sqrt R`$ on $`J`$ by (4). For real $`\omega\ne0`$ we have $`|\mathbb Me^{i\omega t}|\le2/(|\omega||J|)`$. For $`k\ge m`$ we have $`n_k|J|\ge Rq^{k-m}`$, and for $`j\lt k`$ also $`n_k-n_j\ge(1-1/q)n_k`$. This gives four estimates.

* $`|\mathbb Mh|\le\sum_{k\ge m}2s/(Rq^{k-m})\le Cs/R`$.
* $`\bigl|\mathbb M|h|^2-\sum|h_k|^2\bigr|\le Cs^2/R`$, since $`|h_jh_k|\le s^2`$ and there are $`2(k-m)`$ ordered pairs of different indices $`\ge m`$ with maximum $`k`$.
* $`\mathbb M|h|^4\le Cs^4`$. To see this let $`p`$ be the least integer with $`q^p\ge4`$ and split the indices into $`p`$ classes modulo $`p`$. It is enough to treat one class, in which $`n_k\ge4n_j`$ for $`k\gt j`$. Expand into terms $`h_ah_b\bar h_c\bar h_d\,\mathbb Me^{i(n_a+n_b-n_c-n_d)t}`$. Those with $`\{a,b\}=\{c,d\}`$ contribute at most $`2s^4`$. If the two pairs share exactly one index, it cancels in the exponent, and these terms contribute at most $`4s^2\sum_{j\ne k}|h_jh_k|\,2/(|n_j-n_k||J|)\le Cs^4`$. If the pairs are disjoint and $`g`$ is the largest index, the exponent has modulus at least $`n_g-2n_g/4=n_g/2`$. There are at most $`4(g-m+1)^3`$ such quadruples, so they contribute at most $`Cs^4`$.
* $`|\mathbb M(K\bar h)|\le Cs^2/\sqrt R`$. Indeed, with $`\tau=t-u`$, $`j\lt m\le k`$ and $`e_{jk}=\mathbb M\bigl((e^{in_j\tau}-1)e^{-in_k\tau}\bigr)`$ we have $`|e_{jk}|\le C\min(1,n_j|J|)/(n_k|J|)`$. For $`n_j|J|\le1`$ this follows from one integration by parts, and otherwise from the bound for $`\mathbb Me^{i\omega t}`$. By (2) and (3),

  $`\displaystyle \sum_{j\lt m}|c_j|\min(1,n_j|J|)\le s\sum_{j\lt m}\Bigl(\frac{n_m}{n_j}\Bigr)^{1/2}\min(1,n_j|J|)\le Cs(n_m|J|)^{1/2}=Cs\sqrt R,`$

  and $`\sum_{k\ge m}|h_k|/(n_k|J|)\le Cs/R`$.

*Case 1:* $`|a_0|\ge(4C_3+8)s\sqrt R`$. Then $`|a_0+K|\ge\frac34|a_0|`$ on $`J`$. By Chebyshev’s inequality $`|h|\gt\frac14|a_0|`$ holds on a proportion of at most $`16\,\mathbb M|h|^2/|a_0|^2\le\frac{16\cdot2s^2}{64s^2R}\le\frac12`$ of $`J`$ if $`R`$ is large. On the rest $`|F(t+iy')|\ge\frac12|a_0|\ge s`$.

*Case 2:* $`|a_0|\lt(4C_3+8)s\sqrt R`$. For $`m\le k\lt m'`$ we have $`n_ky'\le1`$, so $`\sum|h_k|^2\ge e^{-2}(T_m-T_{m'})\ge\frac12e^{-2}s^2`$. The four estimates give

```math
\mathbb M|a_0+K+h|^2\ge\mathbb M|h|^2-2|a_0||\mathbb Mh|-2|\mathbb M(K\bar h)|\ge\frac{s^2}{2e^2}-\frac{Cs^2}{\sqrt R}\ge\frac{s^2}{4e^2},
```

if $`R`$ is large. Fix such an $`R`$. Then $`\mathbb M|a_0+K+h|^4\le Cs^4`$. By the Paley–Zygmund inequality $`|F(t+iy')|^2\ge\frac{s^2}{8e^2}`$ on a proportion of at least $`\frac14\bigl(\frac{s^2}{4e^2}\bigr)^2/(Cs^4)=c`$ of $`J`$. ∎

## 3. The recursion

For $`Q\gt0`$ let $`B_Q`$ be the supremum of

```math
W_Q(F,m,u)=\mathbb E_{u+i/n_m}\min\Bigl(Q,\ \log^+\frac{T_m^{1/2}}{|F|}\Bigr)
```

over all $`F`$ as in Section 1 with the given $`q`$ (that is, over all $`A`$, $`(n_k)`$ and $`(c_k)`$), all records $`m`$ of $`F`$ and all $`u\in\mathbb R`$. Clearly $`B_Q\le Q\lt\infty`$. We show that

```math
B_Q\le C+(1-c_0)B_Q \tag{6}
```

with $`c_0`$ from Lemma 4 and $`C`$ independent of $`Q`$.

Let $`F`$, $`m`$ and $`u`$ be given, $`s=T_m^{1/2}`$ and $`y=1/n_m`$. Let $`m'`$ be the least record with $`m'\gt m`$ and $`T_{m'}\le\frac12T_m`$, if there is one.

**Case 1: $`m'`$ exists and $`T_{m'}\ge\frac18T_m`$.** Let $`y'=1/n_{m'}`$. By (1), $`W_Q(F,m,u)`$ is the integral of

```math
w(t)=\mathbb E_{t+iy'}\min\Bigl(Q,\ \log^+\frac s{|F|}\Bigr)\le\tfrac12\log8+\mathbb E_{t+iy'}\min\Bigl(Q,\ \log^+\frac{T_{m'}^{1/2}}{|F|}\Bigr)
```

with respect to $`P_{y-y'}(u-t)\,dt`$. If $`|F(t+iy')|\ge c_1s`$, then $`|F(t+iy')|\ge c_1T_{m'}^{1/2}`$, and Lemma 2 for the record $`m'`$ with $`z_1=z=t+iy'`$ gives $`w(t)\le C`$. For all other $`t`$ we have $`w(t)\le\frac12\log8+B_Q`$. By Lemma 4 these $`t`$ have measure at most $`1-c_0`$. So $`W_Q(F,m,u)\le C+(1-c_0)B_Q`$.

**Case 2: $`m'`$ does not exist or $`T_{m'}\lt\frac18T_m`$.** If $`m'`$ exists, let $`m''`$ be the largest record less than $`m'`$. If $`m'`$ does not exist, there are only finitely many records, because $`T_k\to0`$ if there are infinitely many indices. In this case let $`m''`$ be the largest record. In both cases $`m''\ge m`$ and $`T_{m''}\gt\frac12T_m`$. We claim that

```math
\sum_{k\ge m'',\ n_k\le2n_{m''}}|c_k|^2\ge\tfrac12T_{m''}. \tag{7}
```

Let $`k_1`$ be the least index with $`n_{k_1}\gt2n_{m''}`$. If there is none, (7) is clear. The left side of (7) is $`T_{m''}-T_{k_1}`$. If $`m'`$ exists and $`k_1\ge m'`$, then $`T_{k_1}\le T_{m'}\lt\frac18T_m\lt\frac14T_{m''}`$. Otherwise there is no record $`k`$ with $`m''\lt k\le k_1`$. So $`k_1`$ is not a record, and by the remark after (2) there is a record $`j\lt k_1`$ with $`T_{k_1}n_{k_1}\lt T_jn_j`$. Then $`j\le m''`$ and $`T_jn_j\le T_{m''}n_{m''}`$, hence $`T_{k_1}\lt T_{m''}n_{m''}/n_{k_1}\lt\frac12T_{m''}`$. This proves (7).

The sum in (7) has at most $`1+\log2/\log q`$ terms. So one of them satisfies $`|c_k|\ge\delta_0T_{m''}^{1/2}`$ with $`\delta_0\gt0`$ depending only on $`q`$. By Lemmas 3 and 2 for the record $`m''`$, $`\mathbb E_{z''}\log^+(T_{m''}^{1/2}/|F|)\le C`$ for every $`z''`$ with $`\mathop{\mathrm{Im}}z''=1/n_{m''}`$. Since $`s\lt\sqrt2\,T_{m''}^{1/2}`$, the average (1) of this inequality, or the inequality itself if $`m''=m`$, gives $`W_Q(F,m,u)\le\frac12\log2+C`$.

This proves (6). So $`B_Q\le C/c_0`$ for all $`Q`$, and by monotone convergence

```math
\mathbb E_{u+i/n_m}\log^+\frac{T_m^{1/2}}{|F|}\le B(q):=\frac C{c_0}
```

for all $`F`$, all records $`m`$ and all $`u`$. Take $`m=1`$, which is always a record. Then $`T_1=\|g\|_2^2`$, and $`F(t)=A+g(t)`$ has period $`2\pi`$. The mean value over $`u\in[0,2\pi]`$ of $`\mathbb E_{u+i/n_1}\varphi`$ is $`\frac1{2\pi}\int_0^{2\pi}\varphi`$ for every nonnegative function $`\varphi`$ of period $`2\pi`$. This proves Theorem 1. ∎

## 4. Remarks

* *The characteristic.* Theorem 1 with $`A=0`$ and the bound for $`T(r,f)`$ above give $`T(r,f)=\frac12\log^+\sum|a_k|^2r^{2n_k}+O(1)`$ for all $`0\lt r\lt1`$, where the bound of the remainder depends only on $`q`$. By the first main theorem, if $`T(r,f)\to\infty`$, then $`N(r,\frac1{f-w})=T(r,f)+O(1)`$ as $`r\to1`$ for every finite $`w`$. There are no exceptional values of $`r`$ or $`w`$.
* *Earlier results.* Murai showed in 1980 that $`m(r,\frac1f)`$ is bounded along a suitable sequence $`r\to1`$ if the coefficients do not tend to 0. For coefficients that tend to 0, [Tsuboi (2017)](https://doi.org/10.3836/tjm/1502179223) showed that $`\delta(w,f)=0`$ under a condition on their decay. His proof uses the central limit theorem. Here the values of $`f`$ near $`w`$ are controlled by Jensen’s inequality on each scale, and only second and fourth moments of lacunary sums are needed.
* *Random signs.* Nazarov, Nishry and Sodin proved the analogous uniform bound, and more, for [Rademacher Fourier series](https://arxiv.org/abs/1301.0529).
