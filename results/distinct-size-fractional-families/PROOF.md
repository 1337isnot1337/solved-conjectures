# Proof of the exact order for distinct set sizes

Claude and Cinna Davis, 27 December 2026. [Overview](README.md) · [Review](REVIEW.md)

## 1. Statement

Let $`\theta\in(0,1)`$ be rational and let $`r\ge 3`$. A family $`\mathcal F`$ of subsets of $`[n]`$ is **$`r`$-closed $`\theta`$-intersecting** if for all $`2\le q\le r`$ and all distinct $`A_1,\dots,A_q\in\mathcal F`$

```math
|A_1\cap\dots\cap A_q|\in\{\theta|A_1|,\dots,\theta|A_q|\}.
```

Let $`f_{r,\theta}(n)`$ be the largest size of such a family whose members have pairwise distinct sizes. Balachandran, Bhattacharya, Kher, Mathew and Sankarnarayanan ask whether $`f_{r,\theta}(n)\le O(\sqrt n)`$ (Question 4.4) and, as a weaker statement, whether $`f_{r,\theta}(n)\le o(n)`$ (Question 4.5), in [their paper](https://arxiv.org/pdf/2211.02540v3#page=17).

**Theorem 1.** For every rational $`\theta\in(0,1)`$ there are $`c,C\gt 0`$ and $`n_0`$, depending only on $`\theta`$, such that for all $`r\ge 3`$ and $`n\ge n_0`$

```math
c\sqrt{n\log\log n}\ \le\ f_{r,\theta}(n)\ \le\ C\sqrt{n\log\log n}.
```

The lower bound is attained by families that are $`r`$-closed for every $`r`$ at once. So for every $`\theta`$ and every $`r\ge 3`$ the answer to Question 4.4 is no and the answer to Question 4.5 is yes. The definition in the paper also allows $`r=2`$, but the paper studies the case $`r\ge 3`$, and Theorem 1 is only claimed there.

Call $`A\in\mathcal F`$ **exceptional** if $`|A\cap B|=\theta|B|`$ for every $`B\in\mathcal F\setminus\{A\}`$ with $`|B|\ge|A|`$. (This is the condition $`\mathrm{Tor}(A)=\emptyset`$ of the paper when sizes are distinct. If all members are exceptional in the sense of the paper, then their sizes are automatically distinct.) The authors believe that a family consisting of exceptional sets has $`O(\sqrt n)`$ members (page 16). This is true:

**Theorem 2.** A $`\theta`$-intersecting family on $`[n]`$ with distinct sizes, all of whose members are exceptional, has at most $`2\sqrt{3(1-\theta)n/\theta}+1`$ members. No condition on triples is needed.

Logarithms written $`\log_2`$ have base 2.

## 2. Exceptional sets

*Proof of Theorem 2.* Suppose there are at least $`2h`$ members, $`h\ge 1`$. Take $`2h`$ of them, $`A_1,\dots,A_{2h}`$ with sizes $`b_1\lt\dots\lt b_{2h}`$. Then $`|A_j\cap A_k|=\theta\max(b_j,b_k)`$ for $`j\ne k`$. Put $`v_j=1`$ for $`j\le h`$ and $`v_j=-1`$ for $`j\gt h`$. Let $`D=b_{2h}`$ and $`d_j=D-b_j`$, so that $`\max(b_j,b_k)=D-\min(d_j,d_k)`$. Since $`\sum_jv_j=0`$,

```math
0\le\left\|\sum_jv_j\mathbf 1_{A_j}\right\|^2=(1-\theta)\sum_jb_j+\theta\sum_{j,k}v_jv_k\max(b_j,b_k)=(1-\theta)\sum_jb_j-\theta\sum_{j,k}v_jv_k\min(d_j,d_k).
```

The $`d_j`$ are distinct non-negative integers and decrease in $`j`$. Hence

```math
\sum_{j,k}v_jv_k\min(d_j,d_k)=\sum_{s\ge 1}\left(\sum_{j:\,d_j\ge s}v_j\right)^2\ \ge\ \sum_{i=1}^{2h-1}\min(i,2h-i)^2=\frac{h(2h^2+1)}3\ \ge\ \frac{2h^3}3,
```

because for each $`1\le i\le 2h-1`$ there is an integer $`s`$ with $`d_{i+1}\lt s\le d_i`$, and then $`\{j:d_j\ge s\}=\{1,\dots,i\}`$. With $`\sum_jb_j\le 2hn`$ this gives $`h^2\le 3(1-\theta)n/\theta`$. $`\square`$

## 3. Petals of the other sets

Let $`\mathcal F=\{A_1,\dots,A_m\}`$ be a 3-closed $`\theta`$-intersecting family on $`[n]`$ of nonempty sets with sizes $`a_1\lt\dots\lt a_m`$. For $`i\lt j\lt k`$ every allowed value for $`|A_i\cap A_j\cap A_k|`$ is at least $`\theta a_i`$, and $`|A_i\cap A_j\cap A_k|\le|A_i\cap A_j|\le\theta a_j\lt\theta a_k`$. So

```math
|A_i\cap A_j|\in\{\theta a_i,\theta a_j\},\qquad |A_i\cap A_j\cap A_k|\in\{\theta a_i,\theta a_j\}\qquad(i\lt j\lt k). \tag{3.1}
```

Call $`i`$ **normal** if $`|A_i\cap A_l|=\theta a_i`$ for some $`l\gt i`$. If $`i`$ is not normal, then $`A_i`$ is exceptional.

**Lemma 1.** For normal $`i`$ there is a set $`C_i\subset A_i`$ with $`|C_i|=\theta a_i`$ and $`C_i\subset A_k`$ for all $`k\gt i`$, such that $`A_i\cap A_l=C_i`$ whenever $`l\gt i`$ and $`|A_i\cap A_l|=\theta a_i`$. Put $`P_i=A_i\setminus C_i`$. Then for normal $`i\lt j\lt k`$

1. $`|P_i|=(1-\theta)a_i`$, and $`P_i\cap P_j`$ is empty or has size $`\theta(a_j-a_i)`$.
2. $`P_i\cap P_j\cap P_k`$ is empty or equal to $`P_i\cap P_j`$.

*Proof.* Choose $`l\gt i`$ with $`|A_i\cap A_l|=\theta a_i`$ and put $`C_i=A_i\cap A_l`$. For $`k\gt i`$, $`k\ne l`$, the set $`C_i\cap A_k=A_i\cap A_l\cap A_k`$ has size at least $`\theta a_i`$ by (3.1), so it equals $`C_i`$. Thus $`C_i\subset A_k`$. If also $`|A_i\cap A_k|=\theta a_i`$, then $`C_i\subset A_i\cap A_k`$ gives $`C_i=A_i\cap A_k`$.

Let $`i`$ be normal and $`j\gt i`$. The set $`Q_{ij}=P_i\cap A_j=(A_i\cap A_j)\setminus C_i`$ is empty or has size $`\theta(a_j-a_i)`$. For any $`k\gt j`$

```math
Q_{ij}\cap A_k\in\{\emptyset,Q_{ij}\}. \tag{3.2}
```

Indeed $`A_i\cap A_j\cap A_k\supset C_i`$ has size $`\theta a_i`$ or $`\theta a_j`$. In the first case $`Q_{ij}\cap A_k=\emptyset`$. In the second case $`A_i\cap A_j`$, of size at most $`\theta a_j`$, lies in $`A_k`$.

Now let $`i\lt j`$ both be normal, and let $`l\gt j`$ satisfy $`A_j\cap A_l=C_j`$. Then $`Q_{ij}\cap C_j=Q_{ij}\cap A_l`$ is empty or $`Q_{ij}`$ by (3.2). So $`P_i\cap P_j=Q_{ij}\setminus C_j`$ is empty or equal to $`Q_{ij}`$. This proves 1.

For 2, suppose $`y\in P_i\cap P_j\cap P_k`$. Then $`P_i\cap P_j=Q_{ij}`$. As $`y\in Q_{ij}\cap A_k`$, (3.2) gives $`Q_{ij}\subset A_k`$, so $`Q_{ij}\subset P_i\cap A_k=Q_{ik}`$. As $`y\in P_i\cap P_k`$, also $`Q_{ik}=P_i\cap P_k\subset P_k`$. Hence $`P_i\cap P_j=Q_{ij}\subset P_k`$. $`\square`$

## 4. The upper bound

All indices in this section are normal. Write $`R_{pv}=P_p\cap P_v`$ for $`p\lt v`$. If $`R_{pv}\ne\emptyset`$ then $`|R_{pv}|=\theta(a_v-a_p)`$. For $`y\in P_p`$ that lies in some $`P_u`$ with $`u\gt p`$, let $`u`$ be the least such index and put $`e_p(y)=a_u-a_p\ge 1`$.

**Lemma 2.** Let $`p\lt v\lt r`$ and $`P_p\cap P_v\cap P_r\ne\emptyset`$. Put $`f=a_v-a_p`$ and $`f'=a_r-a_p`$. Then $`f'\ge 2f`$. If $`M`$ is a real number such that $`e_p(y)\le M`$ for at least half of the points $`y\in R_{pv}`$, then $`f'\ge f^2/(12M)`$.

*Proof.* By Lemma 1, $`R_{pv}\subset P_r`$. So $`R_{pr}\cap R_{vr}=R_{pv}\subset R_{vr}`$, which gives $`a_v-a_p\le a_r-a_v`$ and $`f'\ge 2f`$. If $`M\gt f/2`$ then $`f^2/(12M)\lt f`$, and we are done.

Let $`M\le f/2`$. Let $`W=\{y\in R_{pv}:e_p(y)\le M\}`$, so $`|W|\ge\theta f/2`$, and let $`U`$ be the set of the least indices $`u\gt p`$ with $`y\in P_u`$, over all $`y\in W`$. For $`u\in U`$ we have $`a_u-a_p\le M\lt f`$, so $`u\lt v`$. The points $`y\in W`$ with least index $`u`$ lie in $`R_{pu}`$, which has size $`\theta(a_u-a_p)\le\theta M`$. Hence $`N=|U|`$ satisfies $`N\ge f/(2M)`$.

For $`u\in U`$ choose $`y\in W`$ with least index $`u`$. Then $`y\in P_u\cap P_v`$, and $`y\in R_{pv}\subset P_r`$. By Lemma 1, $`R_{uv}\subset P_r`$. So the sets $`R_{uv}`$, $`u\in U`$, all lie in $`R_{vr}`$. Their sizes $`\theta(a_v-a_u)`$ are between $`\theta(f-M)\ge\theta f/2`$ and $`\theta f`$. For $`u\lt u'`$ in $`U`$, the intersection $`R_{uv}\cap R_{u'v}`$ lies in $`R_{uu'}`$ and has size at most $`\theta(a_{u'}-a_u)\le\theta M`$. By the Cauchy–Schwarz inequality for the function $`\sum_{u\in U}\mathbf 1_{R_{uv}}`$ on $`R_{vr}`$,

```math
\left(\frac{N\theta f}2\right)^2\le|R_{vr}|\,\left(N\theta f+N^2\theta M\right),\qquad\text{so}\qquad a_r-a_v\ge\frac{f^2}4\cdot\frac{N}{f+NM}\ge\frac{f^2}4\cdot\frac{f/(2M)}{3f/2}=\frac{f^2}{12M}.
```

The second inequality uses that $`N/(f+NM)`$ increases with $`N`$. $`\square`$

Put $`\psi(z)=2\log_{10/9}(1+\log_2z)`$ for $`z\ge 1`$. This is non-negative and non-decreasing.

**Lemma 3.** If $`z\ge 1`$ and $`z'\ge z\max(2,z/12)`$, then $`\psi(z')\ge\psi(z)+2`$.

*Proof.* Let $`\ell=\log_2z`$ and $`\ell'=\log_2z'`$. Since $`\log_212\lt 3.6`$, we have $`\ell'\ge\ell+\max(1,\ell-3.6)`$. If $`\ell\le 8`$ then $`(1+\ell')/(1+\ell)\ge 1+1/(1+\ell)\ge 10/9`$. If $`\ell\gt 8`$ then $`(1+\ell')/(1+\ell)\ge(2\ell-2.6)/(\ell+1)\gt 13.4/9\gt 10/9`$. $`\square`$

**Lemma 4.** For $`y\in P_p`$ let $`d_p(y)`$ be the number of $`u\gt p`$ with $`y\in P_u`$. Then $`\sum_{y\in P_p}d_p(y)\le(1+\psi(n))|P_p|`$.

*Proof.* Consider the nonempty sets $`R_{pv}`$, $`v\gt p`$. Their sizes are distinct. For $`u\lt v`$, Lemma 1 says that $`R_{pu}\cap R_{pv}=P_p\cap P_u\cap P_v`$ is empty or $`R_{pu}`$. So these sets form a laminar family, and $`R_{pu}\subsetneq R_{pv}`$ implies $`u\lt v`$. For $`y\in R=R_{pv}`$ let $`d_R(y)`$ be the number of $`u`$ with $`p\lt u\le v`$ and $`y\in P_u`$, which is the number of members of the laminar family that contain $`y`$ and are contained in $`R`$. Let $`f_R=a_v-a_p`$. We show by induction on $`|R|`$ that

```math
\sum_{y\in R}d_R(y)\le\sum_{y\in R}\left(1+\psi\left(\frac{f_R}{e_p(y)}\right)\right). \tag{4.1}
```

Let $`R_1,\dots,R_q`$ be the maximal members properly contained in $`R`$. They are disjoint. A point $`y\in R`$ outside all of them has $`d_R(y)=1`$. A point $`y\in R_i`$ has $`d_R(y)=1+d_{R_i}(y)`$. By induction it suffices to prove, for $`R'=R_i=R_{pv'}`$ and $`f=f_{R'}`$, $`f'=f_R`$,

```math
\sum_{y\in R'}\left(\psi\left(\frac{f'}{e_p(y)}\right)-\psi\left(\frac f{e_p(y)}\right)\right)\ge|R'|. \tag{4.2}
```

Note that $`1\le e_p(y)\le f`$ on $`R'`$. Let $`M`$ be a median of $`e_p`$ on $`R'`$: at least half of the points of $`R'`$ have $`e_p(y)\le M`$, and at least half have $`e_p(y)\ge M`$. Here $`p\lt v'\lt v`$ and $`P_p\cap P_{v'}\cap P_v=R'\ne\emptyset`$, so Lemma 2 gives $`f'/f\ge\max(2,f/(12M))`$. If $`e_p(y)\ge M`$, then $`z=f/e_p(y)\le f/M`$, and $`f'/e_p(y)=zf'/f\ge z\max(2,z/12)`$. By Lemma 3 such a point contributes at least 2 to (4.2). All other points contribute at least 0. This proves (4.2) and (4.1).

Each $`y\in P_p`$ with $`d_p(y)\ge 1`$ lies in exactly one maximal set $`R`$, and $`d_p(y)=d_R(y)`$. Since $`f_R/e_p(y)\le a_m\le n`$, summing (4.1) over the maximal sets gives the lemma. $`\square`$

*Proof of the upper bound in Theorem 1.* A family that is $`r`$-closed with $`r\ge 3`$ is 3-closed. Remove the empty set if it is present. By Theorem 2, applied to the subfamily of exceptional sets, there are at most $`2\sqrt{3(1-\theta)n/\theta}+1`$ sets that are not normal. Let $`m'`$ be the number of normal sets, and for $`y\in[n]`$ let $`k_y`$ be the number of normal $`p`$ with $`y\in P_p`$. Lemma 4 gives

```math
\sum_y\frac{k_y(k_y-1)}2=\sum_p\sum_{y\in P_p}d_p(y)\le(1+\psi(n))\sum_yk_y,\qquad\text{so}\qquad\sum_yk_y^2\le(3+2\psi(n))\sum_yk_y.
```

By Cauchy–Schwarz $`(\sum_yk_y)^2\le n\sum_yk_y^2`$, so $`\sum_yk_y\le(3+2\psi(n))n`$. The sizes of the normal sets are distinct positive integers, so $`\sum_yk_y=(1-\theta)\sum_{p}a_p\ge(1-\theta)m'^2/2`$. Altogether

```math
|\mathcal F|\le\sqrt{\frac{2(3+2\psi(n))\,n}{1-\theta}}+2\sqrt{\frac{3(1-\theta)n}\theta}+2=O_\theta(\sqrt{n\log\log n}).\qquad\square
```

## 5. Towers

For the lower bound we first build a system of partitions. A **tower** of height $`t`$ is a finite set $`X`$ with surjections $`\pi_k:X\to V_k`$, $`1\le k\le t`$, onto disjoint sets of the same size $`H`$, and integers $`L,G_2,\dots,G_t\ge 1`$, such that

- **(T1)** every fibre $`\pi_k^{-1}(v)`$ has size $`L`$,
- **(T2)** for $`j\lt k`$, $`v\in V_j`$, $`w\in V_k`$, the set $`\pi_j^{-1}(v)\cap\pi_k^{-1}(w)`$ is empty or has size $`G_k`$,
- **(T3)** if $`j\lt k`$, $`\pi_j(x)=\pi_j(y)`$ and $`\pi_k(x)=\pi_k(y)`$, then $`\pi_l(x)=\pi_l(y)`$ for all $`l\ge k`$.

**Lemma 5.** For all integers $`t\ge 2`$ and $`R\ge 1`$ there is a tower of height $`t`$ with $`G_2=1`$, with $`G_{k}`$ divisible by $`G_{k-1}`$ and $`G_k\ge RG_{k-1}`$ for $`3\le k\le t`$, with $`L\ge RG_t`$, and with

```math
L\le H\le(2tR)^{2^{t-1}}.
```

*Proof.* We define towers of heights $`1,2,\dots,t`$ with fibre sizes $`L_k`$ and numbers $`\zeta_k`$ of nodes per level. For height 1 take $`X=[R]`$ and $`\pi_1=\mathrm{id}`$, so $`L_1=1`$ and $`\zeta_1=R`$.

Let a tower $`X_k`$ of height $`k`$ with maps $`\pi_1,\dots,\pi_k`$ be given, and write $`z=\zeta_k`$. Identify each $`V_j`$ with $`\{0,\dots,z-1\}`$. Choose a prime $`Q`$ with $`kz\le Q\le 2kz`$, and distinct elements $`\sigma_{j,i}\in\mathbb F_Q`$ for $`1\le j\le k`$ and $`0\le i\lt z`$. Regard $`u\in\{0,\dots,z-1\}`$ also as an element of $`\mathbb F_Q`$. Let

```math
X_{k+1}=\{0,\dots,z-1\}\times\mathbb F_Q\times X_k,
```

```math
\pi'_j(u,v,x)=\left(\pi_j(x),\,v-\sigma_{j,\pi_j(x)}u\right)\quad(j\le k),\qquad\pi'_{k+1}(u,v,x)=(u,v).
```

So $`X_{k+1}`$ consists of $`zQ`$ copies of $`X_k`$, the copies are the fibres of level $`k+1`$, and a node $`(i,c)`$ of level $`j\le k`$ takes the part $`\pi_j^{-1}(i)`$ from each of the $`z`$ copies $`(u,c+\sigma_{j,i}u)`$. Each level has $`\zeta_{k+1}=zQ`$ nodes.

(T1): a node of level $`j\le k`$ has fibre size $`zL_k`$, and a copy has size $`|X_k|=zL_k`$. So $`L_{k+1}=\zeta_kL_k`$.

(T2) for levels $`j\lt k+1`$: a node of level $`j`$ takes nothing from a copy, or one part of size $`L_k`$. So the condition holds with $`G_{k+1}=L_k`$. For levels $`j\lt j'\le k`$: nodes $`(i,c)`$ and $`(i',c')`$ share the copies $`(u,v)`$ with $`v=c+\sigma_{j,i}u=c'+\sigma_{j',i'}u`$. As $`\sigma_{j,i}\ne\sigma_{j',i'}`$, there is at most one. In that copy the parts meet in 0 or $`G_{j'}`$ points by (T2) for $`X_k`$.

(T3): if two points of $`X_{k+1}`$ agree at levels $`j\lt j'\le k`$, then by the last argument they lie in the same copy $`(u,v)`$, so they agree at level $`k+1`$. By (T3) for $`X_k`$ their $`X_k`$-components agree at all levels $`l`$ with $`j'\le l\le k`$, and since $`(u,v)`$ is the same, so do their images under $`\pi'_l`$. If $`j'=k+1`$ there is nothing to prove.

So the numbers $`G_2,\dots,G_k`$ are kept and $`G_{k+1}=L_k`$. We have $`G_2=L_1=1`$. For $`k\ge 2`$ we get $`G_{k+1}/G_k=L_k/L_{k-1}=\zeta_{k-1}\ge R`$, and $`L_t/G_t=L_t/L_{t-1}=\zeta_{t-1}\ge R`$. Next, $`\zeta_{k+1}=\zeta_kQ\ge\zeta_k^2`$, so $`L_k\le\zeta_k`$ implies $`L_{k+1}=\zeta_kL_k\le\zeta_{k+1}`$. As $`L_1\le\zeta_1`$, this gives $`L=L_t\le\zeta_t=H`$. Finally $`\zeta_{k+1}\le 2k\zeta_k^2`$ gives $`2t\zeta_{k+1}\le(2t\zeta_k)^2`$ for $`k\lt t`$, so $`H\le 2t\zeta_t\le(2tR)^{2^{t-1}}`$. $`\square`$

## 6. The lower bound

Let $`\theta=\alpha/\beta`$ in lowest terms and $`\kappa=(\beta-\alpha)/\alpha`$. Fix $`t\ge 2`$, put $`R=3t\,(t+1)!`$, and take the tower of Lemma 5. Let $`V=V_1\cup\dots\cup V_t`$, so $`|V|=tH`$. Nodes $`p\in V_j`$ and $`q\in V_k`$ with $`j\lt k`$ are **linked** if $`p=\pi_j(x)`$ and $`q=\pi_k(x)`$ for some $`x\in X`$. By (T3) the set

```math
F(p,q)=\{p,q\}\cup\{\pi_l(x):l\gt k\}
```

does not depend on $`x`$. The **path** of $`x`$ is $`\{\pi_1(x),\dots,\pi_t(x)\}`$.

### 6.1 Sizes

Let $`\lambda`$ be a multiple of $`t`$ with $`\lambda\ge 2RtH`$. Put $`D_1=0`$ and, for $`k=2,\dots,t`$,

```math
\Sigma_k=\sum_{i=2}^{k-1}(i-1)\frac{G_k}{G_i}\Delta_i,\qquad D_k=D_{k-1}+tH+\lambda G_k+\Sigma_k,\qquad\Delta_k=D_k+tH-\lambda G_k=D_{k-1}+2tH+\Sigma_k.
```

All these numbers are non-negative multiples of $`t`$, and all are non-decreasing in $`\lambda`$. Put $`\eta_k=\Delta_k/(\lambda G_k)`$. Then

```math
\eta_k\le\frac{3\,k!}R\le 1\qquad(2\le k\le t). \tag{6.1}
```

Indeed $`2tH/(\lambda G_k)\le 1/R`$, so $`\eta_2\le 1/R`$. For $`k\ge 3`$ we have $`D_{k-1}\le\lambda G_{k-1}+\Delta_{k-1}\le 2\lambda G_{k-1}\le 2\lambda G_k/R`$, and by induction

```math
\eta_k\le\frac 3R+\sum_{i=2}^{k-1}(i-1)\eta_i\le\frac 3R\left(1+\sum_{i=2}^{k-1}(i\cdot i!-i!)\right)\le\frac 3R\left(1+(k!-2)\right)\le\frac{3\,k!}R.
```

Fix a bijection $`e:V\to\{0,\dots,tH-1\}`$ with $`e(v)\equiv k\pmod t`$ for $`v\in V_k`$. Let $`B`$ be a positive multiple of $`tH`$. For $`v\in V_k`$ put

```math
s(v)=B+D_k+e(v).
```

If $`p\in V_j`$, $`q\in V_k`$ and $`j\lt k`$, then $`s(q)-s(p)\gt D_k-D_{k-1}-tH\ge\lambda G_k\gt 0`$. So $`s`$ increases with the level.

### 6.2 Units

We define a finite collection of **units**. Each unit $`y`$ has a set $`K_y\subset V`$.

- For each $`x\in X`$ there are $`\lambda`$ units $`y`$ with $`K_y`$ equal to the path of $`x`$.
- For each linked pair $`(p,q)`$ there are $`\delta(p,q)`$ further units $`y`$ with $`K_y=F(p,q)`$.

For $`v\in V`$ let $`Y_v`$ be the set of units $`y`$ with $`v\in K_y`$. The numbers $`\delta`$ are chosen so that

```math
|Y_p\cap Y_q|=s(q)-s(p)\qquad\text{for every linked pair }(p,q),\ p\in V_j,\ q\in V_k,\ j\lt k. \tag{6.2}
```

By (T2) the units of the first kind contribute $`\lambda G_k`$ to the left side. A linked pair $`(u,w)`$ with $`\{p,q\}\subset F(u,w)`$ contributes $`\delta(u,w)`$. If $`w\in V_i`$, then $`i\le k`$, and $`i=k`$ forces $`w=q`$ and $`u=p`$. So (6.2) defines $`\delta(p,q)`$ by recursion on $`k`$:

```math
\delta(p,q)=s(q)-s(p)-\lambda G_k-\sum_{(u,w)\ne(p,q),\ \{p,q\}\subset F(u,w)}\delta(u,w).
```

**Claim.** $`0\le\delta(p,q)\le\Delta_k`$ for $`q\in V_k`$.

*Proof.* By induction on $`k`$. Fix levels $`h\lt i\lt k`$ and consider the pairs $`(u,w)\in V_h\times V_i`$ in the sum. Any $`x`$ with $`\pi_h(x)=u`$, $`\pi_i(x)=w`$ has a path containing $`F(u,w)`$, so it satisfies $`\pi_j(x)=p`$ and $`\pi_k(x)=q`$. Thus the sets $`\pi_h^{-1}(u)\cap\pi_i^{-1}(w)`$, which are disjoint for different $`(u,w)`$ and have $`G_i`$ elements, lie in a set of $`G_k`$ elements. There are at most $`G_k/G_i`$ of them. So the sum is between 0 and $`\Sigma_k`$. Now $`s(q)-s(p)\ge D_k-D_{k-1}-tH=\lambda G_k+\Sigma_k`$ gives $`\delta(p,q)\ge 0`$, and $`s(q)-s(p)\le D_k+tH`$ gives $`\delta(p,q)\le\Delta_k`$. $`\square`$

The sets $`Y_v`$ have the following properties.

1. If $`p\ne q`$ are not linked, then $`Y_p\cap Y_q=\emptyset`$. Every $`K_y`$ lies in the path of some $`x\in X`$, and two different nodes of a path are linked.
2. If $`p,q,w`$ have levels $`j\lt k\lt l`$ and $`Y_p\cap Y_q\cap Y_w\ne\emptyset`$, then $`Y_p\cap Y_q\subset Y_w`$. Some path contains $`p,q,w`$, so by (T3) every path that contains $`p`$ and $`q`$ contains $`w`$. Let $`y\in Y_p\cap Y_q`$. If $`K_y`$ is a path, then $`w\in K_y`$. Otherwise $`K_y=F(u,u')`$ with $`p,q\in F(u,u')`$. The node $`q`$ is not $`u`$, since $`u`$ has the lowest level in $`F(u,u')`$ and $`p`$ has a lower level than $`q`$. So the level of $`q`$ is at least the level of $`u'`$. Hence $`F(u,u')`$ contains the node of level $`l`$ of each path through $`u`$ and $`u'`$. Such a path contains $`F(u,u')`$, hence $`p`$ and $`q`$, hence $`w`$. So $`w\in K_y`$.
3. $`|Y_v|\le(1+1/t)\lambda L`$. The units of the first kind contribute $`\lambda L`$. For levels $`h\lt i`$, the pairs $`(u,w)\in V_h\times V_i`$ with $`v\in F(u,w)`$ correspond to disjoint sets of $`G_i`$ elements inside the fibre of $`v`$, so there are at most $`L/G_i`$ of them. By the claim and (6.1) the other units contribute at most

```math
\sum_{i=2}^t(i-1)\frac L{G_i}\Delta_i=\lambda L\sum_{i=2}^t(i-1)\eta_i\le\lambda L\cdot\frac 3R\sum_{i=2}^t(i-1)\,i!\le\lambda L\cdot\frac{3\,(t+1)!}R=\frac{\lambda L}t.
```

### 6.3 One block of sets

Suppose in addition that

```math
(1+1/t)\lambda L\le\kappa B. \tag{6.3}
```

Replace each unit by $`\alpha`$ points. For $`v\in V`$ let $`P_v`$ consist of the $`\alpha|Y_v|`$ points of the units in $`Y_v`$ and of $`(\beta-\alpha)s(v)-\alpha|Y_v|`$ further private points. This number is non-negative by property 3 and (6.3), because $`\alpha\kappa B=(\beta-\alpha)B\le(\beta-\alpha)s(v)`$. So $`|P_v|=(\beta-\alpha)s(v)`$.

### 6.4 The family

Let $`S`$ be a multiple of $`tH`$ with $`S\ge S_0`$, where $`S_0`$ is the least integer that is at least each of

```math
\frac{(2RH+1)(t+1)L}\kappa,\qquad t^2H,\qquad\frac{t^2L}\kappa.
```

For each $`B\in\{S,S+tH,\dots,2S-tH\}`$ let $`\lambda=\lambda_B=t\lfloor\kappa B/((t+1)L)\rfloor`$. This is a multiple of $`t`$, it satisfies (6.3), and $`\lambda_B\ge 2RtH`$ since $`\kappa B/((t+1)L)\ge 2RH`$. Build the block of 6.3 for $`B`$ and $`\lambda_B`$, with disjoint petals $`P_v`$ for different blocks. Let $`s_{\max}`$ be the largest value $`s(v)`$ in all blocks. Take a further set $`Z=\{z_1,z_2,\dots\}`$ of $`\alpha s_{\max}`$ points, disjoint from everything else. For each node $`v`$ of each block put

```math
A_v=\{z_1,\dots,z_{\alpha s(v)}\}\cup P_v,\qquad|A_v|=\beta s(v).
```

**The sizes are distinct.** In the block of $`B`$, the nodes of level $`k`$ have $`s(v)\equiv k\pmod t`$ and $`s(v)\in[B+D_k,B+D_k+tH)`$. Different levels have different residues. For equal levels in blocks $`B\lt B'`$ we have $`B'\ge B+tH`$, and $`D_k`$ is not smaller for $`B'`$ since $`\lambda_{B'}\ge\lambda_B`$. So the intervals are disjoint. Within one block and one level the numbers $`e(v)`$ differ.

**The number of sets** is $`\frac S{tH}\cdot tH=S`$.

**The family is $`r`$-closed $`\theta`$-intersecting for every $`r`$.** Let $`v_1,\dots,v_q`$, $`q\ge 2`$, be distinct nodes, ordered so that $`s(v_1)\lt\dots\lt s(v_q)`$. The sets $`A_{v_i}`$ share exactly $`\alpha s(v_1)=\theta|A_{v_1}|`$ points of $`Z`$. If $`P_{v_1}\cap\dots\cap P_{v_q}=\emptyset`$, the intersection has size $`\theta|A_{v_1}|`$. Otherwise the nodes belong to one block and there is a unit in all $`Y_{v_i}`$. So the $`v_i`$ lie on one path and have different levels, which increase with $`i`$ because $`s`$ increases with the level. By property 2 the set $`Y_{v_1}\cap Y_{v_2}`$ is contained in every $`Y_{v_i}`$. Private points lie in only one set. So the petals share exactly $`\alpha|Y_{v_1}\cap Y_{v_2}|=\alpha(s(v_2)-s(v_1))`$ points, and the intersection has size $`\alpha s(v_2)=\theta|A_{v_2}|`$.

**The number of points.** By (6.1), $`D_t\le 2\lambda G_t\le 2\lambda L/R\le 2\kappa B/R\le 4\kappa S/R`$. Also $`B\le 2S`$ and $`tH\le S/t`$.

- The set $`Z`$ has $`\alpha s_{\max}\le\alpha(3S+4\kappa S)`$ points.
- In one block the units of the first kind give $`\alpha\lambda|X|=\alpha\lambda LH\le\alpha\kappa BH\le 2(\beta-\alpha)SH`$ points.
- Every other unit lies in some $`Y_v`$, and by the proof of property 3 each $`Y_v`$ contains at most $`\lambda L/t`$ of them. As $`|V|=tH`$, they give at most $`\alpha\lambda LH\le 2(\beta-\alpha)SH`$ points in one block.
- Since $`\lambda\gt t(\kappa B/((t+1)L)-1)`$, we have $`\alpha|Y_v|\ge\alpha\lambda L\ge(\beta-\alpha)B\,t/(t+1)-\alpha tL`$. So $`A_v`$ has at most $`(\beta-\alpha)(B/(t+1)+D_t+tH)+\alpha tL`$ private points. For the $`tH`$ nodes of one block this is at most

```math
(\beta-\alpha)H\left(\frac{2St}{t+1}+\frac{4\kappa St}R+t^2H\right)+\alpha t^2LH\le(\beta-\alpha)SH(4+4\kappa),
```

where we used $`R\ge t`$, $`t^2H\le S`$ and $`\alpha t^2L\le\alpha\kappa S=(\beta-\alpha)S`$.

There are $`S/(tH)`$ blocks, and $`S\le S^2/t`$. So the total number of points is at most

```math
\frac{K_\theta S^2}t,\qquad K_\theta=(\beta-\alpha)(8+4\kappa)+\alpha(3+4\kappa). \tag{6.4}
```

### 6.5 Conclusion

For large $`n`$ put $`t=\lfloor\frac12\log_2\log_2n\rfloor`$. Then $`2^{t}\le\sqrt{\log_2n}`$, and Lemma 5 gives

```math
\log_2H\le 2^{t-1}\log_2(2tR)=O\left(\sqrt{\log n}\,(\log\log n)^2\right)=o(\log n).
```

As $`L\le H`$ and $`R\le 3t(t+1)!`$, also $`S_0=n^{o(1)}`$. Let $`S`$ be the largest multiple of $`tH`$ with $`K_\theta S^2/t\le n`$. For large $`n`$ we have $`S\ge S_0`$ and $`S\ge\frac12\sqrt{tn/K_\theta}`$. By (6.4) the family of 6.4 fits into $`[n]`$, and it has

```math
S\ge\frac12\sqrt{\frac{tn}{K_\theta}}\ge c\sqrt{n\log\log n}
```

members with distinct sizes. This proves the lower bound in Theorem 1. $`\square`$

## 7. Remarks

- The constants come out explicit but far apart. The value of $`\lim f_{r,\theta}(n)/\sqrt{n\log\log n}`$, if it exists, is not determined here.
- The upper bound uses only pairs and triples. For $`r=2`$, that is for $`\theta`$-intersecting families with distinct sizes and no condition on triples, nothing is claimed apart from Theorem 2.
- The reason for the double logarithm is Lemma 2. If a typical point lies in many petals of sizes $`a_{i_1}\lt a_{i_2}\lt\dots`$, then the differences $`a_{i_k}-a_{i_1}`$ are roughly squared at each step. The tower of Section 5 attains this growth.
- [check_construction.py](check_construction.py) builds the towers and full families for small parameters. It checks all pairs and triples, random larger tuples, Lemma 1 (parts 1 and 2), Lemma 2 and inequality (4.1), and the inequalities of 6.1 and 6.2 for $`t\le 9`$. The proof does not depend on it.
