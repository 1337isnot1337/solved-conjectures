# The lattice constant is also below 2

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

[PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/separable-packing-constant/PROOF.md) shows $`\gamma(X)\lt2`$ for separable and for super-reflexive spaces. Here the 2-separated set is chosen to be a subgroup. Notation, lemma numbers and equation numbers without further comment refer to PROOF.md.

**Theorem 3.** Let $`X`$ be an infinite-dimensional Banach space.

1. If $`X`$ is separable, then $`\gamma^*(X)\lt2`$. If it also contains a copy of $`c_0`$, then $`\gamma^*(X)\le16/9`$.
2. If $`X`$ is super-reflexive, then $`\gamma^*(X)\le2-\Delta(1/3)/20`$ for the modulus of convexity $`\Delta`$ of any equivalent uniformly convex norm.

The bound $`\gamma^*(X)\le2`$ for all infinite-dimensional $`X`$ is due to De Bernardi, Russo and Somaglia. Since $`\gamma\le\gamma^*`$, Theorem 3 contains Theorems 1 and 2 for infinite-dimensional Banach spaces.

## 1. Adding one generator

As before $`R=2-\varepsilon`$ and $`t=2-2\varepsilon`$. In this section $`0\lt\varepsilon\le1/8`$.

**Lemma 1.** Let $`Z\subseteq X`$ be a subspace, $`D\subseteq Z`$ a 2-separated subgroup, and $`x\in Z`$ with $`\|x+g\|\gt R`$ for all $`g\in D`$. Let $`u\in B_X`$ satisfy

- (i) $`\|q+u\|\ge\frac34`$ for all $`q\in Z`$, and
- (ii) $`\|w+2tu\|\ge4+2\varepsilon`$ for all $`w\in D\setminus\{0\}`$.

Then there is $`d=y+su`$ with $`y\in Z`$ and $`t\le|s|\le t+\varepsilon`$ such that $`\|d-x\|\le R`$ and $`D+\mathbb Zd`$ is 2-separated.

*Proof.* Apply Lemma 2.1 to the set $`D=-D`$. If distinct $`f,g\in D`$ satisfied (2.1), then $`\|(g-f)+2tu\|\lt4+2\varepsilon`$, against (ii). So there is $`d=x+\sigma tu+a`$ with $`\|d-x\|\le R`$ and $`\|d-g\|\ge2`$ for all $`g\in D`$. By the proof of Lemma 2.1, either $`a=0`$ or $`a=\varepsilon z/\|z\|`$ with $`z=x-f+\sigma tu`$, $`f\in D`$ and $`\|z\|\gt R\gt t`$. Hence $`d=y+su`$ with $`y\in Z`$ and $`s=\sigma t`$ or $`s=\sigma t(1+\varepsilon/\|z\|)`$, which gives the bounds on $`|s|`$.

Let $`g\in D`$ and $`k\in\mathbb Z\setminus\{0\}`$. If $`k=\pm1`$, then $`\|g+kd\|\ge2`$ by the above. If $`|k|\ge2`$, then (i) gives

```math
\|g+kd\|=|ks|\,\left\|\frac{g+ky}{ks}+u\right\|\ge2t\cdot\tfrac34=3-3\varepsilon\gt2 .
```

So every nonzero element of $`D+\mathbb Zd`$ has norm at least 2. ∎

**Lemma 2.** Let $`\tau:X\to[0,\infty)`$ be convex with $`\tau(0)\le1`$, let $`W\subseteq X`$ be a subspace, $`v\in X`$ and $`\delta\gt0`$. If $`\tau(q+\frac12\varsigma v)\ge1+\delta`$ for all $`q\in W`$ and $`\varsigma=\pm1`$, then $`\tau(q+cv)\ge1+\delta`$ for all $`q\in W`$ and all real $`c`$ with $`|c|\ge\frac12`$.

*Proof.* Let $`\lambda=1/(2|c|)\in(0,1]`$ and let $`\varsigma`$ be the sign of $`c`$. Then $`\lambda q+\frac12\varsigma v=\lambda(q+cv)+(1-\lambda)0`$, so $`1+\delta\le\lambda\tau(q+cv)+1-\lambda`$. Thus $`\tau(q+cv)\ge1+\delta/\lambda\ge1+\delta`$. ∎

## 2. Super-reflexive spaces

Use the notation of Section 3 of PROOF.md: $`h`$, $`L`$, $`Y_*`$, $`\delta=\eta=\Delta_0/10`$ and $`\varepsilon=\delta/2`$. Let $`(x_\alpha)_{\alpha\lt\kappa}`$ be dense in $`X`$. We build an increasing chain of 2-separated subgroups $`D_\alpha`$, starting from $`D_{\lt0}=\{0\}`$, and write $`D_{\lt\alpha}=\bigcup_{\beta\lt\alpha}D_\beta`$ for $`\alpha\gt0`$. At stage $`\alpha`$ do nothing, with $`u_\alpha=0`$, if $`x_\alpha`$ has distance at most $`R`$ from $`D_{\lt\alpha}`$. Otherwise let $`Y_\alpha`$ be the closed span of $`Y_*\cup D_{\lt\alpha}\cup\{x_\beta:\beta\le\alpha\}\cup\{u_\beta:\beta\lt\alpha\}`$. Each stage adds at most one generator, so $`Y_\alpha\in\mathcal Y`$. Choose $`u_\alpha\in B_X`$ with $`d(u_\alpha,Y_\alpha)\ge L-\eta`$. We check Lemma 1 for $`Z=Y_\alpha`$, $`D=D_{\lt\alpha}`$, $`x=x_\alpha`$ and $`u=u_\alpha`$.

(i) For $`q\in Y_\alpha`$ we have $`L-\eta\le d(u_\alpha,Y_\alpha)=d(q+u_\alpha,Y_\alpha)\le\|q+u_\alpha\|h(Y_\alpha)`$. So $`\|q+u_\alpha\|\ge(L-\eta)/(L+\eta)\ge0.9/1.1\gt\frac34`$, since $`L\ge1`$ and $`\eta\le1/10`$.

(ii) Let $`w\in D_{\lt\alpha}\setminus\{0\}`$. Write $`w`$ as an integer combination of the generators and let $`d_\beta=y_\beta+s_\beta u_\beta`$ be the last one with a nonzero coefficient $`k`$. All earlier generators and $`y_\beta`$ lie in $`Y_\beta`$, so $`w=q+ks_\beta u_\beta`$ with $`q\in Y_\beta`$. Lemma 3.1 says that $`\|q'+\frac12\varsigma u_\beta+u_\alpha\|\gt1+\delta`$ for all $`q'\in Y_\beta`$. Apply Lemma 2 with $`\tau(p)=\|p+u_\alpha\|`$ and $`W=Y_\beta`$. As $`|ks_\beta|/(2t)\ge\frac12`$, we get $`\|w/(2t)+u_\alpha\|\ge1+\delta=1+2\varepsilon`$. Hence $`\|w+2tu_\alpha\|\ge(4-4\varepsilon)(1+2\varepsilon)\ge4+3\varepsilon`$, by the identity at the end of Lemma 2.2.

Lemma 1 gives $`d_\alpha`$, and we put $`D_\alpha=D_{\lt\alpha}+\mathbb Zd_\alpha`$. The union of the $`D_\alpha`$ is a 2-separated subgroup at distance at most $`R`$ from every $`x_\alpha`$, so it is $`R'`$-dense for every $`R'\gt R`$. Hence $`\gamma^*(X)\le R=2-\Delta_0/20`$. ∎

## 3. Separable spaces without $`c_0`$

By Proposition 4.2 property (S) holds with some $`\delta\in(0,1/2]`$ and $`(v_j)`$ in $`B_X`$. We first improve the sequence.

**Lemma 3.** Let $`\delta_1=\delta/2`$. There is a sequence $`(v_j)`$ in $`B_X`$ such that $`\lambda(q)=\lim_j\|q+v_j\|`$ exists for all $`q\in X`$, and for all $`q\in X`$ and $`\varsigma=\pm1`$

```math
\lambda(q)\ge\tfrac{16}{17},\qquad \liminf_{k\to\infty}\lambda\bigl(q+\tfrac12\varsigma v_k\bigr)\ge1+\delta_1 .
```

*Proof.* Start with the sequence from (S). By separability a subsequence has the limits $`\lambda(q)`$ for all $`q`$, and (S) passes to subsequences. Let $`\rho=\inf_q\lambda(q)`$, so $`\rho\le\lambda(0)\le1`$. If $`\lambda(q)\lt r`$, then $`\|q+v_k\|\lt r`$ for all large $`k`$, so $`\|\frac32q+\frac12v_k+v_j\|\lt\frac32r`$ for all large $`j,k`$. By (S) this forces $`\frac32r\ge1+\delta`$. Hence $`\rho\ge\frac23`$.

Let $`\eta=\delta/8\le1/16`$ and choose $`q_0`$ with $`\lambda(q_0)\lt\rho(1+\eta)`$. Put $`v'_j=(q_0+v_j)/(\rho(1+\eta))`$, which lies in $`B_X`$ for large $`j`$. For the new sequence the limit function is at least $`1/(1+\eta)\ge16/17`$ everywhere. Moreover $`q+\frac12\varsigma v'_k+v'_j`$ equals $`(q'+\frac12\varsigma v_k+v_j)/(\rho(1+\eta))`$ for a vector $`q'`$ that depends only on $`q`$ and $`\varsigma`$. So the second quantity is at least $`(1+\delta)/(1+\eta)\ge1+\delta/2`$, because $`(1+\frac\delta2)(1+\frac\delta8)\le1+\delta`$. ∎

Fix this sequence and put $`\varepsilon=\delta_1/8`$. Let $`(x_n)_{n\ge1}`$ be dense in $`X`$ and $`D_0=\{0\}`$. At stage $`n`$ let $`D=D_{n-1}`$, a finitely generated 2-separated group. If $`x_n`$ has distance at most $`R`$ from $`D`$, let $`D_n=D`$. Otherwise let $`Z_n`$ be the span of $`D`$, of $`x_n`$, and of all vectors $`v_{j_m}`$ and spaces $`Z_m`$ used at earlier stages $`m`$. It is finite-dimensional. We choose an index $`j=j_n`$ so large that three conditions hold.

- (i) $`\|q+v_j\|\ge\frac34`$ for all $`q\in Z_n`$. This is clear if $`\|q\|\ge2`$. On the compact set $`\{q\in Z_n:\|q\|\le2\}`$ the 1-Lipschitz functions $`\|q+v_j\|`$ converge uniformly to $`\lambda\ge16/17`$.
- (ii) $`\|w+2tv_j\|\ge4+2\varepsilon`$ for all $`w\in D\setminus\{0\}`$. This is clear if $`\|w\|\ge9`$, as $`2t\lt4`$ and $`2\varepsilon\lt1`$. Only finitely many $`w\in D`$ have $`\|w\|\lt9`$, since $`D`$ is 2-separated in a finite-dimensional space. For such a $`w`$ let $`d_m=y_m+s_mv_{j_m}`$ be the last generator with nonzero coefficient $`k`$. Then $`w=q+ks_mv_{j_m}`$ with $`q\in Z_m`$ and $`|ks_m|\ge t`$. By (iii) at stage $`m`$ and Lemma 2 with $`\tau=\lambda`$ and $`W=Z_m`$, $`\lambda(w/(2t))\ge1+\delta_1/2`$. Since $`(4+2\varepsilon)/(2t)\le1+2\varepsilon=1+\delta_1/4`$, the inequality holds for all large $`j`$.
- (iii) $`\lambda(q+\frac12\varsigma v_j)\ge1+\delta_1/2`$ for all $`q\in Z_n`$ and $`\varsigma=\pm1`$. If $`\|q\|\ge3`$, the left side is at least $`3-\frac12-1=\frac32`$. On $`\{q\in Z_n:\|q\|\le3\}`$ use Lemma 3 and a finite $`\delta_1/8`$-net. Both $`\lambda`$ and the norm are 1-Lipschitz.

Lemma 1 with $`Z=Z_n`$ and $`u=v_j`$ gives $`d_n=y_n+s_nv_{j_n}`$, and we put $`D_n=D+\mathbb Zd_n`$. The union of the $`D_n`$ is a 2-separated subgroup that is $`R'`$-dense for every $`R'\gt R`$. Hence $`\gamma^*(X)\le2-\varepsilon`$. ∎

## 4. Separable spaces containing $`c_0`$

Let $`0\lt\varepsilon\lt2/9`$ and choose $`\Lambda,c,\theta`$ as in Section 5 of PROOF.md, with (5.1). We also take $`\Lambda`$ and $`c`$ close enough to $`1`$ and $`0`$ that $`t-c\ge\Lambda`$, which is possible because $`t\gt14/9`$. Let $`u_i,\varphi_i,\varphi`$ be as there. So $`\|\varphi_i\|\le\Lambda`$, $`\varphi_i(u_j)=\delta_{ij}`$, $`\varphi_i\to\varphi`$ weak*, and $`\|\sum_{i\in I}\pm u_i\|\le1`$ for finite $`I`$.

We build generators $`d_1,d_2,\dots`$, groups $`D_b=\mathbb Zd_1+\cdots+\mathbb Zd_b`$ with $`D_0=\{0\}`$, and finite sets $`\varnothing=I_0\subseteq I_1\subseteq I_2\subseteq\cdots\subseteq\mathbb N`$. Let

```math
M_b=\#\{g\in D_b:\|g\|\le16\},\qquad K_b=2\bigl\lceil b+3+\log_2(14M_{b-1})\bigr\rceil .
```

The number $`K_b`$ is known before $`d_b`$ is chosen. We keep the following true.

- (A) $`D_b`$ is 2-separated.
- (B) If $`w\in D_b\setminus D_{b-1}`$ and $`\|w\|\lt8`$, then $`|\varphi_i(w)|\ge2\theta`$ for at least $`K_b`$ indices $`i\in I_b`$.
- (C) At most $`14M_{b-1}`$ elements $`w\in D_b\setminus D_{b-1}`$ satisfy $`\|w\|\lt8`$.

Suppose this is done up to $`b-1`$ and let $`x=x_n`$ be the next member of the dense sequence with $`\|x+g\|\gt R`$ for all $`g\in D=D_{b-1}`$. Let $`Y=\mathop{\mathrm{span}}(D\cup\{x\})`$, a finite-dimensional space. Let $`I_b=I_{b-1}\cup J`$, where $`J`$ is finite, lies above $`I_{b-1}`$, and starts so late that

```math
|\varphi_i(p)-\varphi(p)|\le c\qquad\text{for all }i\in J\text{ and }p\in Y\text{ with }\|p\|\le11 .
```

Choose signs $`(s_i)_{i\in I_b}`$ uniformly at random and let $`v=\sum_{i\in I_b}s_iu_i`$.

*Blocking elements.* Let $`G=\{g\in D:\|x+g\|\lt4\}`$, a finite set. For $`g\in G`$ let $`N_g=\#\{i\in I_b:|\varphi_i(x+g)|\ge\theta\}`$. As in Section 5 of PROOF.md, $`\|x+g+tv\|\lt2+\varepsilon`$ has probability at most $`2^{-N_g}`$. If $`G\ne\varnothing`$, let $`e\in G`$ minimise $`N_g`$. For $`g\in G\setminus\{e\}`$ let $`a\le b-1`$ be the least index with $`g-e\in D_a`$. Then $`\|g-e\|\lt8`$, and by (B) at least $`K_a`$ indices $`i\in I_a`$ satisfy $`|\varphi_i(g-e)|\ge2\theta`$. Each of them is counted in $`N_g`$ or in $`N_e`$. So $`2N_g\ge N_g+N_e\ge K_a`$. By (C) at most $`14M_{a-1}`$ elements $`g`$ have a given $`a`$. Therefore

```math
\sum_{g\in G\setminus\{e\}}2^{-N_g}\le\sum_{1\le a\lt b}14M_{a-1}2^{-K_a/2}\le\sum_{a\ge1}2^{-(a+3)}=\tfrac18 .
```

*Choice of signs.* With probability at least $`\frac78`$ we have $`\|x+g+tv\|\ge2+\varepsilon`$ for all $`g\in G\setminus\{e\}`$. With probability at least $`\frac12`$ we have $`\|x+e+tv\|\ge\|x+e\|\gt R`$, by symmetry. If $`J`$ is large, then with probability at least $`\frac78`$ each of the two signs occurs at least $`K_b`$ times among $`(s_i)_{i\in J}`$. Fix signs with all three properties. If $`G=\varnothing`$, there is no $`e`$, and only the last property is needed.

If $`G\ne\varnothing`$, let $`z=x+e+tv`$ and $`d_b=x+tv+\varepsilon z/\|z\|`$. Otherwise let $`d_b=x+tv`$. Then $`\|d_b-x\|\le R`$, and $`d_b=y+sv`$ with $`y\in Y`$ and $`t\le s\le t+\varepsilon`$, because $`\|z\|\gt R\gt t`$.

*Verification.* First let $`g\in D`$. If $`g=e`$, then $`\|g+d_b\|=\|z\|+\varepsilon\gt2`$. If $`g\in G\setminus\{e\}`$, then $`\|g+d_b\|\ge2+\varepsilon-\varepsilon=2`$. If $`g\notin G`$, then $`\|g+d_b\|\ge4-t-\varepsilon\gt2`$.

Now let $`w=g+kd_b`$ with $`g\in D`$ and $`k\ne0`$, and put $`p=(g+ky)/k\in Y`$, so that $`w=k(p+sv)`$. If $`\|p\|\gt11`$, then $`\|w\|\ge|k|(11-s)\gt9|k|`$. If $`\|p\|\le11`$, take any $`i\in J`$ for which $`s_i`$ is the sign of $`\varphi(p)`$, either sign being allowed if $`\varphi(p)=0`$. Then

```math
|\varphi_i(w)|=|k|\,|\varphi_i(p)+ss_i|\ge|k|\bigl(|\varphi(p)|-c+s\bigr)\ge|k|(t-c). \tag{1}
```

In both cases $`\|w\|\ge|k|`$, because $`(t-c)/\Lambda\ge1`$. For $`|k|\ge2`$ this gives $`\|w\|\ge2`$. With the case $`k=\pm1`$ above, (A) holds for $`D_b`$.

If $`\|w\|\lt8`$, then $`\|p\|\le11`$, and (1) holds for at least $`K_b`$ indices. As $`t-c\ge2\theta`$ by (5.1), this is (B). Also $`1\le|k|\le7`$. For fixed $`k`$ any two elements $`g`$ with $`\|g+kd_b\|\lt8`$ differ by an element of $`D_{b-1}`$ of norm less than 16. So there are at most $`M_{b-1}`$ of them, and (C) follows.

The union of the groups $`D_b`$ is a 2-separated subgroup at distance at most $`R`$ from every $`x_n`$, so it is $`R'`$-dense for every $`R'\gt R`$. Hence $`\gamma^*(X)\le2-\varepsilon`$ for every $`\varepsilon\lt2/9`$. ∎
