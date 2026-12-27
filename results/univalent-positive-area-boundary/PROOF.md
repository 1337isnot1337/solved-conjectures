# A univalent power series with absolutely convergent coefficients whose boundary curve has positive area

**Prior work (noted 27 December 2026).** The Kiwi collection by Adrián Vázquez Velasco and contributors posted a [complete proof](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/04b212e504d03e8a8639e892fe431fcc6d25dd0b/research/opus-research/univalent-wiener-osgood/PROOF.md) of the same answer on 25 December 2026, two days before this one. Its function is also injective on the closed disc, so the boundary is a Jordan curve. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/univalent-positive-area-boundary/REVIEW.md#earlier-work) compares the two proofs.

## Question

Let $`D`$ be the open unit disc and $`T`$ the unit circle. The class $`S`$ consists of the univalent analytic functions $`f`$ in $`D`$ with $`f(0)=0`$ and $`f'(0)=1`$. The following is Problem 6.19 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

> If $`f(z)=\sum_{n=1}^\infty a_nz^n`$ is analytic in $`D`$ and $`\sum_{n=1}^\infty|a_n|<+\infty`$, can $`f(z)`$ map the unit circle $`T`$ onto a curve of positive two-dimensional measure if (a) $`f(z)`$ in $`S`$, (b) more generally, $`f'(z)\ne0`$ in $`D`$?

## Result

**Theorem 1.** There is a univalent function $`f(z)=\sum a_nz^n`$ in $`D`$ with $`\sum|a_n|\lt\infty`$ such that $`f(T)`$ has positive area.

After the normalization $`(f-f(0))/f'(0)`$ the function is in $`S`$. So the answer to (a), and therefore to (b), is yes.

*Idea.* The image of $`f`$ is a thin neighbourhood of a tree. The tree branches like the letter H at every scale, and its nodes accumulate at every point of a Cantor set $`K`$ of positive area. So $`K`$ is in the closure of the image. In stage $`j`$ we attach $`2^j`$ thin channels of length about $`2^{-j/2}`$. If the Taylor coefficients of these $`2^j`$ pieces were added without cancellation, or like random numbers, then stage $`j`$ would contribute about $`2^{j/2}`$ or $`1`$ to $`\sum|a_n|`$. But the positions of the channels on $`T`$ and their directions have a product structure. Because of this the contribution is only of order $`2^{-j/2}(4/\pi)^j`$, and $`4/(\pi\sqrt2)\lt1`$.

For an absolutely convergent power series $`g=\sum b_nz^n`$ we write $`\|g\|_A=\sum|b_n|`$. Then $`|g|\le\|g\|_A`$ on the closed disc $`\overline D`$. For a set $`X\subset\mathbb C`$ let $`N_\eta(X)`$ be the open $`\eta`$-neighbourhood. “Univalent on $`\overline D`$” means analytic and univalent in a neighbourhood of $`\overline D`$.

## 1. The tree

*Rectangles.* Let $`\tau_j=2^{-j}/100`$ for $`j\ge1`$, and let $`a_0=1`$, $`a_j=(1-\tau_j)a_{j-1}/\sqrt2`$ and $`b_j=\sqrt2a_j`$. An *address* of length $`j`$ is a word $`\varepsilon=\varepsilon_1\dots\varepsilon_j`$ with letters $`\pm1`$. For $`j\ge1`$ let $`\varepsilon'`$ be the word without the last letter. To each address we assign a direction $`u_\varepsilon`$ and a centre $`c_\varepsilon`$. For the empty word $`u_\emptyset=-i`$ and $`c_\emptyset=0`$, and

```math
u_\varepsilon=i\varepsilon_ju_{\varepsilon'},\qquad c_\varepsilon=c_{\varepsilon'}+\tfrac12b_{j-1}u_\varepsilon\qquad(|\varepsilon|=j\ge1).
```

Let $`R_\varepsilon`$ be the closed rectangle with centre $`c_\varepsilon`$, half-length $`a_j`$ in the direction $`u_\varepsilon`$ and half-length $`b_j`$ in the perpendicular direction. The *axis* of $`R_\varepsilon`$ is the line $`c_\varepsilon+\mathbb Ru_\varepsilon`$. We have $`a_{j}=(1-\tau_{j})b_{j-1}/2`$ and $`b_{j}=(1-\tau_{j})a_{j-1}`$. So for $`|\varepsilon|=j\ge1`$ the rectangle $`R_\varepsilon`$ lies in the half of $`R_{\varepsilon'}`$ on the side $`u_\varepsilon`$ of the axis of $`R_{\varepsilon'}`$, and

- its distance from the axis of $`R_{\varepsilon'}`$ is $`\frac12\tau_jb_{j-1}=\tau_ja_{j-1}/\sqrt2`$, and
- its distance from the complement of $`R_{\varepsilon'}`$ is the minimum of $`\frac12\tau_jb_{j-1}`$ and $`\tau_ja_{j-1}`$, that is also $`\tau_ja_{j-1}/\sqrt2`$.

Let $`K=\bigcap_j\bigcup_{|\varepsilon|=j}R_\varepsilon`$. The $`2^j`$ rectangles of generation $`j`$ are disjoint, and their total area is $`4\sqrt2\,2^ja_j^2=4\sqrt2\prod_{l\le j}(1-\tau_l)^2`$. So $`K`$ is a compact set of area at least $`4\sqrt2(1-0.02)>5`$. Note that $`a_j\le2^{-j/2}`$.

*Arcs.* Let $`r_j=\tau_ja_{j-1}/10`$ for $`j\ge1`$, and let $`q_\varepsilon=c_\varepsilon-r_{j+1}u_\varepsilon`$ for $`|\varepsilon|=j\ge0`$. For $`|\varepsilon|=j\ge1`$ let $`C_\varepsilon`$ be the following arc from $`q_{\varepsilon'}`$ to $`q_\varepsilon`$. It begins with a quarter of a circle of radius $`r_j`$, with initial direction $`u_{\varepsilon'}`$ and final direction $`u_\varepsilon`$. This ends at $`c_{\varepsilon'}+r_ju_\varepsilon`$. Then it follows the segment to $`q_\varepsilon`$, which has the direction $`u_\varepsilon`$. All arcs of generation $`j`$ have the same length $`L_j`$, and

```math
0.9\cdot\tfrac12b_{j-1}\le L_j\le2\cdot\tfrac12b_{j-1}\le2\cdot2^{-j/2}.
```

With constant speed, $`C_\varepsilon(t)=q_{\varepsilon'}+L_j\int_0^tu_{\varepsilon'}e^{i\varepsilon_j\varphi_j(\tau)}d\tau`$ for $`0\le t\le1`$, where $`\varphi_j(t)=\min(L_jt/r_j,\pi/2)`$. We have $`\varphi_j(t)=\pi/2`$ for $`t\ge\frac1{10}`$. Let $`C_\emptyset=\{q_\emptyset\}`$.

**Lemma 2.** *Let $`m_j=\tau_{j+1}a_j/\sqrt2`$. If $`|\delta|\le|\varepsilon|`$ and $`\delta\ne\varepsilon`$, then $`\mathrm{dist}(R_\varepsilon,C_\delta)\ge m_{|\delta|}`$. If $`|\delta|\ge1`$, then the quarter circle of $`C_\delta`$ has distance at least $`m_{|\delta|-1}-r_{|\delta|}>0`$ from $`R_\delta`$, and so $`C_\delta\cap R_\delta`$ lies on the axis of $`R_\delta`$.*

*Proof.* The numbers $`m_j`$ decrease. By the facts above every child of a rectangle $`R_\delta`$ of generation $`l`$ has distance $`m_l`$ from the axis of $`R_\delta`$ and from the complement of $`R_\delta`$.

Let $`|\delta|=l\ge1`$. The quarter circle of $`C_\delta`$ has distance at most $`r_l`$ from the axis of $`R_{\delta'}`$, and $`R_\delta`$ has distance $`m_{l-1}`$ from this axis. Here $`r_l=\frac{\sqrt2}{10}m_{l-1}\lt m_{l-1}`$. The rest of $`C_\delta`$ lies on the segment from $`c_{\delta'}`$ to $`c_\delta`$, which is on the axis of $`R_\delta`$. This is the second assertion.

Let $`\delta`$ be a prefix of $`\varepsilon`$ and $`|\delta|=l\lt|\varepsilon|`$. Then $`R_\varepsilon`$ lies in a child of $`R_\delta`$. The points of $`C_\delta`$ are on the axis of $`R_\delta`$ or outside $`R_\delta`$. (For $`l=0`$ the point $`q_\emptyset`$ is on the axis.) So the distance is at least $`m_l`$.

Let $`\delta`$ be no prefix of $`\varepsilon`$, and let $`k\lt|\delta|`$ be the length of the longest common prefix $`p`$. Then $`R_\varepsilon`$ lies in one child of $`R_p`$, and $`C_\delta`$ lies in $`R_{\delta'}`$, on the axis of $`R_p`$ or on the other side of it. So the distance is at least $`m_k\ge m_{|\delta|}`$. ∎

*Neighbourhoods.* We fix positive numbers $`\eta_0\ge\eta_1\ge\cdots`$ with $`\eta_j\le r_{j+1}/10`$ and $`\eta_j\le8^{-j}`$, such that the total area of the sets $`N_{\eta_{|\delta|}}(C_\delta)`$ over all addresses $`\delta`$ is less than 1. Since $`r_{j+1}=\frac{\sqrt2}{10}m_j`$, we have $`\eta_j\lt0.015\,m_j`$.

## 2. Attaching channels

Let $`\zeta\in T`$, let $`v:[0,1]\to\mathbb C`$ be continuous, let $`s_0\ge0`$, $`w>0`$ and $`s_1=s_0+1/w`$. We put

```math
G(z)=G[\zeta,v,s_0,w](z)=w\int_{s_0}^{s_1}\frac{v(w(\sigma-s_0))}{1+e^\sigma(1-z\bar\zeta)}\,d\sigma . \tag{1}
```

The integrand has a pole at $`z=(1+e^{-\sigma})\zeta`$. So $`G`$ is analytic in a neighbourhood of $`\overline D`$. Also $`G(\zeta)=\int_0^1v`$. If $`\zeta`$ is fixed, we write $`x=1-z\bar\zeta`$. For $`z\in\overline D`$ we have $`\mathop{\mathrm{Re}}x\ge\frac12|x|^2`$.

**Lemma 3.** *Let $`f`$ be univalent on $`\overline D`$. Let $`\zeta_1,\dots,\zeta_M\in T`$ be different points and $`A_i=\zeta_if'(\zeta_i)`$. Let $`\gamma_1,\dots,\gamma_M:[0,1]\to\mathbb C`$ be injective $`C^1`$ arcs with $`\gamma_i(0)=f(\zeta_i)`$ whose derivatives are Lipschitz, have no zeros and are constant on $`[\frac34,1]`$. Suppose that the arcs are pairwise disjoint, that $`\gamma_i((0,1])`$ does not meet $`f(\overline D)`$, and that $`|\arg(\gamma_i'(0)/A_i)|\le\frac1{10}`$. Let*

```math
F=f+\sum_{i=1}^MG_i,\qquad G_i=G[\zeta_i,\gamma_i',s_0,w].
```

*For all $`s_0\ge0`$ and $`\eta>0`$ there is $`w^*>0`$ such that the following holds for $`0\lt w\le w^*`$.*

- *(a) $`F`$ is univalent on $`\overline D`$.*
- *(b) For every $`z\in\overline D`$ the point $`F(z)`$ has distance at most $`\eta`$ from $`f(z)`$ or from some $`\gamma_i`$.*
- *(c) $`|F(\zeta_i)-\gamma_i(1)|\le\eta`$ and $`|\arg(\zeta_iF'(\zeta_i)/\gamma_i'(1))|\le\eta`$.*
- *(d) Let $`\varrho_i`$ be half the distance of $`\gamma_i(1)`$ from $`f(\overline D)\cup\bigcup_{k\ne i}\gamma_k\cup\gamma_i([0,\frac78])`$. There is no $`z\in\overline D`$ with $`0\lt|F(z)-F(\zeta_i)|\le\varrho_i`$ and $`|\arg((F(z)-F(\zeta_i))/\gamma_i'(1))|\le\frac\pi3`$.*

The proof is in Section 5. The image of $`F`$ is approximately the image of $`f`$ with a channel of width $`\pi w|\gamma_i'|`$ along each $`\gamma_i`$.

## 3. The Taylor coefficients of one stage

Let $`q_\sigma=e^\sigma/(1+e^\sigma)`$ and $`p_\sigma(n)=(1-q_\sigma)q_\sigma^n`$. These weights are positive with $`\sum_{n\ge0}p_\sigma(n)=1`$, and

```math
\frac1{1+e^\sigma(1-z\bar\zeta)}=\sum_{n\ge0}p_\sigma(n)\bar\zeta^nz^n .
```

So the $`n`$-th Taylor coefficient of $`G[\zeta,v,s_0,w]`$ is $`w\int_{s_0}^{s_1}p_\sigma(n)\bar\zeta^nv(w(\sigma-s_0))\,d\sigma`$, and $`\|G[\zeta,v,s_0,w]\|_A\le\int_0^1|v|`$.

**Lemma 4.** *Let $`j\ge1`$, let $`\lambda_1,\dots,\lambda_j`$ and $`\pi`$ be linearly independent over $`\mathbb Q`$, and let $`\zeta_\varepsilon=\exp(i\sum_{l\le j}\varepsilon_l\lambda_l)`$ for $`|\varepsilon|=j`$. Let $`v_\varepsilon(t)=u_{\varepsilon'}e^{i\varepsilon_j\varphi_j(t)}`$. There is $`s^*`$ such that for $`s_0\ge s^*`$ and all $`w>0`$ the following bound holds.*

```math
\left\|\sum_{|\varepsilon|=j}G[\zeta_\varepsilon,v_\varepsilon,s_0,w]\right\|_A\le2\left(\frac4\pi\right)^j .
```

*Proof.* By definition $`u_{\varepsilon'}=-i\prod_{l\lt j}(i\varepsilon_l)`$. So for every $`n`$ and every real $`\varphi`$

```math
\left|\sum_{|\varepsilon|=j}\bar\zeta_\varepsilon^{\,n}u_{\varepsilon'}e^{i\varepsilon_j\varphi}\right|=\prod_{l\lt j}\left|ie^{-in\lambda_l}-ie^{in\lambda_l}\right|\cdot\left|e^{i(\varphi-n\lambda_j)}+e^{-i(\varphi-n\lambda_j)}\right|=2^j\prod_{l\lt j}|\sin n\lambda_l|\cdot|\cos(\varphi-n\lambda_j)|=:P(n,\varphi).
```

By Weyl’s theorem the points $`(n\lambda_1,\dots,n\lambda_j)`$ are uniformly distributed modulo $`2\pi`$. The mean value of $`|\sin|`$ and of $`|\cos|`$ is $`2/\pi`$. As $`\sigma\to\infty`$, the Abel means $`\sum_np_\sigma(n)P(n,\varphi)`$ tend to the mean value $`2^j(2/\pi)^j=(4/\pi)^j`$. This is uniform in $`\varphi`$, since the functions $`P(n,\cdot)`$ are Lipschitz with a common constant. So there is $`s^*`$ such that these sums are at most $`2(4/\pi)^j`$ for all $`\sigma\ge s^*`$ and all $`\varphi`$. The norm in the lemma is at most $`w\int_{s_0}^{s_1}\sum_np_\sigma(n)P(n,\varphi_j(w(\sigma-s_0)))\,d\sigma`$. ∎

## 4. Proof of Theorem 1

We construct functions $`f_0,f_1,\dots`$ that are univalent on $`\overline D`$ and numbers $`\lambda_1,\lambda_2,\dots>0`$. For $`|\varepsilon|=j`$ let $`\zeta_\varepsilon=\exp(i\sum_{l\le j}\varepsilon_l\lambda_l)`$, and $`\zeta_\emptyset=1`$. The following shall hold for every $`j\ge0`$.

- **(I)** $`f_j(\overline D)\subset X_j:=\bigcup_{|\delta|\le j}N_{\eta_{|\delta|}}(C_\delta)`$.
- **(II)** For $`|\varepsilon|=j`$ we have $`|f_j(\zeta_\varepsilon)-q_\varepsilon|\le\eta_{j+1}/100`$ and $`|\arg(\zeta_\varepsilon f_j'(\zeta_\varepsilon)/u_\varepsilon)|\le\frac1{50}`$.
- **(III)** For $`|\varepsilon|=j`$ no point $`y\in f_j(\overline D)`$ satisfies $`0\lt|y-f_j(\zeta_\varepsilon)|\le4\eta_j`$ and $`|\arg((y-f_j(\zeta_\varepsilon))/u_\varepsilon)|\le1`$.
- **(IV)** $`\|f_j-f_{j-1}\|_A\le4\left(\frac4{\pi\sqrt2}\right)^j+4^{-j}`$ if $`j\ge1`$.

*Start.* Let $`f_0(z)=q_\emptyset+\frac13\eta_0u_\emptyset(z-1)`$. Then $`f_0(1)=q_\emptyset`$, and $`f_0(\overline D)`$ is a disc in the half-plane $`\mathop{\mathrm{Re}}((y-q_\emptyset)/u_\emptyset)\le0`$ with diameter less than $`\eta_0`$. So (I), (II) and (III) hold.

*Step.* Let $`j\ge1`$, and let $`f=f_{j-1}`$ and $`\lambda_1,\dots,\lambda_{j-1}`$ be constructed. We choose a small number $`\lambda=\lambda_j>0`$ such that $`\lambda_1,\dots,\lambda_j,\pi`$ are linearly independent over $`\mathbb Q`$. For $`|\varepsilon|=j`$ let $`\beta_\varepsilon=f(\zeta_\varepsilon)`$, where $`\zeta_\varepsilon=\zeta_{\varepsilon'}e^{i\varepsilon_j\lambda}`$. As $`\lambda\to0`$ we have $`\beta_\varepsilon\to\tilde q_{\varepsilon'}:=f(\zeta_{\varepsilon'})`$. By (II) we may assume that

```math
|\beta_\varepsilon-q_{\varepsilon'}|\le\eta_j/50 . \tag{2}
```

Let $`\chi:[0,1]\to[0,\infty)`$ be the continuous function that is 0 on $`[0,\frac12]`$, constant on $`[\frac34,1]`$ and linear on $`[\frac12,\frac34]`$, with integral 1. Then $`\chi\le\frac83`$. Let $`\kappa_\varepsilon=q_{\varepsilon'}-\beta_\varepsilon`$ and

```math
\gamma_\varepsilon(t)=\beta_\varepsilon+\int_0^t\left(L_ju_{\varepsilon'}e^{i\varepsilon_j\varphi_j(\tau)}+\kappa_\varepsilon\chi(\tau)\right)d\tau .
```

So $`\gamma_\varepsilon(1)=q_\varepsilon`$, and $`|\gamma_\varepsilon(t)-C_\varepsilon(t)|\le|\kappa_\varepsilon|\le\eta_j/50`$ for all $`t`$. The term with $`\kappa_\varepsilon`$ is very small compared with $`L_j`$, since $`\eta_j\le r_{j+1}/10\lt L_j/1000`$.

*The arcs $`\gamma_\varepsilon`$ satisfy the hypotheses of Lemma 3 if $`\lambda`$ is small.* The derivative is Lipschitz, has no zeros and is constant on $`[\frac34,1]`$. The real part of $`\gamma_\varepsilon'(t)/(u_{\varepsilon'}+u_\varepsilon)`$ is positive, so $`\gamma_\varepsilon`$ is injective. We have $`\gamma_\varepsilon'(0)=L_ju_{\varepsilon'}`$, and $`\arg(\zeta_\varepsilon f'(\zeta_\varepsilon)/u_{\varepsilon'})`$ is close to $`\arg(\zeta_{\varepsilon'}f'(\zeta_{\varepsilon'})/u_{\varepsilon'})`$, which is at most $`\frac1{50}`$ in absolute value. So the condition on the angle holds.

*Disjoint arcs.* If $`\varepsilon'\ne\delta'`$, then $`\gamma_\varepsilon`$ and $`\gamma_\delta`$ are within $`\eta_j/50`$ of $`R_{\varepsilon'}`$ and $`R_{\delta'}`$. The distance of these two rectangles is at least $`m_{j-1}>\eta_j`$, because they lie in different children of a common rectangle. Now let $`\varepsilon'=\delta'`$ and $`\varepsilon_j=1`$, $`\delta_j=-1`$. Put $`u=u_{\varepsilon'}`$ and $`n(y)=\mathop{\mathrm{Im}}((y-\tilde q_{\varepsilon'})/u)`$. Since $`f(\zeta_{\varepsilon'}e^{\pm i\lambda})-\tilde q_{\varepsilon'}=\pm i\lambda\zeta_{\varepsilon'}f'(\zeta_{\varepsilon'})+O(\lambda^2)`$, we have $`n(\beta_\varepsilon)>0>n(\beta_\delta)`$ for small $`\lambda`$ by (II). For $`t\le\frac12`$ we get $`n(\gamma_\varepsilon(t))=n(\beta_\varepsilon)+L_j\int_0^t\sin\varphi_j>0`$. For $`t\ge\frac12`$ we have $`n(\gamma_\varepsilon(t))\ge L_j\int_{0}^{1/2}\sin\varphi_j-\eta_j>0`$. In the same way $`n\lt0`$ on $`\gamma_\delta`$. So the arcs are disjoint.

*The arcs leave $`f(\overline D)`$.* Consider first the limit arcs for $`\lambda\to0`$,

```math
\Gamma_\varepsilon(t)=\tilde q_{\varepsilon'}+\int_0^t\left(L_ju_{\varepsilon'}e^{i\varepsilon_j\varphi_j}+(q_{\varepsilon'}-\tilde q_{\varepsilon'})\chi\right)d\tau .
```

We claim that $`\Gamma_\varepsilon((0,1])`$ does not meet $`f(\overline D)`$. Write $`\eta=\eta_{j-1}`$ and $`u=u_{\varepsilon'}`$. Then $`4\eta\lt r_j/2`$. First let $`0\lt|\Gamma_\varepsilon(t)-\tilde q_{\varepsilon'}|\le4\eta`$. Then $`\Gamma_\varepsilon(t)`$ is on the quarter circle, and the chord from $`\tilde q_{\varepsilon'}`$ to $`\Gamma_\varepsilon(t)`$ forms an angle of at most $`\frac\pi4\lt1`$ with $`u`$. By (III) for $`j-1`$ the point $`\Gamma_\varepsilon(t)`$ is not in $`f(\overline D)`$. Now let $`|\Gamma_\varepsilon(t)-\tilde q_{\varepsilon'}|>4\eta`$. We have $`|\Gamma_\varepsilon(t)-C_\varepsilon(t)|\le\eta/100`$ by (II). Let $`y=C_\varepsilon(t)\in R_{\varepsilon'}`$. Then $`|y-q_{\varepsilon'}|\ge3.9\eta`$ and $`\mathop{\mathrm{Re}}((y-q_{\varepsilon'})/u)\ge0`$. By Lemma 2 the distance of $`y`$ from $`N_{\eta_{|\delta|}}(C_\delta)`$ is at least $`m_{|\delta|}-\eta_{|\delta|}\ge0.985\,m_{j-1}>\eta`$ for all $`\delta\ne\varepsilon'`$ with $`|\delta|\le j-1`$. The part of $`C_{\varepsilon'}`$ on the axis of $`R_{\varepsilon'}`$ lies in $`\{q_{\varepsilon'}-\tau u:\tau\ge0\}`$, and its distance from $`y`$ is at least $`|y-q_{\varepsilon'}|\ge3.9\eta`$. The rest of $`C_{\varepsilon'}`$ (if $`j\ge2`$) is on its quarter circle, and by Lemma 2 this has distance more than $`2\eta`$ from $`R_{\varepsilon'}`$. So the distance of $`y`$ from $`X_{j-1}`$ is more than $`\eta/100`$, and $`\Gamma_\varepsilon(t)\notin X_{j-1}\supset f(\overline D)`$. This proves the claim.

Near $`\tilde q_{\varepsilon'}`$ the curve $`f(T)`$ is analytic, and its outward normal forms an angle of at most $`\frac1{50}`$ with $`u`$. So there is $`\varrho>0`$ such that for every $`\beta\in f(T)`$ with $`|\beta-\tilde q_{\varepsilon'}|\lt\varrho`$ the set of all $`y`$ with $`0\lt|y-\beta|\lt\varrho`$ and $`|\arg((y-\beta)/u)|\le1`$ does not meet $`f(\overline D)`$. For small $`t`$ the points $`\gamma_\varepsilon(t)`$ are in this set for $`\beta=\beta_\varepsilon`$. The remaining $`t`$ are bounded away from 0, uniformly in $`\lambda`$. For these we use that $`\gamma_\varepsilon\to\Gamma_\varepsilon`$ uniformly as $`\lambda\to0`$ and that $`\Gamma_\varepsilon`$ has positive distance from $`f(\overline D)`$ there. So $`\gamma_\varepsilon((0,1])`$ does not meet $`f(\overline D)`$ if $`\lambda`$ is small. All hypotheses of Lemma 3 are satisfied. We fix such a $`\lambda_j`$.

*The new function.* Take $`s_0`$ from Lemma 4. Let $`\eta'>0`$ be small, take $`w\le w^*`$ from Lemma 3 for $`\eta'`$, and let

```math
f_j=f_{j-1}+\sum_{|\varepsilon|=j}G[\zeta_\varepsilon,\gamma_\varepsilon',s_0,w].
```

We verify (I)–(IV) for small $`\eta'`$.

(I) Since $`f_{j-1}(\overline D)`$ is a compact subset of the open set $`X_{j-1}`$, this follows from Lemma 3 (b) and $`|\gamma_\varepsilon(t)-C_\varepsilon(t)|\le\eta_j/50`$.

(II) This follows from Lemma 3 (c), because $`\gamma_\varepsilon(1)=q_\varepsilon`$ and $`\gamma_\varepsilon'(1)=L_ju_\varepsilon+\frac83\kappa_\varepsilon`$, where $`\frac83|\kappa_\varepsilon|\lt L_j/1000`$.

(III) The point $`q_\varepsilon`$ is in $`R_\varepsilon`$. By (I) for $`j-1`$ and Lemma 2 its distance from $`f_{j-1}(\overline D)`$ and from the arcs $`\gamma_\delta`$ with $`|\delta|=j`$, $`\delta\ne\varepsilon`$, is at least $`0.9m_j`$, because $`m_{|\delta|}-\eta_{|\delta|}\ge0.985\,m_{|\delta|}\ge0.985\,m_j`$ for $`|\delta|\le j`$. Its distance from $`\gamma_\varepsilon([0,\frac78])`$ is at least $`L_j/8-\eta_j>m_j`$. So the radius in Lemma 3 (d) is at least $`0.45m_j>4\eta_j`$. The directions $`\gamma_\varepsilon'(1)`$ and $`u_\varepsilon`$ differ by less than $`\frac1{500}`$, and $`1+\frac1{500}\lt\frac\pi3`$. So (III) holds.

(IV) We have $`\gamma_\varepsilon'=L_jv_\varepsilon+\kappa_\varepsilon\chi`$ with $`v_\varepsilon`$ as in Lemma 4. So

```math
\|f_j-f_{j-1}\|_A\le L_j\cdot2\left(\frac4\pi\right)^j+\sum_{|\varepsilon|=j}|\kappa_\varepsilon|\le4\cdot2^{-j/2}\left(\frac4\pi\right)^j+2^j\frac{\eta_j}{50}\le4\left(\frac4{\pi\sqrt2}\right)^j+4^{-j}.
```

This completes the construction.

*The limit.* We have $`\frac4{\pi\sqrt2}=0.9003\ldots\lt1`$. By (IV) the functions $`f_j`$ converge in the norm $`\|\cdot\|_A`$ to a function $`f(z)=\sum a_nz^n`$ with $`\sum|a_n|\lt\infty`$. The convergence is uniform on $`\overline D`$.

*$`K\subset f(\overline D)`$.* Let $`y\in K`$. For every $`j`$ there is $`\varepsilon`$ with $`|\varepsilon|=j`$ and $`y\in R_\varepsilon`$. So

```math
|y-f(\zeta_\varepsilon)|\le|y-q_\varepsilon|+|q_\varepsilon-f_j(\zeta_\varepsilon)|+\sup_{\overline D}|f_j-f|\le4a_j+\eta_{j+1}+\sup_{\overline D}|f_j-f| .
```

The right side tends to 0, and $`f(\overline D)`$ is compact. So $`y\in f(\overline D)`$.

In particular $`f`$ is not constant. As a limit of univalent functions it is univalent in $`D`$ by Hurwitz’s theorem.

*Area.* The area of the image of a univalent function $`\sum b_nz^n`$ is $`\pi\sum n|b_n|^2`$. By Fatou’s lemma and (I)

```math
\mathrm{area}\,f(D)\le\liminf_{j\to\infty}\mathrm{area}\,f_j(D)\le\sum_\delta\mathrm{area}\,N_{\eta_{|\delta|}}(C_\delta)\lt1 .
```

Since $`K\subset f(\overline D)=f(D)\cup f(T)`$, the area of $`f(T)`$ is at least $`\mathrm{area}\,K-1>4`$. ∎

## 5. Proof of Lemma 3

We fix $`f`$, the arcs and $`s_0`$. The letter $`C`$ stands for constants that depend on these data but not on $`w`$, and $`o(1)`$ for quantities that tend to 0 as $`w\to0`$, uniformly in all other variables. Let $`c_i=\gamma_i'(0)/A_i`$, so $`|\arg c_i|\le\frac1{10}`$.

### 5.1 Estimates for one channel

Near $`\zeta_i`$ we use the coordinates $`x=1-z\bar\zeta_i`$ and $`s=a+ib`$ with $`x=e^{-s}`$. For $`z\in\overline D\setminus\{\zeta_i\}`$ we have $`\mathop{\mathrm{Re}}x>0`$ and $`|b|\lt\frac\pi2`$. The set $`\Sigma`$ of all $`s`$ that belong to $`z\in\overline D\setminus\{\zeta_i\}`$ with $`|x|\le1`$ is

```math
\Sigma=\{a+ib:a\ge0,\ |b|\le\arccos(\tfrac12e^{-a})\} .
```

It is convex, since the second derivative of $`\arccos(\frac12e^{-a})`$ is negative. Let $`t=t(s)=w(a-s_0)`$ and $`[t]=\max(0,\min(t,1))`$. Since $`\mathop{\mathrm{Re}}(e^\sigma x)\ge0`$, we have $`|1+e^{\sigma-s}|\ge\max(1,e^{\sigma-a})`$ and

```math
\left|\frac1{1+e^{\sigma-s}}\right|\le\min(1,e^{a-\sigma}),\qquad\left|\frac1{1+e^{\sigma-s}}-1\right|\le\min(1,e^{\sigma-a}) .
```

If we compare the kernel in (1) with 1 for $`\sigma\lt a`$ and with 0 for $`\sigma>a`$, we get

```math
|G_i(z)-(\gamma_i([t])-\gamma_i(0))|\le Cw . \tag{3}
```

The derivative of $`G_i`$ with respect to $`s`$ is

```math
G_i'=w\int_{s_0}^{s_1}\gamma_i'(w(\sigma-s_0))\,k(s-\sigma)\,d\sigma,\qquad k(s)=\frac d{ds}\frac1{1+e^{-s}}=\frac1{2+2\cosh s}.
```

For $`|b|\le\frac\pi2`$ we have $`\mathop{\mathrm{Re}}\cosh s\ge0`$ and $`|\cosh s|\ge|\sinh a|`$, so $`|k(s)|\le2e^{-|a|}`$. Let $`E_0(s)=1/(1+e^{s_0-s})`$ and $`E_1(s)=1/(1+e^{s_1-s})`$. Then $`\int_{s_0}^{s_1}k(s-\sigma)d\sigma=E_0-E_1`$. Since $`\gamma_i'`$ is Lipschitz, this gives

```math
G_i'(s)=w\gamma_i'([t])(E_0(s)-E_1(s))+O(w^2) . \tag{4}
```

Let $`t\ge\frac78`$. The function $`\gamma_i'`$ is constant on $`[\frac34,1]`$, and $`1-E_0=O(e^{s_0-a})`$ and $`1-E_1=1/(1+e^{s-s_1})`$. So $`G_i'(s)`$ and $`w\gamma_i'(1)/(1+e^{s-s_1})`$ differ by at most $`Cwe^{-(a-s_1)-1/(4w)}`$. Since $`|1/(1+e^{s-s_1})|\ge\frac12\min(1,e^{-(a-s_1)})`$ and $`a-s_1\ge-\frac1{8w}`$, the relative error is $`O(e^{-1/(8w)})`$. So

```math
G_i'(s)=\frac{w\gamma_i'(1)(1+o(1))}{1+e^{s-s_1}}\qquad(t\ge\tfrac78). \tag{5}
```

The other terms in $`F`$ are $`h_i=f+\sum_{k\ne i}G_k`$. Near $`\zeta_i`$ we have $`h_i=f+O(w)`$, also for the derivatives, because $`|1-z\bar\zeta_k|`$ is bounded from below there. Since $`dz/ds=\zeta_ix`$, we get $`dh_i/ds=A_ix(1+O(|x|)+O(w))`$. So with (4)

```math
\frac{dF}{ds}=A_ix(1+O(|x|)+O(w))+w\gamma_i'([t])(E_0-E_1)+O(w^2) . \tag{6}
```

### 5.2 Three regions

Let $`\theta>0`$ be a small constant that does not depend on $`w`$. It is chosen in 5.4. Let $`w`$ be small and

```math
V_i=\{z\in\overline D:|1-z\bar\zeta_i|\le\theta\sqrt w\},\qquad U=\{z\in\overline D:|1-z\bar\zeta_i|\ge\tfrac1{10}\theta\sqrt w\text{ for all }i\}.
```

These sets cover $`\overline D`$, and the $`V_i`$ are disjoint. In $`V_i`$ we have $`a\ge s_0`$, so $`t\ge0`$. By (3)

```math
F=f+O(w\log\tfrac1w)\ \text{ on }U,\qquad F=\gamma_i([t])+O(\sqrt w)\ \text{ on }V_i. \tag{7}
```

This proves (b). The first part of (c) follows from $`G_i(\zeta_i)=\gamma_i(1)-\gamma_i(0)`$ and $`G_k(\zeta_i)=O(w)`$ for $`k\ne i`$.

We show that $`F`$ is injective on $`\overline D`$ and that $`F'\ne0`$ on $`T`$. By compactness $`F`$ is then univalent in a neighbourhood of $`\overline D`$, which is (a).

### 5.3 The outer region

*$`F`$ is injective on $`U`$, and $`F'\ne0`$ on $`U`$.* There is $`\mu>0`$ with $`|f(z_1)-f(z_2)|\ge\mu|z_1-z_2|`$ on $`\overline D`$. By (4) we have $`|dG_i/dz|=|G_i'(s)/x|\le Cw/|x|\le C\sqrt w/\theta`$ on $`U`$ where $`|x|\le1`$, and $`|dG_i/dz|\le Cw`$ elsewhere. Two points of $`U`$ can be joined in $`U`$ by a curve of length at most $`\frac\pi2|z_1-z_2|`$. To see this, replace the parts of the segment in the small discs around the $`\zeta_i`$ by arcs of the boundary circles. So $`|(F-f)(z_1)-(F-f)(z_2)|\le C\theta^{-1}\sqrt w|z_1-z_2|\le\frac\mu2|z_1-z_2|`$ for small $`w`$.

### 5.4 One channel

*$`F`$ is injective on $`V_i`$, and $`F'\ne0`$ on $`V_i`$.* Let $`S_i\subset\Sigma`$ be the convex set of all $`s`$ that belong to points of $`V_i\setminus\{\zeta_i\}`$. If $`dF/ds`$ has values in an open half-plane (whose boundary contains 0) on a convex subset of $`S_i`$, then $`F`$ is injective on it.

*(i) The mouth.* Choose $`t_0\in(0,\frac14)`$ such that $`|\arg(\gamma_i'(t)/A_i)|\le\frac15`$ and $`|\gamma_i'(t)|\ge\frac12|\gamma_i'(0)|`$ for $`t\le t_0`$ and all $`i`$. For $`s\in S_i`$ and $`t\le t_0`$ we have $`\mathop{\mathrm{Re}}x\ge0`$, $`|x|^2\le\theta^2w`$, $`E_0=1+o(1)`$ since $`e^{s_0}|x|\le C\sqrt w`$, and $`E_1=o(1)`$. So (6) gives

```math
\mathop{\mathrm{Re}}\frac1{A_i}\frac{dF}{ds}\ge\frac w3|c_i|-C\theta^2w-o(w) .
```

We choose $`\theta`$ so small that this is positive for small $`w`$.

*(ii) The middle.* Let $`s\in S_i`$ and $`\frac12t_0\le t\le\frac{15}{16}`$. Here $`|x|=e^{-a}\le e^{-t_0/(2w)}`$, $`E_0=1+o(1)`$ and $`E_1=o(1)`$. So $`dF/ds=w(\gamma_i'(t)+o(1))`$.

*(iii) The end.* Let $`s\in S_i`$ and $`t\ge\frac78`$. The first term in (6) is at most $`Ce^{-a}`$. Compared with (5) it is smaller by the factor $`Cw^{-1}e^{-s_0-7/(8w)}`$. So

```math
\frac{dF}{ds}=\frac{w\gamma_i'(1)(1+o(1))}{1+e^{s-s_1}}\qquad(t\ge\tfrac78). \tag{8}
```

Let $`X=e^{s_1-s}=e^{s_1}x`$ and $`\Psi=-(F-F(\zeta_i))/(w\gamma_i'(1))`$. Then (8) says that

```math
\frac{d\Psi}{dX}=\frac{1+e(X)}{1+X},\qquad|e(X)|\le\omega=o(1). \tag{9}
```

The variable $`X`$ runs through the intersection of the disc $`|X-e^{s_1}|\le e^{s_1}`$ and the disc $`|X|\le e^{1/(8w)}`$. This is a convex subset of $`\{\mathop{\mathrm{Re}}X\ge0\}`$ that contains the point $`X=0`$, which belongs to $`\zeta_i`$. By (9) $`F'\ne0`$ there. At $`X=0`$ we get $`\zeta_iF'(\zeta_i)=-\frac{dF}{dx}=e^{s_1}w\gamma_i'(1)(1+o(1))`$, which is the second part of (c).

We show that $`\Psi`$ is injective on this set. For $`|X|\le4`$ the real part of $`1/(1+X)`$ is at least $`\frac1{25}`$, so $`\Psi`$ is injective on the convex part $`|X|\le4`$. For $`|X|\ge1`$ we have $`\mathop{\mathrm{Re}}(1+1/X)\ge1`$ and $`|1+1/X|\le2`$. So the real part of $`1/(1+e^{s-s_1})=1/(1+1/X)`$ is at least $`\frac14`$, and by (8) $`F`$ is injective on the part $`|X|\ge1`$, which is convex in the coordinate $`s`$. Let $`|X_1|\le1`$ and $`|X_2|\ge4`$. Integration of (9) along the segment from 0 to $`X`$, with $`|1+X|\ge(1+|X|)/\sqrt2`$, gives

```math
|\Psi(X)-\log(1+X)|\le\sqrt2\,\omega\log(1+|X|) . \tag{10}
```

So $`\mathop{\mathrm{Re}}\Psi(X_1)\le\log2+o(1)\lt0.7`$. Also $`\mathop{\mathrm{Re}}\Psi(X_2)\ge(1-\sqrt2\omega)\log(1+|X_2|)-\frac12\log2\ge\log5-\frac12\log2-o(1)>1.2`$. So $`\Psi(X_1)\ne\Psi(X_2)`$.

*(iv) Two points of $`V_i`$.* The function $`\gamma_i'`$ is continuous and has no zeros. So there is $`t_1\in(0,\frac1{16})`$ with $`t_1\le\frac12t_0`$ such that $`\gamma_i'`$ varies by less than $`\frac12|\gamma_i'|`$ on intervals of length $`t_1`$. Let $`z,z^*`$ be two different points of $`V_i`$ with parameters $`t,t^*`$, where $`t=\infty`$ for the point $`\zeta_i`$. If both parameters are at least $`\frac78`$, then $`F(z)\ne F(z^*)`$ by (iii). If $`|[t]-[t^*]|\ge t_1`$, then $`|\gamma_i([t])-\gamma_i([t^*])|`$ is bounded from below by a constant, and $`F(z)\ne F(z^*)`$ by (7) for small $`w`$. In the remaining case $`|t-t^*|\lt t_1`$ and both parameters are less than $`\frac{15}{16}`$. Then the segment between the two points in $`S_i`$ lies in the region of (i) or in the region of (ii), and $`dF/ds`$ has values in a half-plane on it. So again $`F(z)\ne F(z^*)`$.

### 5.5 Points in different regions

Let $`z\in V_i`$ and $`z^*\notin V_i`$. We show that $`F(z)\ne F(z^*)`$ for small $`w`$. If $`z^*\in V_k`$ with $`k\ne i`$, this follows from (7), because $`\gamma_i`$ and $`\gamma_k`$ are disjoint. So let $`z^*`$ be in no $`V_k`$. If $`z\in U`$, then both points are in $`U`$, and we use 5.3. So let $`|x|\lt\frac1{10}\theta\sqrt w`$, where $`x=1-z\bar\zeta_i`$. Let $`x^*=1-z^*\bar\zeta_i`$, so $`|x^*|>\theta\sqrt w`$.

Suppose that $`F(z)=F(z^*)`$. By (7) the point $`f(z^*)`$ has distance $`O(\sqrt w)`$ from $`\gamma_i([t])`$. Since $`\gamma_i((0,1])`$ does not meet $`f(\overline D)`$, it follows that $`t=o(1)`$, and then $`f(z^*)=f(\zeta_i)+o(1)`$ and $`x^*=o(1)`$. The Taylor formula for $`f`$ at $`\zeta_i`$, together with (3) and (7), gives

```math
-A_ix^*+O(|x^*|^2)+O(w\log\tfrac1w)=F(z^*)-f(\zeta_i)=F(z)-f(\zeta_i)=-A_ix+O(|x|^2)+\gamma_i(t)-\gamma_i(0)+O(w) .
```

We divide by $`A_i`$. Since $`|x|\le\frac1{10}|x^*|`$ and $`w\log\frac1w=o(|x^*|)`$, this is

```math
\frac{\gamma_i(t)-\gamma_i(0)}{A_i}=x-x^*+o(|x^*|) .
```

The absolute value of the right side is at least $`0.8|x^*|`$. Its real part is at most $`|x|+o(|x^*|)\le0.2|x^*|`$, because $`\mathop{\mathrm{Re}}x^*\ge0`$. The left side is a number with $`|\arg|\le\frac15`$, by the choice of $`t_0`$, so its real part is at least $`0.9`$ times its absolute value. This is a contradiction.

So $`F`$ is injective on $`\overline D`$. By 5.3 and 5.4 we have $`F'\ne0`$ on $`\overline D`$. This proves (a).

### 5.6 The end of the channel

*Proof of (d).* Let $`z\in V_i`$ with $`t\ge\frac78`$, and let $`X\ne0`$ be as in (iii). For $`\mathop{\mathrm{Re}}X\ge0`$ we have $`\mathop{\mathrm{Re}}\log(1+X)\ge0`$ and $`|\log(1+X)|\ge\frac14\log(1+|X|)`$. (For $`|X|\ge\frac12`$ use $`|1+X|^2\ge1+|X|^2`$, and for $`|X|\le\frac12`$ use $`|\log(1+X)-X|\le\frac12|X|`$.) With (10) it follows that $`|\arg\Psi(X)|\le\frac\pi2+o(1)`$. Since $`F(z)-F(\zeta_i)=-w\gamma_i'(1)\Psi`$, the angle between $`F(z)-F(\zeta_i)`$ and $`\gamma_i'(1)`$ is at least $`\frac\pi2-o(1)>\frac\pi3`$. For all other $`z\in\overline D`$ the point $`F(z)`$ has distance $`o(1)`$ from $`f(\overline D)\cup\bigcup_{k\ne i}\gamma_k\cup\gamma_i([0,\frac78])`$ by (7), and $`F(\zeta_i)=\gamma_i(1)+o(1)`$. So $`|F(z)-F(\zeta_i)|\ge2\varrho_i-o(1)>\varrho_i`$. ∎

## Remarks

1. *The constant.* The proof uses that $`\frac4{\pi\sqrt2}\lt1`$. Here $`\sqrt2`$ comes from the lengths of the channels, which are $`2^{-j/2}`$ because $`2^j`$ of them fill a fixed area. The number $`\frac4\pi`$ is the mean value of $`2|\sin|`$. By the Cauchy–Schwarz inequality alone one would get $`\sqrt2`$ in place of $`\frac4\pi`$, and the resulting series would diverge.
2. *Large area.* The area of $`f(D)`$ can be made as small as we like compared with the area of $`f(T)`$.
3. *A check by computer.* For the base function $`0.3(z-1)`$ and two channels that turn left and right we computed the curve $`F(T)`$ from formula (1). It is simple for small $`w`$ and has the end points that Lemma 3 predicts. This check is not part of the proof.

## Source

- W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), 2018, Problem 6.19. The update there says that no progress has been reported.
