# Separable and super-reflexive spaces have packing and covering constant below 2

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

This file answers [Problem 7.5](https://arxiv.org/pdf/2602.12934v2.pdf#page=38) of De Bernardi, Russo, Sezgek and Somaglia in the negative. Section 6 settles the metrisable case of their Problem 7.3.

## 1. Statements

All spaces are real. Let $`X`$ be a normed space with closed unit ball $`B_X`$. A set $`D\subseteq X`$ is *2-separated* if $`\|d-d'\|\ge 2`$ for distinct $`d,d'\in D`$, and *$`r`$-dense* if every $`x\in X`$ satisfies $`\|x-d\|\le r`$ for some $`d\in D`$. Then

```math
\gamma(X)=\inf\{r\gt 0:\ X\text{ has a 2-separated }r\text{-dense subset}\},
```

and $`\gamma^*(X)`$ is the same infimum over subsets that are also subgroups. For $`X\ne\{0\}`$ we have $`1\le\gamma(X)\le 2`$.

**Theorem 1.** Every separable normed space $`X`$ satisfies $`\gamma(X)\lt 2`$. If the completion of $`X`$ contains an isomorphic copy of $`c_0`$, then $`\gamma(X)\le 16/9`$.

**Theorem 2.** Every super-reflexive Banach space $`X`$, of any density, satisfies $`\gamma(X)\lt 2`$. If $`|\cdot|`$ is an equivalent uniformly convex norm on an infinite-dimensional $`X`$, with modulus of convexity $`\Delta`$, then $`\gamma(X)\le 2-\Delta(1/3)/20`$.

No bound below 2 holds for all separable super-reflexive spaces at once, because $`\gamma(\ell_p)=2^{1-1/p}\to 2`$ as $`p\to\infty`$.

**Two reductions.** Finite-dimensional spaces satisfy $`\gamma(X)\lt 2`$ by [Fact 5.15](https://arxiv.org/pdf/2602.12934v2.pdf#page=26) of the source paper, so we take $`X`$ infinite-dimensional. We may also take $`X`$ complete. Let $`\hat X`$ be the completion, let $`D\subseteq\hat X`$ be 2-separated and $`R`$-dense, and let $`c\gt 0`$. For each $`d\in D`$ pick $`d'\in X`$ with $`\|d'-(1+c)d\|\le c`$. These points are 2-separated and $`((1+c)R+c)`$-dense in $`X`$, so $`\gamma(X)\le\gamma(\hat X)`$.

The set $`D`$ is built one point at a time. Fix $`0\lt\varepsilon\le 1/8`$ and put

```math
R=2-\varepsilon,\qquad t=2-2\varepsilon .
```

When a point $`x`$ is farther than $`R`$ from the current set $`F`$, we add a point $`d`$ with $`\|d-x\|\le R`$ that keeps the set 2-separated. A generic displacement of length $`t`$ can be blocked by points of $`F`$. The proof shows that a suitable displacement is blocked by at most one point, and one blocking point can always be avoided.

## 2. Two elementary lemmas

**Lemma 2.1.** Let $`F\subseteq X`$ and $`x\in X`$ with $`\|x-f\|\gt R`$ for all $`f\in F`$, and let $`u\in B_X`$. Suppose there are no distinct $`f,g\in F`$ with

```math
\|x-f+tu\|\lt 2+\varepsilon\quad\text{and}\quad\|x-g-tu\|\lt 2+\varepsilon. \tag{2.1}
```

Then there are a sign $`\sigma`$ and a vector $`a`$ with $`\|a\|\le\varepsilon`$ such that $`d=x+\sigma tu+a`$ satisfies $`\|d-x\|\le R`$ and $`\|d-f\|\ge 2`$ for all $`f\in F`$.

*Proof.* Let $`A^{\sigma}=\{f\in F:\|x-f+\sigma tu\|\lt 2+\varepsilon\}`$. If $`A^\sigma=\varnothing`$ for some $`\sigma`$, take that $`\sigma`$ and $`a=0`$. Otherwise the hypothesis says that every element of $`A^+`$ equals every element of $`A^-`$, so $`A^+=A^-=\{f\}`$ for one $`f`$. The two vectors $`x-f\pm tu`$ have average $`x-f`$, so some sign gives $`z=x-f+\sigma tu`$ with $`\|z\|\ge\|x-f\|\gt R`$. Put $`a=\varepsilon z/\|z\|`$. Then $`\|d-f\|=\|z\|+\varepsilon\gt 2`$. For the other $`g\in F`$ we get $`\|d-g\|\ge(2+\varepsilon)-\varepsilon=2`$. In both cases $`\|d-x\|\le t+\varepsilon=R`$. ∎

**Lemma 2.2.** Suppose (2.1) holds for distinct $`f,g`$. Let one of them be $`h=z+\sigma' tv+a`$ with $`\sigma'=\pm1`$ and $`\|a\|\le\varepsilon`$, and let $`e`$ be the other. Then there are signs $`\tau,\varsigma`$ such that, with $`q=\tau(z-e)/(2t)`$,

```math
\left\|q+\tfrac12\varsigma v+u\right\|\lt 1+2\varepsilon .
```

*Proof.* Subtracting the two vectors in (2.1) gives $`\|(g-f)+2tu\|\lt 4+2\varepsilon`$. Here $`g-f=\tau(h-e)=\tau(z-e)+\tau\sigma' tv+\tau a`$ for a sign $`\tau`$. Drop $`\tau a`$ at a cost of $`\varepsilon`$ and divide by $`2t`$. The result holds with $`\varsigma=\tau\sigma'`$ and bound $`(4+3\varepsilon)/(4-4\varepsilon)`$. This is at most $`1+2\varepsilon`$ because $`(1+2\varepsilon)(4-4\varepsilon)-(4+3\varepsilon)=\varepsilon(1-8\varepsilon)\ge 0`$. ∎

## 3. Super-reflexive spaces

*Proof of Theorem 2.* Let $`X`$ be infinite-dimensional, complete and super-reflexive, with density $`\kappa\ge\omega`$. By Enflo's theorem $`X`$ has an equivalent uniformly convex norm $`|\cdot|`$. Scale it so that $`\|x\|\le|x|\le C\|x\|`$. Let

```math
\Delta(s)=\inf\left\{1-\tfrac12|x+y|:\ |x|\le1,\ |y|\le1,\ |x-y|\ge s\right\},\qquad \Delta_0=\Delta(1/3)\in(0,1).
```

Let $`\mathcal Y`$ be the family of finite-dimensional subspaces if $`\kappa=\omega`$, and of closed subspaces of density less than $`\kappa`$ if $`\kappa\gt\omega`$. For $`Y\in\mathcal Y`$ write $`d(u,Y)=\inf_{y\in Y}|u-y|`$ and

```math
h(Y)=\sup_{u\in B_X}d(u,Y),\qquad L=\inf_{Y\in\mathcal Y}h(Y).
```

Here $`B_X`$ is the ball of the original norm. Each $`Y\in\mathcal Y`$ is closed and proper, so Riesz's lemma and $`|\cdot|\ge\|\cdot\|`$ give $`h(Y)\ge1`$. Hence $`1\le L\le C`$. The function $`h`$ decreases as $`Y`$ grows. Put

```math
\delta=\eta=\Delta_0/10
```

and choose $`Y_*\in\mathcal Y`$ with $`h(Y_*)\le L+\eta`$. Then $`L\le h(Y)\le L+\eta`$ whenever $`Y_*\subseteq Y\in\mathcal Y`$.

**Lemma 3.1.** Let $`Y_*\subseteq Y\subseteq Y'`$ be in $`\mathcal Y`$. Let $`v\in B_X\cap Y'`$ with $`d(v,Y)\ge L-\eta`$, and let $`u\in B_X`$ with $`d(u,Y')\ge L-\eta`$. Then for all $`q\in Y`$ and $`\varsigma=\pm1`$,

```math
\left\|q+\tfrac12\varsigma v+u\right\|\gt 1+\delta .
```

*Proof.* Let $`z=q+\frac12\varsigma v+u`$ and suppose $`\|z\|\le1+\delta`$. Put $`M=(1+\delta)(L+2\eta)`$. Since $`d(z,Y)\le\|z\|h(Y)\le(1+\delta)(L+\eta)`$ and $`d(u,Y)\le L+\eta`$, there are $`y_1,y_2\in Y`$ with $`|u-y_1|\le M`$ and $`|z-y_2|\le M`$. The difference of these two vectors is

```math
(z-y_2)-(u-y_1)=\tfrac12\varsigma v+(q-y_2+y_1),
```

which has $`|\cdot|`$-norm at least $`\frac12d(v,Y)\ge\frac12(L-\eta)`$. As $`L\ge1`$ and $`\delta=\eta\le1/10`$, we have $`M\le1.32L`$ and $`\frac12(L-\eta)\ge0.45L\ge M/3`$. Uniform convexity bounds the midpoint of $`u-y_1`$ and $`z-y_2`$ by $`M(1-\Delta_0)`$. That midpoint is $`u+\frac12(q+\frac12\varsigma v-y_1-y_2)\in u+Y'`$, so its norm is at least $`d(u,Y')\ge L-\eta`$. Thus $`L-\eta\le M(1-\Delta_0)`$. Dividing by $`L\ge1`$ gives

```math
1-0.1\Delta_0\le(1+0.1\Delta_0)(1+0.2\Delta_0)(1-\Delta_0)=1-0.7\Delta_0-0.28\Delta_0^2-0.02\Delta_0^3,
```

which is false. ∎

Now put $`\varepsilon=\delta/2`$, so $`\varepsilon\le1/20`$. Let $`(x_\alpha)_{\alpha\lt\kappa}`$ be dense in $`X`$. We define $`F_\alpha`$, for $`\alpha\lt\kappa`$, by recursion. Each stage adds at most one point. Let $`F_{\lt\alpha}=\bigcup_{\beta\lt\alpha}F_\beta`$, a 2-separated set.

- If $`\inf_{f\in F_{\lt\alpha}}\|x_\alpha-f\|\le R`$, let $`F_\alpha=F_{\lt\alpha}`$ and $`u_\alpha=0`$.
- Otherwise let $`Y_\alpha`$ be the closed span of $`Y_*\cup F_{\lt\alpha}\cup\{x_\beta:\beta\le\alpha\}\cup\{u_\beta:\beta\lt\alpha\}`$. It belongs to $`\mathcal Y`$. Choose $`u_\alpha\in B_X`$ with $`d(u_\alpha,Y_\alpha)\ge L-\eta`$.

In the second case we check the hypothesis of Lemma 2.1 for $`x=x_\alpha`$, $`F=F_{\lt\alpha}`$ and $`u=u_\alpha`$. Suppose $`f\ne g`$ in $`F_{\lt\alpha}`$ satisfy (2.1). Let $`h`$ be the one added later, at stage $`\beta\lt\alpha`$, and $`e`$ the other. Then $`h=x_\beta+\sigma'tu_\beta+a`$ with $`\|a\|\le\varepsilon`$, and $`e\in F_{\lt\beta}`$. Lemma 2.2 gives $`\|q+\frac12\varsigma u_\beta+u_\alpha\|\lt1+2\varepsilon=1+\delta`$ with $`q=\tau(x_\beta-e)/(2t)\in Y_\beta`$. Since $`Y_\beta\subseteq Y_\alpha`$ and $`u_\beta\in Y_\alpha`$, this contradicts Lemma 3.1 with $`Y=Y_\beta`$ and $`Y'=Y_\alpha`$. So Lemma 2.1 applies. Let $`F_\alpha=F_{\lt\alpha}\cup\{d\}`$ with the $`d`$ it provides.

The union $`D`$ of all $`F_\alpha`$ is 2-separated, and every $`x_\alpha`$ has distance at most $`R`$ from $`D`$. By density $`D`$ is $`R'`$-dense for every $`R'\gt R`$. Hence $`\gamma(X)\le R=2-\Delta_0/20`$. Scaling $`|\cdot|`$ does not change $`\Delta`$, so this holds for any equivalent uniformly convex norm. ∎

## 4. Separable spaces without $`c_0`$

Let $`X`$ be a separable infinite-dimensional Banach space. Consider the following property.

> **(S)** There are $`\delta\in(0,1/2]`$ and a sequence $`(v_j)`$ in $`B_X`$ such that for all $`q\in X`$ and $`\varsigma=\pm1`$,
>
> ```math
> \liminf_{k\to\infty}\ \liminf_{j\to\infty}\ \left\|q+\tfrac12\varsigma v_k+v_j\right\|\ge1+\delta .
> ```

**Proposition 4.1.** If (S) holds, then $`\gamma(X)\le2-\delta/4`$.

*Proof.* Put $`\varepsilon=\delta/4\le1/8`$ and let $`(x_n)_{n\ge1}`$ be dense in $`X`$. Start with $`F_0=\varnothing`$. At stage $`n`$ do nothing if $`x_n`$ has distance at most $`R`$ from the finite set $`F=F_{n-1}`$. Otherwise we claim that for all large $`j`$ the hypothesis of Lemma 2.1 holds with $`x=x_n`$ and $`u=v_j`$. If not, some fixed pair $`f\ne g`$ in $`F`$ satisfies (2.1) with $`u=v_j`$ for infinitely many $`j`$. Let $`h=x_m+\sigma'tv_k+a`$ be the one added later, at stage $`m\lt n`$, and $`e\in F_{m-1}`$ the other. By Lemma 2.2 there are signs $`\tau,\varsigma`$ with

```math
\liminf_{j\to\infty}\left\|\frac{\tau(x_m-e)}{2t}+\tfrac12\varsigma v_k+v_j\right\|\le1+2\varepsilon=1+\delta/2. \tag{4.1}
```

At stage $`m`$ we choose the index $`k`$ so large that (4.1) fails for all $`e\in F_{m-1}`$ and all signs $`\tau,\varsigma`$. By (S) this is possible, as only finitely many vectors $`q`$ are involved. This proves the claim. Now choose $`j`$ large enough for the claim and also large enough to make (4.1) fail at the present stage, that is with $`(x_n,F_{n-1},j)`$ in place of $`(x_m,F_{m-1},k)`$. Add the point $`d`$ from Lemma 2.1. As in Section 3, the union of the $`F_n`$ is 2-separated and $`R'`$-dense for all $`R'\gt R`$. ∎

**Proposition 4.2.** If (S) fails, then $`X`$ contains an isomorphic copy of $`c_0`$.

The proof uses fronts. Let $`N\subseteq\mathbb N`$ be infinite. A *front* on $`N`$ is a family $`\mathcal F`$ of nonempty finite subsets of $`N`$ such that every infinite $`M\subseteq N`$ has exactly one initial segment in $`\mathcal F`$, and no member of $`\mathcal F`$ is a proper initial segment of another. For infinite $`N'\subseteq N`$ the family $`\mathcal F|N'=\{s\in\mathcal F:s\subseteq N'\}`$ is a front on $`N'`$. Nash-Williams' theorem says that for every partition of $`\mathcal F`$ into two parts there is an infinite $`N'\subseteq N`$ with $`\mathcal F|N'`$ inside one part. Write $`s\lt t`$ if $`\max s\lt\min t`$, and let $`\mathcal F^+=\{s\cup t:s,t\in\mathcal F,\ s\lt t\}`$. This is again a front, and $`s\cup t`$ determines $`s`$ and $`t`$.

**Lemma 4.3.** Suppose (S) fails. Let $`\mathcal F`$ be a front on $`N`$, let $`0\lt b\lt b'`$ and let $`y:\mathcal F\to bB_X`$. Then there are $`q\in X`$, a sign $`\varsigma`$ and an infinite $`N'\subseteq N`$ with

```math
\left\|q+\tfrac12\varsigma y(s)+y(t)\right\|\le b'\qquad\text{for all }s\lt t\text{ in }\mathcal F|N'.
```

*Proof.* List the pairs $`(q_i,\varsigma_i)_{i\ge1}`$ with $`q_i`$ in a countable dense subset of $`X`$ and $`\varsigma_i=\pm1`$. Colour $`s\cup t\in\mathcal F^+`$ by whether the inequality holds for $`(q_i,\varsigma_i)`$. Nash-Williams' theorem, applied successively, gives $`N\supseteq N_1\supseteq N_2\supseteq\cdots`$ such that the $`i`$-th colour is constant on $`\mathcal F^+|N_i`$. If for some $`i`$ the inequality holds throughout, we are done. Otherwise, for every $`i`$, the norm exceeds $`b'`$ for all $`s\lt t`$ in $`\mathcal F|N_i`$. Pick $`n_1\lt n_2\lt\cdots`$ with $`n_i\in N_i`$ and pick $`s_1\lt s_2\lt\cdots`$ in $`\mathcal F|\{n_i:i\ge1\}`$. Put $`v_j=y(s_j)/b\in B_X`$. For each $`i`$ all but finitely many $`s_j`$ lie in $`N_i`$, so $`\|q_i/b+\frac12\varsigma_iv_k+v_j\|\gt b'/b`$ for all large $`k\lt j`$. The vectors $`q_i/b`$ are dense and the norm is 1-Lipschitz, so (S) holds with $`\delta=\min(b'/b-1,1/2)`$. This is a contradiction. ∎

**Cubes and ranks.** For $`A\subseteq X`$ let $`\mathcal T(A)`$ be the set of finite sequences $`(w_1,\dots,w_n)`$, $`n\ge0`$, with $`\|w_i\|\ge\frac12`$ for all $`i`$, for which some $`z\in X`$ satisfies

```math
z+\sum_{i=1}^n\epsilon_iw_i\in A\qquad\text{for all }\epsilon\in\{0,1\}^n .
```

This is a tree: it is closed under initial segments. For a tree $`T`$ and a one-term sequence $`(w)\in T`$ let $`T_w`$ be the tree of all $`\bar w`$ with $`(w)^\frown\bar w\in T`$. Define $`\mathop{\mathrm{rk}}T\ge0`$ if $`T\ne\varnothing`$, $`\mathop{\mathrm{rk}}T\ge\alpha+1`$ if $`\mathop{\mathrm{rk}}T_w\ge\alpha`$ for some $`w`$, and $`\mathop{\mathrm{rk}}T\ge\lambda`$ for a limit $`\lambda`$ if $`\mathop{\mathrm{rk}}T\ge\alpha`$ for all $`\alpha\lt\lambda`$. Rank is monotone under inclusion of trees.

**Lemma 4.4.** Suppose (S) fails. For every $`\alpha\lt\omega_1`$, every $`b\gt1`$ and every infinite $`N\subseteq\mathbb N`$ there are an infinite $`N'\subseteq N`$, a front $`\mathcal F`$ on $`N'`$ and a map $`y:\mathcal F\to bB_X`$ such that for every infinite $`N''\subseteq N'`$

- (a) $`\mathop{\mathrm{rk}}\mathcal T\bigl(y(\mathcal F|N'')\bigr)\ge\alpha`$, and
- (b) there are $`s,s'\in\mathcal F|N''`$ with $`\|y(s)-y(s')\|\ge1`$.

*Proof.* We use induction on $`\alpha`$.

*Case $`\alpha=0`$.* Choose unit vectors $`x_m`$ one at a time, each at distance exactly $`1`$ from the span of the previous ones: take a vector outside this finite-dimensional span, subtract a nearest point of the span and normalise. Then $`\|x_m-x_n\|\ge1`$ for $`m\ne n`$. Take $`N'=N`$, $`\mathcal F=\{\{m\}:m\in N\}`$ and $`y(\{m\})=x_m`$.

*Case $`\alpha+1`$.* Apply the induction hypothesis with $`(1+b)/2`$ to get $`N_1,\mathcal F,y`$. Lemma 4.3 gives $`q,\varsigma`$ and $`N'\subseteq N_1`$ such that

```math
y^+(s\cup t)=q+\tfrac12\varsigma y(s)+y(t)
```

maps $`\mathcal F^+|N'`$ into $`bB_X`$. Let $`N''\subseteq N'`$ be infinite. By (b) for $`y`$ there are $`s,s'\in\mathcal F|N''`$ with $`\|y(s)-y(s')\|\ge1`$. Let $`w=\frac12\varsigma(y(s)-y(s'))`$, so $`\|w\|\ge\frac12`$, and let $`N'''`$ be the set of elements of $`N''`$ above $`\max(s\cup s')`$. Suppose $`(w_1,\dots,w_n)\in\mathcal T(y(\mathcal F|N'''))`$ with base point $`z`$. Then for all $`\epsilon_0,\dots,\epsilon_n\in\{0,1\}`$ the vector

```math
q+\tfrac12\varsigma y(s')+z+\epsilon_0w+\sum_{i=1}^n\epsilon_iw_i
```

has the form $`q+\frac12\varsigma y(s^*)+y(t)`$ with $`s^*\in\{s,s'\}`$ and $`t\in\mathcal F|N'''`$, so it lies in $`y^+(\mathcal F^+|N'')`$. Thus $`(w,w_1,\dots,w_n)\in\mathcal T(y^+(\mathcal F^+|N''))`$. By (a) for $`N'''`$ the rank of the latter tree is at least $`\alpha+1`$. For (b), fix $`s\in\mathcal F|N''`$ and use (b) for $`y`$ beyond $`\max s`$: if $`s\lt t,t'`$ and $`\|y(t)-y(t')\|\ge1`$, then $`\|y^+(s\cup t)-y^+(s\cup t')\|\ge1`$.

*Case of a limit $`\lambda`$.* Let $`\alpha_1\lt\alpha_2\lt\cdots`$ converge to $`\lambda`$. By induction there are $`N\supseteq N_1\supseteq N_2\supseteq\cdots`$, fronts $`\mathcal F_i`$ on $`N_i`$ and maps $`y_i:\mathcal F_i\to bB_X`$ as in the lemma for $`\alpha_i`$. Pick $`n_1\lt n_2\lt\cdots`$ with $`n_i\in N_i`$, let $`N'=\{n_i:i\ge1\}`$, and define

```math
\mathcal F=\left\{\{n_i\}\cup s:\ i\ge1,\ s\in\mathcal F_i,\ s\subseteq\{n_{i+1},n_{i+2},\dots\}\right\},\qquad y(\{n_i\}\cup s)=y_i(s).
```

This is a front on $`N'`$. If $`N''\subseteq N'`$ is infinite and $`n_i\in N''`$, then $`y(\mathcal F|N'')`$ contains $`y_i(\mathcal F_i|\{n\in N'':n\gt n_i\})`$. So the rank in (a) is at least $`\alpha_i`$ for infinitely many $`i`$, hence at least $`\lambda`$. Property (b) follows in the same way. ∎

*Proof of Proposition 4.2.* Apply Lemma 4.4 with $`b=3/2`$. If $`(w_1,\dots,w_n)\in\mathcal T(\frac32B_X)`$, then $`\|\sum_{i\in I}w_i\|\le3`$ for all $`I\subseteq\{1,\dots,n\}`$, as this is a difference of two points of $`\frac32B_X`$. So the tree

```math
T=\left\{(w_1,\dots,w_n):\ \|w_i\|\ge\tfrac12\text{ for all }i,\ \left\|\sum_{i\in I}w_i\right\|\le3\text{ for all }I\right\}
```

has rank at least $`\alpha`$ for every $`\alpha\lt\omega_1`$. Let $`Q`$ be a countable dense subset of $`X`$ and choose maps $`\pi_i:X\to Q`$ with $`\|\pi_i(w)-w\|\le2^{-i-1}`$ for $`i\ge1`$. The map $`(w_1,\dots,w_n)\mapsto(\pi_1(w_1),\dots,\pi_n(w_n))`$ preserves length and initial segments. It sends $`T`$ into the countable tree $`T'`$ of sequences in $`Q`$ with $`\|w_i\|\ge\frac14`$ and all partial subset sums of norm at most $`4`$. Hence $`T'`$ also has rank at least $`\alpha`$ for every $`\alpha\lt\omega_1`$. A countable tree without infinite branches has countable rank, so $`T'`$ has an infinite branch $`(w_i)_{i\ge1}`$. All its finite subset sums have norm at most $`4`$, so $`\sum_i|x^*(w_i)|\le8\|x^*\|`$ for each $`x^*\in X^*`$. Thus $`\sum w_i`$ is weakly unconditionally Cauchy, and it diverges as $`\|w_i\|\ge\frac14`$. By the Bessaga–Pełczyński theorem $`X`$ contains $`c_0`$. ∎

## 5. Separable spaces containing $`c_0`$

**Proposition 5.1.** If a separable Banach space $`X`$ contains an isomorphic copy of $`c_0`$, then $`\gamma(X)\le16/9`$.

*Proof.* Let $`0\lt\varepsilon\lt2/9`$, with $`R=2-\varepsilon`$ and $`t=2-2\varepsilon`$ as before. The bound $`\varepsilon\le1/8`$ is not used in this section. Let $`\Lambda\gt1`$ and $`c\gt0`$, and put

```math
\theta=\Lambda(2+\varepsilon)-t .
```

As $`\Lambda\to1`$ and $`c\to0`$ we have $`\theta\to3\varepsilon`$ and $`t-c-\Lambda\varepsilon-2\theta\to2-9\varepsilon\gt0`$. Fix $`\Lambda`$ and $`c`$ with

```math
2\theta\le t-c-\Lambda\varepsilon . \tag{5.1}
```

By James' distortion theorem there are $`u_1,u_2,\dots\in X`$ with $`\Lambda^{-1}\max|a_i|\le\|\sum a_iu_i\|\le\max|a_i|`$ for all finitely supported scalars. The coordinate functionals extend to $`\varphi_i\in X^*`$ with $`\varphi_i(u_j)=\delta_{ij}`$ and $`\|\varphi_i\|\le\Lambda`$. Since $`X`$ is separable, we may pass to a subsequence and assume that $`\varphi_i\to\varphi`$ weak*.

Let $`(x_n)`$ be dense in $`X`$, and let $`K_b=2b+6`$. We build points $`f_1,f_2,\dots`$ and finite sets $`\varnothing=I_0\subseteq I_1\subseteq I_2\subseteq\cdots\subseteq\mathbb N`$ such that

```math
\#\{i\in I_b:|\varphi_i(f_b-f_a)|\ge2\theta\}\ge K_b\qquad\text{for }a\lt b. \tag{5.2}
```

Suppose $`f_1,\dots,f_p`$ and $`I_1,\dots,I_p`$ are built and the next $`x=x_n`$ has distance greater than $`R`$ from all of them. Points $`x_n`$ closer than that are skipped. Let $`I=I_p\cup J`$, where $`J`$ is finite, lies above $`I_p`$, and starts so late that

```math
|\varphi_i(x-f_a)-\varphi(x-f_a)|\le c\qquad\text{for }i\in J,\ a\le p .
```

Choose signs $`s\in\{\pm1\}^I`$ uniformly at random and let $`v=\sum_{i\in I}s_iu_i\in B_X`$. Then $`\varphi_i(v)=s_i`$ for $`i\in I`$.

*Blocking points.* Let $`N_a=\#\{i\in I:|\varphi_i(x-f_a)|\ge\theta\}`$. If $`i`$ is counted here and $`s_i`$ is the sign of $`\varphi_i(x-f_a)`$, then

```math
\|x-f_a+tv\|\ge\Lambda^{-1}|\varphi_i(x-f_a)+ts_i|\ge\Lambda^{-1}(\theta+t)=2+\varepsilon .
```

So $`\|x-f_a+tv\|\lt2+\varepsilon`$ has probability at most $`2^{-N_a}`$. If $`a\lt b\le p`$ and $`i`$ is counted in (5.2), then $`i`$ is counted in $`N_a`$ or in $`N_b`$. Hence $`N_a+N_b\ge K_b`$. It follows that at most one index $`e\le p`$ has $`N_e\lt K_e/2`$: two such indices $`a\lt b`$ would give $`N_a+N_b\lt(K_a+K_b)/2\le K_b`$. With probability at least $`1-\sum_{a\ge1}2^{-(a+3)}=\frac78`$ we therefore have

```math
\|x-f_a+tv\|\ge2+\varepsilon\qquad\text{for all }a\le p\text{ with }a\ne e. \tag{5.3}
```

*The exceptional point.* If $`e`$ exists, then $`v`$ and $`-v`$ have the same distribution and $`x-f_e`$ is the average of $`x-f_e\pm tv`$. So $`\|x-f_e+tv\|\ge\|x-f_e\|\gt R`$ with probability at least $`\frac12`$.

*Fresh coordinates.* Let $`\varsigma_a`$ be the sign of $`\varphi(x-f_a)`$, with $`\varsigma_a=1`$ if this number is $`0`$. If $`J`$ is large enough, then with probability at least $`\frac78`$ every $`a\le p`$ has at least $`K_{p+1}`$ indices $`i\in J`$ with $`s_i=\varsigma_a`$.

As $`\frac12-\frac18-\frac18\gt0`$, some choice of signs has all three properties. If $`e`$ exists, let $`z=x-f_e+tv`$ and $`a^*=\varepsilon z/\|z\|`$. Otherwise let $`a^*=0`$. Define $`f_{p+1}=x+tv+a^*`$ and $`I_{p+1}=I`$. Then $`\|f_{p+1}-x\|\le t+\varepsilon=R`$, $`\|f_{p+1}-f_e\|=\|z\|+\varepsilon\gt2`$, and $`\|f_{p+1}-f_a\|\ge2`$ for the other $`a`$ by (5.3). For $`i\in J`$ with $`s_i=\varsigma_a`$,

```math
|\varphi_i(f_{p+1}-f_a)|\ge\varsigma_a\bigl(\varphi_i(x-f_a)+ts_i+\varphi_i(a^*)\bigr)\ge|\varphi(x-f_a)|-c+t-\Lambda\varepsilon\ge2\theta
```

by (5.1). There are at least $`K_{p+1}`$ such $`i`$, so (5.2) holds for $`b=p+1`$.

The points $`f_a`$ form a 2-separated set within distance $`R`$ of every $`x_n`$. Hence $`\gamma(X)\le2-\varepsilon`$ for every $`\varepsilon\lt2/9`$. ∎

*Proof of Theorem 1.* By the reductions in Section 1, let $`X`$ be a separable infinite-dimensional Banach space. If $`X`$ contains $`c_0`$, use Proposition 5.1. If not, (S) holds by Proposition 4.2, and Proposition 4.1 gives $`\gamma(X)\lt2`$. ∎

## 6. The metrisable case of Problem 7.3

[Problem 7.3](https://arxiv.org/pdf/2602.12934v2.pdf#page=38) asks whether $`\gamma^*(C(K))=1`$ for all (metrisable) compact spaces $`K`$.

**Proposition 6.1.** If $`K`$ is a nonempty compact metrisable space, then $`\gamma^*(C(K))=1`$.

*Proof.* We build a finite or infinite list of points $`p_1,p_2,\dots`$ of $`K`$ and functions $`\psi_1,\psi_2,\dots`$ in $`C(K)`$ with

```math
\psi_j(p_j)=1,\qquad \psi_j(p_i)=0\quad\text{for }i\lt j. \tag{6.1}
```

Let $`G`$ be the group of finite sums $`\sum c_j\psi_j`$ with $`c_j\in2\mathbb Z`$. If $`g=\sum c_j\psi_j`$ and $`i`$ is the least index with $`c_i\ne0`$, then $`g(p_i)=c_i`$. So $`G`$ is 2-separated for any choice satisfying (6.1).

Let $`(x_n)`$ be a sequence in $`C(K)`$ in which every element of some countable dense set occurs infinitely often, and let $`\varepsilon_n\to0`$ with $`\varepsilon_n\gt0`$. Let $`\rho`$ be a metric on $`K`$. At stage $`n`$ we have a finite set $`P`$ of points and the group $`G_P`$ of their functions. By (6.1) we can choose the coefficients in order and find $`g\in G_P`$ with $`|x_n-g|\le1`$ on $`P`$. Let $`y=x_n-g`$ and $`A=\{|y|\ge1+\varepsilon_n\}`$, a compact set disjoint from $`P`$. If $`A=\varnothing`$, go to the next stage. Otherwise choose $`r\gt0`$, at most the distance from $`P`$ to $`A`$, such that $`|y(q)-y(q')|\le\varepsilon_n`$ when $`\rho(q,q')\lt r`$. Let $`q_1,\dots,q_m`$ be a maximal subset of $`A`$ with mutual distances at least $`r`$, and put

```math
\beta_i(q)=\max\bigl(0,1-\rho(q,q_i)/r\bigr),\qquad S=\sum_{i=1}^m\beta_i,\qquad \mu=\min_AS,\qquad \psi_{(i)}=\frac{\beta_i}{\max(S,\mu)} .
```

By maximality $`\mu\gt0`$, and $`\mu\le S(q_1)=1`$. So $`\psi_{(i)}`$ is continuous, $`\psi_{(i)}(q_k)=\delta_{ik}`$, and $`\psi_{(i)}`$ vanishes on $`P`$. The functions have sum at most $`1`$ on $`K`$ and exactly $`1`$ on $`A`$. Append the points $`q_i`$ and functions $`\psi_{(i)}`$ to the lists. Then (6.1) still holds.

Choose $`c_i\in2\mathbb Z`$ with $`|y(q_i)-c_i|\le1`$ and let $`h=\sum_ic_i\psi_{(i)}`$. If $`\psi_{(i)}(q)\gt0`$, then $`\rho(q,q_i)\lt r`$ and $`|y(q)-c_i|\le1+\varepsilon_n`$. On $`A`$ the value $`h(q)`$ is a convex combination of such $`c_i`$, so $`|y-h|\le1+\varepsilon_n`$. Off $`A`$ it is a convex combination of such $`c_i`$ and $`0`$, and $`|y(q)-0|\lt1+\varepsilon_n`$ as well. Hence $`\|x_n-(g+h)\|\le1+\varepsilon_n`$ with $`g+h\in G`$.

Since each member of a dense set is treated for arbitrarily small $`\varepsilon_n`$, the group $`G`$ is $`r`$-dense for every $`r\gt1`$. ∎

For $`K=[0,1]`$ one can take the even integer combinations of the Faber–Schauder functions. That special case is contained in the quantisation theorem of Dilworth, Odell, Schlumprecht and Zsák for the Schauder basis of $`C([0,1])`$ ([Theorem 3.2](https://arxiv.org/pdf/math/0606317v1.pdf#page=11)). The nonmetrisable case of Problem 7.3 is not treated here.
