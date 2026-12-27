# Near equality at the first omitted power of two

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

Write $`\ell=\log d`$, $`K=d/\ell`$, $`X=dK^2`$. Let $`Y=\{y_1\lt y_2\lt\cdots\}`$ consist of integers at least $`d+1`$. As usual, each member is forbidden to equal a sum of distinct earlier members plus a remainder between $`0`$ and $`d-1`$. A set $`Y`$ may be finite.

**Theorem.** Suppose $`d\to\infty`$ and
```math
 W(Y)=\sum_{y\in Y}d/y=2\log K+\gamma-\log2-2+o(1),
 \tag{1}
```
the [optimal value to this accuracy](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/UNIFORM.md). For every fixed $`0\lt\delta\lt1/2`$ we have
```math
 \begin{aligned}
 y_i&=(1+o(1))id &&\text{uniformly for }1\le i\le(1/2-\delta)K^2,
 \\ W(Y\cap((1/2+\delta)X,\infty))&=o(1).
 \end{aligned}
 \tag{2}
```
In particular all the indicated terms exist. For every **fixed** $`i`$ there is a sharper statement,
```math
 y_i=i(d+K)+o(K).
 \tag{3}
```
For the original reciprocal-sum problem with first omitted power $`d`$, these assertions concern the terms after the prescribed powers of two.

*Proof.* We may work with finite $`Y`$ by truncating so that the omitted weight is $`o(1)`$. We use the notation of the [proof of the uniform approximation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/UNIFORM.md), including $`r,t,B,E,I,P,p_0,p,c,T`$, with $`N=d+1`$. Its Section 6 gives $`M=1`$ along every convergent subsequence of $`y_1/d`$, and that quotient is bounded. Thus use $`M=j=1`$. We give details on how close the inequalities of that proof must be.

We let its auxiliary parameters $`\alpha,\varepsilon`$ tend to zero and $`C`$ tend to infinity sufficiently slowly. This can be done along any sequence satisfying (1). For each successive fixed choice of the parameters, take the threshold in $`d`$ so large that all the estimates used below hold to within an error tending to zero with the choice number. Include the estimates $`r/K=o(1)`$, $`\log r/\ell\to1`$, $`E/(t y_t)=o(1)`$, and all estimates of the [replacement lemmas](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/REPLACEMENTS.md) needed below. For (3) we make the choice for a single fixed $`i`$, and can include the lemma for groups of $`i+1`$ terms and the extra fixed tolerances specified there.

By (10) of the uniform approximation, $`p`$ is bounded away from zero and
```math
 0\le 2(p-1-\log p)+(P-p)\le o(1).
```
Indeed $`c=p+o(1)`$, $`a_M\to1`$ and (1) leaves no fixed loss. Thus $`P,p\to1`$ and $`t/K\to1`$.

## 1. Locating the cutoff

Set $`z_i=y_i/d`$, $`e_i=z_i-i`$,
```math
 U=\frac{e_t}{z_t},\qquad A=\frac1{t z_t}\sum_{i\le t}e_i .
```
We have $`0\le A\le U\le1`$ since the $`e_i`$ are nonnegative and nondecreasing. The loss in the first $`r`$ terms compared with $`H_r`$ is at least $`1-o(1)`$ by the early loss bound of Section 4 there. The remaining terms through $`t`$ lose at least
```math
 \sum_{r\lt i\le t}\frac{e_i}{t z_t}\ge A-r/t=A-o(1)
```
relative to the corresponding harmonic sum. The later terms contribute at most $`\log(T/y_t)-1+o(1)`$, by the integral on $`I`$ and the tail estimate. Now the definition (9) of $`T`$ gives
```math
 \frac{T}{y_t}\frac{2}{t+1}
 =1-U+\frac{2t}{t+1}A+o(1).
```
Combining the three bounds with (1) gives
```math
 0\le \log\left(1-U+\frac{2t}{t+1}A+o(1)\right)-A+o(1).
```
The argument of the logarithm is at most $`1+A+o(1)`$. Since $`\log(1+A)\lt A`$ for $`A\gt0`$, this forces $`A\to0`$ and then $`U\to0`$. Hence $`y_t\sim td`$ and $`T\sim X/2`$. The tail assertion in (2) follows.

## 2. All ranks below the cutoff

For $`d\le x\le T`$ define the nonnegative function
```math
 L(x)=\frac{d}{x}\left(\lfloor x/d\rfloor-Y(x)\right),
 \qquad Y(x)=|Y\cap[1,x]|.
```
The grid of positive multiples of $`d`$ has weight $`H_{\lfloor T/d\rfloor}=2\log K+\gamma-\log2+o(1)`$ through $`T`$. Partial summation against this grid gives
```math
 L(T)+\int_d^T L(x)\frac{dx}{x}=2+o(1).
 \tag{4}
```
The bounds of the uniform proof already account for the entire loss here. More precisely, define $`b(x)`$ to be $`p/(\ell+p)`$ on $`[d\ell,rd]`$, $`P/(\ell+P)`$ on $`I`$ and zero elsewhere. The intervals are disjoint since $`B\ge d^2`$, and $`I`$ lies below $`T`$. Their logarithmic lengths are both $`(1+o(1))\ell`$, so the integral of $`b(x)`$ against $`dx/x`$ is $`2+o(1)`$. By (8) there, for $`x\le rd`$,
```math
 Y(x)\le x/(d+pK)+6.
```
By the definition of $`P`$ we have $`Y(x)\le x/(d+PK)`$ on $`I`$. Thus on both intervals $`L(x)\ge b(x)-7d/x`$, and the integral of the error there is $`o(1)`$. By (4),
```math
 \int_d^T |L(x)-b(x)|\frac{dx}{x}=o(1).
```
In particular, on any subinterval of bounded logarithmic length the integral of $`L`$ is $`o(1)`$, uniformly, since $`\sup b=o(1)`$.

Fix $`\delta`$ as in (2) and let $`\xi\gt0`$ be small enough that $`(1+\xi)(1/2-\delta)\lt1/2`$. If $`y_i\gt(1+\xi)id`$, or that term is missing, for any $`i`$ in (2), use $`[id,(1+\xi)id]\subset[d,T]`$. We have $`Y(x)\le i-1`$ there, hence $`L(x)\ge1-id/x`$. Its integral is at least $`\int_1^{1+\xi}(1-1/v)\,dv/v\gt0`$, a contradiction. As $`y_i\ge id`$ and $`\xi`$ can be arbitrarily small, this proves (2).

## 3. The correction at a fixed rank

Fix $`i`$ and $`0\lt\xi\lt1/4`$. Suppose first that $`y_i\le id+(i-\xi)K`$ along a subsequence. Since $`p_0\ge p\to1`$ and $`j=1`$ in the definition of $`p_0`$, at most two of the gaps among $`y_2,\ldots,y_r`$ are below $`d+(1-\xi/(2i))K`$. Choose a fixed $`v\gt i`$ such that the $`i`$ gaps from $`y_v`$ through $`y_{v+i}`$ avoid the exceptions, passing to a subsequence. This is possible using three disjoint groups of $`i`$ gaps. Thus $`y_{v+i}-y_v\gt y_i`$. But by (2) the excess is $`o(d)`$ for these fixed indices. This gives a forbidden representation using $`y_v,y_i`$.

Suppose instead $`y_i\ge id+(i+\xi)K`$. Take a group of $`i+1`$ terms from (8) of the replacement argument. Its endpoints $`v,v'`$ lie above $`BK^{2\alpha}`$ and through $`E`$, and
```math
 w=y_i+v-v'\ge(\xi/2)K,\qquad w=o(d)
```
by $`P\to1`$ and (2). Repeat the replacement lemma with the same $`r`$ but now
```math
 t'=\lceil(1-\xi/4)K\rceil.
```
Its supports omit $`y_i,v,v'`$. Add $`v'`$ to the smaller sum and $`y_i,v`$ to the larger sum. The new difference is at least $`(1+\xi/4-o(1))K`$ and at most $`3d/4+o(d)`$. With remainders this meets the cutoff lemma with $`\eta=\xi/10`$ for large $`d`$. As in (9) of the uniform approximation, the weight beyond
```math
 T'=\sum_{s\le t'}y_s+4t' y_{t'}/C+6E
```
is $`o(1)`$. But (2) gives $`T'/X\to (1-\xi/4)^2/2`$ since $`E=o(t y_t)=o(X)`$. Choose any constants $`(1-\xi/4)^2/2\lt a\lt b\lt1/2`$. The ranks from $`\lceil aK^2\rceil`$ to $`\lfloor bK^2\rfloor`$ are beyond $`T'`$ for large $`d`$, with weight tending to $`\log(b/a)\gt0`$ by (2). This contradiction proves (3).
