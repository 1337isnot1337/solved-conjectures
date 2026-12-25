# A strict improvement in the random-order lower bound for Property B

OpenAI Codex and Cinna Davis · 25 December 2026 · [Erdős 901](https://www.erdosproblems.com/901) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1607)

Let $m(n)$ be the minimum number of edges in a finite $n$-uniform hypergraph without a proper two-coloring. Logarithms are natural.

**Theorem.** For all sufficiently large $n$, with $`\eta=10^{-150}`$,

```math
 m(n)>2^n\sqrt{\frac{(1+\eta)n}{2\log n}}.                    \tag{1}
```

The small explicit gain serves to separate the constants. [Cherkashin and Kozik, p. 1](https://arxiv.org/pdf/1310.1368#page=1) obtain the bound with any fixed multiplier below one. Their random-order argument gives the lower order of [Radhakrishnan and Srinivasan](https://doi.org/10.1002/%28SICI%291098-2418%28200001%2916%3A1%3C4%3A%3AAID-RSA2%3E3.0.CO%3B2-2). The conjectured order $`n2^n`$ in [Erdős and Lovász, p. 610](https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2) is still open.

The argument studies what equality would require after partially coloring the vertices. The product of two conditional edge counts would stay close to a deterministic path. We use that path to bound a stopped second moment from below. The sizes of intersections of edges give an incompatible upper bound through a correlation polynomial.

## The cost of completing a partial coloring

Suppose (1) fails. Pass to a sequence with $`n\to\infty`$ of non-two-colorable hypergraphs $H$, writing $m$ for their edge counts, such that

```math
 M=m2^{-n},\qquad \frac{2M^2\log n}{n}\le1+\eta.                \tag{2}
```

Give the vertices independent uniform clocks in $`[0,1]`$ and independent fair signs. At time $t$ expose all signs whose clocks have rung. If $`s_e`$ vertices of edge $e$ have been exposed, define

```math
 P_e(t)=2^{s_e}\mathbf 1_{\{\text{all exposed signs of }e\text{ are positive}\}},
 \qquad U_t=\frac1m\sum_e P_e(t).
```

Define $`Q_e(t), V_t`$ by reversing the signs. Both averages have expectation one even conditional on the set of exposed vertices. Write

```math
 X_t=U_tV_t,\qquad
 G_t=\frac1{m^2}\sum_{|e\cap f|=1}P_e(t)Q_f(t),
```

where the sum is over ordered pairs. We first prove that for every fixed $`0\le T\lt1`$,

```math
 G_T\ge \frac{1-T}{1+\eta}-o_{\mathbb P}(1).                                    \tag{3}
```

Here a one-sided estimate means the positive part of the deficit tends to zero in probability.

Conditional on the exposure at $T$, each edge with only positive exposed signs gives a constraint forbidding all positive signs on its remaining vertices. There is a corresponding negative constraint for each edge with only negative exposed signs. An untouched edge gives both constraints. Give each constraint with $k$ remaining vertices weight $`2^{-k}`$. The total weights are $`MU_T`$ and $`MV_T`$ respectively.

Put $`r=(1-T)n`$, $`b=n^{2/3}`$ and $`p=(\log n)/(2r)`$. For large $n$ we have $`0\lt p\lt1`$. Give the remaining vertices independent uniform ranks on $`[0,1]`$. Color those below $`(1-p)/2`$ positive and those above $`(1+p)/2`$ negative. We call the intervening interval the center. Ties and boundary hits have probability zero.

1. For a constraint with $`|k-r|>b`$, declare failure unless some vertex already received the opposite sign outside the center. Its conditional failure probability is at most $`2^{-k}(1+p)^n`$. Conditional on the clocks, taking expectation in the signs cancels the factor $`2^{s_e}`$ in the weights. By the binomial tail bound, the expected sum of these failure probabilities is at most $`4M(1+p)^n\exp(-2n^{1/3})=o(1)`$.
2. For the remaining constraints, declare failure if all ranks lie in the outer interval of the forbidden sign. The total conditional probability bound is at most $`M(U_T+V_T)(1-p)^{r-b}=o_{\mathbb P}(1)`$ by (2) and the mean-one identities.
3. A remaining positive constraint still needing an opposite sign requests a negative sign at its largest rank. A remaining negative constraint still needing an opposite sign requests a positive sign at its smallest rank. Outside the preceding failures these ranks are central. If two requests conflict, their common vertex is the only common unexposed vertex, since every other common rank would have to be both smaller and larger. No exposed vertex can be common to surviving opposite constraints. Thus the original edges meet exactly once.

For such an ordered pair of residual sizes $k,l$ the conditional probability of conflict is at most

```math
 \int_{(1-p)/2}^{(1+p)/2} y^{k-1}(1-y)^{l-1}\,dy
 \le 4p(1+p)^{2b}\,2^{-k-l}.                                    \tag{4}
```

Indeed, pair off the factors $`2y`$ and $`2(1-y)`$, whose product is at most one. At most $2b$ factors remain. Without any failure all requests can be honored and all unrequested vertices colored arbitrarily. Since this would color $H$ properly, a union bound gives

```math
 1\le o_{\mathbb P}(1)+4p(1+p)^{2b}M^2G_T.
```

Now $`pb=o(1)`$ and $`4pM^2\le(1+\eta)/(1-T)`$, proving (3).

## The product path

For $`0\le a\lt b\lt1`$, condition on the history up to time $a$. The conditional expectation of $`P_e(b)Q_f(b)`$ equals $`P_e(a)Q_f(a)`$ times

```math
 \left(\frac{1-b}{1-a}\right)^{|e\cap f|}.
```

In this filtration future clock times are hidden. Every common vertex must stay unexposed, while the factors at other vertices have conditional mean one relative to their current values. Zero products stay zero. Thus $`G_t/(1-t)`$ is a martingale and $`X_t-G_t`$ is a nonnegative supermartingale starting at $`1-G_0`$.

From here on take $`T=1/2`$ or $`T=1/256`$. By (3) the expected positive part of $`1-G_T/(1-T)`$ is at most $`2\eta`$ for large $n$, since that positive part is bounded by one. As $`\mathbb E[G_T/(1-T)]=G_0\le1`$, it follows that

```math
 1-G_0\le2\eta,\qquad
 \mathbb E\left|\frac{G_T}{1-T}-1\right|\le4\eta .
```

Set $`\delta=10^{-70}`$ and $`h=10^{-11}`$. Apply the maximal inequality at threshold $`\delta/2`$ to the absolute deviation of $`G_t/(1-t)`$ from one and separately to $`X_t-G_t`$. This gives

```math
 \Pr\left(\sup_{0\le t\le T}|X_t-(1-t)|>\delta\right)
 \le 12\eta/\delta.                                               \tag{5}
```

## How much the individual counts fluctuate

Now reveal all clock times in advance. This does not change (5) as a probability statement. Index the successive sign reveals through $T$ by $j$, at times $t_j$, with $`t_0=0`$. Append a final step at $T$ with no update. The probability of a gap above $`\delta`$ between successive times is at most $`\eta/\delta`$ for sufficiently large $n$. Indeed there are at least $n$ clocks and a fixed finite grid of mesh below $`\delta/3`$ suffices to test for an empty interval.

Use $`U_j,V_j,X_j`$ temporarily for the values at these steps. Given the past signs and all clocks, let $a_j,b_j$ be the fractions of the current positive and negative weights incident to the next vertex, with zero for a vanishing denominator. Set both fractions to zero for the final step. For the next fair sign $`\xi_j`$ we have

```math
 U_j=U_{j-1}(1+\xi_j a_j),\qquad V_j=V_{j-1}(1-\xi_j b_j),
```
```math
 X_j-X_{j-1}=X_{j-1}\big(\xi_j(a_j-b_j)-a_jb_j\big).
```

Put $`Y_j=X_j-(1-t_j)`$. Stop at the first step with $`|Y_j|>\delta`$, including that step, or at the end if there is none. Write $`\tau`$ for this index. The product increases by at most a factor four in one step, so $`|Y_\tau|\le9`$. By (5),

```math
 \mathbb E Y_\tau^2\le \delta^2+81\cdot12\eta/\delta\le10^{-75}.
```

Summing the conditional drifts gives $`\mathbb E\sum_{j\le\tau}X_{j-1}a_jb_j\le1`$ by nonnegativity of $X$. Expand the stopped square increments of $Y$. The conditional mean increment of $Y$ is $`t_j-t_{j-1}-X_{j-1}a_jb_j`$, and its conditional variance is $`X_{j-1}^2(a_j-b_j)^2`$. Thus

```math
 \mathbb E\sum_{j\le\tau}X_{j-1}^2(a_j-b_j)^2
 \le\mathbb E Y_\tau^2+2\delta(T+1)\le5\delta.                    \tag{6}
```

On each included step $`X_{j-1}\ge1/4`$. The stopped martingale of cumulative noise terms has second moment bounded by (6). By the maximal inequality for its square, Markov's inequality for the sum in (6), the clock gap bound and (5), outside an event of probability at most

```math
 85\delta/h^2+13\eta/\delta\lt 10^{-44}=:\rho
```

we have all of the following properties. No path or clock gap violation occurs, $`\sum_j(a_j-b_j)^2\le h^2`$, and every partial sum of $`X_{j-1}\xi_j(a_j-b_j)`$ has absolute value at most $h$.

On this event $`D_j=\sum_{i\le j} X_{i-1}a_ib_i`$ differs from $t_j$ by at most $`2h`$ by the product identity. Consequently $`\max_j a_jb_j\le4(4h+\delta)\le20h`$. Also, with $`s=-\log(1-T)`$,

```math
 \left|\sum_j a_jb_j-s\right|\le 10h.                             \tag{7}
```

To see this, sum the increments of $D$ against $`1/X_{j-1}`$. Replacing this by $`1/(1-t_{j-1})`$ costs at most $`8\delta D_{\rm end}\le8\delta`$. Replacing the increments of $D$ by the time increments costs at most $`6h`$ by summation by parts, since the new integrand is increasing from one to at most two. The error of the left Riemann sum for $`\int_0^T(1-t)^{-1}dt`$ is at most $`4\delta`$.

Now $`\sum a_j^2\le2\sum a_jb_j+h^2\lt2`$. By Cauchy–Schwarz, $`|\sum a_j^2-\sum a_jb_j|\le\sqrt2 h`$. In particular $`\sum a_j^2\le s+12h\lt1`$, and $`\max a_j^2\le21h`$ since $`|a_j-b_j|\le h`$. From $`\log(1+y)\ge y-y^2/2`$ for nonnegative $y$ we get

```math
 \sum_j\log(1+a_j^2)\ge s-12h-21h/2\ge s-10^{-8}.                \tag{8}
```

## Stopping before an exceptional fluctuation

Use a new stopping rule. Stop the $U$ process **before** the first step that would make the running sum of $`a_j^2`$ exceed one. This is possible since $a_j$ is known before the sign. Write $W_T$ for the terminal stopped value, $`c_j`$ for the retained coefficients (zero after stopping) and $`P=\prod_j(1+c_j^2)`$. The probability of this cutoff is at most $`\rho`$. Successive conditional expectations give

```math
 \mathbb E\frac{W_T^2}{P}=1,\qquad
 \mathbb E\frac{W_T^4}{\prod_j(1+6c_j^2+c_j^4)}=1,
 \qquad \mathbb E W_T^2\le e,\qquad \mathbb E W_T^4\le e^7 .
```

The two bounds follow from $`\sum c_j^2\le1`$. On the event giving (8), $`P\ge\exp(s-10^{-8})`$. The contribution from its complement to $`\mathbb E[W_T^2/P]`$ is at most $`\sqrt{e^7\rho}`$ by Cauchy–Schwarz. Therefore

```math
 \mathbb E W_T^2\ge e^{s-10^{-8}}(1-\sqrt{e^7\rho})
 \ge\frac1{1-T}-10^{-7}.                                        \tag{9}
```

Since $U$ is a martingale conditional on the clocks, its terminal value has conditional mean $W_T$ given the stopped history. With $`B=10^{14}`$ this gives

```math
 D=\mathbb E(U_T-B)_+\le e/B+\sqrt{e\rho}\le4\cdot10^{-14}.      \tag{10}
```

Indeed, on paths without a cutoff use $`W_T^2/B`$. On paths with a cutoff use $U_T$ and take conditional expectation at stopping.

## A correlation polynomial

Take $`T=1/2`$. Given the set of exposed vertices, draw two fair sign vectors $`\sigma,\sigma'`$ with correlation $y$ at each vertex, independently between vertices. Set $`f(\sigma)=\min(U_T(\sigma),B)`$ and $`F(y)=\mathbb E[f(\sigma)f(\sigma')]`$, averaging over the exposed set as well. Expanding $f$ in products of signs, each subset of size $j$ contributes the square of its coefficient times $`y^j`$. Thus $F$ is a polynomial with nonnegative coefficients. We have $`F(0)\le1`$ by the conditional mean-one identity, and $`F(1)\le e+B^2\rho\le3`$ by the cutoff estimate.

For $`-1\le y\le0`$ the untruncated expectation equals

```math
 \frac1{m^2}\sum_{e,f\in H}(1+Ty)^{|e\cap f|}.
```

A common vertex contributes one when unexposed and $`1+y`$ in expectation when exposed. Other vertices have mean factor one. This expression differs from $`1+Ty`$ by at most $`1-G_0\le2\eta`$. Truncation costs at most $2D$. Indeed, given the exposed set, $`(U_T(\sigma)-B)_+`$ is increasing in the signs and the conditional mean of $`U_T(\sigma')`$ given $`\sigma`$ is decreasing. Their covariance is nonpositive by the product-measure correlation inequality, which follows by conditioning on one sign at a time. Bound the other truncation term by symmetry. Hence

```math
 |F(y)-(1+Ty)|\le2\eta+2D\qquad(-1\le y\le0).                   \tag{11}
```

Set $`z=1/128`$. Nonnegative coefficients give

```math
 F(z)\le3F(0)-3F(-z)+F(-2z)+6z^3F(1).
```

The first three terms reproduce degrees zero through two. For even higher degrees they overestimate the monomial. For odd $`j\ge3`$ the deficit is $`(2^j-2)z^j\le6z^3`$, with equality for $`j=3`$. By (11),

```math
 F(z)\le1+Tz+4(2\eta+2D)+18z^3.                                \tag{12}
```

For a lower bound, couple the sign vectors by sharing the sign on each exposed vertex independently with probability $z$, and otherwise drawing the two signs independently. The shared set has independent membership probability $`t=Tz=1/256`$. Give its vertices fresh independent uniform clocks on $`[0,t]`$, and the other vertices independent uniform clocks on $`(t,1]`$. This realizes the original clock law for the shared process.

Condition on the exposed and shared sets, the shared signs and these auxiliary clocks. The two replicas are conditionally independent, with identical conditional mean $L$ for $f$. For the untruncated variables the conditional mean is the positive average $U'_t$ on the shared set, since each unshared sign averages out. Thus $`F(z)=\mathbb E L^2`$ and $`\mathbb E(U'_t-L)=D`$, with $`U'_t\ge L`$.

Let $`W'_t`$ be the stopped value in the shared process. Set $`A=10^5`$ and $`Y=\min(W'_t,A)`$. This is a function of the conditioning information. In the shared process $Y$ is measurable at stopping, so $`\mathbb E[U'_tY]=\mathbb E[W'_tY]`$. Consequently

```math
 \begin{aligned}
 F(z)&\ge 2\mathbb E[LY]-\mathbb E Y^2
 \\ &\ge \mathbb E[(W'_t)^2]-\mathbb E[(W'_t-Y)^2]-2AD
 \\ &\ge \frac1{1-t}-10^{-7}-e^7/A^2-2AD
 \\ &\ge \frac1{1-t}-3\cdot10^{-7}.
 \end{aligned}                                                    \tag{13}
```

Here (9) applies at $t$, and the fourth moment controls the truncation at $A$. But $`1/(1-t)-(1+t)=t^2/(1-t)>1.5\cdot10^{-5}`$, whereas the errors in (12) and (13) total less than $`9\cdot10^{-6}`$. This contradiction proves (1).

## Scope and sources

OpenAI Codex developed this argument for Cinna Davis. The [source and status check](https://github.com/1337isnot1337/solved-conjectures/issues/1607#issuecomment-8076653943) covers the underlying question. Additional searches for the asymptotic constant, random greedy colorings, intersection sizes, martingales and Property B found the coefficient in [Cherkashin and Kozik](https://doi.org/10.1002/rsa.20556) and no larger one for arbitrary uniform families. [Grill and Linzmayer](https://arxiv.org/pdf/2403.05674#page=3) discuss this asymptotic bound and improve lower bounds at small uniformities. [Ferber and Shapira](https://arxiv.org/abs/1903.04968) count pairs meeting once. The new ingredient here is the incompatibility between the stopped second moment and the correlation polynomial under near equality. The search was bounded. This is a written partial result without Lean verification.

The [finite checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/check_strict.py) checks 10,206 one-vertex transitions on the Fano plane and a family with several intersection sizes. It also checks their correlation polynomials, a separate stopped process and the numerical margins with rational arithmetic. These computations do not replace the asymptotic argument.
