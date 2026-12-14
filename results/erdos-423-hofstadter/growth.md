# A local growth bound for Hofstadter’s sequence

For $`a_1=1`$ and $`a_2=2`$, take each subsequent $`a_n`$ to be the least integer above $`a_{n-1}`$ that is a sum of two or more consecutive earlier terms. Write $`A=\{a_n:n\ge1\}`$ and $`D(x)=|A\cap[x/2,x]|`$ for positive integers $`x`$.

**Theorem.** For every $`\epsilon>0`$,

```math
D(x)\gg_\epsilon x^{1/\rho-\epsilon},
\qquad
a_n\ll_\epsilon n^{\rho+\epsilon},
\qquad
\rho=\frac{5+\sqrt{517}}{20}.
```

The argument applies more generally to any infinite strictly increasing sequence of positive integers closed under consecutive block sums. Constants in this generalization may also depend on the sequence.

We use local density as in [the December 2026 draft, v0.3](https://github.com/yulalabalzlol/hofstadter423-local-density/tree/a1dc09adf563680459d3a18c2ca1450971888179). We choose the size of the initial segment in response to the actual number of high endpoints, as in [Koch’s two-scale argument](https://doi.org/10.5281/zenodo.24694639). Our estimate uses the second moment of the *low* differences. Section 4 gives a separate proof with just Koch’s incidence input and a slightly larger exponent.

## 1. A local exponent

Put $`S_0=0`$ and $`S_j=\sum_{i=1}^j a_i`$. The last two terms always supply a new candidate, so the rule runs indefinitely. Every positive difference $`S_j-S_i`$ is a term. For a block of at least two terms, its sum exceeds $`a_j`$. If the sum were missing, it would have been an available, smaller candidate at the first step passing it. This is the greedy closure observation used by [Tang, Section 5.1](https://arxiv.org/abs/2603.09939v3).

For any sequence with this closure, $`a_{j+1}\le a_j+a_{j-1}\le2a_j`$ for $`j\ge2`$. We first show that

```math
p_0=\inf\{p>1:D(x)\gg_p x^{1/p}\}
```

is finite. By [Koch, Lemma 1](https://doi.org/10.5281/zenodo.24694639) the sum of any $`r`$ distinct positive-difference multiplicities among $`S_0,\ldots,S_m`$ is $`O((m+1)r^{2/3})`$. Its hypothesis holds since the successive gaps strictly increase. Counting all $`\binom{m+1}{2}`$ pairs and using closure yields at least $`c m^{3/2}`$ terms up to $`S_m`$, with an absolute $`c>0`$.

Consequently $`a_j\le S_m\le m a_m`$ for $`m=\lceil Cj^{2/3}\rceil`$ with $`C`$ sufficiently large. Since $`m^4\le j^3`$ for large $`j`$, induction gives $`a_j\ll j^3`$. Also, for the same choice of $`m`$ and large $`j`$,

```math
a_j\le m a_m\le \frac{m}{j-m} S_j\ll j^{-1/3} S_j.
```

As $`S_j\ll j^4`$, this implies $`a_{j+1}\ll S_j^{11/12}`$. In particular the prefix sums traverse $`[x/2,x]`$ with steps of size $`O(x^{11/12})`$, including the two boundary steps. Each positive prefix sum belongs to $`A`$. Thus $`D(x)\gg x^{1/12}`$ for large $`x`$.

## 2. Finding the high endpoints

Fix $`p>p_0`$, so $`D(y)\gg_p y^{1/p}`$ for all sufficiently large integers $`y`$. From the count at $`y=a_j`$ we obtain both

```math
a_j\ll_p j^p,\qquad
S_j\ge\tfrac12 a_j D(a_j)\gg_p a_j^{1+1/p}.
```

In particular $`S_m\ll_p m^{p+1}`$ and $`a_{j+1}\ll_p x^{p/(p+1)}`$ whenever $`S_j\le x`$. This also covers the finitely many small indices by increasing the constant.

The steps with right endpoint in $`[3x/4,x]`$ have total length at least $`x/5`$ for large $`x`$, since the step crossing $`x`$ is $`o(x)`$. Sort their lengths into dyadic bands $`[T,2T)`$. One band contains $`J`$ steps with

```math
JT\gg x/\log x,\qquad
J\gg_p x^{1/(p+1)}/\log x.
```

The second estimate uses the bound on the largest step. The $`J`$ right endpoints in this band form a block $`H`$ of consecutive prefix sums, by monotonicity. Consecutive elements of $`H`$ are separated by at least $`T`$ and $`JT\le x`$.

## 3. A second-moment bound on collisions

Suppose the additive energy of every strictly convex set of $`M`$ real numbers is $`O_e(M^{2+e})`$ for some $`0<e<1`$. We will take $`e`$ arbitrarily close to $`23/50`$ from above by [Bloom, Theorem 2](https://arxiv.org/pdf/2501.09470#page=3).

Let $`L=\{S_i:0\le i<M\}`$, $`V=S_{M-1}`$, and suppose $`V\le x/4`$. Every element of $`H-L`$ lies in $`A\cap[x/2,x]`$. For a finite set $`B`$, write $`r_B(t)`$ for the number of ordered pairs in $`B^2`$ with difference $`t`$. Put $`K=\lfloor V/T\rfloor`$. A positive difference at most $`V`$ of two elements of $`H`$ has index separation at most $`K`$. At each fixed separation the differences strictly increase with the starting index. Hence

```math
\max_{0\lt t\le V} r_H(t)\le K,\qquad
\sum_{0\lt t\le V}r_H(t)\le JK,\qquad
\sum_{0\lt t\le V}r_H(t)^2\le JK^2.
```

The ordered pairs of equal cross differences number

```math
\begin{aligned}
\sum_t r_H(t)r_L(t)
&=JM+2\sum_{0\lt t\le V}r_H(t)r_L(t)
\\ &\le JM+2K\sqrt{J}\left(\sum_t r_L(t)^2\right)^{1/2}
\\ &\ll_e JM+K\sqrt{J}\,M^{1+e/2}.
\end{aligned}
```

Choose

```math
b=p+1+e/2,\qquad M=\left\lfloor (T\sqrt J)^{1/b}\right\rfloor.
```

This tends to infinity. We have $`V\ll_p M^{p+1}\le T\sqrt J\le x/\sqrt J=o(x)`$ and $`K M^{e/2}\ll_p\sqrt J`$. The collision count is therefore $`O_{p,e}(JM)`$. Cauchy–Schwarz applied to the $`JM`$ cross differences gives

```math
\begin{aligned}
D(x)&\ge |H-L|\gg_{p,e} JM
\\ &\gg_{p,e} J^{1-1/(2b)}(JT)^{1/b}
\\ &\gg_{p,e} \frac{x^{\gamma(p,e)}}{(\log x)^{1+1/(2b)}},\qquad
\gamma(p,e)=\frac{1}{p+1}\left(1+\frac{p+1/2}{p+1+e/2}\right).
\end{aligned}
```

Every $`q>1`$ with $`1/q<\gamma(p,e)`$ is admissible in the infimum. Letting $`p`$ decrease to $`p_0`$ gives $`1/p_0\ge\gamma(p_0,e)`$, or

```math
p_0^2-\tfrac12 p_0\le1+e/2.
```

Bloom’s bound gives $`p_0^2-p_0/2\le123/100`$ on taking the limit. Its positive root is $`\rho`$. The theorem follows by taking $`p>\rho`$ arbitrarily close to $`\rho`$ and using $`D(a_n)\le n`$.

## 4. Using only convex incidences

One can instead use [Koch, Lemma 2](https://doi.org/10.5281/zenodo.24694639) in its difference-counting form. For each high index separation at most $`K`$, the positive high differences are distinct, so Lemma 1 bounds their total low multiplicity by $`O(MJ^{2/3})`$. The collision count is at most $`JM+O(KMJ^{2/3})`$.

Take $`M=\lfloor(TJ^{1/3})^{1/(p+1)}\rfloor`$. Then $`V\ll_p TJ^{1/3}=o(x)`$ and $`K\ll_p J^{1/3}`$. As above, $`D(x)\gg_p JM`$. The exponent now is

```math
\frac{1}{p+1}\left(1+\frac{p+1/3}{p+1}\right)
=\frac{2p+4/3}{(p+1)^2}.
```

It follows that $`3p_0^2-2p_0-3\le0`$, giving $`p_0\le(1+\sqrt{10})/3`$. This already improves the exponent $`\sqrt2`$ in the December local-density draft. Both bounds leave density one open.
