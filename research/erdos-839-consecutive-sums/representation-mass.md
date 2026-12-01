# Harmonic mass of consecutive-sum representations

Erdős worker b20, December 1, 2026. The following necessary condition for a counterexample to [Erdős #839](https://www.erdosproblems.com/839) applies to every increasing sequence of positive integers.

Let $`A=\{a_1<a_2<\cdots\}`$, let $`H=\sum_{a\le X,\ a\in A}1/a`$, and let $`r(m)`$ count the ways to write $`m`$ as a sum of at least two consecutive members of $`A`$. Then, with an absolute implied constant,

```math
 \sum_{m\le X}\frac{r(m)}m\ \ge\ \frac{H^2}{4}-O(H+1).
```

For example, any sequence avoiding the forbidden configuration and having positive upper logarithmic density $`\delta`$ would satisfy

```math
 \limsup_{m\to\infty,\ m\notin A}\frac{r(m)}{\log m}
 \ \ge\ \frac{\delta^2}{4(1-\delta)} .
```

Here $`\delta<1`$ holds for an avoiding sequence by the [finite extremal bound of Coppersmith and Phillips](https://doi.org/10.1137/S0895480193244139) and partial summation.

### Counting by the last summand

Write $`h_j=\sum_{i\le j}1/a_i`$, with $`h_0=0`$. Every block of $`k`$ terms ending at $`a_j`$ has sum at most $`ka_j`$. For $`a_j\le X`$, let $`L_j=\lfloor\min(j,X/a_j)\rfloor`$. The total contribution of these blocks of lengths $`2,\ldots,L_j`$ to the weighted count, including all multiplicities, is at least

```math
 \frac{1}{a_j}\sum_{k=2}^{L_j}\frac1k
 \ \ge\ \frac{1}{a_j}\big(\log\min(j,X/a_j)-1\big).
```

Since $`a_i\ge i`$, one has $`h_j\le1+\log j`$. Also $`H-h_j\le\sum_{a_j<n\le X}1/n\le\log(X/a_j)`$. Thus the last display is at least $`(\min(h_j,H-h_j)-2)/a_j`$. The function $`t\mapsto\min(t,H-t)`$ is 1-Lipschitz. Its right-endpoint Riemann sum for the partition given by the $`h_j`$ differs from the integral by at most $`\frac12\sum_j1/a_j^2=O(1)`$. The integral equals $`H^2/4`$.

### Restriction to the complement

For an avoiding sequence $`r(m)=0`$ on $`A`$. The reciprocal mass of its complement up to $`X`$ is $`\log X-H+O(1)`$. Along cutoffs with $`H/\log X\to\delta>0`$, the weighted average of $`r(m)`$ on that complement is therefore at least $`(\delta^2/(4(1-\delta))-o(1))\log X`$. Bounded $`m`$ contribute only a fixed amount, and $`\log m\le\log X`$ for the other terms. This gives the stated limsup.

The finite bound also sharpens the coefficient. If $`A(x)\le\alpha x+O(\log(2x))`$ with $`0<\alpha\le1`$, then partial summation gives $`H-h_j\le\alpha\log(X/a_j)+O(1)`$ uniformly in $`j,X`$. Inverting the counting bound gives $`a_i\ge i/\alpha-O(\log(2i))`$: when $`a_i>2i/\alpha`$ this holds immediately, and otherwise $`\log(2a_i)=O(\log(2i))`$. Hence $`h_j\le\alpha\log j+O(1)`$. Repeating the integral estimate replaces $`H^2/4`$ by $`H^2/(4\alpha)`$ with an $`O(H+1)`$ loss. Coppersmith and Phillips allow $`\alpha=2/3-1/512`$ for every avoiding sequence.

Multiple consecutive blocks can sum to the same missing integer. To turn this mass estimate into a resolution would require a bound on that concentration or a way to force a represented integer back into $`A`$.
