# From probability measures to complete covers and back

We prove the [limit identities](README.md). Fix $`h\ge2`$. Write $`k(N)`$ for the least size of a set of integers containing zero whose $`h`$-fold sumset covers $`\{0,\ldots,N\}`$. In the nonnegative convention require the set to be in this interval. This minimum differs by at most one from the corresponding $`F_h`$ or $`F_h^+`$, since one can adjoin zero and remove any nonnegative denominations exceeding $`N`$ when all denominations are nonnegative.

Counting multisets gives $`N+1\le\binom{k(N)+h-1}{h}`$. The union of $`h`$ digit sets in base $`\lceil(N+1)^{1/h}\rceil`$ gives $`k(N)=O_h(N^{1/h})`$, deleting unused elements above $`N`$ when needed. Thus we may pass to subsequences with $`k(N)^h/N\to c`$ finite and positive.

## Necessity

Let $`\mu_N`$ be the empirical probability measure on an optimal set divided by $`N`$. Of the target sums, at most $`O_h(k(N)^{h-1})`$ can have a representation with repeated entries. Every other target has at least $`h!`$ distinct ordered representations.

For nonnegative elements the support is compact in $`[0,1]`$. Pass to a further weakly convergent subsequence. Testing the convolution powers against continuous nonnegative functions, the exceptional sums cost $`O_h(1/k(N))`$ times the sup norm. The Riemann sum on the other targets gives for the limit $`\mu`$

```math
 \mu^{*h}\ge(h!/c)\,\mathbf1_{[0,1]}\,dx .
```

Here convergence of the powers follows from weak convergence of the finite product measures and continuity of addition.

For arbitrary integers we avoid any assumption that the scaled supports stay bounded. Fix $`0\lt\delta\lt1/h`$. Smooth $`\mu_N`$ by a continuous probability density supported on $`[0,\delta]`$. Write $`K`$ for the $`h`$-fold convolution of this density, supported on $`[0,h\delta]`$. The $`h`$-fold convolution of the smoothed measure has density bounded below on $`[h\delta,1]`$ by

```math
 \frac{h!}{k(N)^h}\sum_{j=0}^N K(x-j/N)
 -O_h\left(\frac{\|K\|_\infty}{k(N)}\right)
 =\frac{h!}{c}-o(1).
```

Uniform continuity gives the uniform Riemann estimate, since for these $`x`$ the integral of $`K(x-y)`$ over $`0\le y\le1`$ is one. Apply the map $`z\mapsto(z-\delta)/(1-h\delta)`$ to each smoothed summand. This gives a compactly supported probability measure for each $`N`$, whose convolution power dominates Lebesgue measure on $`[0,1]`$ at level $`(1-h\delta)(h!/c-o(1))`$. First let $`N`$ grow along the subsequence, then let $`\delta`$ decrease to zero. Thus in either case $`B_h(S)\ge h!/c`$ for the corresponding support $`S`$.

## Choosing a fixed step density

Fix $`0\lt b\lt B_h(S)`$ and $`0\lt\eta\lt1/10`$. Start with a compactly supported law on $`S`$ whose $`h`$-fold convolution dominates Lebesgue measure at some level $`b_0\gt b`$ on $`[0,1]`$. Add independent noise with continuous density supported on $`[0,\delta]`$, taking $`0\lt\delta\lt\eta/(2h)`$, and divide the summand by $`1+\delta`$. This preserves the required support condition. The new density $`f_0`$ is continuous of compact support, and

```math
 f_0^{*h}(x)\ge (1+\delta)b_0
 \quad\text{on}\quad
 [h\delta/(1+\delta),1/(1+\delta)]\supseteq[\eta,1-\eta].
```

Indeed the sum of the noises is in $`[0,h\delta]`$ before scaling. Average the density on equal cells of width $`1/L`$ for a sufficiently large integer $`L`$. The new step density $`f`$ has the correct support and $`f^{*h}\ge b`$ on $`[\eta,1-\eta]`$, since

```math
 \|f^{*h}-f_0^{*h}\|_\infty\le h\|f-f_0\|_\infty
```

by telescoping and unit mass.

## Covering all but a few blocks

Apply the [placement lemma](placement.md) with $`A=1`$, taking a fixed graph with $`M\ge h/\eta`$. Use the [integer lift](lift.md), and for any sufficiently large $`N`$ take the largest available $`P`$ with $`MP\le N`$. The successive ratios give $`N/(MP)\to1`$ for this fixed graph, so $`N-MP\lt P`$ eventually.

The union of the lifted sets has at most

```math
 (1+o(1))|V|(P/g)^{1/h}
 \le (1+o(1))\left(\frac{h!MP}{(1-2\eta)b}\right)^{1/h}
```

elements. Translate the entire union by $`P`$. This makes the elements nonnegative when the marks are nonnegative, since the error at any vertex is $`o(P)`$ beyond its interval. In the integer version both signs are allowed. The covered blocks move up by exactly $`h`$ blocks. The missing targets lie in at most $`k=O_h(\eta M)`$ blocks of width $`P`$, accounting also for the initial translation and final partial block.

## Repair by shared digits

If there are $`k\ge1`$ blocks to repair set $`r=\lceil(kP)^{1/h}\rceil`$. Use the following # From probability measures to complete covers and back

We prove the [limit identities](README.md). Fix $`h\ge2`$. Write $`k(N)`$ for the least size of a set of integers containing zero whose $`h`$-fold sumset covers $`\{0,\ldots,N\}`$. In the nonnegative convention require the set to be in this interval. This minimum differs by at most one from the corresponding $`F_h`$ or $`F_h^+`$, since one can adjoin zero and remove any nonnegative denominations exceeding $`N`$ when all denominations are nonnegative.

Counting multisets gives $`N+1\le\binom{k(N)+h-1}{h}`$. The union of $`h`$ digit sets in base $`\lceil(N+1)^{1/h}\rceil`$ gives $`k(N)=O_h(N^{1/h})`$, deleting unused elements above $`N`$ when needed. Thus we may pass to subsequences with $`k(N)^h/N\to c`$ finite and positive.

## Necessity

Let $`\mu_N`$ be the empirical probability measure on an optimal set divided by $`N`$. Of the target sums, at most $`O_h(k(N)^{h-1})`$ can have a representation with repeated entries. Every other target has at least $`h!`$ distinct ordered representations.

For nonnegative elements the support is compact in $`[0,1]`$. Pass to a further weakly convergent subsequence. Testing the convolution powers against continuous nonnegative functions, the exceptional sums cost $`O_h(1/k(N))`$ times the sup norm. The Riemann sum on the other targets gives for the limit $`\mu`$

```math
 \mu^{*h}\ge(h!/c)\,\mathbf1_{[0,1]}\,dx .
```

Here convergence of the powers follows from weak convergence of the finite product measures and continuity of addition.

For arbitrary integers we avoid any assumption that the scaled supports stay bounded. Fix $`0\lt\delta\lt1/h`$. Smooth $`\mu_N`$ by a continuous probability density supported on $`[0,\delta]`$. Write $`K`$ for the $`h`$-fold convolution of this density, supported on $`[0,h\delta]`$. The $`h`$-fold convolution of the smoothed measure has density bounded below on $`[h\delta,1]`$ by

```math
 \frac{h!}{k(N)^h}\sum_{j=0}^N K(x-j/N)
 -O_h\left(\frac{\|K\|_\infty}{k(N)}\right)
 =\frac{h!}{c}-o(1).
```

Uniform continuity gives the uniform Riemann estimate, since for these $`x`$ the integral of $`K(x-y)`$ over $`0\le y\le1`$ is one. Apply the map $`z\mapsto(z-\delta)/(1-h\delta)`$ to each smoothed summand. This gives a compactly supported probability measure for each $`N`$, whose convolution power dominates Lebesgue measure on $`[0,1]`$ at level $`(1-h\delta)(h!/c-o(1))`$. First let $`N`$ grow along the subsequence, then let $`\delta`$ decrease to zero. Thus in either case $`B_h(S)\ge h!/c`$ for the corresponding support $`S`$.

## Choosing a fixed step density

Fix $`0\lt b\lt B_h(S)`$ and $`0\lt\eta\lt1/10`$. Start with a compactly supported law on $`S`$ whose $`h`$-fold convolution dominates Lebesgue measure at some level $`b_0\gt b`$ on $`[0,1]`$. Add independent noise with continuous density supported on $`[0,\delta]`$, taking $`0\lt\delta\lt\eta/(2h)`$, and divide the summand by $`1+\delta`$. This preserves the required support condition. The new density $`f_0`$ is continuous of compact support, and

```math
 f_0^{*h}(x)\ge (1+\delta)b_0
 \quad\text{on}\quad
 [h\delta/(1+\delta),1/(1+\delta)]\supseteq[\eta,1-\eta].
```

Indeed the sum of the noises is in $`[0,h\delta]`$ before scaling. Average the density on equal cells of width $`1/L`$ for a sufficiently large integer $`L`$. The new step density $`f`$ has the correct support and $`f^{*h}\ge b`$ on $`[\eta,1-\eta]`$, since

```math
 \|f^{*h}-f_0^{*h}\|_\infty\le h\|f-f_0\|_\infty
```

by telescoping and unit mass.

## Covering all but a few blocks

Apply the [placement lemma](placement.md) with $`A=1`$, taking a fixed graph with $`M\ge h/\eta`$. Use the [integer lift](lift.md), and for any sufficiently large $`N`$ take the largest available $`P`$ with $`MP\le N`$. The successive ratios give $`N/(MP)\to1`$ for this fixed graph, so $`N-MP\lt P`$ eventually.

The union of the lifted sets has at most

```math
 (1+o(1))|V|(P/g)^{1/h}
 \le (1+o(1))\left(\frac{h!MP}{(1-2\eta)b}\right)^{1/h}
```

elements. Translate the entire union by $`P`$. This makes the elements nonnegative when the marks are nonnegative, since the error at any vertex is $`o(P)`$ beyond its interval. In the integer version both signs are allowed. The covered blocks move up by exactly $`h`$ blocks. The missing targets lie in at most $`k=O_h(\eta M)`$ blocks of width $`P`$, accounting also for the initial translation and final partial block.

## Repair by shared digits

If there are $`k\ge1`$ blocks to repair set $`r=\lceil(kP)^{1/h}\rceil`$. h-1`$ digit sets once for the whole repair.

```math
 \{r^i d:0\le d\lt r\},\qquad 0\le i\le h-2 .
```

For each missing block with index $`m`$, add

```math
 \{mP+r^{h-1}d:0\le d\lt\lceil P/r^{h-1}\rceil\}.
```

Here all digit variables are integers. Ordinary division with remainder fills every such block. The total cost is at most

```math
 (h-1)r+k\lceil P/r^{h-1}\rceil
 \le h(kP)^{1/h}+h+k .
```

Adjoin zero if necessary. In the nonnegative case discard elements above $`N`$. In the integer case keep all the summands, since there may be cancellations.

With all graph data fixed, first let $`N`$ grow. We obtain

```math
 \limsup_{N\to\infty}\frac{k(N)}{N^{1/h}}
 \le\left(\frac{h!}{(1-2\eta)b}\right)^{1/h}
     +O_h(\eta^{1/h}).
```

Now let $`\eta`$ decrease to zero and $`b`$ increase to $`B_h(S)`$. Together with necessity this proves the formulas. Every order of choice uses only fixed-parameter estimates. No rate in the number of labels or in the block dimension is required.
