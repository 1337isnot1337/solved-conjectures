# Macroscopic cycles of non-power words in two random permutations

## Theorem

Fix a nonempty positive word $`w`$ in two letters. Suppose $`w`$ is not a concatenation of two or more copies of a shorter word. For each $`n`$, substitute two independent uniform permutations of $`[n]`$ for the letters, reusing the same permutations at every occurrence. Write $`W`$ for the resulting permutation and $`X_n`$ for its decreasing cycle lengths divided by $`n`$, padded with zeros. Then

```math
X_n\Longrightarrow\mathrm{PD}(1),
\qquad
\frac{\text{length of the cycle of }1\text{ in }W}{n}
\Longrightarrow\mathop{\mathrm{Unif}}[0,1].
```

Here $`\mathrm{PD}(1)`$ is the decreasing rearrangement of the pieces obtained by repeatedly breaking off independent uniform fractions of the remaining unit stick. We prove convergence of the ranked vector in the product topology and also in $`\ell^1`$.

This answers the [generalization to primitive words in Féray’s Problem 5, pp. 146–147](https://ems.press/content/serial-article-files/53596?nt=1#page=66). Primitivity here means precisely the non-power condition in the theorem. No convergence of the full permutation law in total variation is asserted. For instance, if both letter counts are even, the output is always even.

## 1. Colors at different phases

Number the letters in the order of application, reversing the printed word if necessary. Reversal preserves the hypothesis. Write $`a_i`$ for the letter at phase $`i`$, where phases are indexed cyclically modulo the length $`L`$. The permutations are $`g_a`$. Put

```math
P_0=\mathrm{id},\qquad P_{i+1}=g_{a_i}P_i\quad(0\le i\lt L),\qquad P_L=W.
```

Fix a finite color set and a constant $`B`$. Consider **all** colorings $`c`$ of the labels with at most $`B`$ vertices satisfying $`c(Wx)\ne c(x)`$. Define $`c_i(x)=c(P_i^{-1}x)`$ for $`0\le i\lt L`$.

**Phase lemma.** Conditional on the generators, take $`x`$ uniform. The total variation distance between the law of $`(c_i(x))_{i=0}^{L-1}`$ and the product of $`L`$ copies of the empirical color law of $`c`$ tends to zero in probability, uniformly over these colorings. In particular the coloring may be chosen after seeing the whole permutation.

To prove this, count arbitrary arrays of $`L`$ colors on each of the $`n`$ vertices. Write $`p`$ for the empirical row distribution and $`p_I`$ for its projection to an ordered list of phases. For each used letter $`a`$ write $`I_a`$ for its list of occurrences, and $`I_a+1`$ for that list shifted by one modulo $`L`$, in the same list order. The phase arrays above satisfy

```math
(c_i(x))_{i\in I_a}=(c_{i+1}(g_a x))_{i\in I_a}
```

except at most $`B`$ vertices for each letter. Only the wrap from the last phase can fail. Thus the projected laws on $`I_a`$ and $`I_a+1`$ differ in total variation by at most $`B/n`$.

There are at most $`\exp(nH(p))`$ arrays of a given type, with natural-log entropy $`H`$. For a **fixed** array, permuting the target rows on $`I_a+1`$ by $`g_a`$ gives a uniform ordering of a multiset. Its number of distinct orders is the multinomial coefficient

```math
\frac{n!}{\prod_z (n p_{I_a+1}(z))!}
=\exp\big(nH(p_{I_a+1})+O(\log(n+1))\big).
```

At most polynomially many orders agree with the source rows off at most $`B`$ sites, by choosing the sites and their colors. The generators are independent. Thus the expected count of admissible arrays of this type is at most

```math
(n+1)^{O(1)}\exp\left(n\left[H(p)-\sum_a H(p_{I_a+1})\right]\right).
```

There are polynomially many types. The shifted lists partition the coordinates. By entropy subadditivity the exponent is nonpositive. A union bound excludes every fixed positive entropy deficit with probability tending to one.

Consider any limiting type with zero deficit and $`p_{I_a}=p_{I_a+1}`$ for all letters. The shifted blocks are independent by equality in subadditivity. The unshifted blocks have the same entropies and hence are independent too. Since their corresponding joint block laws agree, the entire row law is invariant under a cyclic shift. It therefore factors over every cyclic translate of the letter partition.

A law that factors over two partitions also factors over their common refinement. Indeed, marginalize the second factorization to each block of the first and multiply. The common refinement of all translates consists of singletons. Two phases never separated would give a nonzero cyclic period, making the word a repetition of its first $`\gcd(L,\text{period})`$ letters. Hence the row law is a product with identical marginals. Compactness of the finite probability simplex and continuity of entropy give the uniform assertion. Otherwise a sequence of types bounded away from the asserted products, with projection errors and deficit tending to zero, would have a contrary limiting type.

## 2. Simultaneous cuts

Choose one used letter $`a`$, occurring at $`i_1\lt\cdots\lt i_r`$. Choose $`u,v`$ independently and uniformly on $`[n]`$, independently of the generators, allowing equality. Replace $`g_a`$ by $`g_a(u\,v)`$ and use the identity if $`u=v`$. The new generators still have the original law. Pulling each inserted transposition to the right through the original prefixes gives the exact identity

```math
W'=W T_r\cdots T_1,\qquad
T_j=(P_{i_j}^{-1}u\ \ P_{i_j}^{-1}v).
```

It holds even when endpoints coincide. Indeed inserting a switch at phase $`i`$ changes the partial product $`P_i R`$ to $`g_{a_i}P_i(P_i^{-1}(u\,v)P_i)R`$.

Compare $`W'`$ with $`\widehat W`$ obtained from $`W`$ by $`r`$ independent right transpositions, with all $`2r`$ endpoints independent uniform labels. We need to compare the ranked partitions and the **changes** in cycle count. Individual endpoints can be strongly dependent as labels.

Fix $`0\lt\delta\lt1`$ and take $`b=\lfloor\delta n\rfloor\ge1`$. On each cycle longer than $`b`$ give a separate color to each consecutive arc of at most $`b`$ labels, using full arcs followed by at most one shorter arc. Pack the other cycles whole in separate bins, closing a bin as soon as it reaches $`b`$ labels. Each bin gets its own color. There are at most $`3n/b+1`$ colors, each with at most $`2b`$ labels. Only the arc boundaries change color under $`W`$, so their number is bounded for fixed $`\delta`$.

Apply the phase lemma to the two independent labels $`u,v`$ and project to the chosen occurrences. Conditional on the generators we can couple the ordered list of endpoint colors to that for $`\widehat W`$ by maximal coupling, then sample the labels given the colors in each model. The average probability of a mismatch tends to zero, since the conditional error is bounded and tends to zero in probability. The independent list has a repeated color with probability at most $`2\delta\binom{2r}{2}`$.

On a match with distinct colors, both lists have distinct marks. On long cycles the cyclic order of marks agrees, and each mark moves by at most $`b`$ positions within its arc. A marked short cycle has just one mark and is paired to a possibly different short cycle with one mark in the same bin. Thus the permutation $`s`$ taking each mark to the next one around its old cycle is identical in both models. The positive gaps $`d_j`$ from mark $`j`$ to that next mark differ by at most $`2b`$, counting a full turn for a sole mark.

Let $`T`$ exchange the paired marks. After right multiplication the successor on marks is $`sT`$, with gap $`d_{Tj}`$ out of $`j`$. Indeed the outgoing edge is the one that formerly left $`Tj`$. Each new affected length is a sum of those gaps on a cycle of $`sT`$. The cycle-count change in both models is the number of cycles of $`sT`$ minus that of $`s`$. Paired new lengths differ by at most $`4rb`$. Uncut long cycles agree, and leftover uncut short cycles can be paired with one another or zeros at cost at most $`b`$. Sorting cannot increase the maximum discrepancy.

Consequently the two normalized ranked outputs differ by at most $`4r\delta`$ in sup norm on the good event. On its complement the absolute cycle-count changes are each at most $`r`$. Taking $`n`$ to infinity first and then $`\delta`$ to zero, the two models agree asymptotically in expectations of bounded uniformly continuous functions of the normalized ranks and in expected cycle-count change. The latter expectation for $`W'`$ is exactly zero by stationarity. This comparison does not require any bound on the expected number of cycles.

## 3. The limiting kernel and a second stationarity identity

Use the compact space

```math
\Delta=\left\{x_1\ge x_2\ge\cdots\ge0:\ \sum_i x_i\le1\right\}
```

with sup distance. It is product-closed in the unit cube by the partial sum inequalities, and $`x_i\le1/i`$ makes the two topologies agree. We allow the missing mass $`1-s(x)`$, where $`s(x)=\sum_i x_i`$, so no tightness of the small-cycle mass has been assumed.

Define the kernel $`K`$ by two independent picks, each choosing atom $`i`$ with probability $`x_i`$ and missing with the remaining probability. If either misses, do nothing. Merge two distinct picked atoms, or split a twice-picked atom at a uniform fraction. Sort after the move. On the face $`s=1`$ this is the uniform split–merge chain of [Diaconis, Mayer-Wolf, Zeitouni and Zerner](https://arxiv.org/pdf/math/0305313), also described in [Schramm, p. 4](https://arxiv.org/pdf/math/0404356#page=4).

For a continuous function $`f`$ on $`\Delta`$, the function $`Kf`$ is continuous. Suppressing moves involving any index beyond $`m`$ changes an output by at most $`1/(m+1)`$ in sup norm, even for a merger with a large atom. The resulting expectation is continuous, being a finite sum with continuous weights, sorted merges and integrals of sorted splits. Sorting is nonexpansive, as follows by comparing counts above thresholds. Uniform continuity gives the claimed limit.

Let $`K_n`$ be one independent right transposition on a normalized cycle partition of size $`n`$, with replacement as above. Given two hits on a cycle of length $`k`$, their directed distance is uniform on $`0,\ldots,k-1`$. Zero gives no change and positive distance $`d`$ splits it into $`d,k-d`$. Hits on different cycles merge them. Coupling the distance to $`\lfloor kU\rfloor`$ with $`U`$ uniform on $`[0,1)`$ changes the normalized output relative to $`K`$ by at most $`1/n`$. Thus for each fixed $`j`$,

```math
\sup_{x\text{ a partition at size }n}
\left\lvert K_n^j f(x)-K^j f(x)\right\rvert\longrightarrow0.
```

This follows by induction using continuity of $`K^j f`$ and contraction of expectations in sup norm.

The conditional expected change in the number of cycles in one discrete step is

```math
D_n(x)=D(x)-1/n,\qquad D(x)=2\sum_i x_i^2-1.
```

The same-cycle probability is $`\sum_i x_i^2`$, but coincident labels, of probability $`1/n`$, give zero change instead of a split. The tail of the sum of squares is at most $`1/(m+1)`$ beyond $`m`$, so $`D`$ is continuous.

Take a subsequential weak limit $`\nu`$ of $`X_n`$. Section 2, stationarity of $`W'`$ in law and the kernel convergence give

```math
\nu K^r=\nu,\qquad
\sum_{j=0}^{r-1}\nu K^j D=0.
```

Indeed the discrete expected change for $`r`$ independent transpositions is the expectation at $`X_n`$ of $`\sum_{j=0}^{r-1}K_n^j D_n`$. Passing to the limit uses only bounded continuous functions. In particular the possibly unbounded cycle count itself is never passed to the limit.

## 4. No mass is lost

Write $`\rho=r^{-1}\sum_{j=0}^{r-1}\nu K^j`$. Then $`\rho K=\rho`$ and $`\rho D=0`$. The one-step identity alone would allow partitions of total mass less than one.

Let $`M=\int s(x)^2\,d\rho(x)`$. Since $`s(x)^2\ge\sum_i x_i^2`$, the drift identity gives $`M\ge1/2`$. On the unit-mass face define a probability law $`\eta`$ by

```math
\eta f=\frac1M\int_{s(x)>0}s(x)^2 f(x/s(x))\,d\rho(x).
```

This law is invariant for the ordinary unit-mass split–merge kernel. Indeed the mass is preserved, and with probability $`s(x)^2`$ both picks hit atoms. Conditional on this event the normalized partition makes exactly the unit-mass move. Apply stationarity of $`\rho`$ to the bounded Borel function $`f(x/s(x))`$, extended by zero at zero, and cancel the holding terms. The mass and normalization maps are Borel by partial sums. On the unit face the product and $`\ell^1`$ topologies agree, since coordinate convergence there controls tails by the remaining mass.

By [Diaconis–Mayer-Wolf–Zeitouni–Zerner, Theorem 5.1](https://arxiv.org/pdf/math/0305313#page=18), the unique invariant unit-mass law is $`\mathrm{PD}(1)`$. For this law the expected sum of squares is $`1/2`$. More generally the independent uniform stick fractions give, for each integer $`k\ge1`$,

```math
\mathbb E_{\mathrm{PD}(1)}\sum_i x_i^{k+1}
=\sum_{j=0}^\infty (k+2)^{-(j+1)}
=\frac1{k+1}.
```

It follows that $`1/2=\int\sum_i x_i^2\,d\rho=M/2`$. Therefore $`M=1`$, so $`s=1`$ almost surely and $`\rho=\eta=\mathrm{PD}(1)`$.

## 5. Removing the phase average

For $`r>1`$ the preceding step only identifies the average of $`r`$ laws. We now show they coincide. Put $`\nu_j=\nu K^j`$, indexed modulo $`r`$, and $`h_j=d\nu_j/d\rho`$. These densities exist and are bounded by $`r`$. Take $`X`$ with law $`\rho`$ and $`Y`$ one $`K`$-step from $`X`$. Stationarity gives both marginals $`\rho`$. Testing against bounded functions of $`Y`$ gives

```math
h_{j+1}(Y)=\mathbb E[h_j(X)\mid Y].
```

The $`L^2`$ norms cannot increase and return to the initial norm after $`r`$ steps. By equality for conditional expectation,

```math
h_{j+1}(Y)=h_j(X)\quad\text{almost surely}.
```

In particular for almost every $`X`$ this holds for **every** merger of two positive parts of $`X`$. Each such merger has positive conditional probability and there are only countably many.

Realize $`X`$ by sorting the pieces made from independent uniform fractions $`U_1,U_2,\ldots`$. Merge the pieces in birth positions $`k,k+1`$ and sort to obtain $`Y_k`$. Both pieces are positive almost surely. The merged construction simply uses the fractions

```math
U_1,\ldots,U_{k-1},\quad 1-(1-U_k)(1-U_{k+1}),\quad U_{k+2},\ldots.
```

These are still independent. The changed fraction has density $`-\log(1-t)`$ on $`0\lt t\lt1`$, by integrating the product of two independent uniforms. This density has squared integral 2. Hence for any bounded Borel $`b`$,

```math
\mathbb E\lvert b(Y_k)\rvert\le \sqrt{2}\,\lVert b\rVert_{L^2(\rho)}
```

by changing one coordinate of the product law and using Cauchy–Schwarz before sorting. Meanwhile $`\lVert X-Y_k\rVert_\infty`$ is bounded by the remaining stick before piece $`k`$, whose expectation is $`2^{1-k}`$.

For continuous $`b`$ it follows that $`b(Y_k)-b(X)`$ tends to zero in $`L^1`$. For bounded Borel $`b`$ approximate it in $`L^2(\rho)`$ by continuous functions on the compact metric space $`\Delta`$. The displayed bound controls the approximation error uniformly in $`k`$, and Cauchy–Schwarz controls the error at $`X`$. Apply this to $`h_{j+1}`$. Since $`h_{j+1}(Y_k)=h_j(X)`$ almost surely for each $`k`$, we get $`h_{j+1}=h_j`$ almost everywhere. Their average is 1. Thus $`\nu=\rho=\mathrm{PD}(1)`$ even when the letter counts have a common divisor.

## 6. Both limits

Every subsequential limit is the same, proving ranked convergence. All the laws and the limit are supported on the unit-mass face. Weak convergence holds there too by the relative open-set criterion, hence also for $`\ell^1`$ by the topology observation in Section 4.

Simultaneous conjugation preserves the law of the inputs, so the cycle of label 1 has the length law seen from a uniform label. For integer $`k\ge1`$ the $`k`$th moment of its normalized length is $`\mathbb E\sum_i X_{n,i}^{k+1}`$. The sum is continuous on $`\Delta`$ by the uniform tail bound on squares. Section 4 gives the limit $`1/(k+1)`$. Polynomials are dense in the continuous functions on the unit interval, so the limiting distribution is uniform. This completes the proof.
