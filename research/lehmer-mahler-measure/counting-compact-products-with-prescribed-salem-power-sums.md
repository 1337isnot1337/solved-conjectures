# Counting compact products with prescribed Salem power sums

Let $`\lambda>1`$ be a Salem number of degree $`D=2n`$, with $`\lambda\le B`$. Put $`L=\log(3n)`$. Count the monic products of nonreal cyclotomic factors of degree exactly $`D`$ that match all the first $`K`$ power sums of the Salem polynomial. Each irreducible factor can occur at most $`\lceil L^{30}\rceil`$ times. Write $`N`$ for this integer-point count. Uniformly for $`\lambda^K\le\sqrt n`$ as $`n\to\infty`$,

```math
                  \log N\sim\frac{\sqrt{105\zeta(3)}}{\pi}\sqrt{D} .
```

This is the leading logarithmic count of **all** cyclotomic products of degree $`D`$. Thus prescribing a growing prefix of actual noncompact power sums retains the full leading term. For $`\lambda^K\ge\sqrt n L^{21}`$ the capped count is zero in sufficiently large degree. These conclusions also apply to the native integral trace pairing through degree $`\lfloor K/2\rfloor`$ in the lower range: the counted family constructed below contains a real cyclotomic trace component whose degree exceeds $`K`$, supplying denominator saturation. [Power-sum cutoff and trace lattice](multiplicity-in-the-integer-polytope-of-compact-salem-moments.md). [Unconditioned cyclotomic partitions of Boyd and Montgomery, as discussed by Dubickas and Konyagin](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=1).

More generally, for each fixed $`0<a<1`$ the same leading term holds at $`K=\lfloor a\log n/\log\lambda\rfloor`$ when the cap is $`\lceil L^{30} n^{\max(0,2a-1)}\rceil`$. It also holds at the original cap for every power-reduced reciprocal unit of bounded measure with logarithmic house $`u`$ and $`\log M/u\le L`$, provided $`Ku\le\tfrac12\log n`$.

## Cyclotomic products of bounded multiplicity

For a fixed integer $`b\ge1`$, let $`Z_b(t)`$ be the sum of $`e^{-t\deg P}`$ over all products $`P`$ of factors $`\Phi_q`$, $`q>2`$, with multiplicity at most $`b`$. Allow the empty product. The version with arbitrary multiplicities is $`Z_\infty(t)`$. Set $`A=\zeta(2)\zeta(3)/\zeta(6)`$. The number of orders of totient at most $`x`$ is asymptotic to $`Ax`$. Omitting orders one and two does not affect this asymptotic. [Bateman, *The distribution of values of the Euler function*](https://doi.org/10.4064/aa-21-1-329-345).

Partial summation gives $`\sum_{q>2}e^{-v\varphi(q)}\sim A/v`$ as $`v\downarrow0`$ and the bound $`O(1/v)`$ for all $`v>0`$. Take logarithms of the Euler product for $`Z_\infty(t)`$ and expand the logarithms. The sum with repetition index $`j`$ is $`j^{-1}\sum_{q>2}e^{-jt\varphi(q)}`$, bounded by $`O(1/(tj^2))`$. Dominated convergence and the finite geometric series for $`Z_b`$ give

```math
 t\log Z_\infty(t)\longrightarrow C=A\zeta(2),\qquad
 t\log Z_b(t)\longrightarrow C_b=C\frac{b}{b+1} .
```

Indeed $`Z_b(t)=Z_\infty(t)/Z_\infty((b+1)t)`$. The number $`U_b(X)`$ of products of degree at most $`X`$ satisfies $`\log U_b(X)\sim2\sqrt{C_bX}`$. For the upper bound use $`U_b(X)\le e^{tX}Z_b(t)`$ at $`t=\sqrt{C_b/X}`$. For the lower bound give each product probability $`e^{-t\deg P}/Z_b(t)`$. For fixed $`0<\eta<1`$, its degree is in $`[(1-\eta)C_b/t^2,(1+\eta)C_b/t^2]`$ with probability tending to one. To see the upper tail, apply the exponential Markov inequality using $`Z_b((1-h)t)/Z_b(t)`$ with fixed small $`h>0`$. The coefficient of $`C_b/t`$ in the logarithmic upper bound is $`(1-h)^{-1}-1-h(1+\eta)<0`$. For the lower tail it is $`(1+h)^{-1}-1+h(1-\eta)<0`$. Set $`t=\sqrt{(1+\eta)C_b/X}`$ and bound each probability in the displayed interval by $`e^{-(1-\eta)C_b/t}/Z_b(t)`$. Letting $`\eta`$ decrease to zero proves the lower bound. The upper bound with $`b=\infty`$ gives $`\log N\le (2\sqrt C+o(1))\sqrt D`$.

## Many products corrected by one common factor

Fix $`0<\epsilon<1`$ and an integer $`b\ge1`$. Group all the $`U_b((1-\epsilon)D)`$ products according to their degree and their first $`K`$ integer power sums. Each power sum has absolute value at most $`D`$. There are at most $`(2D+1)^{K+1}`$ groups. In the three claimed ranges $`K=O_B(L^5)`$, so the logarithm of the number of groups is $`o(\sqrt D)`$. A largest group already has logarithmic size at least $`(2\sqrt{(1-\epsilon)C_b}-o(1))\sqrt D`$.

Let $`d`$ and $`v_j`$ be the common degree and moments of that group. The totient-count bound and its fixed cap give $`|v_j|\ll_b j\sqrt D`$ for each $`j`$. Subtract these moments from the desired native moments $`s_j`$. The difference has integral Euler coordinates, since both moment vectors come from integral monic polynomials. Apply the private-prime construction (3) in the linked proof to the difference, with cap equal to the final cap minus $`b+1`$. It produces a single cyclotomic product $`Q`$, independent of the member of the group, of degree $`o(D)`$. Here are the uniform estimates justifying that cost. [Construction and moment bound (2)](multiplicity-in-the-integer-polytope-of-compact-salem-moments.md#a-construction-with-bounded-multiplicity).

* In the two lower-window results, $`\max_j|s_j-v_j|\ll_{b,B}\sqrt n(L+K)`$. With $`K\ll_B L^5`$, the part of (3) quadratic in this maximum is $`O_{b,B}(n L^{-9}(1+\log L)^3)`$; the linear part is $`o(n)`$ as well.
* For fixed $`a>1/2`$, the same maximum is $`O_{b,B}(n^a+K\sqrt{nL})`$. The cap includes the factor $`n^{2a-1}`$, again making (3) cost $`o(n)`$. The case $`a\le1/2`$ is already included in the lower window.

The remaining even degree $`R=D-d-\deg Q`$ is at least $`\epsilon D/2`$ for sufficiently large $`n`$. Append the same $`X^R+1`$ to every corrected product. It has zero moments through $`K`$ and each of its factors occurs once. The cap follows by adding the three multiplicity bounds, even if factors coincide. Multiplication by $`Q(X)(X^R+1)`$ is injective. Its primitive $`2R`$th roots supply the asserted cyclotomic trace component, since $`\varphi(2R)\ge\sqrt R`$. Every product in the selected group now gives a different integer solution in the native degree. Taking $`n\to\infty`$, then $`b\to\infty`$ and $`\epsilon\downarrow0`$, proves the lower bound with constant $`2\sqrt C=\sqrt{105\zeta(3)}/\pi`$.

For Salem numbers, proving that the counts vanish by $`K=C_0\log n`$ with $`C_0`$ independent of $`\lambda`$ remains equivalent to a uniform gap. The counting formula exhibits a large population of integral solutions throughout the earlier window. A proof of uniform extinction would have to control where that window ends as the field varies.

The [exact replay](verify_compact_moment_multiplicity.gp) injects all thirteen squarefree products of degree twelve with first two moments equal to zero into the same moment slice of a degree-362 Salem polynomial, using one common correction and padding.
