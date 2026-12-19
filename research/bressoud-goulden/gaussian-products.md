# Gaussian products at the boundary of the central interval

This appendix to [the eventual unimodality argument](eventual.md) deals with a difficulty in passing from a large tournament to a smaller one. The recurrence retains factors that can be much wider than the remaining distribution. For a single uniform factor the limiting density can even be constant on a long interval. We isolate that case and prove a strict slope estimate for the rest.

## Notation and statements

Normalize a nonzero polynomial with nonnegative coefficients by its value at one and interpret its coefficients as a probability mass function. Multiplication adds independent variables. The rectangular factors are the Gaussian polynomials

```math
 G(m,n)=\prod_{j=1}^m\frac{1-q^{n+j}}{1-q^j},\qquad
 1\le m\le n,\qquad w=w(m,n)=\sqrt{mn(m+n+1)} .
```

We omit constant factors. For a product $`H`$ put $`W=W(H)=(\sum_i w_i^2)^{1/2}`$. Each factor has mean $`mn/2`$ and variance $`w^2/12`$, so $`H`$ has standard deviation $`W/\sqrt{12}`$. We use [classical Gaussian unimodality](https://arxiv.org/abs/1304.5044). All such products are symmetric unimodal, by decomposition into centered intervals.

For a law of mean $`\mu`$ and mass function $`p`$, a first-order local limit at a scale $`v\to\infty`$ with smooth density $`f`$ means weak convergence after centering and division by $`v`$, together with the uniform estimates

```math
 \begin{aligned}
 v p(k)&=f((k-\mu)/v)+o(1),
 \\ v^2(p(k+1)-p(k))&=f'((k+1/2-\mu)/v)+o(1).
 \end{aligned}
```

We will use three facts.

1. At the standard deviation scale, the limit is standard normal with the above estimates for one rectangle with $`m\to\infty`$, or any product with $`\max_i w_i/W\to0`$ and $`W\to\infty`$.
2. For arbitrary products with $`W\to\infty`$, every weak limit at the standard deviation scale is symmetric log-concave with variance one. The largest atom is $`O(1/W)`$.
3. Suppose $`W\to\infty`$ and **no** factor $`G(1,n_i)`$ satisfies
   $`w_i\gt4\sqrt{W^2-w_i^2}`$.
   Let $`Z`$ be symmetric unimodal with largest atom tending to zero and let $`P`$ be arbitrary. Assume $`\mathrm{Var}(P)+\mathrm{Var}(Z)=o(W^2)`$. For the product $`PZH`$, of mean $`\mu`$, if
   $`(k+1/2-\mu)/W\to1/2`$,
   then eventually $`p(k+1)\lt p(k)`$.

Here $`P,Z`$ may vary along the sequence. The third assertion concerns a single moving lattice bond, even in the presence of possible parity effects. The endpoint $`W/2`$ is $`\sqrt3`$ standard deviations of $`H`$.

## Fourier control for the normal limits

Write $`b=m+n`$, so $`w\asymp b\sqrt m`$. The centered characteristic function $`\phi`$ of a factor is the product of $`\mathrm{sinc}((n+j)t/2)/\mathrm{sinc}(jt/2)`$, with $`\mathrm{sinc}(x)=\sin(x)/x`$ and the continuous interpretation at removable singularities. Expanding its logarithm near zero gives the stated variance and, for $`b|t|`$ sufficiently small,

```math
 \log\phi(t)=-w^2 t^2/24+O(m b^4t^4).
 \tag{1}
```

The fourth cumulant is nonpositive since the coefficient of the fourth power in $`\log\mathrm{sinc}`$ is negative and $`n+j\gt j`$. This remains true for products, whose fourth centered moment is thus at most three times the squared variance.

We use the two elementary characteristic-function estimates in [Caleshu's central theorem, Section 1](https://github.com/Caleshu/math-conjectures/blob/c19ef28d72c32e369e687a31e4e52c8afa03e30d/ResearchNotes/BressoudGoulden/CentralUnimodality.md). For $`0\lt |t|\le\pi`$,

```math
 |\phi(t)|\le e^{-c m\min(1,b^2t^2)},\qquad
 |\phi(t)|\le \left[C\left(\frac{1}{b|t|}+\sqrt{m/b}\right)\right]^m .
 \tag{2}
```

The second bound only needs the sparse range there, since a larger absolute $`C`$ makes the rest trivial. For the first, the finitely many small $`b`$ are covered by decreasing $`c`$, using (1) and consecutive exponents.

Here is the uniform consequence needed for arrays with many different widths. Write $`u=w|t|`$. For large $`u`$, if $`m\ge K\log u`$, the first estimate is at most $`u^{-L}`$ for any fixed $`L`$ by taking $`K`$ sufficiently large. Indeed the exponent in magnitude is at least a constant times $`\min(m,u^2)`$. If $`m\lt K\log u`$, then $`b\gg u/\sqrt m`$ and the bracket in (2) is $`O(\sqrt m/u+m^{3/4}/\sqrt u)\le u^{-1/3}`$ for large $`u`$. Thus, for an absolute $`c_0\gt0`$,

```math
 |\phi(t)|\le(1+c_0 w^2t^2)^{-1/8}.
 \tag{3}
```

For bounded $`u`$ use the first estimate of (2), reducing $`c_0`$. For a sequence with $`m\to\infty`$ the exponent $`1/8`$ in (3) can eventually be replaced by four, with a smaller constant.

If $`\max w_i=o(W)`$, partition the factors into 32 groups, each of squared weight at least $`W^2/64`$. Greedily filling the first 31 groups up to that threshold works when each individual squared weight is below the threshold. Multiplying (3) within each group and using $`\prod(1+x_i)\ge1+\sum x_i`$ for $`x_i\ge0`$ gives the same exponent four at scale $`W`$. In both normal regimes (1) gives the pointwise Gaussian limit since $`\sum m_i b_i^4/W^4=O(\sum w_i^4/(m_iW^4))=o(1)`$. For a single growing height use $`1/m=o(1)`$. Fourier inversion at scale $`v=W/\sqrt{12}`$ now gives assertion 1. The functions after the frequency change $`u=vt`$ are dominated by $`(1+c_1u^2)^{-4}`$ and the bond difference uses multiplier $`-2iv\sin(u/(2v))`$, bounded by $`|u|`$. Convergence in the two Fourier integrals is uniform in lattice position.

## Weak limits and atom bounds for general products

We recall the shape of a fixed-height rectangle. Its coefficients enumerate multisets of size $`m`$ drawn from $`0,\ldots,n`$, by sum, using the usual rectangle interpretation of partitions. A uniform multiset can also be sampled by taking a random permutation of $`m`$ slots and assigning an independent uniform draw from $`0,\ldots,n`$ to each cycle. In this description **weight the permutations in proportion to** $`(n+1)^{\#\text{cycles}}`$. Equivalently take a uniform pair of a permutation and a tuple it fixes. Each multiset then appears in exactly $`m!`$ pairs by orbit-stabilizer. A cycle of length $`d`$ contributes a uniform variable multiplied by $`d`$. For fixed $`m`$ the identity permutation has probability $`1-O_m(1/n)`$.

To see log-concavity of weak limits, replace each centered rectangle by $`m`$ independent centered continuous uniforms of common full length $`w/\sqrt m`$. Variances match. For every fixed frequency at scale $`W`$, the products before and after replacement differ by $`o(1)`$ in characteristic function. In detail, restrict first to indices with $`w_i/(\sqrt{m_i}W)\le\delta`$. For sufficiently small $`\delta`$, (1) and the same log-sinc expansion for the replacements show the total log discrepancy there is $`O_t(\delta^2)`$, using $`\sum w_i^2/W^2=1`$. At most $`\delta^{-2}`$ other indices remain, all of bounded height depending on $`\delta`$ and with $`n_i\to\infty`$. The multiset construction gives the same limiting characteristic function as the replacement for each, since $`w_i/\sqrt{m_i}\sim n_i`$. Let $`\delta\downarrow0`$. Continuous uniforms are log-concave, and convolution and weak limits preserve this property by [Saumard and Wellner, Propositions 3.5 and 3.6](https://pmc.ncbi.nlm.nih.gov/articles/PMC4847755/). The fourth moment bound gives uniform integrability of squared standardized variables and hence variance one in the limit.

For the atom bound pass to subsequences. If all factors have $`w_i=o(W)`$ uniformly, assertion 1 applies. Otherwise one factor has $`w_i\asymp W`$. For growing height use assertion 1 on it, and for fixed height the cycle description bounds its largest atom by $`1/(n_i+1)=O(1/W)`$. Convolution cannot increase a largest atom. This proves assertion 2.

## The slope at half the quadratic weight

Put $`v=W/\sqrt{12}`$, so that $`(k+1/2-\mu)/v\to\sqrt3`$. It suffices to work along further subsequences of any proposed violations. The centered laws of $`P,Z`$ divided by $`v`$ tend in probability to zero.

If all weights are $`o(W)`$ uniformly or a factor of weight comparable to $`W`$ has growing height, assertion 1 gives a smooth normal first-order local limit for all of $`H`$ or that factor. In the latter case take a weak limit for the remaining factors at scale $`v`$. It is symmetric unimodal, possibly a point mass at zero, by assertion 2 and scaling. The local limit for a sum follows by averaging the uniform estimates over the other variables. The limiting derivative is strictly negative at every positive argument. Indeed a symmetric unimodal law is a mixture of centered uniforms, allowing a point at zero, and a normal density averaged over any centered interval has derivative strictly negative there by comparing its two endpoint values. This proves the desired sign in these cases.

Otherwise fix a factor of bounded height $`m`$ with $`w\asymp W`$, pass to constant $`m`$, and suppose $`n/v\to a\gt0`$. We have $`a\lt2\sqrt3`$. For $`m\ge2`$ this follows from $`ma^2\le12`$, and for $`m=1`$ from the excluded dominance condition in assertion 3.

In its cycle description the nonidentity part contributes $`o(v^{-2})`$ to a first difference, including its probability weight. To see this, let $`z`$ be the mass function of $`Z`$. For a cycle of length $`d`$, convolution of its law with $`z`$ has first differences at most

```math
 \frac{1}{n+1}\sum_{j=0}^n |z(k+1-dj)-z(k-dj)|
 \le \frac{2\max z}{n+1}=o(1/n)
```

in absolute value, by unimodality. Further averaging preserves this bound. Multiply by the $`O_m(1/n)`$ probability. This handles discrete oscillations that weak convergence alone could miss.

In the identity part split off one discrete uniform on $`0,\ldots,n`$. Call the remaining rectangle product $`J`$, including the other $`m-1`$ discrete uniforms. Its centered law at scale $`v`$ has a subsequential symmetric log-concave limiting density $`r`$ with variance

```math
 1-a^2/12=bc/3,\qquad b=\sqrt3-a/2\gt0,\qquad c=\sqrt3+a/2 .
```

Indeed the variance change from replacing the fixed-height rectangle by $`m`$ discrete uniforms is $`O_m(n)`$, and the remaining variance is a positive fraction of $`v^2`$. Apply assertion 2.

The point $`b`$ is interior to the support. Otherwise a centered interval mixture supported on $`[-b,b]`$ would have variance at most $`b^2/3`$. Also the central plateau cannot reach $`c`$, since that would force variance at least $`c^2/3`$ by the same mixture representation. By log-concavity the density cannot be constant at a positive value on any interval to the right of the central plateau. Consequently $`r(b)\gt r(c-)`$, with zero beyond the support. This includes the case of a uniform limit.

Let $`R=PZJ`$ have mass function $`p_R`$. Averaging over the split uniform gives the exact difference

```math
 \frac{p_R(k+1)-p_R(k-n)}{n+1}.
```

The two arguments relative to the mean of $`R`$, divided by $`v`$, tend to $`c`$ and $`b`$, respectively. At these points $`v p_R`$ has upper limit at most $`r(c-)`$ and lower limit at least $`r(b)`$, respectively. For $`J`$ alone, bound a lattice mass by its averages on a short interval immediately to the left and to the right, using monotonicity on the positive side. Take weak limits, then shrink the intervals. This works along every sequence of arguments tending to the given points. For $`PZJ`$ average over centered displacements from $`PZ`$ that are $`o(v)`$ with probability tending to one. Larger displacements contribute $`o(1)`$ after scaling, by the largest-atom bound for $`J`$.

Thus the upper limit of $`v^2`$ times the difference is at most $`(r(c-)-r(b))/a\lt0`$. The identity probability tends to one and the discarded differences were negligible. This proves assertion 3.
