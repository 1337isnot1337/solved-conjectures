# Fourier moments from transporting a selected measure

**Research note, 27 December 2026.** This is a partial estimate for [Friedgut and Kalai's conjecture](https://terrytao.wordpress.com/2007/08/16/gil-kalai-the-entropyinfluence-conjecture/). The high-degree entropy cost is still logarithmic. See [issue 2389](https://github.com/1337isnot1337/solved-conjectures/issues/2389), [checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/selection.py) and [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/SOURCES.md).

For a sign $`f`$ on a finite uniform cube put $`\mu_S=\widehat f(S)^2`$, $`k=|S|`$, $`I=\sum_S k\mu_S`$, $`V=1-\mu_\emptyset`$. Use natural logarithms and $`h(x)=-x\ln x`$ with $`h(0)=0`$. All logarithmic sums omit terms of zero weight.

## Results

For $`A>2`$ put $`C_1=(A-1)\ln(A/(A-2))`$. For every $`\eta>0`$,

```math
 \sum_{S\ne\emptyset} k^{1-(2+2\eta)/A}\mu_S^{1-1/(Ak)}
 \le \exp\!\left(\frac{C_1+5/3+2/(\mathrm e\eta)}{A}\right) I .
 \tag{1}
```

In particular with $`A=3`$, $`\eta=1/4`$ we obtain

```math
 \begin{aligned}
 \sum_{S\ne\emptyset} k^{1/6}\mu_S^{1-1/(3k)}
 &\le 10 I,
 \\ \sum_{|S|\ge2} k^{1/6}\mu_S^{1-1/(3k)}
 &\le 163 (I-V).
 \end{aligned}
 \tag{2}
```

Compare [Uyar, version 2, Section 7.6, (U1)](https://doi.org/10.5281/zenodo.25126903), which gives $`4096(I-V)`$ on the fair cube for the second sum without the power $`k^{1/6}`$. That paper also treats product measures. The argument here uses fair inputs.

Let $`\mathcal D`$ be **any** collection of frequencies of sizes $`1`$ through $`d`$ inclusive. Put $`m=\sum_{S\in\mathcal D}k\mu_S>0`$. Then

```math
 \sum_{S\in\mathcal D} h(\mu_S)
 \le m\left(2\ln d+A\ln(I/m)+C_1+\frac83+\frac2{\mathrm e}\right).
 \tag{3}
```

The bound is zero for a null selection. For example, $`A=5/2`$ gives an additive constant below six. The majority example in the [cutoff note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md) shows that no fixed coefficient below two on $`\ln(I/m)`$ works with an absolute additive constant, already at $`d=1`$.

## A potential and one deletion

Choose arbitrary nonnegative numbers $`q_S`$ supported on the nonempty frequencies of positive $`\mu_S`$. They need not be probabilities. Write $`w_k=Ak-1`$, $`m=\sum kq_S`$, and

```math
 G(f,q)=\sum_{S\ne\emptyset}
 \left[h(q_S)-w_k q_S\ln\frac{q_S}{\mu_S}\right]
 =\sum_{S\ne\emptyset} Akq_S\ln\frac{\mu_S^{1-1/(Ak)}}{q_S}.
```

When deleting coordinate $`i`$, fix it to a uniform sign $`\sigma`$. For each nonempty $`T`$ avoiding $`i`$ write

```math
 t=|T|,\quad a=\widehat f(T),\quad b=\widehat f(T\cup\{i\}),\quad
 x=a^2,\quad y=b^2,\quad r=q_T,\quad s=q_{T\cup\{i\}},\quad l=r+s.
```

The restricted coefficient at $`T`$ is $`a+\sigma b`$. Skip pairs with $`l=0`$, assigning zero new mass. Otherwise put

```math
 \gamma_\sigma=\frac{(a+\sigma b)^2}{2(x+y)},\qquad
 \beta=\frac{w_t}{1+w_t},\qquad
 u_\sigma=\frac{\gamma_\sigma^\beta}{\gamma_+^\beta+\gamma_-^\beta},
 \qquad q'_T=2l u_\sigma .
```

The new mass is supported on the new spectrum. Its mean is $`l`$, so expected masses under deletion evolve by intersecting sets with the remaining coordinates. A singleton deleted down to the empty set disappears.

Let $`D_iG`$ be the old potential minus its average after this deletion, and let $`D(P\Vert Q)`$ denote relative entropy. Write $`U`$ for the fair law, $`v=y/(x+y)`$, $`v'=s/l`$ and $`D(v'\Vert v)`$ for binary relative entropy. With $`E(r,s)=h(r)+h(s)-h(l)`$, the contribution of this pair to $`D_iG`$ is

```math
 E(r,s)-As\ln(s/y)
 +l\bigl[D(u\Vert U)+w_t D(u\Vert\gamma)-w_tD(v'\Vert v)\bigr].
 \tag{4}
```

Indeed the entropy of the pair loses $`E(r,s)+lD(u\Vert U)`$. The old relative entropy is $`l\ln(l/(x+y))+l D(v'\Vert v)`$, before weighting. Its new mean replaces the last divergence by $`D(u\Vert\gamma)`$. The upper weight exceeds the lower by $`A`$.

Set $`c=2\beta-1=(w_t-1)/(w_t+1)>0`$. The first two divergences in brackets satisfy

```math
 D(u\Vert U)+w_tD(u\Vert\gamma)
 =-(1+w_t)\ln\frac{\mathbb E_\sigma |a+\sigma b|^{2\beta}}{(x+y)^\beta}
 \le -w_t\ln(1-v+cv).
```

The equality follows by substitution. The inequality uses the two-point Bonami estimate
$`(\mathbb E|a+\sigma b|^p)^{2/p}\ge a^2+(p-1)b^2`$ at $`p=2\beta\in(1,2)`$. For completeness, in the case $`a\ne0`$ differentiate the left side twice in $`b`$ away from $`\pm a`$. Discarding a nonnegative square leaves at least
$`2(p-1)(\mathbb E|a+\sigma b|^p)^{(2-p)/p}\mathbb E|a+\sigma b|^{p-2}\ge2(p-1)`$
by Jensen. The first derivative is continuous everywhere and vanishes at zero. Integrate twice. The case $`a=0`$ is immediate.

Nonnegativity of the divergence from the Bernoulli law of parameter $`v'`$ to that of parameter $`cv/(1-v+cv)`$ gives

```math
 -\ln(1-v+cv)\le D(v'\Vert v)+v'\ln(1/c).
```

Thus (4) is bounded by $`E(r,s)-As\ln(s/y)+C_t s`$, where

```math
 C_t=w_t\ln\frac{w_t+1}{w_t-1}.
```

All formulas hold on their supports, also when one square is zero.

## The empty set and the drift

Put $`b_0=\sum q_S`$, $`r_0=\sum_{|S|\ge2}q_S`$ and $`q_i=q_{\{i\}}`$. Each singleton deleted to zero contributes exactly its old potential. Sum (4) with the bound above and subtract $`G`$. The log ratio coefficient is $`-Ak+w_k=-1`$ at size at least two and zero at size one. We get

```math
 \begin{aligned}
 \sum_i D_iG-G
 &\le \sum_{|S|\ge2} k C_{k-1} q_S
 -\sum_{|S|\ge2}q_S\ln(q_S/\mu_S)
 \\ &\quad+\sum_{i,T\ne\emptyset}E(q_T,q_{T\cup\{i\}})
 +\sum_i h(q_i)-\sum_{S\ne\emptyset}h(q_S),
 \end{aligned}
 \tag{5}
```

where the pairs require $`i\notin T`$. Add an auxiliary mass $`z>0`$ at the empty set. For this enlarged measure the sum of $`E`$ over all pairs is at most its mass times its normalized Shannon entropy. This follows by bounding the conditional entropy of each membership bit given all the other bits by its conditional entropy given the preceding bits, then using the chain rule. Subtracting the added pairs, the second line of (5) is at most

```math
 h(z)-h(z+b_0)+\sum_i[h(z+q_i)-h(z)]
 \le r_0(1+\ln z)+\frac{b_0^2}{2z}.
```

Use the tangent upper bound on $`h(z+q_i)`$ and $`h''(x)=-1/x\ge-1/z`$ for $`x\ge z`$. The relative entropy sum being subtracted in (5) is at least $`r_0\ln r_0`$ by the log-sum inequality since total spectral mass is one. Take $`z=b_0^2/r_0`$, or let $`z`$ tend to infinity if $`r_0=0`$. This proves

```math
 \sum_i D_iG-G \le
 \sum_{|S|\ge2} k C_{k-1}q_S
 +r_0\left(\frac32+2\ln\frac{b_0}{r_0}\right)
 \tag{6}
```

with zero last term at $`r_0=0`$.

## Deleting in random order

Retain each coordinate independently with probability $`p`$. Erase the rest in uniformly random order with independent fair values and transport the masses as above. Let $`F(p)`$ be the mean final potential. Then $`pF'(p)`$ is the mean of $`\sum_i D_iG`$ in the surviving state. To see this, condition on the number of retained coordinates. The distribution for one fewer coordinate is obtained by erasing one uniformly chosen survivor. Differentiating the binomial mixture gives the assertion, even though the transported masses can depend on deletion order.

For each original size $`k`$ write $`Y_k\sim\mathrm{Binomial}(k,p)`$. By preservation of pair mass in expectation the mean surviving mass at size $`j\ge1`$ is $`Q_j(p)=\sum_S q_S\Pr(Y_k=j)`$. In particular

```math
 B(p)=\sum_{j\ge1}Q_j(p)=\sum_S q_S[1-(1-p)^k],\qquad
 R(p)=\sum_{j\ge2}Q_j(p)=B(p)-pB'(p).
```

Also $`\sum jQ_j(p)=pm`$. By concavity of $`r\ln(b/r)`$ and (6),

```math
 \left(\frac{F(p)}p\right)'
 \le \frac1{p^2}\left[
 \sum_{j\ge2} j C_{j-1}Q_j(p)+R(p)\left(\frac32+2\ln\frac{B(p)}{R(p)}\right)\right].
 \tag{7}
```

At zero survivors the potential is zero. In the limit of $`F(p)/p`$ at zero only one-survivor restrictions contribute. For each surviving coordinate their potential is $`A h(q_i')`$ on a nonconstant sign and zero otherwise, since a nonconstant one-bit sign has squared coefficient one. The probabilities of being nonconstant sum to $`I`$ over choices of survivor, and the mean masses sum to $`m`$. Jensen yields $`\lim_{p\downarrow0}F(p)/p\le A m\ln(I/m)`$. We may assume $`m>0`$.

## Integration

Let $`L_j=\sum_{t=1}^j1/t`$, with $`L_0=0`$. For $`2\le j\le k`$ the integral of $`\Pr(Y_k=j)/p^2`$ from zero to one is $`k/[j(j-1)]`$ by the beta integral. Also $`C_j-2\le 2/[3(w_j^2-1)]`$ by expanding the logarithm, hence $`C_j-2\le1/[6j(j-1)]`$ for $`j\ge2`$. Therefore

```math
 \int_0^1\sum_{j\ge2} j C_{j-1}Q_j(p)\frac{dp}{p^2}
 =\sum_S kq_S\sum_{j=1}^{k-1}\frac{C_j}{j}
 \le 2\sum_S kq_S L_{k-1}+(C_1-2+1/6)m .
 \tag{8}
```

The same integrals give $`\int_0^1 R(p)\,dp/p^2=\sum_S(k-1)q_S\le m`$. Integration by parts using $`R/p^2=-(B/p)'`$ gives

```math
 \int_0^1 R(p)\ln(1/p)\frac{dp}{p^2}
 =\int_0^1\frac{m-B(p)/p}{p}\,dp
 =\sum_S kq_S(L_k-1)
 \le\sum_S kq_S\ln k .
```

Indeed $`[1-(1-p)^k]/p=\sum_{j=0}^{k-1}(1-p)^j`$ and $`\sum_{j=1}^{k-1}L_j=k(L_k-1)`$. Since $`R\ln(B/R)\le\eta R\ln(1/p)+p^\eta B/\mathrm e`$ and $`B\le pm`$, integration of (7) with (8) and $`L_{k-1}\le1+\ln k`$ gives

```math
 G(f,q)\le Am\ln(I/m)+(2+2\eta)\sum_S kq_S\ln k
 +\left(C_1+\frac53+\frac2{\mathrm e\eta}\right)m.
 \tag{9}
```

Choose $`q_S=k^{-(2+2\eta)/A}\mu_S^{1-1/(Ak)}`$. The logarithmic degree terms in (9) cancel, and rearranging proves (1).

For the selection bound assume $`q`$ vanishes above degree $`d`$. The exact harmonic sum in (8), without its factor two, equals $`\int_0^1(pm-Q_1(p))\,dp/p^2`$. On $`[1/d,1]`$ use $`R\ln(B/R)\le B-R=Q_1`$, so together the two integrals cost at most $`m\ln d`$ before the factor two. On $`(0,1/d]`$ use

```math
 pm-Q_1\le dmp^2,\qquad R\le dmp^2/2,\qquad
 R\ln(B/R)\le R\ln(1/(pd))+pdB/\mathrm e .
```

The first two bounds follow from $`\mathbb E[Y_k(Y_k-1)]=k(k-1)p^2`$. Integrating the combined terms against $`dp/p^2`$ over this lower interval costs at most $`(3/2+1/\mathrm e)m`$. Inserting these bounds in (7) and choosing $`q_S=\mu_S`$ on the selection and zero elsewhere proves (3).

## The influence deficit

At $`A=3`$, $`\eta=1/4`$, the exponential factor in (1) is below ten. To obtain the second line of (2) assume at least two variables and choose a largest singleton square, at coordinate $`i`$. The [degree-one estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/fei-restriction-entropy/README.md#the-pairs-at-the-empty-set) gives

```math
 \sum_{j\ne i}\mu_{\{j\}}\le\frac{45}8\sum_{|S|\ge2}\mu_S .
```

Indeed discarding the largest of the constant and singleton squares leaves at least the displayed singleton sum. Thus $`I-I_i\le(61/8)(I-V)`$, since $`k\le2(k-1)`$ at $`k\ge2`$ and $`I_i=\sum_{S\ni i}\mu_S`$.

Fix $`i`$ to either sign. For each nonempty remaining frequency $`T`$ of size $`t`$, use $`a,b`$ as in (4). Both $`|a|^{2-2/(3t)}`$ and $`|b|^{2-2/(3t)}`$ are at most the mean of $`|a+\sigma b|^{2-2/(3t)}`$ by convexity and symmetry. The exponent at size $`t+1`$ is larger and $`|b|\le1`$. Its degree factor is at most $`2^{1/6}t^{1/6}`$. Summing, the left side of the second inequality in (2) is at most $`1+2^{1/6}`$ times the average first sum on the two restrictions. Their mean influence is $`I-I_i`$. Now $`10(1+2^{1/6})61/8<163`$, proving (2).
