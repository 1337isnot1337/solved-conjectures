# When does the first relay bit buy a full bit?

A direct observation and an independent relay observation can have the same marginal channel even when the relay sees a different noise realization. That distinction matters. For example, with two equally noisy binary symmetric channels of crossover strictly between zero and one half the capacity has right derivative one at zero relay rate. We give a finite-dimensional criterion for this derivative to be one, and a strict linear converse when it fails.

## Model and theorem

Use finite alphabets, base-two logarithms and relative entropy in bits. At each use the input $`x`$ gives independent observations with distribution $`W(y\mid x)V(z\mid x)`$ at the destination and relay respectively. Across uses the channel is memoryless. The relay can send an index of at most $`nR`$ bits after observing $`Z^n`$. Write $`C(R)`$ for average-error capacity in bits per use. A separate noiseless pipe operated with strictly causal relay encoding gives the same rates by sending the previous block's index during the next block. One extra block suffices to flush any fixed number of blocks, then that number can tend to infinity.

Assume that every entry of $`V`$ is positive and $`V=WT`$ for a stochastic matrix $`T`$. Only the marginals obey this factorization. The destination and relay noises in the actual experiment are independent given the input.

Let $`C=C(0)`$, let $`P_*`$ achieve the capacity of $`W`$, and set $`q=P_*W`$, $`b=qT`$. Drop impossible direct output symbols. Put

```math
g(x)=C-D(W_x\Vert q),\qquad
\mathcal A=\{x:g(x)=0\},\qquad
F(P)=D(PW\Vert q),\qquad G(P)=D(PV\Vert b).
```

Here $`W_x`$ denotes row $`x`$. The distribution $`q`$ is positive on the remaining alphabet. Otherwise mixing in a row charging a missing symbol with probability $`t`$ increases output entropy by a positive multiple of $`t\log(1/t)`$ up to $`O(t)`$, while conditional entropy changes by $`O(t)`$. Differentiating mutual information from $`P_*`$ towards each point mass gives $`g\ge0`$. Its mean under $`P_*`$ is zero, so $`P_*`$ is supported on $`\mathcal A`$. The identity $`I_P(X;Y)=C-Pg-F(P)`$ also gives uniqueness of the optimal output.

**Theorem.** We have $`C'(0+)=1`$ if and only if there exists a probability vector $`P`$ supported on $`\mathcal A`$ with

```math
F(P)=G(P)>0. \tag{1}
```

When (1) fails, some $`s\lt1`$ satisfies $`C(R)\le C+sR`$ for every $`R\ge0`$. For binary symmetric channels with direct crossover $`p_1`$ and relay crossover $`p_2`$, where $`0\lt p_1\lt p_2\lt 1/2`$, one may take

```math
\rho=\frac{1-2p_2}{1-2p_1},\qquad
s=\frac{2\rho^2}{1+\rho^2}. \tag{2}
```

Once $`q`$ and the active rows are given, (1) can be tested by linear programming. Under the reference joint law $`q(y)T(z\mid y)`$, the likelihood ratio $`(PV)(z)/b(z)`$ is the conditional mean of $`(PW)(y)/q(y)`$ given $`z`$. Strict convexity of $`t\log t`$ shows that equality holds exactly when the two ratios agree on every edge where $`T(z\mid y)>0`$. Impose these linear equalities and maximize and minimize each coordinate of $`PW-q`$ to test whether a nonzero vector occurs.

## Block identities

Write $`X^n`$ for any input block, and $`J`$ for a deterministic finite-valued function of the relay block. Define

```math
\Delta=nC-I(X^n;Y^n)
=D(P_{Y^n}\Vert q^{\otimes n})+\sum_i\mathbb E g(X_i). \tag{3}
```

The equality follows by expanding the divergence of the conditional output from the product reference. Independence of the two observations given the input gives

```math
I(X^n;Y^n,J)-nC=H(J\mid Y^n)-H(J\mid X^n)-\Delta. \tag{4}
```

Fano's inequality applied to (4) gives $`C(R)\le C+R`$. Conversely, for any such block, rate $`I(X^n;Y^n,J)/n`$ is achievable at pipe cost $`H(J\mid Y^n)/n`$ in the closure. Indeed, use an independent random code over repeated input blocks and Slepian–Wolf binning of the relay decisions with the destination blocks as side information. Averaged over the codebook and message the block pairs are iid, so the mean bin decoding error vanishes with arbitrarily small rate slack. The ordinary random coding error with the true decisions also vanishes. A union bound and selection of a codebook and bins give both requirements. This is the deterministic-test case of [Mergen, Lemma 1](https://doi.org/10.5281/zenodo.25173659).

Time sharing gives concavity, so the right derivative is the supremum of the slopes of chords from zero. In particular it suffices for unit slope to make

```math
\frac{\Delta+H(J\mid X^n)}{H(J\mid Y^n)}
```

arbitrarily small with positive denominator.

## The strict converse

### A comparison that survives correlated inputs

Suppose (1) fails. We first show that for some $`\eta\lt1`$ and every input distribution,

```math
G(P)\le\eta\big(F(P)+Pg\big). \tag{5}
```

Data processing gives $`G\le F`$. If the ratio with positive denominator could approach one, take a convergent subsequence of the inputs. A positive limiting denominator would give (1). Otherwise $`F\to0`$ and $`Pg=o(F)`$, with $`F>0`$ along the tail. The mass outside $`\mathcal A`$ is $`o(F)`$ by finiteness. Transfer this mass to $`P_*`$. Both divergences change by $`o(F)`$ since the limiting output laws are positive. We can therefore assume all inputs in the sequence are supported on $`\mathcal A`$.

Put $`v=PW-q`$ and normalize it to Euclidean length one. Every limit direction $`u`$ belongs to the closed polyhedral cone generated by $`W_x-q`$ for active $`x`$. Taylor expansion of both divergences at the reference gives

```math
\sum_y\frac{u(y)^2}{q(y)}
=\sum_z\frac{(uT)(z)^2}{b(z)}.
```

Equality of these second moments forces $`u(y)/q(y)=(uT)(z)/b(z)`$ on every reference edge by conditional variance. Normalizing the nonnegative coefficients of a cone representation gives an active mixture with $`PW=q+t u`$ for some $`t>0`$. The linear equality test gives (1), a contradiction.

Choose $`\epsilon>0`$ small enough that the stochastic matrix $`B`$ with rows $`B_x=(V_x-\epsilon b)/(1-\epsilon)`$ satisfies

```math
D(PB\Vert b)\le F(P)+Pg \qquad\text{for all }P. \tag{6}
```

Indeed positivity of $`V`$ permits this extrapolation. The ratio of the new divergence to $`G(P)`$ tends uniformly to one where $`G(P)>0`$. Away from $`b`$ this follows by compactness, and as $`PV\to b`$ the quadratic expansion gives ratio $`(1-\epsilon)^{-2}+o(1)`$ uniformly for small $`\epsilon`$. At $`PV=b`$ both sides of the comparison of divergences vanish. Now apply (5).

Let $`A^n`$ be the output of $`B^{\otimes n}`$ from the actual input law. Then

```math
D(P_{A^n}\Vert b^{\otimes n})\le\Delta. \tag{7}
```

To see this, start with all direct outputs and replace one coordinate at a time by a $`B`$ output, also replacing its reference $`q`$ by $`b`$. The other outputs have the same joint law across that step. Conditional on them, use (6) with the posterior law of $`X_i`$. The divergence chain rule bounds the increase by $`\mathbb E g(X_i)`$. Summing proves (7) without any product assumption on the input.

### Noise and the entropy of a relay message

Pass each $`A_i`$ independently through the kernel $`K=(1-\epsilon)I+\epsilon\mathbf 1 b`$ that refreshes from $`b`$ with probability $`\epsilon`$. This simulates the correct relay marginal since $`BK=V`$. In this coupling $`X^n\to A^n\to Z^n\to J`$ is a Markov chain. We use it only for $`H(J\mid X^n)`$.

For some $`1\lt r\lt2`$, the averaging operator $`K`$ satisfies

```math
\|K f\|_{2,b}\le\|f\|_{r,b}\qquad(f\ge0). \tag{8}
```

Here is a proof including the constant needed for the binary case. Write $`m=\mathbb E_b f`$ and $`h=f-m`$. For $`m>0`$, differentiate $`\|m+t h\|_{r,b}^2`$ twice for $`0\le t\lt1`$. With $`w=m+t h`$, dropping a nonnegative square gives the lower bound

```math
2(r-1)(\mathbb E_b w^r)^{(2-r)/r}\mathbb E_b(w^{r-2}h^2)
\ \ge\ 2(r-1)\|h\|_{r,b}^2
```

by Hölder. The first derivative vanishes at zero. Integrating and using continuity gives $`\|f\|_{r,b}^2\ge m^2+(r-1)\|h\|_{r,b}^2`$. Choose $`r`$ close enough to two that $`(r-1)\|h\|_{r,b}^2\ge(1-\epsilon)^2\|h\|_{2,b}^2`$ uniformly by compactness on the unit sphere. This proves (8), with the zero function immediate. For uniform binary $`b`$, $`|h|`$ is constant and $`r=1+(1-\epsilon)^2`$ works.

The bound tensorizes. For two factors apply (8) in the first variable at fixed second output, interchange the mixed norms by Minkowski in the direction $`L^2_z(L^r_y)\le L^r_y(L^2_z)`$, then apply (8) in the second variable. Induction gives every block length.

Write $`\mu=b^{\otimes n}`$, $`f_j`$ for the indicator of the relay cell for index $`j`$, $`a_j=\mu(f_j)`$, and $`h_j=K^{\otimes n}f_j`$. Ignore empty cells. With $`c=2/r-1>0`$, (8) yields

```math
\mathbb E_\mu L\le1,\qquad
L(a)=\sum_j h_j(a)^2 a_j^{-c},
```

because $`\sum_j a_j^{2/r-c}=1`$. For the actual simulated law $`\nu=P_{A^n}`$, the entropy inequality $`\mathbb E_\nu\log L\le D(\nu\Vert\mu)+\log\mathbb E_\mu L`$ follows by Jensen. Applying Jensen also to the conditional weights $`h_j(a)`$ gives

```math
-H(J\mid A^n)+cH(J)
\le\mathbb E_\nu\sum_j h_j\log(h_j/a_j^c)
\le\mathbb E_\nu\log L
\le\Delta.
```

The first step uses cross-entropy with reference $`(a_j)_j`$. Hence $`H(J\mid X^n)\ge cH(J)-\Delta`$. In (4) this gives a gain at most $`(1-c)H(J)`$, proving the strict converse with $`s=1-c`$. Private code randomness can be fixed by averaging.

For the binary pair choose $`B=W`$, $`b=q`$ uniform and $`1-\epsilon=\rho`$ directly. Then (7) holds with equality. The binary choice of $`r`$ above gives (2).

## Achieving unit slope

Assume (1), write $`D=F(P)=G(P)`$, and use $`P`$ as the alternative to the usual capacity-achieving input $`P_*`$. The construction uses a single binary switch for a whole block. Under the alternative, define the one-symbol log likelihoods

```math
L_Y=\log\frac{(PW)(Y)}{q(Y)},\qquad
L_Z=\log\frac{(PV)(Z)}{b(Z)}.
```

These have the same distribution because the ratios agree on every edge of the simulation $`T`$. Their common mean is $`D`$ and their variance $`\sigma^2`$ is positive, since $`PV`$ has full support and differs from $`b`$. In the *actual* joint law under $`P`$ their correlation $`\gamma`$ is strictly less than one. Indeed, $`L_Z`$ has positive conditional variance in each input row by positivity of $`V`$, and conditional independence implies $`\mathbb E (L_Z-L_Y)^2>0`$.

Fix $`a>0`$. Set $`t_n=nD+a\sigma\sqrt n`$ and $`\alpha=2^{-t_n}`$. Draw a bit $`B_0`$ of mean $`\alpha`$. Given zero use input law $`P_*^{\otimes n}`$, and given one use $`P^{\otimes n}`$. Denote these experiments by subscripts 0 and 1. Let $`S_Y,S_Z`$ be the respective sums of log likelihoods and let the relay send the decision

```math
J=\mathbf1\{S_Z\ge t_n+n^{1/4}\}.
```

The false-alarm probability is at most $`\alpha 2^{-n^{1/4}}`$ by the likelihood ratio bound. Thus

```math
H(J\mid X^n)\le H(J\mid B_0)
\le h_2(\alpha 2^{-n^{1/4}})+\alpha
=o(\alpha\sqrt n),
```

for large $`n`$, where $`h_2`$ is binary entropy. The first inequality uses $`B_0\to X^n\to J`$.

All inputs used are active. In (3) the output density relative to $`q^{\otimes n}`$ is $`1-\alpha+\alpha 2^{S_Y}`$. Its expected log under experiment 0 is nonpositive by Jensen. Hence

```math
\Delta\le \alpha\,\mathbb E_1\big[1+(S_Y-t_n)_+\big]. \tag{9}
```

For a lower bound on $`H(J\mid Y^n)`$, let $`l,s,u`$ be the probabilities conditional on $`Y^n`$ of a true hit $`\{B_0=1,J=1\}`$, a hit $`\{J=1\}`$, and the alternative $`\{B_0=1\}`$, respectively. Since $`u\ge l`$, we have

```math
h_2(s)\ge l\log(1/s)\ge l\log(1/u)-(s-l)/\ln 2.
```

Use continuity at zero and $`\ln(s/l)\le s/l-1`$. By Bayes' rule $`1/u=1+(1-\alpha)2^{t_n-S_Y}`$ on true hits. Integrating and bounding the false-alarm term shows

```math
H(J\mid Y^n)\ge
\alpha\,\mathbb E_1\big[J(t_n-S_Y)_+\big]-o(\alpha\sqrt n). \tag{10}
```

Indeed $`\log(1/u)\ge (t_n-S_Y)_++\log(1-\alpha)`$.

Under experiment 1 the pair $`(S_Y-nD,S_Z-nD)/(\sigma\sqrt n)`$ converges to standard normal marginals $`(G_1,G_2)`$ with correlation $`\gamma`$ by the bivariate central limit theorem. The moving hit threshold converges to $`a`$ in these units. The limiting boundary has zero probability, and bounded second moments give uniform integrability of the positive parts. Dividing (9) and (10) by $`\alpha\sigma\sqrt n`$ therefore gives, with $`\phi`$ the standard normal density and $`\bar\Phi`$ its upper tail,

```math
\begin{aligned}
\limsup_n \frac{\Delta}{\alpha\sigma\sqrt n}
&\le \phi(a)-a\bar\Phi(a),
\\ \liminf_n \frac{H(J\mid Y^n)}{\alpha\sigma\sqrt n}
&\ge \mathbb E[\mathbf1_{\{G_2\ge a\}}(a-G_1)_+]
\ge a\bar\Phi(a)-\gamma\phi(a).
\end{aligned}
```

The last step drops the positive part and uses normal regression. Integration by parts gives $`a\bar\Phi(a)/\phi(a)\to1`$. Thus for all sufficiently large fixed $`a`$ the lower bound is positive. The ratio of the upper to the lower bound tends to zero as $`a\to\infty`$, since $`\gamma\lt1`$. First choose $`a`$ and then take $`n`$ large. Equation (4) and the block achievability argument now give $`C'(0+)=1`$. This proves the theorem.

## Examples and limits

* For two identical positive channels of positive capacity take any active row as $`P`$ in (1), meaning the point mass on its input. In particular this recovers the equal-crossover result of [Mergen, Theorem 2](https://doi.org/10.5281/zenodo.25173659). The argument above uses no random inner codebook.
* For binary symmetric channels with $`0\lt p_2\lt p_1\lt1/2`$ the relay is stronger. It can decode the whole message at any rate below $`1-h_2(p_2)`$ using uniform random coding and send a bin index. The destination needs rate below $`1-h_2(p_1)`$ within each bin. Thus the initial slope is one. Together with (2) and the equal case, this locates the entire unit-slope region for crossovers strictly between zero and one half.
* A disconnected simulation alone does not suffice. Let the input be a uniform binary sign at capacity, and let the destination see two conditionally independent binary symmetric observations of crossovers $`1/5`$ and $`1/4`$. Project onto the first to simulate the relay marginal. Uniform input achieves capacity by symmetry and concavity. For a biased input the likelihood ratio varies with the second symbol even with the first fixed, since the posterior odds under the reference multiply by different factors. Hence (1) fails. If the second observation is replaced by an independent fair coin, (1) holds.
* The bound (2) need not be sharp. The theorem determines when the derivative equals one. It leaves the value in the strict regime and the general capacity function open. For example, at $`p_1=1/8`$, $`p_2=1/4`$ it gives $`\rho=2/3`$ and $`s=8/13`$.

[Scope and source audit](AUDIT.md)
