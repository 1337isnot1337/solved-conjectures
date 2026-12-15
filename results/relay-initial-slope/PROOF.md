# When does the first relay bit buy a full bit?

A direct observation and an independent relay observation can have the same marginal channel even when the relay sees a different noise realization. That distinction matters. For example, with two equally noisy binary symmetric channels of crossover strictly between zero and one half the capacity has right derivative one at zero relay rate. We give a finite-dimensional criterion for this derivative to be one, and a strict linear converse when it fails.

## Model and theorem

Use finite alphabets, base-two logarithms and relative entropy in bits. At each use the input $`x`$ gives independent observations with distribution $`W(y\mid x)V(z\mid x)`$ at the destination and relay respectively. Across uses the channel is memoryless. The relay can send an index of at most $`nR`$ bits after observing $`Z^n`$. Write $`C(R)`$ for average-error capacity in bits per use. A separate noiseless pipe operated with strictly causal relay encoding gives the same rates by sending the previous block's index during the next block. One extra block suffices to flush any fixed number of blocks, then that number can tend to infinity.

Assume $`V=WT`$ for a stochastic matrix $`T`$. Only the marginals obey this factorization. The destination and relay noises in the actual experiment are independent given the input.

Let $`C=C(0)`$, let $`P_*`$ achieve the capacity of $`W`$, and set $`q=P_*W`$, $`b=qT`$. Drop impossible output symbols on each side. Since $`V=WT`$, positivity of $`q`$ on the retained alphabet also implies positivity of $`b`$. Put

```math
g(x)=C-D(W_x\Vert q),\qquad
\mathcal A=\{x:g(x)=0\},\qquad
F(P)=D(PW\Vert q),\qquad G(P)=D(PV\Vert b).
```

Here $`W_x`$ denotes row $`x`$. The distribution $`q`$ is positive on the remaining alphabet. Otherwise mixing in a row charging a missing symbol with probability $`t`$ increases output entropy by a positive multiple of $`t\log(1/t)`$ up to $`O(t)`$, while conditional entropy changes by $`O(t)`$. Differentiating mutual information from $`P_*`$ towards each point mass gives $`g\ge0`$. Its mean under $`P_*`$ is zero, so $`P_*`$ is supported on $`\mathcal A`$. The identity $`I_P(X;Y)=C-Pg-F(P)`$ also gives uniqueness of the optimal output.

**Theorem.** We have $`C'(0+)=1`$ if and only if there exists a probability vector $`P`$ supported on $`\mathcal A`$ satisfying two conditions. First, the two divergences satisfy

```math
F(P)=G(P)>0. \tag{1}
```

Second, the ratio $`(PV)(z)/b(z)`$ is nonconstant on the support of at least one row $`V_x`$. This row may be inactive.

When the test fails, some $`s\lt1`$ satisfies $`C(R)\le C+sR`$ for every $`R\ge0`$. For binary symmetric channels with direct crossover $`p_1`$ and relay crossover $`p_2`$, where $`0\lt p_1\lt p_2\lt 1/2`$, one may take

```math
\rho=\frac{1-2p_2}{1-2p_1},\qquad
s=\rho^2. \tag{2}
```

Once $`q`$ and the active rows are given, both conditions can be tested by linear programming. Under the reference joint law $`q(y)T(z\mid y)`$, the likelihood ratio $`(PV)(z)/b(z)`$ is the conditional mean of $`(PW)(y)/q(y)`$ given $`z`$. Strict convexity of $`t\log t`$ shows that equality holds exactly when the two ratios agree on every edge where $`T(z\mid y)>0`$. Impose these linear equalities and maximize each difference $`(PV)(z)/b(z)-(PV)(z')/b(z')`$ over ordered pairs sharing an input row. A positive optimum for any pair suffices.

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

## Which relay symbols can be confused?

On the relay alphabet join $`z,z'`$ if some row used by $`P_*`$ gives both symbols positive probability. Denote the connected component of $`z`$ by $`k(z)`$. For each $`y`$ there is a used row with $`W_x(y)>0`$, so all letters in the support of $`T(\cdot\mid y)`$ belong to one component $`k_Y(y)`$. On every input row the labels $`k_Y(Y), k(Z)`$ have the same distribution by the marginal simulation. Under $`P_*`$ they agree almost surely even in the actual independent experiment, since each is determined by the input.

**A row spanning two components.** Suppose $`V_{x_0}`$ charges two components. The test holds. Condition $`P_*`$ on one of those components, which is a function of its input. Both ratios are then the same normalized component indicator on simulation edges, and the relay ratio varies on row $`x_0`$.

Use input law $`(1-\epsilon)P_*+\epsilon\delta_{x_0}`$ and report $`J=k(Z)`$. Then $`\Delta=O(\epsilon)`$ by (3) and $`H(J\mid X)=O(\epsilon)`$. Choose $`y`$ charged by $`W_{x_0}`$ and a component $`j\ne k_Y(y)`$ charged by $`V_{x_0}`$. By conditional independence $`\Pr(Y=y,J=j)`$ is a positive constant times $`\epsilon`$, while $`\Pr(Y=y)\to q(y)>0`$. This term alone in $`H(J\mid Y)`$ is of order $`\epsilon\log(1/\epsilon)`$. The block argument gives unit slope.

**No spanning row.** Now the component is determined by the input for every row and seen exactly at both outputs. If the test holds, its ratio varies within some component and hence on a row used by $`P_*`$ along a path. Replace $`P`$ by $`(P+P_*)/2`$. The edge equalities and variation persist, and this varying row now has positive probability under the alternative. We prove achievability below.

If the test fails, restrict to a component of mass $`w`$ under $`b`$, conditioning both references and $`P_*`$ accordingly. Each direct row there has divergence $`C+\log w-g(x)`$ from the conditional reference. The conditioned input achieves $`C+\log w`$, and the row identity bounds every input by this value. The gaps are unchanged. No active mixture in this restriction can have equal positive divergences. Otherwise the relay ratio varies within the component and hence along a graph edge. Extending the mixture by zero multiplies both ratios there by $`1/w`$, giving a witness for the original test.

## The strict converse

### A one-coordinate comparison

Use the notation $`W,V,q,b,C`$ within one of the restricted components where no active mixture has equal positive divergences. We first show that for some $`\eta\lt1`$ and every input distribution,

```math
G(P)\le\eta\big(F(P)+Pg\big). \tag{5}
```

Data processing gives $`G\le F`$. If the ratio with positive denominator could approach one, take a convergent subsequence of the inputs. A positive limiting denominator would give equal positive divergences on active rows. Otherwise $`F\to0`$ and $`Pg=o(F)`$, with $`F>0`$ along the tail. The mass outside $`\mathcal A`$ is $`o(F)`$ by finiteness. Transfer this mass to $`P_*`$. Both divergences change by $`o(F)`$ since the limiting output laws are positive. We can therefore assume all inputs in the sequence are supported on $`\mathcal A`$.

Put $`v=PW-q`$ and normalize it to Euclidean length one. Every limit direction $`u`$ belongs to the closed polyhedral cone generated by $`W_x-q`$ for active $`x`$. Taylor expansion of both divergences at the reference gives

```math
\sum_y\frac{u(y)^2}{q(y)}
=\sum_z\frac{(uT)(z)^2}{b(z)}.
```

Equality of these second moments forces $`u(y)/q(y)=(uT)(z)/b(z)`$ on every reference edge by conditional variance. Normalizing the nonnegative coefficients of a cone representation gives an active mixture with $`PW=q+t u`$ for some $`t>0`$. The linear equality test gives equal positive divergences, a contradiction.

It follows that some finite $`L\ge1`$ works for every input law $`P`$ and every relay output law $`r`$ within the component:

```math
D(r\Vert b)\le F(P)+Pg+L D(r\Vert PV). \tag{6}
```

Indeed, for any $`\delta>0`$ we have $`D(r\Vert b)\le(1+\delta)D(v\Vert b)+L D(r\Vert v)`$ uniformly over laws $`r,v`$ for sufficiently large $`L`$. Otherwise along violations with $`L\to\infty`$, boundedness on the left gives $`D(r\Vert v)\to0`$. Passing to a subsequence, the common limit must be $`b`$ by continuity and the factor $`1+\delta`$. Near $`b`$ each divergence equals the corresponding squared distance in the norm $`\|u\|_b^2=\sum_z u(z)^2/b(z)`$ times $`(1+o(1))/(2\ln2)`$, by integrating the negative entropy Hessian along the segment. This contradicts

```math
\|r-b\|_b^2\le (1+\delta/2)\|v-b\|_b^2+(1+2/\delta)\|r-v\|_b^2.
```

Take $`v=PV`$ and $`(1+\delta)\eta\le1`$ to obtain (6).

### From one coordinate to the whole message

Condition on a fixed component sequence of positive probability. This only restricts the inputs and keeps the conditional channels in the specified components. Use their respective references $`q_i,b_i`$ and the maximum $`L`$ over all components.

Set $`S_i=(J,Z^{i-1},Y_{i+1}^n)`$. Apply (6) to the input distribution given $`S_i`$ and to $`r=P_{Z_i\mid S_i}`$. Given $`S_i`$ the direct output law is $`P_{X_i\mid S_i}W`$ by conditional independence. The relay law can change on conditioning. By the log-sum inequality,

```math
\mathbb E D(P_{Z_i\mid S_i}\Vert P_{X_i\mid S_i}V)
\le \mathbb E D(P_{Z_i\mid X^n,S_i}\Vert V_{X_i})
= I(Z_i;J\mid X^n,Z^{i-1}).
```

The equality holds because given the input the direct future is independent of the relay block and its message. Summing costs at most $`H(J\mid X^n)`$.

Compare the divergences conditional on $`J`$ of $`(Z^i,Y_{i+1}^n)`$ and $`(Z^{i-1},Y_i^n)`$ from their respective product references. The chain rule cancels the common coordinates. Thus summing the averaged inequalities (6) telescopes to

```math
D(P_{Z^n}\Vert\textstyle\prod_i b_i)+H(J)
\le D(P_{Y^n}\Vert\textstyle\prod_i q_i)+I(Y^n;J)
+\sum_i\mathbb E g(X_i)+L H(J\mid X^n).
```

Drop the first term and average over component sequences. Both $`X^n`$ and $`Y^n`$ determine that sequence, and the average conditional direct divergence is at most the full direct divergence by the chain rule. Thus in the original law

```math
H(J\mid Y^n)\le\Delta+L H(J\mid X^n). \tag{7}
```

By (4) the gain over $`nC`$ is at most $`(1-1/L)H(J\mid Y^n)`$. This proves the strict converse with $`s=1-1/L`$. Private code randomness can be fixed by averaging.

### Explicit binary bound

In the binary case the references are uniform by symmetry and the gaps vanish. Use bias, the mean of a sign in $`\{-1,1\}`$, to index binary distributions. If $`PW`$ has bias $`t`$, then $`PV`$ has bias $`\rho t`$. Let $`d(r)`$ denote divergence from uniform in **nats** at bias $`r`$, and $`d(r\Vert v)`$ the divergence in nats between the indicated biases. We claim

```math
(1-\rho^2)(d(r)-d(t))\le d(r\Vert\rho t). \tag{8}
```

Only $`|r|>|t|`$ matters. For fixed magnitudes the right side is smallest with equal signs. Take $`0\le t\lt r\le1`$. Integrate $`d''(u)=1/(1-u^2)`$ over $`[0,r]`$. The weights multiplying this curvature in $`d(r\Vert\rho t)`$ and $`d(r)-d(t)`$ are respectively

```math
(r-u)\mathbf1_{\{u\ge\rho t\}},\qquad (r-u)-(t-u)_+.
```

This follows by Taylor's integral remainder and $`d'(0)=0`$, with endpoints by continuity. Subtract $`1-\rho^2`$ times the second weight from the first. The result is nonpositive below $`\rho t`$ and nonnegative above. Replacing the increasing curvature by its value at $`\rho t`$ can therefore only decrease the integral. The integral of the weight difference alone is

```math
\frac{(r-\rho t)^2-(1-\rho^2)(r^2-t^2)}2
=\frac{(\rho r-t)^2}2\ge0.
```

This proves (8), hence (6) with $`L=1/(1-\rho^2)`$ after changing log base. Equation (7) proves (2).

## Achieving unit slope

In the remaining unit-slope case take the modified witness above, with variation on a row of positive $`P`$-mass. Write $`D=F(P)=G(P)`$, and use $`P`$ as the alternative to the usual capacity-achieving input $`P_*`$. The construction uses a single binary switch for a whole block. Under the alternative, define the one-symbol log likelihoods

```math
L_Y=\log\frac{(PW)(Y)}{q(Y)},\qquad
L_Z=\log\frac{(PV)(Z)}{b(Z)}.
```

These are finite and have the same distribution because the ratios agree on every edge of the simulation $`T`$ and the modified witness contains $`P_*`$ with positive weight. Their common mean is $`D`$ and their variance $`\sigma^2`$ is positive by the variation condition. In the *actual* joint law under $`P`$ their correlation $`\gamma`$ is strictly less than one. Indeed, $`L_Z`$ has positive conditional variance on a row of positive probability, and conditional independence implies $`\mathbb E (L_Z-L_Y)^2>0`$.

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
* For two conditionally independent copies of the same binary erasure channel with erasure probability strictly between zero and one, take the point mass at input zero. The ratio on its output row is two at zero and one at erasure, so the slope is one. For two noiseless copies every row is a singleton and the gain vanishes.
* For binary symmetric channels with $`0\lt p_2\lt p_1\lt1/2`$ the relay is stronger. It can decode the whole message at any rate below $`1-h_2(p_2)`$ using uniform random coding and send a bin index. The destination needs rate below $`1-h_2(p_1)`$ within each bin. Thus the initial slope is one. Together with (2) and the equal case, this locates the entire unit-slope region for crossovers strictly between zero and one half.
* A disconnected simulation alone does not suffice. Let the input be a uniform binary sign at capacity, and let the destination see two conditionally independent binary symmetric observations of crossovers $`1/5`$ and $`1/4`$. Project onto the first to simulate the relay marginal. Uniform input achieves capacity by symmetry and concavity. For a biased input the likelihood ratio varies with the second symbol even with the first fixed, since the posterior odds under the reference multiply by different factors. Hence (1) fails. If the second observation is replaced by an independent fair coin, (1) holds.
* The bound (2) need not be sharp. The theorem determines when the derivative equals one. It leaves the value in the strict regime and the general capacity function open. For example, at $`p_1=1/8`$, $`p_2=1/4`$ it gives $`\rho=2/3`$ and $`s=4/9`$.

[Exponential converse above the linear bounds](EXPONENT.md) · [Scope and source audit](AUDIT.md)
