# Real directional losses at the dyadic splits of one binary word

Let the entries of $`W`$ be independent with law $`p_q(t)=4^{-q}\binom{2q}{q+t}`$, where $`q\ge1`$ is an integer and $`p_q(t)=0`$ for $`|t|>q`$. For a full-row-rank real matrix $`A`$ with finitely many columns, let $`\nu`$ be the discrete law of $`AW`$ and set $`\pi(z)=\nu(z)^2/\sum_y\nu(y)^2`$. Given an invertible real map $`M`$ on the target, put $`G=AA^{\mathsf T}`$ and $`B=G^{-1/2}MG^{1/2}`$.

There are absolute constants $`K>1`$ and $`c>0`$ with the following property. Let $`n_+`$ count the singular values of $`B`$ at least $`K`$, and $`n_-`$ those at most $`1/K`$. Then

```math
 -\ln\mathop{\mathrm{Aff}}(\pi,M_*\pi)\ge c(n_++n_-).                    \tag{1}
```

Here $`M_*\pi`$ is the image law, and the Hellinger affinity is the sum of the square roots of the products of the two point masses over their combined supports. The constants are independent of the dimensions, the stacking parameter $`q`$ and the integer relations between the columns of $`A`$.

## Projections of the squared endpoint law

Condition independent copies $`W,W'`$ on $`A(W-W')=0`$. Their common endpoint has law $`\pi`$. Write $`D=W-W'`$. Before conditioning, its entries are independent with law $`p_{2q}`$. Given $`D`$, the variables $`W_i+q`$ are independent hypergeometrics. Each counts marked items in a sample of $`2q`$ drawn from $`4q`$ items, of which $`2q+D_i`$ are marked. Indeed, the two initial independent binomial counts are $`W_i+q`$ and $`q-W'_i`$, whose sum is $`2q+D_i`$. Hence

```math
 \mathbb E(W_i\mid D)=D_i/2,\qquad
 \mathop{\mathrm{Var}}(W_i\mid D)=\frac{q^2-D_i^2/4}{4q-1}.
```

The conditional mean of the endpoint vanishes since $`AD=0`$. Each variance is at most $`q/3`$, and at positions with $`|D_i|\le q`$ it is at least $`3q/16`$. For $`X_i=W_i-D_i/2`$ one has $`\mathbb E(\exp(tX_i)\mid D)\le\exp(qt^2/4)`$. To see this, assign weights $`1`$ and $`e^t`$ to the unmarked and marked items. The elementary symmetric mean inequality bounds the mean product of $`2q`$ distinct items’ weights by the $`2q`$-th power of their arithmetic mean. Apply the centered Bernoulli bound $`\exp(t^2/8)`$ to each of the resulting $`2q`$ draws with replacement. Thus the conditional subgaussian norms of the $`X_i`$ are at most $`C\sqrt q`$.

For any set of positions $`I`$ we have

```math
 \Pr\!\left(\bigcap_{i\in I}\{|D_i|>q\}\,\middle|\,AD=0\right)
       \le (2/3)^{|I|}.                                                  \tag{2}
```

For the numerator, bound every atom of the sum on the complementary positions by its zero atom, which is maximal since the law is an autocorrelation. For the denominator, force all selected $`D_i=0`$ and use the same zero atom. The resulting upper bound per position is $`\Pr(|D_i|>q)/p_{2q}(0)`$ under the unconditioned law. At $`j\ge q`$ the successive ratios of $`p_{2q}`$ on its support are at most $`q/(3q+1)\lt1/3`$. Thus both tails together have mass at most $`p_{2q}(q)`$, and the last factor of the decreasing product gives $`p_{2q}(q)/p_{2q}(0)\le(q+1)/(3q)\le2/3`$.

Write $`V=G^{-1/2}A`$, and let $`Y`$ be the image of the common endpoint under $`G^{-1/2}`$, so that $`Y=VX`$ given $`D`$. For an orthogonal projection $`H`$ of rank $`r\ge1`$ and the columns $`v_i`$ of $`V`$, put $`l_i=\|Hv_i\|^2`$. Since $`VV^{\mathsf T}=I`$, we have $`0\le l_i\le1`$ and $`\sum_i l_i=r`$. The probability that positions with $`|D_i|>q`$ carry more than $`9r/10`$ of this sum is at most $`e^{-c_0r}`$, where $`c_0=(9/10)\ln2-\ln(5/3)>0`$. Indeed, expand the exponential moment at $`\ln2`$ over subsets and apply (2). Each factor in the resulting product is at most $`1+(2/3)(2^{l_i}-1)\le(5/3)^{l_i}`$ by convexity of the Bernoulli log moment.

The conditional mean of $`\|HY\|^2`$ is at most $`qr/3`$. Outside that exceptional event it is at least $`3qr/160`$. Given $`D`$, apply Hanson–Wright to the independent centered entries of $`X`$ and the matrix $`V^{\mathsf T}HV`$, whose operator norm is one and squared Hilbert–Schmidt norm is $`r`$. Either centered tail at level $`t`$ is bounded by $`2\exp[-c\min(t^2/(q^2r),t/q)]`$. Discard the exceptional $`D`$ in the lower tail estimate. Taking $`a_0=3/320`$ gives (3) with absolute constants $`c_1,C_1>0`$. [Rudelson and Vershynin, Theorem 1.1](https://arxiv.org/abs/1306.2872).

```math
 \Pr(\|HY\|^2\le a_0qr)+\Pr(\|HY\|^2\ge2qr)\le C_1e^{-c_1r}.         \tag{3}
```

There is also an absolute $`b_0>0`$ such that $`\Pr(\|HY\|^2>a_0qr)\ge b_0`$ at every positive rank. By (2), each position has $`|D_i|\le q`$ with probability at least $`1/3`$, giving $`\mathbb E\|HY\|^2\ge qr/16`$. Each unit linear form of $`Y`$ has fourth moment at most $`Cq^2`$ by the centered conditional exponential bound and $`VV^{\mathsf T}=I`$. Cauchy–Schwarz in an orthonormal basis of the projected space gives $`\mathbb E\|HY\|^4\le Cq^2r^2`$. Paley–Zygmund gives the stated probability since $`a_0\lt1/16`$.

## Comparing the two projected laws

Choose $`K`$ with $`a_0K^2>2`$ and $`1/(3a_0K^2)\lt b_0/2`$. Take $`r=n_+>0`$ and let $`H_L,H_R`$ project onto the corresponding left and right singular spaces. Then $`\|H_L B y\|\ge K\|H_R y\|`$ for every $`y`$. For the event $`F=\{y:\|H_L y\|^2>a_0K^2qr\}`$, (3) bounds both $`\Pr(Y\in F)`$ and $`\Pr(BY\notin F)`$ by $`C_1e^{-c_1r}`$. Cauchy–Schwarz on $`F`$ and its complement bounds the affinity by $`2\sqrt{C_1}\,e^{-c_1r/2}`$. At every rank $`\Pr(BY\in F)\ge b_0`$, whereas Markov gives $`\Pr(Y\in F)\le 1/(3a_0K^2)\lt b_0/2`$. Hence the total variation distance is at least $`b_0/2`$. By Cauchy–Schwarz its square is at most one minus the squared affinity. This supplies a fixed positive loss on the finitely many small positive ranks left by the exponential estimate. Thus $`-\ln\mathop{\mathrm{Aff}}\ge c_2 n_+`$ for an absolute $`c_2>0`$. Affinity is invariant under an invertible common transformation and under swapping its arguments. Applying the result to $`B^{-1}`$ as well proves (1) with $`c=c_2/2`$.

## The same original sites

For an algebraic unit $`\alpha`$ of degree $`d`$, put $`\beta_j=\alpha^{2^j}`$, $`\delta_j=\deg\beta_j`$, $`e_j=d/\delta_j`$ and $`r_j=2^j/e_j`$. At a terminal index $`J`$ take $`R=r_J`$ and physical width $`M_0=2dR`$. Write $`E_{M_0}(\alpha)`$ for the fair collision entropy and $`U_{R,2\delta_J}(\beta_J)`$ for the zero-return probability on the first $`2\delta_J`$ powers of $`\beta_J`$ with independent $`p_R`$ coefficients.

At each step $`j\lt J`$ with $`\delta_{j+1}=\delta_j`$, let $`A`$ have all $`w=M_0/2^{j+1}`$ columns $`1,\beta_j^2,\ldots,\beta_j^{2(w-1)}`$ in the power basis of $`\mathbb Z[\beta_j^2]`$. Take $`M`$ to be multiplication by $`\beta_j`$ and $`q=r_j`$. The dyadic split gives exactly the squared endpoint law $`\pi`$ above. Let $`A_j`$ be the lower bound from the finite quotient $`\mathbb Z[\beta_j]/\mathbb Z[\beta_j^2]`$, and put $`k_j=n_{+,j}+n_{-,j}`$ using this step’s Gram matrix. Both tests bound the loss from the same affinity $`a_j`$, so one can use the larger at each step. [Exact split and finite-quotient bound, (1)–(2)](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md).

```math
 E_{M_0}(\alpha)\ge e_J\big[-\ln U_{R,2\delta_J}(\beta_J)\big]
    +\sum_{\substack{j\lt J\\\delta_{j+1}=\delta_j}}e_j\max\{A_j,ck_j\}.
```

Degree drops split into independent summands before these comparisons. For an eligible slow prime multiplier at width $`N`$ and $`M_0\le N`$, the full-word comparison costs a single transfer error $`C\min(M_0,\deg D)\varepsilon(h)`$, with $`D`$ the full plateau polynomial and $`h=E_N(x)/N`$. In the near-ceiling regime of (5) of the dyadic bound, the mean of $`(-\ln a_j)/\delta_j`$ over the degree-preserving steps tends to zero. Hence the mean of $`k_j/\delta_j`$ tends to zero as well. A uniform growth conclusion still requires arithmetic information forcing an affinity loss for nontorsion inputs. [Near-ceiling bound, (5)](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md#a-necessary-joint-condition-at-the-original-prime).

The right-hand side of the last displayed bound, including its exact terminal term and its tested contribution at each split, is at most $`C d\ln^2(2R)`$. Indeed the all-zero stacked digit vector at the terminal $`2\delta_J`$ sites gives $`-e_J\ln U_{R,2\delta_J}(\beta_J)\le2d\,b(R)`$. Each clipped Smith term satisfies $`\phi_R(t)\le\ln(1/c_R)`$, and the parity rank and the directional count are each at most $`\delta_j`$. There are $`\log_2 R`$ same-degree steps with $`e_j\delta_j=d`$. Thus this bound divided by the physical width $`M_0=2dR`$ tends to zero as $`R\to\infty`$. A positive density of strained directions can sharpen the degree ceiling. Proving a uniform positive rate for the original word requires stronger estimates on the exact losses $`-\ln a_j`$ than these tests provide.
