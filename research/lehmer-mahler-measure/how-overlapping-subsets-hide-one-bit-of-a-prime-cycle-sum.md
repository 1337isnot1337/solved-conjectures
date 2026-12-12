# How overlapping subsets hide one bit of a prime-cycle sum

Consider a fair bit $`B`$ with a fixed nonzero additive step $`d`$ in a finite abelian group. Let $`W`$ index independent random steps $`X_j`$, also independent of $`B`$. In the prime-cycle application $`d=1`$ and $`X_j=B_jx^j`$ for fair bits $`B_j`$. For $`A\subseteq W`$ put $`Z_A=Bd+\sum_{j\in A}X_j`$, $`S=2B-1`$ and
```math
 m_A=\mathbb E[S\mid Z_A],\qquad v_A=\mathbb E[m_A^2],\qquad Q_A=v_A^{-1}-1.
```
Use $`Q_A=+\infty`$ if $`v_A=0`$. Larger $`Q_A`$ means the endpoint gives less information about the bit. All these numbers can be computed by counting endpoints. If $`\nu_A`$ is the law without the bit, then
```math
 v_A=\frac12\sum_z\frac{(\nu_A(z)-\nu_A(z-d))^2}{\nu_A(z)+\nu_A(z-d)},
 \qquad \rho_A=\sum_z\min(\nu_A(z),\nu_A(z-d)),                       \tag{1}
```
with zero terms at zero denominators. Here $`\mathbb E|m_A|=1-\rho_A`$, so $`(1-\rho_A)^2\le v_A\le1-\rho_A`$. For fair binary inputs $`\rho_A`$ is the maximum fraction of words in pairs with opposite distinguished bits and equal endpoints.

## One collection of weights controls every subset

For nonnegative weights $`\lambda_A`$ with $`\sum_{A\ni j}\lambda_A\le1`$ at every site,
```math
          \sum_{A:\lambda_A>0}\lambda_A Q_A\le Q_W.                    \tag{2}
```
More precisely, if $`v_W>0`$ there are explicit nonnegative $`a_T`$ indexed by the nonempty subsets of $`W`$ such that
```math
      Q_A\le \sum_{\varnothing\ne T\subseteq A}a_T\quad(A\subseteq W),
      \qquad \sum_{T\ne\varnothing}a_T=Q_W.                             \tag{3}
```
Splitting each $`a_T`$ equally among its sites produces coordinate weights $`c_j`$ with $`Q_A\le\sum_{j\in A}c_j`$ simultaneously for every mask, and $`\sum_{j\in W}c_j=Q_W`$. This is the least possible total since the full mask already requires it.

To prove (3), set $`f(Z_W)=m_W/v_W`$. Then $`\mathbb E[f\mid S]=S`$ since $`\mathbb Ef=0`$ and $`\mathbb E[Sf]=1`$. With $`S`$ fixed, expand $`f-S`$ into its orthogonal components on the independent steps, one for each nonempty $`T\subseteq W`$. The component for $`T`$ depends on those steps and has zero conditional mean on dropping any one of them. This decomposition follows by inclusion and exclusion on the conditional expectations over subsets of the steps. Let $`a_T`$ be the expected square of that component, averaged over $`S`$. Their sum is $`\mathbb E f^2-1=Q_W`$. Orthogonal decompositions on independent subsets also give the variance-drop inequality in the work of Madiman and Barron. [Generalized entropy power inequalities, Lemma 4](https://www.stat.yale.edu/~arb4/publications_files/GeneralizedEntropyPowerInequalities.pdf)

Now average $`f(Z_W)`$ over the steps outside $`A`$ with the remaining steps and $`S`$ fixed. The result $`g_A`$ depends only on $`Z_A`$, by independent addition. Its correlation satisfies $`\mathbb E[Sg_A]=1`$ and its second moment is $`1+\sum_{\varnothing\ne T\subseteq A}a_T`$. Cauchy–Schwarz applied to $`\mathbb E[m_Ag_A]=1`$ proves (3). Each nonempty $`T`$ receives total weight $`\sum_{A\supseteq T}\lambda_A\le1`$, proving (2). If $`v_W=0`$, (2) holds in the extended order. For equal steps $`X_j=B_jd`$ with $`d`$ of order greater than $`|W|+1`$, exchangeability of the bits in their binomial sum gives $`Q_A=|A|`$. Every fractional packing saturating the sites then attains equality.

For powers at $`x\ne0`$ take $`W=\{1,\ldots,m-1\}`$, and write $`h_m=H(Z_W)`$ in nats. Its difference $`h_m-h_{m-1}`$ is the information about the first bit, and decreases with $`m`$ by independent convolution. The relative entropy of the posterior sign from a fair sign is at most the squared posterior mean. Hence every fractional packing gives, for $`n\ge m`$,
```math
   \frac{h_n}{n}\le\frac{m-1}{n}\ln2+
      \left(1+\sum_{A:\lambda_A>0}\lambda_A\frac{\rho_A}{1-\rho_A}\right)^{-1}.        \tag{4}
```
In particular overlapping tests can use a site repeatedly provided their total weight there is at most one. Conversely when the binary support at width $`n`$ is subexponential, a prefix of length $`o(n)`$ already supplies disjoint sets with unbounded total $`\rho_A`$. This gives both implications as a purely finite statement. [Disjoint sets and the support equivalence](when-disjoint-repairs-force-slow-growth-of-binary-sums.md#an-equivalence-at-the-original-width)

## A small Mahler measure certified at a single prime

Put $`W=\{1,\ldots,m-1\}`$ and $`m\ge2`$. If $`p>m^{m-1}`$ and $`\varphi(\mathrm{ord}_p x)>m-1`$, then any fractional tests with $`D=\sum_A\lambda_A Q_A>0`$ certify a nontorsion algebraic unit $`\alpha`$ satisfying
```math
  [\mathbb Q(\alpha):\mathbb Q]\le m-1,\qquad
  0<\ln M(\alpha)\le\tfrac12\ln(1+D^{-1}).                             \tag{5}
```
One may use the smaller, directly countable $`D=\sum_A\lambda_A\rho_A/(1-\rho_A)`$ instead. All binary word equalities on this prime window hold at the same $`\alpha`$ and conversely.

Indeed $`D>0`$ implies at least one nonzero signed word vanishes at $`x`$. Collect all such words in the $`m`$ sites, divide out each initial power of $`T`$ and make it monic. Let $`b\le m-1`$ be their maximum degree and $`G`$ their monic rational gcd, integral by monicity. The coefficient columns of all shifts of these polynomials of degree below $`2b`$ span precisely the multiples of $`G`$ in that window. To see this, reduce modulo a degree-$`b`$ input. The other inputs generate the ideal of the image of $`G`$ in the quotient, with multipliers of degree below $`b`$. Adding shifts of the degree-$`b`$ input restores every required multiple. Thus the column rank is $`2b-\deg G`$. Every column has Euclidean norm at most $`\sqrt m`$, so a nonzero minor of this rank has absolute value at most $`m^b<p`$. Rank persists modulo $`p`$. If $`G(x)\ne0`$, the reduced columns are all multiples of $`(T-x)G`$, contradicting this rank. An irreducible factor of $`G`$ reducing to zero at $`x`$ supplies $`\alpha`$. Its constant term is a unit because every trimmed input has constant term $`\pm1`$. A cyclotomic factor $`\Phi_q`$ of degree at most $`m-1`$ could only give a residue of order dividing $`q`$, contrary to the assumed totient bound. Conversely any signed word vanishing at $`\alpha`$ is divisible by its monic minimal polynomial and vanishes at $`x`$. The same argument applies to words confined to any subset. [Short-cell minor argument](sparse-subsets-in-the-original-prime-cycle-window.md#counting-signed-relations-with-repetitions)

For this unit put $`H=\ln M(\alpha)`$. On the strictly contracting embeddings there is a real linear functional taking $`1`$ to $`u_0=1`$ and $`\alpha^j`$ to $`u_j`$, with $`\sum_{j\ge1}u_j^2=(e^{2H}-1)^{-1}`$. The determinant identity for its controllability Gramian gives this formula in every degree. At each mask the centered signed observable $`S+\sum_{j\in A}u_j(2B_j-1)`$ is determined by its algebraic endpoint. Its correlation with $`S`$ is one. Thus $`Q_A\le\sum_{j\in A}u_j^2`$. The exact partition transfer and a sum against the fractional weights prove (5). The finite power-basis observation in the same calculation has squared tail at most $`(2^{[\mathbb Q(\alpha):\mathbb Q]/m}-1)^{-1}`$. Using it in the identical argument sharpens the degree bound to $`[\mathbb Q(\alpha):\mathbb Q]\le m\log_2(1+D^{-1})`$. [Gramian calculation](how-many-disjoint-sets-can-match-the-first-binary-power.md#a-linear-observation-shared-by-the-matchings)

In particular take any prescribed integer $`m(p)\to\infty`$ satisfying $`m(p)^{m(p)-1}<p`$, and fix $`0<a<1/2`$. A uniform bound on the disjoint repair totals at this width for every sufficiently large prime and every multiplier of order greater than $`p^a`$ is equivalent to Lehmer's conjecture. A Mahler gap gives the bound directly by (5), since $`\varphi(q)\ge\sqrt{q/2}`$. If the gap fails, reductions of fixed small-measure units violate every proposed bound on a positive proportion of primes in every sufficiently large dyadic interval, by the short-prefix equivalence. The missing step is an absolute bound on the total at these high-order multipliers. [Reduction at a prescribed scale](when-disjoint-repairs-force-slow-growth-of-binary-sums.md#a-prescribed-testing-scale-across-primes)

## Using the whole logarithmic window

In the original width $`m=\lceil C\ln p\rceil`$, put $`R=\sum_A\lambda_A\rho_A`$ for any fractional packing. Fix $`0<\theta<1/2`$ and let $`s(\theta)=-\theta\ln\theta-(1-\theta)\ln(1-\theta)+\theta\ln2`$. Outside at most $`X^{2Cs(\theta)+o(1)}`$ primes per dyadic interval $`X<p\le2X`$, the following holds for **every** mark satisfying $`\varphi(\mathrm{ord}_p x)>m-1`$ and every packing there. If $`R>1/\theta`$, (5) holds with $`D=R-1/\theta`$, including the sharper degree bound. This test uses bounded matching fractions at the full width. A nearly uniform endpoint on one large mask contributes at most one unit to $`R`$.

Indeed masks larger than $`\theta m`$ have total weight at most $`1/\theta`$, by summing the site loads. Put $`N=\lceil C\ln(2X)\rceil`$. List all nonzero signed words on $`N`$ positions with at most $`1+\lfloor\theta N\rfloor`$ nonzero terms. There are at most $`\exp(Ns(\theta)+O(\ln(2N)))`$ by the binomial estimate, uniformly when $`2/N\le\theta<1/2`$. Trim and normalize these words as above. List all distinct monic rational irreducible factors and remove the primes dividing the nonzero resultants of pairs of distinct factors. There are at most $`N`$ factors per word. Each factor has Mahler measure at most $`\sqrt N`$ by Parseval and Jensen. The product formula for a resultant and $`|z-w|\le2\max(1,|z|)\max(1,|w|)`$ bound its log absolute value by $`O(N^2+N\ln(2N))`$. Consequently at most $`\exp(2Ns(\theta)+O(\ln(2N)))`$ dyadic primes are removed.

At a remaining prime, a given mark is a root of at most one listed irreducible factor. If the small masks have positive total overlap, at least one signed difference vanishes there. Its marked factor supplies a nontorsion unit, and the binary partitions on **every** retained mask with its distinguished bit agree with the partitions at this one unit. The coordinate weights from the algebraic linear observation bound the sum of the corresponding $`Q_A`$ with their fractional weights. This gives the assertion since $`Q_A\ge\rho_A`$ and the discarded masks contribute at most $`1/\theta`$ to $`R`$.

Choosing $`2Cs(\theta)<1`$ gives the full-width equivalence on density-one primes. A Mahler gap bounds every fractional matching total there. If Lehmer fails, the disjoint packings of any prescribed divergent sublogarithmic prefix already exceed any fixed bound on a positive dyadic proportion, and those same sets lie in the full window. Quantitatively, along dyads with a threshold $`T\to\infty`$, choose $`\theta=2/T`$. Except at $`X^{O_C(\ln(2T)/T)+o(1)}`$ primes, a high-order mark of total $`R\ge T`$ gives a nontorsion unit of logarithmic measure at most $`\tfrac12\ln(1+2/T)`$ and degree at most $`m\log_2(1+2/T)`$. The nonvacuous range has $`T\le m-1`$ because each nonempty mask uses at least one site. Thus even a fixed positive power of $`X`$ distinct witnessing primes per dyad along a subsequence with $`T\to\infty`$ would disprove Lehmer. Existence of such witnesses is open.
