# An exponential lower bound for subset sums of distinct roots of unity

Take $`c=1/5`$. For every finite set $`A`$ of distinct complex roots of unity and independent fair bits $`\varepsilon_a`$, the Shannon entropy in nats satisfies

```math
 H\left(\sum_{a\in A}\varepsilon_a a\right)\ge c|A|.                     \tag{1}
```

Consequently $`A`$ has at least $`\exp(c|A|)`$ different subset sums. Its elements can have arbitrary orders and can include whole vanishing polygons. There is also a subset of at least $`\lceil |A|/20\rceil`$ elements whose binary subset sums are all distinct.

The proportional extraction conclusion also appears in the Erdős project’s L21 theorem. Conditioning on the bits outside the extracted set gives (1) for some positive constant. Ramsey and Graham studied this question under the name of planar Sidonicity. The proof below gives a direct estimate of the entropy lost at each prime and applies it to the finite-field collision problem. [Prior proportional-dissociation result](https://erdosproblems.ai/wiki/theory/integer_sequences/L21_roots_of_unity_proportional_dissociation) and [Ramsey and Graham](https://doi.org/10.2140/pjm.2006.225.325)

## The entropy lost on adjoining one prime

Write $`\mu_m`$ for the group of complex $`m`$th roots of unity, $`B_m=\sum_{a\in\mu_m}\varepsilon_a a`$ and $`H_m=H(B_m)`$. Let $`q`$ be a prime and $`u=\prod_{\ell<q,\ \ell\ {\rm prime}}\ell`$. Put $`d=\varphi(u)`$. For independent copies $`X_1,\ldots,X_q`$ of $`B_u`$, the distribution of $`B_{uq}`$ is that of $`\sum_{j=1}^q X_j\zeta_q^j`$, where $`\zeta_q`$ is primitive. The sole relation over $`\mathbb Q(\zeta_u)`$ among the $`q`$ phases is their full sum, since the cyclotomic extension has degree $`q-1`$. Thus the observation is equivalent to the list $`Y=(X_j-X_q)_{1\le j<q}`$, and

```math
                  H_{uq}=q H_u-H(X_q\mid Y).                              \tag{2}
```

Use the real vector space $`V=\mathbb Q(\zeta_u)\otimes_{\mathbb Q}\mathbb R`$ in its conjugate-symmetric embedding coordinates. Give it the inner product $`d^{-1}\sum_\sigma v_\sigma\overline{w_\sigma}`$, which is real on this space. Its dimension is $`d`$ and every root of unity is a unit vector. Orthogonality of the distinct frequency rows indexed by $`(\mathbb Z/u\mathbb Z)^\times`$ gives

```math
  \sum_{a\in\mu_u}\langle a,v\rangle^2=(u/d)\|v\|^2,\qquad
  {\rm Cov}(B_u)=\frac{u}{4d}I .                                          \tag{3}
```

For the first identity take the squared moduli of the $`u`$ Fourier coefficients of the sequence equal to $`v_\sigma`$ on the primitive frequencies and zero elsewhere. The second identity uses independence and the variance $`1/4`$ of each bit.

Take an ordered integral basis $`b_1,\ldots,b_d`$ of $`\mathbb Z[\zeta_u]`$. Let $`e_i`$ be its Gram–Schmidt unit directions and $`L_i>0`$ its undivided Gram–Schmidt lengths. Write $`X_q=\sum k_i b_i`$. Given $`Y`$, the average $`\bar X=q^{-1}\sum_jX_j`$ differs from $`X_q`$ by a known vector. Given also $`k_j`$ for $`j>i`$, the coordinate $`\langle\bar X,e_i\rangle`$ is a known translate of $`L_i k_i`$. Its expected conditional variance is at most its unconditional variance $`u/(4dq)`$ by (3).

Adding independent uniform noise on $`[-L_i/2,L_i/2]`$ turns this lattice coordinate into a real variable whose conditional differential entropy is $`H(k_i\mid Y,k_{>i})+\ln L_i`$. The Gaussian maximum-entropy bound at a given variance and Jensen's inequality therefore imply

```math
 H(X_q\mid Y)
 \le \frac12\sum_{i=1}^d
       \ln\left(2\pi e\left(\frac1{12}+\frac{u}{4dqL_i^2}\right)\right). \tag{4}
```

This uses the chain rule in reverse basis order. All entropy comparisons take place in real dimension $`d`$.

## The lengths in a cyclotomic basis

Use the basis of products of $`1,\zeta_\ell,\ldots,\zeta_\ell^{\ell-2}`$ over primes $`\ell\mid u`$, in lexicographic order. These products span $`\mathbb Z[\zeta_u]`$ by reduction with the prime cyclotomic equations and give $`d`$ elements. The Gram matrix is a tensor product because the embeddings run through the product of the local Galois groups. The prime Gram matrix has diagonal $`1`$ and off-diagonal $`-1/(\ell-1)`$. Successive principal determinant ratios show that its squared Gram–Schmidt lengths are

```math
       \frac{\ell}{\ell-1}\frac{k}{k+1},
                 \qquad k=\ell-1,\ldots,1.                                \tag{5}
```

The triangular factors of the tensor Gram matrix are tensor products of the prime triangular factors. Thus a uniformly chosen $`i`$ gives $`L_i^2`$ distributed as the product of the local values in (5), with independent $`k_\ell`$ uniform on $`1,\ldots,\ell-1`$. Set $`W_i=\ln(u/(dqL_i^2))`$. The constants cancel since $`u/d=\prod_{\ell\mid u}\ell/(\ell-1)`$, giving

```math
 W_i=\sum_{\ell\lt q}\ln(1+1/k_\ell)-\ln q,\qquad
 \mathbb E_i W_i=\sum_{\ell\lt q}\frac{\ln\ell}{\ell-1}-\ln q=O(1),       \tag{6}
```

where sums over $`\ell`$ are over primes. The expectation telescopes in $`k_\ell`$, and its last bound is Mertens' first theorem. The independent summands have variances at most $`(\ell-1)^{-1}\sum_{k\ge1} k^{-2}`$. Hence $`{\rm Var}_i(W_i)=O(1+\ln\ln q)`$. Equations (4) and (6), with $`\mathbb E (W_i)_+\le|\mathbb EW_i|+\sqrt{{\rm Var}(W_i)}`$, give

```math
                H(X_q\mid Y)\ll d\sqrt{1+\ln\ln q}.                      \tag{7}
```

All constants are absolute. [Mertens’ prime-sum and product estimates](https://math.mit.edu/classes/18.785/2016fa/ProblemSet9.pdf#page=2)

## A positive lower bound per root

There is a useful lower bound before summing (7). For any $`u`$ above, project the Bernoulli sum onto the character torus of its rank-$`d`$ lattice. At a character $`x`$ write $`f_a(x)=|\cos(\pi\langle x,a\rangle)|`$, using the natural torus pairing modulo one inside the absolute cosine. By Fourier inversion the largest atom is at most the Haar integral of $`\prod_{a\in\mu_u}f_a`$. Take all $`u`$ multiplicative translates of the integral basis of $`d`$ roots used above. Every root occurs exactly $`d`$ times. Applying Hölder to these $`u`$ products gives

```math
 \max_b \Pr(B_u=b)
  \le \left(\int_0^1 |\cos(\pi t)|^{u/d}\,dt\right)^d
  \le \left(C\sqrt{d/u}\right)^d .                                        \tag{8}
```

Indeed the translated bases still give independent Haar coordinates. To obtain the exponent $`u/d`$, write the original product as the product over translates of the $`1/d`$ powers of the basis products and use Hölder with exponent $`u`$. The scalar integral bound follows by comparison with a Gaussian near the maxima of the absolute cosine.

Now fix a large cutoff $`Q`$ and put $`v=\prod_{\ell\le Q}\ell`$. Shannon entropy dominates the negative logarithm of the largest atom. Since $`\varphi(v)/v\asymp1/\ln Q`$, (8) gives

```math
                   \frac{H_v}{v}\gg\frac{\ln\ln Q}{\ln Q}.               \tag{9}
```

At each later prime $`q`$, (2) and (7) bound the loss in entropy per root by $`C(\varphi(u)/u)\sqrt{1+\ln\ln q}/q`$ with $`u`$ the product of the primes below $`q`$. Their total contribution is bounded by

```math
 \sum_{\substack{q>Q\\q\ {\rm prime}}}
        O\left(\frac{\sqrt{1+\ln\ln q}}{q\ln q}\right)
         \ll\frac{\sqrt{1+\ln\ln Q}}{\ln Q}.                              \tag{10}
```

For example, apply $`\pi(t)\ll t/\ln t`$ on the intervals $`[2^jQ,2^{j+1}Q]`$ and sum. Choose $`Q`$ once so that (10) is less than half the lower bound (9). Equations (2), (9) and (10) give an absolute $`c>0`$ such that $`H_m/m\ge c`$ for every primorial $`m`$ containing this prefix.

Every squarefree $`r`$ divides one of these primorials. Partitioning the larger group into cosets of $`\mu_r`$ gives $`H_m\le(m/r)H_r`$ by entropy subadditivity. For a general $`m`$, let $`r`$ be its radical and $`b=m/r`$. Since $`[\mathbb Q(\zeta_m):\mathbb Q(\zeta_r)]=b`$, the first $`b`$ powers of $`\zeta_m`$ are independent over $`\mathbb Q(\zeta_r)`$. The $`b`$ coset outputs hence determine each other’s separate values from their joint sum, so $`H_m=b H_r`$. This proves $`H_m\ge cm`$ for all $`m`$.

For any $`A\subseteq\mu_m`$ let $`F(A)`$ denote the entropy in (1). Adding independent noise decreases the mutual information between a new bit and the sum observing it. Thus $`F`$ is submodular, with $`F(\varnothing)=0`$. Apply fractional subadditivity to all $`m`$ rotations of $`A`$, which cover each root $`|A|`$ times and all have the same entropy. Explicitly, expand each $`F`$ in successive increments in a common ordering of the roots. Each increment is at least its value with all earlier roots present, by submodularity. Summing gives $`mF(A)\ge|A|F(\mu_m)`$, proving (1). [Madiman, *On the Entropy of Sums*](https://doi.org/10.1109/ITW.2008.4578674)

To get a subset with all binary sums distinct, keep the lexicographically first bit word for each value of the sum on $`A`$. If these representatives realize every binary pattern on a set of sites $`T`$, then all subset sums on $`T`$ are distinct. Otherwise replace the later of two colliding patterns by the earlier in a representative exhibiting the later pattern, keeping all outside bits fixed. This contradicts the choice of representative. By the Sauer–Shelah lemma, a family with no shattered $`k`$-set has size at most $`\sum_{j<k}{|A|\choose j}`$. The family has size at least $`\exp(c|A|)`$ by (1). Take $`k=\lceil |A|/20\rceil`$ for nonempty $`A`$. The binomial sum is at most $`\exp(|A|h_2(1/20))`$, where the binary entropy in nats satisfies $`h_2(1/20)=\ln20-(19/20)\ln19<1/5`$. This follows by weighting each coefficient with the corresponding Bernoulli $`1/20`$ probability. The explicit value $`c=1/5`$ established below therefore forces a shattered set of at least $`k`$ sites, including for bounded $`|A|`$.

Conditioning on the bits outside this shattered set shows that every individual value of the sum has probability at most $`2^{-\gamma|A|}`$. The remaining bits are independent and give equiprobable distinct outputs.

The best support exponent over arbitrary nonempty root sets also has a simple description. Write $`K(A)`$ for the number of subset sums. If an endpoint of $`\mu_m`$ is chosen uniformly, its lexicographically first representative restricts on every mask to a lexicographically first representative of its restricted sum, by the same replacement argument. Apply the coordinate entropy covering inequality to these representative bits on all rotations of $`A`$. It gives $`|A|\ln K(\mu_m)\le m\ln K(A)`$. Cosets give $`K(\mu_m)\le K(\mu_r)^{m/r}`$ for $`r\mid m`$, with equality for $`r`$ the radical by the field independence above. Consequently the infimum of $`\ln K(A)/|A|`$ over all such sets equals the decreasing limit of $`\ln K(\mu_m)/m`$ along primorials. Formula (1) proves that this limit is positive.

## An explicit exponent for fair binary digits

Write $`r(q)=\prod_{\ell<q}(1-1/\ell)`$ over primes and $`w_q=r(q)/q`$. For a primorial ending just before $`q`$, set $`\mu(q)=\mathbb E_i W_i`$ and $`V(q)={\rm Var}_i(W_i)`$ as in (6). Introduce $`f(w)=\tfrac12\ln((\pi e/6)(1+3e^w))`$. Since $`0\le f''\le1/8`$, Taylor's formula in (4) bounds the loss per site at the prime $`q`$ by

```math
                      w_q\left(f(\mu(q))+V(q)/16\right).                 \tag{12}
```

Start from $`u=30`$ and sum (12) over primes $`7\le q\le317`$. For the initial entropy, express the six roots in the basis $`1,\zeta_3`$ and count their 64 binary words. They give 19 distinct endpoints with integer multiplicities $`m(x)`$. For five ordered choices $`x_1,\ldots,x_5`$ of these endpoints, the observation in (2) determines all five differences from $`x_1`$. Its fiber in the original 30-bit cube has size

```math
             T(x)=\sum_{z\,:\,m(z)>0}\prod_{j=1}^5m(z+x_j-x_1).
```

Use $`m(z)=0`$ outside the 19 endpoints. The entropy is $`30\ln 2-\mathbb E\ln T(x)`$, with each ordered choice having probability $`2^{-30}\prod_jm(x_j)`$. Permuting the five entries preserves the fiber size, so only $`{23\choose5}=33649`$ multisets need evaluation. For the finite prime sum the variance is obtained by adding the variances of $`\ln(1+1/k_\ell)`$ from (6).

For the analytic tail let $`r_0=\prod_{\ell\le317}(1-1/\ell)`$ and let $`V_0`$ be the variance sum through 317, immediately before the next prime. Rosser and Schoenfeld give $`\mu(q)<-\gamma+1/(2\ln q)`$ for $`q\ge319`$ by their equations (2.8) and (3.22). Indeed their constant in (3.22) is $`-\gamma-\sum_\ell\ln\ell/(\ell(\ell-1))`$, and adding back the terms through $`q`$ gives the bound. In particular $`e^{\mu(q)}<5/8`$ for every remaining prime. [Rosser and Schoenfeld, *Approximate formulas for some functions of prime numbers*, Theorem 6](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=7)

The variance increase from a prime $`\ell`$ is at most $`1/(\ell-1)`$. For this use $`\ln^2(1+1/k)\le\int_k^{k+1}t^{-2}\,dt`$ by Cauchy–Schwarz, and sum over $`k`$. The weights telescope because $`r(q)-w_q`$ is the rank fraction immediately after $`q`$. Its limit along primes is zero. Hence $`\sum_{q>317}w_q=r_0`$, and

```math
 \sum_{q>317}w_qV(q)
 \le r_0 V_0+\sum_{\ell>317}\frac{r(\ell)(1-1/\ell)}{\ell-1}
 = r_0(V_0+1).                                                            \tag{13}
```

Thus the tail costs at most $`r_0(f(\ln(5/8))+(V_0+1)/16)`$. The initial entropy per site exceeds $`0.4109`$, the normalized loss bound through 317 is below $`0.128`$, and the tail is below $`0.078`$. Their difference exceeds $`1/5`$. The finite verifier counts the fibers with integers, encloses each integer logarithm between rational endpoints, and sums the bounds using rational arithmetic. Applying the coset and submodularity arguments above now gives (1) with $`c=1/5`$ for arbitrary finite root sets. [Verify the numerical bounds](verify_cyclotomic_entropy_constant.py)

## Application to the prime-field collision theorem

At every prime and for every list where the short-collision theorem (6) applies, take any $`t\le s`$ distinct residues. Their fair binary output has the same equality partition as the vector of independent cyclotomic coset outputs. Entropies therefore add across cosets. Formula (1) gives entropy at least $`t/5`$ and at least $`\exp(t/5)`$ different binary sums, uniformly over the coset sizes and $`p-1`$.

There is also a restriction on the size $`N`$ of the entire list of distinct eligible residues, even when $`N>s`$. In each occupied coset take a subset with all its formal binary sums distinct, retaining at least a proportion $`1/20`$. For $`h=\lfloor s/2\rfloor\ge1`$, all sums of at most $`h`$ distinct retained marks are distinct in the prime field: a collision has at most $`2h`$ terms and vanishes formally in every coset by the classification, so that the two input subsets coincide. In particular

```math
             \sum_{j=0}^{h}{\lceil N/20\rceil\choose j}\le p,
      \qquad N\le20\left(h-1+(h!\,p)^{1/h}\right).             \tag{11}
```

Here binomial coefficients vanish for $`j>\lceil N/20\rceil`$. The packing prefactor 20 is independent of the factorization of $`p-1`$. In the available degree and prime ranges the cutoff $`s`$ still allows more than logarithmically many individually slow marks. Separately, any $`t`$ distinct powers in a single multiplicative cycle in a prime field have $`t`$ distinct characteristic-zero roots of unity as their lifts of the same order. Equation (1) always gives exponential growth for those lifts. The reduction map can identify their subset sums, so the result for complex roots alone supplies no lower bound of this strength for all prime-field power lists. [Short-collision theorem and degree range](which-short-subset-sum-collisions-among-slow-multipliers-come-from-roots-of-unity.md)
