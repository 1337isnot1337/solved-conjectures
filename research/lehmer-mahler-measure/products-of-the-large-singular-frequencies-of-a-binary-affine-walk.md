# Products of the large singular frequencies of a binary affine walk

Fix an odd prime $`p`$, a multiplier $`x\in\mathbb F_p^\times`$ and a time $`t\ge1`$. The forward walk chooses equally between $`u\mapsto xu`$ and $`u\mapsto xu+1`$. Let $`Y`$ count the distinct sums of binary digits on $`1,x,\ldots,x^{t-1}`$, and let $`b`$ be the maximum number of these sites on which all binary sums are distinct. With $`e_p(z)=\exp(2\pi i z/p)`$, the nonconstant frequencies at the square-root threshold form the set

```math
 s(h)=2^{-t}\prod_{i=0}^{t-1}|1+e_p(hx^i)|,\qquad
 T=\{h\in\mathbb F_p^\times:s(h)\ge 2^{-t/2}\}.
```

For every fixed $`0<\delta<1`$ there are positive $`c_\delta,C_\delta`$ such that, at every sufficiently large prime, **every** center $`a\in\mathbb F_p`$, nonempty $`A\subseteq(T-a)\setminus\{0\}`$ and set $`B\subseteq\mathbb F_p^\times`$ of size at least $`p^\delta`$ satisfy

```math
                        |AB|\ge C_\delta^{-1}e^{c_\delta b}|A|.        \tag{1}
```

When $`|A|\ge p^\delta`$ its multiplicative energy, the number of ordered quadruples in $`A`$ with equal pair products, satisfies $`E_\times(A)\le C_\delta e^{-c_\delta b}|A|^3`$, after adjusting the constants. At $`t\asymp\ln p`$ and $`t\le\mathop{\mathrm{ord}}_p(x)`$, one has $`b\gg t(\ln\ln t/\ln t)^3`$ with the width constants fixed. [Every-prime rank bound](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

If one nonzero element is missing from $`(T-a)(T-d)`$ for any pair of centers, then, at the same prime and multiplier,

```math
               Y\ge\left(\frac{2p}{p-1}\,2^{-t}+\sqrt{\frac{2\sqrt p+2}{p-1}}\right)^{-1}.
                                                                        \tag{2}
```

This gives $`Y\gg\min(p^{1/4},2^t)`$. In particular, when $`t\le(\log_2 p)/4`$, a missing product forces a fixed positive fraction of all $`2^t`$ binary values. Thus a sequence with $`t\asymp\ln p`$ and $`\ln Y=o(t)`$ would represent **every** nonzero residue by products from **every** such pair of translates.

## Two harmonics detect the threshold

Put $`S(h)=t^{-1}\sum_{i<t}\cos(2\pi h x^i/p)`$ and $`d_0=1-\ln2`$. For $`-1<u\le1`$, the identity $`u-\ln(1+u)=u^2\int_0^1v/(1+uv)\,dv`$ gives $`\ln(1+u)\le u-d_0u^2`$. At $`h\in T`$ the product of the factors $`1+\cos(2\pi h x^i/p)`$ is at least one. Summing the logarithmic inequality gives $`S(h)\ge d_0(1+S(2h))/2`$ by the double-angle identity. Thus $`S(h)\ge z`$ or $`-S(2h)\ge z`$, where $`z=d_0/(2+d_0)>0`$.

For a probability law $`\nu`$ on the field put $`\beta=\max_{k\ne0}|\mathbb E_\nu e_p(kh)|`$. For an absolute $`c>0`$ we claim

```math
                \nu(T)\le4\exp[-c\min(b,\ln(1/\beta))],                \tag{3}
```

with $`\ln(1/0)=+\infty`$. Condition on either of the two events above having positive mass. Translate a maximum dissociated index set by each integer from $`1-t`$ through $`t-1`$ and intersect with $`[0,t)`$. Each resulting list is dissociated since an index shift rescales all powers, and each position occurs $`b`$ times. On one such list $`I`$, the conditional mean of the sum of the signed cosines is at least $`ztb/(2t-1)\ge zb/2`$. Denote these functions by $`c_i(h)=\pm\cos(2\pi k h x^i/p)`$, with the fixed sign and $`k=1`$ or $`2`$ of the event.

For $`0\le v\le z/4`$ put $`R(h)=\prod_{i\in I}(1+vc_i(h))`$. Its constant Fourier coefficient is one by dissociation, and its Fourier coefficient absolute sum is at most $`(1+v)^b`$. Hence $`\mathbb E_\nu R\le1+\beta e^{vb}`$. On the conditional law, $`\mathbb E\ln R\ge vzb/2-v^2b\ge vzb/4`$ by $`\ln(1+u)\ge u-u^2`$ for $`|u|\le1/2`$. Choose $`v=\min(z/4,\ln(1/\beta)/(2b))`$. Jensen bounds the probability of the event by $`2e^{-vzb/4}`$. Adding the two bounds proves (3). The global estimate uses the uniform frequency law. Formula (3) allows the sampling law to depend on the frequency set. [Global singular-value estimate](how-many-singular-values-of-the-forward-affine-walk-can-be-large.md)

## Expansion of every subset

Write $`K=|AB|/|A|`$ and $`m=\lceil2/\delta\rceil`$. Multiplicative Plünnecke gives a nonempty $`X\subseteq A`$ such that $`P=XB^m`$ satisfies $`|P|\le K^m|X|`$, where $`B^m`$ is the set of all $`m`$-fold products. Sample independently $`v_0`$ uniformly in $`P`$ and $`v_1,\ldots,v_m`$ uniformly in $`B`$. The law of $`a+v_0/(v_1\cdots v_m)`$ gives $`a+X\subseteq T`$ mass **exactly** $`|X|/|P|`$. For every choice of denominators the required numerators form a multiplicative translate of $`X`$ contained in $`P`$. Each of $`P,B^{-1}`$ has size at least $`p^\delta`$ and the product of all sample-set sizes exceeds $`p^{1+\delta/2}`$. Bourgain's multilinear exponential-sum theorem, applied with parameter $`\delta/2`$, gives $`\beta\le p^{-c'_\delta}`$ for this law because translation changes only phases. Since $`2^b\le p`$, (3) implies $`K^m\ge |P|/|X|\ge e^{c''_\delta b}/4`$. This proves (1). [Plünnecke's inequality, Theorem 1.1](https://arxiv.org/pdf/0810.1488#page=1) · [Bourgain's prime-field estimate, Theorem A](https://www.ias.edu/sites/default/files/math/avi/Bourgain_expon2.pdf#page=1)

Above the square-root scale a two-set estimate suffices. Take $`P=AB`$ and sample $`a+v_0/v_1`$ with $`v_0\in P`$, $`v_1\in B`$. Cauchy–Schwarz and additive orthogonality give $`\beta\le\sqrt{p/(|P||B|)}\le\sqrt p/|B|`$. Thus for every $`|B|\ge\sqrt p`$ the expansion factor is at least $`\tfrac14\exp[c\min(b,\ln(|B|/\sqrt p))]`$. For the energy estimate write $`E_\times(A)=|A|^3/L`$. Polynomial Balog–Szemerédi–Gowers gives a subset $`A'`$ of size at least $`|A|/(2L)^D`$ with $`|A'A'|/|A'|\le(2L)^D`$ for an absolute $`D`$. If $`(2L)^D>p^{\delta/2}`$ then $`\ln(2L)\gg_\delta b`$. Otherwise $`|A'|\ge p^{\delta/2}`$ and (1) applied with $`A=B=A'`$ gives the same conclusion up to an additive constant, proving the energy bound. [Polynomial Balog–Szemerédi–Gowers, Theorem 1.6](https://arxiv.org/pdf/math/0701585#page=2)

## Products with two prescribed centers

Let $`F(h)=s(h)^2`$ and $`J=p^{-1}\sum_hF(h)`$. The Fourier coefficients of $`F`$ are the probabilities of the differences of two independent fair binary sums. They are nonnegative, sum to one, and their coefficient at zero is $`J\ge1/Y`$ by Cauchy–Schwarz. Fix centers $`a,d`$ and $`w\ne0`$. Fourier expansion gives

```math
 \left|\sum_{h\ne a}F(h)F\!\left(d+\frac{w}{h-a}\right)-(p-1)J^2\right|
       \le 2\sqrt p.                                                     \tag{4}
```

Indeed the two constant coefficients give the displayed main term. After substituting $`u=h-a`$, any other coefficient pair costs at most $`2\sqrt p`$ by the Kloosterman bound for $`\sum_{u\ne0}e_p(ku+\ell w/u)`$. When just one index is nonzero the sum is $`-1`$. Summing against the nonnegative weights gives (4). [Weil's bound for Kloosterman sums](https://doi.org/10.1073/pnas.34.5.204)

There are at most two inputs for which either argument of $`F`$ is zero. At every other input outside the simultaneous tail the product is at most $`2^{-t}(F(h)+F(d+w/(h-a)))`$. The two arguments run without repetition, so the total of these discarded weights is at most $`2p\,2^{-t}J`$. Consequently the number of ordered pairs $`(h,h')\in T^2`$ with $`(h-a)(h'-d)=w`$ is at least $`(p-1)J^2-2\sqrt p-2p\,2^{-t}J-2`$. If this count vanishes, solving the quadratic inequality gives $`J\le(2p/(p-1))2^{-t}+\sqrt{(2\sqrt p+2)/(p-1)}`$, proving (2). It uses the forward walk's singular values at the stated cutoff. Earlier product and ratio estimates for small Laplacian eigenvalues use powers of the lazy-walk heat. [Small-mode product and ratio estimates](multiplicative-windows-and-products-of-small-prime-cycle-frequencies.md#which-residues-can-two-small-modes-represent)

For $`t\asymp\ln p`$, proving at each eligible mark that either $`|T|/p\le e^{-ct}`$ or a pinned product misses a nonzero value would yield exponential binary growth, by $`J\le |T|/p+2^{-t}+1/p`$ and (2). The expansion estimate alone allows a tail of density $`e^{-o(t)}`$ when $`b=o(t)`$. Taking $`B=\mathbb F_p^\times`$ in (1) bounds that density by $`C_\delta e^{-c_\delta b}`$.
