# Which short subset-sum collisions among slow multipliers come from roots of unity

Let $`s\ge2`$ be an integer and $`M_s=\prod_{\ell\le s,\ \ell\ {\rm prime}}\ell`$. For every $`\eta>0`$ there is a constant $`c_\eta>0`$ with the following property. If nonzero algebraic numbers $`z_1,\ldots,z_s`$ satisfy

```math
 \sum_{i=1}^s z_i=0,\qquad
 \max_i h(z_i)\le c_\eta s^{-2-\eta},                                    \tag{1}
```

where $`h`$ is absolute logarithmic Weil height, the indices admit a partition into zero sums such that every ratio within each block is an $`M_s`$th root of unity. Signs can be incorporated into the terms, and repetitions count towards $`s`$. The constants are independent of the number field and the degrees.

For slow multipliers in a prime field this gives an exact description of simultaneous subset-sum collisions. For instance, write $`n=\lfloor\log_2p\rfloor`$ and $`D=\lfloor(\ln X)^{2/3}\rfloor`$ on $`X<p\le2X`$. Fix $`0<\delta<1/2`$. Consider residues of order greater than $`(\log_2p)^2`$ with at most $`p^\delta`$ binary sums of the first $`n`$ powers and whose assigned algebraic degree lies in $`[D/2,D]`$. For every fixed $`0<\epsilon<1/3`$, outside a density-zero set of primes, the description applies simultaneously to **every** selection of at most $`s=\lfloor(\ln X)^{1/3-\epsilon}\rfloor`$ such residues. Group the selected residues into cosets of the $`M_s`$th roots of unity in the prime field. The number of distinct subset sums factors exactly over the occupied cosets. Within each coset, all equalities can be computed in a characteristic-zero cyclotomic field.

## A small-height relation in characteristic zero

For an embedding $`\sigma`$ put $`v_\sigma(a)=\sigma(a)/|\sigma(a)|`$. Average over all embeddings of any common number field. For every $`0<\kappa<1/2`$ and every nontorsion $`a`$ with $`h(a)\le2H`$ and $`0<H\le1/4`$,

```math
 \left|\mathbb E_\sigma v_\sigma(a)\right|
     \le C_\kappa H^{1/2-\kappa}.                                         \tag{2}
```

In dimension one the generalized degree is $`d=[\mathbb Q(a):\mathbb Q]`$ because $`[\mathbb Q(a):\mathbb Q(a^k)]\le |k|`$ for every nonzero integer $`k`$. Apply quantitative equidistribution to the real and imaginary parts of the phase, which are Lipschitz in logarithmic polar coordinates with smooth circle restrictions and have circle mean zero. The error is $`O(\sqrt{h(a)+\ln(d+1)/d})`$. Dobrowolski's bound gives $`h(a)\gg_\lambda d^{-1-\lambda}`$ for every $`\lambda>0`$ and nontorsion $`a`$. For a nonunit the lower bound follows already from $`d h(a)\ge\ln2`$. Taking $`\lambda`$ sufficiently small in terms of $`\kappa`$ proves (2). Enlarging the field of embeddings preserves every average. [D’Andrea, Narváez-Clauss and Sombra, Theorem 1.2](https://msp.org/ant/2017/11-7/ant-v11-n7-p05-s.pdf#page=5) and [Dobrowolski’s height bound](https://doi.org/10.4064/aa-34-4-391-401)

Partition the original terms by the equivalence relation $`z_i/z_j\in\mu_\infty`$. Choose one original representative $`b_j`$ in each class. The sum of that class is $`b_j Z_j`$, where $`Z_j`$ is a cyclotomic integer. Omit classes with $`Z_j=0`$. For each remaining class choose an expression for $`Z_j`$ as a sum of the least possible number $`n_j`$ of roots of unity. Write $`N=\sum_j n_j\le s`$. The rewritten relation has terms $`a_i`$ of height at most $`H=\max_i h(z_i)`$. Two terms from different classes still have nontorsion ratio.

Suppose $`N>0`$. The terms from a single class contribute $`\mathbb E_\sigma|\sigma(Z_j)|^2`$ to the squared phase sum. For any $`0<\theta<1`$ Loxton’s mean-square estimate bounds this from below by $`c_\theta n_j^{1-\theta}`$. This is the estimate on the conjugate mean proved in section 6, equation (6.1). The absolute value of each cross-class correlation is at most $`C_\kappa H^{1/2-\kappa}`$ by (2), since the ratio has height at most $`2H`$. Thus

```math
 \mathbb E_\sigma\left|\sum_{i=1}^N v_\sigma(a_i)\right|^2
 \ge c_\theta N^{1-\theta}-C_\kappa N^2 H^{1/2-\kappa}.                  \tag{3}
```

Here $`\sum_j n_j^{1-\theta}\ge N^{1-\theta}`$. Minimality of the representations is needed for Loxton’s bound. [Loxton, *On the maximum modulus of cyclotomic integers*, section 6](https://matwbn.icm.edu.pl/ksiazki/aa/aa22/aa2216.pdf#page=13)

For the upper bound let $`u_i=\ln|\sigma(a_i)|`$. The height inequalities for $`a_i`$ and $`a_i^{-1}`$ give $`\mathbb E|u_i|\le2H`$. Where all $`|u_i|\le1`$, the exact zero sum yields

```math
 \left|\sum_i v_\sigma(a_i)\right|^2
 =\left|\sum_i(1-e^{u_i})v_\sigma(a_i)\right|^2
 \le C N\sum_i |u_i|.
```

The complementary event has probability at most $`2NH`$ and the squared sum there is at most $`N^2`$. Therefore the left side of (3) is at most $`C'N^3 H`$. If $`H=0`$ all the original terms are already roots of unity. For $`H>0`$ combining the bounds implies

```math
 c_\theta \le C_\kappa N^{1+\theta}H^{1/2-\kappa}
                       + C' N^{2+\theta}H.                               \tag{4}
```

Choose $`0<\theta<\min(1,\eta/2)`$ and take $`\kappa>0`$ so small that $`(2+\eta)(1/2-\kappa)>1+\theta`$. As $`N\le s`$, (1) contradicts (4) for sufficiently small $`c_\eta`$. Every original class consequently has zero sum. Partition each into minimal nonempty vanishing subsums. After division by a representative, Mann's theorem puts the ratios in each such block in $`\mu_{M_s}`$. [Mann, *On linear relations between roots of unity*](https://doi.org/10.1112/S0025579300005210)

## Transfer all short collisions at once

The transfer works for any finite Galois-stable list of $`L`$ distinct algebraic units of degrees in $`[D/2,D]`$ and log Mahler measures at most $`U`$ for fixed $`U>0`$. Their heights are at most $`2U/D`$ and every complex conjugate has absolute value at most $`e^U`$. Form the product of all nonzero signed sums of length at most $`s`$ from the list, indexing by multisets from its two signed copies. The empty multiset can be omitted. This product is a nonzero rational integer by Galois invariance and integrality, with logarithm of its absolute value at most

```math
 {2L+s\choose s}\ln(s e^U).                                                \tag{5}
```

At every prime $`p>s`$ outside its prime divisors, fix a prime above $`p`$ in a common splitting field containing $`\mu_{M_s}`$. Choose one lift for each residue in the reduced list that lies in $`\mathbb F_p^\times`$. Every signed zero sum of at most $`s`$ of these residues lifts to an exact zero sum of the chosen algebraic numbers, including all signs and repetitions. If $`2U/D\le c_\eta s^{-2-\eta}`$, apply (1) to each relation. Since $`M_s`$ is even, incorporating negative signs preserves membership of ratios in $`\mu_{M_s}`$.

Set $`g=\gcd(p-1,M_s)`$. Fix an anchor $`b`$ in each occupied coset of $`\mu_g(\mathbb F_p)`$. For each residue $`x`$ in that coset let $`\zeta_x`$ be the unique characteristic-zero $`g`$th root of unity reducing to $`x/b`$ at the chosen prime. Such lifting is bijective because $`p\nmid g`$. Every signed relation of length at most $`s`$ is equivalent to the following identities, one for each occupied coset $`C`$:

```math
             \sum_{i:\,x_i\in C} e_i\zeta_{x_i}=0
                \quad\text{in }\mathbb Q(\zeta_g),\qquad e_i\in\{-1,1\}. \tag{6}
```

Indeed, in each minimal characteristic-zero zero block the term ratios before including the signs are $`M_s`$th roots. Reduction on $`\mu_{M_s}`$ is injective since $`p>s`$. Ratios within a block reduce into $`\mathbb F_p^\times`$, hence their orders divide $`g`$. Thus the lifted ratios equal the ratios of the $`\zeta_x`$ for that block. Scaling and summing proves (6), including when several original classes reduce into one coset. The reverse implication follows by reducing (6) and multiplying each equation by its anchor.

For a set $`A`$ of at most $`s`$ such residues, denote by $`\Sigma(A)`$ all its binary subset sums, including zero. For each coset let $`Z_C=\{\zeta_x:x\in A\cap C\}`$. Taking differences of two subset sums cancels the common sites, leaving at most $`s`$ terms. Therefore

```math
             |\Sigma_{\mathbb F_p}(A)|
                = \prod_{C} |\Sigma_{\mathbb Q(\zeta_g)}(Z_C)|.           \tag{7}
```

In particular one representative from each of $`t\le s`$ different cosets has all $`2^t`$ subset sums. For an arbitrary $`t`$ distinct residues the right side is at least $`2^{t\varphi(g)/g}`$. To see this, choose a rational basis of $`\mathbb Q(\zeta_g)`$ from the $`g`$ roots. A uniformly chosen multiplicative translate of that basis retains, in expectation, a proportion $`\varphi(g)/g`$ of each $`Z_C`$, and every retained subset is rationally independent.

The rank bound for arbitrary sets of roots of unity also gives, as $`t\to\infty`$, a lower bound of $`2^{(e^{-\gamma}-o(1))t/\ln\ln t}`$ in (7), uniformly in the conductor. Indeed if the sum of the within-coset ranks is $`r`$, the cyclotomic rank bound on each coset gives $`t\le(e^\gamma+o(1))r\ln\ln r`$. Bounded ranks in individual cosets cause at most $`O(r)`$ terms for any fixed cutoff in this asymptotic argument. Independent subsets of size equal to each rank then give $`2^r`$ distinct sums.

Here are the details of the rank bound. For a finite $`S\subset\mu_g`$, with $`g`$ squarefree as here, and $`0<v<1`$, one has

```math
 \dim_{\mathbb Q}\langle S\rangle\ge
 |S|^v\prod_{\ell\mid g}\min(1,(\ell-1)/\ell^v).
```

To induct on the prime divisors, group the roots by their $`\ell`$th-root coordinate. The rational spans of the largest $`\ell-1`$ fibers form a direct sum because any $`\ell-1`$ of the $`\ell`$ phases are independent over the remaining conductor field. Apply induction within those fibers. On the simplex of decreasing normalized fiber sizes the sum of the first $`\ell-1`$ sizes to the power $`v`$ is concave. Its minimum occurs at a vertex, uniform on an initial segment. Its value there is at least $`\min(1,(\ell-1)/\ell^v)`$. For large rank $`r`$ take $`y=\ln r`$ and $`v=\ln(y-1)/\ln y`$. Factors at primes above $`y`$ are one because $`\ln(t-1)/\ln t`$ increases. The lower-prime product is at least $`\prod_{\ell\le y}(1-1/\ell)`$. Mertens' theorem and $`r^{1/v}=(1+o(1))r`$ give $`|S|\le(e^\gamma+o(1))r\ln\ln r`$.

Applying the entropy bound to the factors in (7) gives at least $`\exp(ct)`$ subset sums for every $`t\le s`$ distinct eligible residues, with an absolute $`c>0`$ independent of the conductor and the coset sizes. [Entropy proof for distinct roots of unity](an-exponential-lower-bound-for-subset-sums-of-distinct-roots-of-unity.md)

## Degree and prime ranges for slow multipliers

For completeness, assign a bounded-measure label on the dyad as follows. Fix one of its at most two widths $`n`$ and put $`B=(2X)^\delta`$. Draw the difference $`F`$ of two independent fair binary words at width $`n`$ conditional on their being different. Write $`c=c_{p,x}=\Pr(F(x)=0)`$ and $`a=a_{p,x}=\max_{P(x)=0}\Pr(P\mid F)`$, taking the maximum over monic rational irreducible factors occurring among the words and zero for an empty list. Nonmonomial factors are unit polynomials since the first and last nonzero coefficients of $`F`$ are signs. Assign each vanishing draw one of its factors through $`x`$ by any fixed rule. Two independent draws both vanish with different assigned factors with probability at least $`c(c-a)`$, by summing the squares of the assignment probabilities. For each pair of draws, let $`V`$ be the monic squarefree part of their product after removal of the initial monomial. Different assigned factors reducing at one common root force $`p\mid\mathrm{disc}(V)`$. The degree of $`V`$ is at most $`2n`$, and $`M(V)\le n`$ by the coefficient Euclidean norm and multiplicativity. Hadamard's bound on the Vandermonde determinant gives $`\ln|\mathrm{disc}(V)|=O(n\ln(2n))`$. Each such prime contributes at most $`2n`$ roots. Averaging therefore gives $`\sum_{X<p\le2X,x\ne0}c(c-a)=O(n^2\ln(2n)/\ln X)`$.

A mark with at most $`p^\delta`$ binary sums has unconditioned collision probability at least $`1/B`$ by Cauchy–Schwarz. The identical-word probability is $`2^{-n}=o(1/B)`$, so $`c\ge1/(2B)`$ for large $`X`$. Outside $`X^{2\delta+o(1)}`$ pairs we have $`a\ge c/2`$. An assigned factor $`P`$ attaining the maximum then has unconditioned native binary collision probability at least $`1/(8B)`$. It is nontorsion at the stated orders since $`\varphi(t)\gg t^{2/3}`$ bounds the conductor of a cyclotomic polynomial of degree below $`n`$ by $`O(n^{3/2})`$. For the totient bound use $`\ell-1\ge\ell^{2/3}`$ at primes $`\ell\ge5`$ and absorb the factors two and three into the constant.

Put $`\Theta(v)=\sum_{j\in\mathbb Z}e^{-v j^2}`$. The reflected Gaussian binary collision bound on a single progression gives native collision probability at most $`(\Theta(M(P)^2)/\Theta(1))^n`$. If $`M(P)\ge\sqrt3`$, then $`\Theta(3)<10/9`$ and $`\Theta(1)>5/3`$ bound it above by $`(2/3)^n=o(1/B)`$ since $`\delta<1/2`$. Hence every assigned factor has $`\ln M(P)<(\ln3)/2<1`$. The height-sensitive polynomial census at cap one gives $`\ln(2L+1)\ll D/\ln(2D)`$ for the list of all nontorsion roots of degree $`D/2\le d\le D`$ with this bound, including all conjugates. At a retained prime the degree window selects marks with a label in this list. The proof of (7) permits every choice from the list. [Native reflected Gaussian bound, equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/2e2b2f7b6115b89260263207564c5e4388ceea84/research/lehmer-mahler-measure/what-one-slow-binary-endpoint-costs-on-every-subset-of-its-sites.md#a-finite-bound-retaining-the-rank-in-each-arithmetic-progression) · [Height-sensitive polynomial census](https://github.com/1337isnot1337/solved-conjectures/blob/b3e0248d9591a89de7f98f73cc4acd76ba0ba5b1/research/lehmer-mahler-measure/counting-polynomials-of-small-log-mahler-measure.md)

Put $`U_\delta=(\ln3)/2`$ and fix an exponent $`0<\rho<1`$. By (5), the number of additional excluded primes on the interval is at most $`{2L+s\choose s}\ln(s e^{U_\delta})/\ln X`$. It is $`O(X^\rho)`$ if $`sD/\ln(2D)\le c_{\delta,\rho}\ln X`$ with the constant sufficiently small and $`s\le D`$. Accordingly it suffices, for each $`\eta>0`$, that

```math
 s\le c_{\delta,\rho,\eta}\min\left(D^{1/(2+\eta)},
                       \frac{\ln X\,\ln(2D)}D\right).                     \tag{8}
```

The stated $`D=\lfloor(\ln X)^{2/3}\rfloor`$ window follows by choosing $`\eta`$ sufficiently small in terms of $`\epsilon`$. Across the full list of degrees up to $`O(\ln X)`$, (5) still permits $`s=c_\delta\ln\ln X`$ after rounding down. In that case retain degrees $`d\ge (U_\delta/c_\eta)s^{2+\eta}`$ so that (1) applies.

There is also an every-prime version for residues already known to lift to a specified degree window. For one tuple, the field it generates has degree at most $`D^s`$. Each archimedean conjugate of its signed sum is bounded by $`s e^U`$. Thus if $`D^s\ln(s e^U)<\ln p`$, no nonzero sum in any tuple can reduce to zero, without an exceptional-prime set. This does not supply a bounded-measure source assignment at a prime where that separate inverse step fails.

These bounds count sums of distinct selected multipliers. The logarithmic census needed for the Mahler gap counts the multipliers themselves, using the sums of successive powers of each one. Formula (7) gives an exact additive law among the marks in the stated ranges. The number of occupied cosets, and the total number of slow marks across degrees, remain uncontrolled at the required logarithmic scale.
