# Three power jumps in one short arithmetic progression

Fix $`C>0`$, write $`n=\lceil C\log p\rceil`$, and let $`S_n(x)`$ consist of the binary sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$. There is an absolute $`c_*>0`$ with the following property. Take $`0<\delta<Cc_*`$, $`0<\eta,\kappa<1`$, with $`\delta+2\eta+3\kappa<1`$. In each dyad $`X<p\le2X`$ the number of pairs $`(p,x)`$ with $`x\ne0`$ violating the following implication is at most

```math
 X^{\delta+2\eta+3\kappa+o(1)}.
```

If $`|S_n(x)|\le p^\delta`$, every arithmetic progression of length at most $`p^\eta`$ meets $`\{\pm x^i:j\le i<j+p^\kappa\}`$ in **at most two distinct residues**, simultaneously for every integer $`j`$. The statement permits repeated powers and every multiplicative order. Two values can always be placed in a progression of length two. More precisely, no three distinct jumps in such a window have a ratio of differences equal modulo $`p`$ to a rational number of numerator and denominator of absolute value at most $`p^\eta`$. Choosing the three exponents $`\delta,\eta,\kappa`$ sufficiently small gives an exceptional count $`O(X^\epsilon)`$ for any prescribed $`\epsilon>0`$.

## Inverting a triple

Let $`w_0,w_1,w_2`$ be distinct nonzero elements of a characteristic-zero field. If $`w_2-w_0=q(w_1-w_0)`$ and $`w_2^{-1}-w_0^{-1}=q(w_1^{-1}-w_0^{-1})`$, dividing the second equality by the first gives $`1/(w_2w_0)=1/(w_1w_0)`$. Thus the two equalities cannot hold together.

For a possible modular triple, subtract the smallest of its three exponents by scaling all three values. Its ratio is unchanged. We obtain three signed monomials $`m_i(T)=s_iT^{b_i}`$, with $`s_i\in\{-1,1\}`$, $`\min_i b_i=0`$ and $`\max_i b_i\le L=\lceil(2X)^\kappa\rceil`$. Write the putative rational ratio as $`a/b`$ in lowest terms. Put $`K=\lceil(2X)^\eta\rceil`$. The differences between distinct progression coordinates give $`0<|a|,|b|\le K`$ and $`a\ne b`$. The congruence is then a root test for

```math
 F(T)=b(m_2(T)-m_0(T))-a(m_1(T)-m_0(T)),
 \qquad \deg F\le L,\qquad \|F\|_1\le4K.
```

Here $`F`$ is nonzero. If the exponents are all equal there are at most two distinct signed values. Otherwise an exponent occurring just once has a nonzero coefficient. Since $`4K<p`$ for large $`X`$, the content is invertible. At a modular root choose a primitive irreducible integer factor $`P`$ vanishing there. For a root $`\alpha`$ of $`P`$, the three $`m_i(\alpha)`$ are distinct: equality would make $`P`$ divide their difference in $`\mathbb Z[T]`$, and the equality would persist at the modular root. In particular a factor $`T`$ cannot supply the marked nonzero root. If $`\alpha^{-1}`$ were a conjugate of $`\alpha`$, evaluation of the same rational identity there would give the forbidden second equality because $`m_i(\alpha^{-1})=m_i(\alpha)^{-1}`$. This excludes all reciprocal factors supplying the triple, including roots of unity.

## Counting prime reductions

Let $`\vartheta>1`$ be the real root of $`z^3-z-1`$. For every eligible factor $`P`$ the number of distinct binary sums at $`\alpha`$ is at least $`\exp(c_*n)`$. For a nonreciprocal algebraic unit use Smyth's lower bound $`M(P)\ge\vartheta`$ and the uniform binary growth theorem, which permits $`c_*=0.44\log\vartheta`$. Submultiplicativity of the support puts every finite-width rate above the limiting rate. If $`\alpha`$ is not an algebraic unit, all $`2^n`$ sums are distinct. A nonzero difference of binary words, after removing its initial power of $`T`$ and normalizing the sign, is monic with constant coefficient $`\pm1`$. [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169) · [Uniform binary growth theorem, Theorem 1](https://arxiv.org/pdf/1810.13363#page=1)

Fix a width on the dyad and choose one binary word for each distinct sum at $`\alpha`$. Draw two such representatives independently and uniformly, with difference $`G`$. The probability of identical representatives is at most $`e^{-c_*n}`$. For each prime and eligible root $`x`$ of $`P`$ with $`|S_n(x)|\le p^\delta`$, Cauchy–Schwarz gives a modular collision probability at least $`p^{-\delta}`$. Thus the probability of a collision between distinct representatives is $`\gg X^{-\delta}`$.

For distinct representatives the integer $`\mathrm{Res}(P,G)`$ is nonzero. At any prime where $`P,G`$ have $`r`$ distinct common residue roots, its absolute value is divisible by $`p^r`$. Indeed evaluation at these roots gives $`r`$ independent left null vectors of the Sylvester matrix modulo $`p`$ by the Vandermonde determinant, and its integer Smith form gives the divisibility. Constant nonzero differences give no common roots. The root-product formula bounds the log absolute resultant by $`(\deg P)\log n+(n-1)\log M(P)`$, with the leading coefficient included in the Mahler measure. Average over the representatives and sum over eligible factors. The degrees sum to at most $`L`$ and their log measures to at most $`\log(4K)`$ by multiplicativity and the coefficient one-norm bound. Hence a fixed $`F`$ accounts for at most

```math
 O\!\left(X^\delta\frac{L\log n+n\log(4K)}{\log X}\right)
```

failing pairs at this width. The dyad has $`O_C(1)`$ widths. Choosing the two free exponents, three signs, and numerator and denominator gives $`O(L^2 K^2)`$ test polynomials, proving the count. The argument only uses the modular support bound at the original logarithmic width. The much longer window concerns the locations of individual jumps. [Conductance and the entire binary support](how-many-power-jumps-can-stay-inside-a-small-set.md#the-whole-digit-sumset-from-one-cut)
