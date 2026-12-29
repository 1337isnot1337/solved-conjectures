# Ordinary sums of a fixed number of powers at a slow multiplier

Let $`S_n(x)`$ consist of the binary sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$. Fix $`C>0`$, $`0<\delta<\min(1,C\log2)`$, an integer $`h\ge2`$, and $`\kappa>0`$. Write $`n=\lceil C\log p\rceil`$. Consider the marks $`x\in\mathbb F_p^\times`$ with $`|S_n(x)|\le p^\delta`$ and $`\mathop{\mathrm{ord}}_p(x)\ge n g(n)`$, where $`g(n)\to\infty`$ is arbitrary. For $`K\ge1`$ put

```math
 A_{K,h}(x)=\left\{\sum_{i=1}^h x^{a_i}:0\le a_1\le\cdots\le a_h\lt K\right\},
 \qquad T_{K,h}=\binom{K+h-1}{h}.
```

On $`X<p\le2X`$, outside $`X^{\delta+(h+1)\kappa+o(1)}`$ prime–multiplier pairs, **the same mark satisfies**

```math
 |A_{K,h}(x)|\ge (1-O_{C,h}(1/\log X))T_{K,h}
 \qquad ((\log X)^4\le K\le X^\kappa).                                 \tag{1}
```

The estimate is simultaneous in the integer $`K`$ with fixed parameters as $`X\to\infty`$. If $`\delta+(h+1)\kappa<1`$, it holds for every such mark at a density-one set of primes. At most $`O_{C,h}(T_{K,h}/\log X)`$ exponent multisets then have a second representation by an $`h`$-multiset. Indeed, a value with $`j\ge2`$ representations contributes $`j-1\ge j/2`$ to the deficit $`T_{K,h}-|A_{K,h}(x)|`$. At $`K=\lfloor X^\kappa\rfloor`$ this gives $`(1-o(1))X^{h\kappa}/h!`$ distinct sums of exactly $`h`$ ordinary powers.

## Unique representations at an algebraic unit

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ with conjugates $`\alpha_i`$. Put $`H=\sum_i\log\max(1,|\alpha_i|)>0`$ and $`G=d\log(2h)/H`$. Consider a vanishing sum of at most $`2h`$ signed powers, counting repetitions. A gap between successive occupied exponents $`a<b`$ with $`b-a>G`$ splits it into two vanishing sums. Divide the upper part by $`\alpha^b`$ to obtain an algebraic integer $`V`$. At a conjugate of modulus at most one its absolute value is at most $`2h`$. At an expanding conjugate the equality with the negative lower part gives the bound $`2h|\alpha_i|^{a-b}`$. Hence

```math
                         |N(V)|\le (2h)^d e^{-(b-a)H}<1.
```

Thus $`V=0`$. Keep all occurrences at coincident exponents even when their coefficients cancel. Split at every gap exceeding $`G`$. Each resulting group has diameter at most $`(2h-1)G`$.

Choose $`h`$ distinct exponents in $`[0,K)`$ whose pairwise distances exceed $`2hG`$. In an equality with any $`h`$-multiset, each of those $`h`$ positive terms lies in a different group. Each group needs a negative term to vanish, and exactly $`h`$ negative terms are available. Each positive power therefore equals its unique negative counterpart. Since $`\alpha`$ is nontorsion, the exponents agree. At least $`T_{K,h}-O_h((1+G)K^{h-1})`$ multisets have this uniqueness property. To count the exclusions, choose a pair of positions in the list, its first exponent, a second within $`2hG`$, and the other $`h-2`$ exponents.

Here $`G\ll_h d^3`$ suffices uniformly. Put $`R=\max_i|\alpha_i|`$. If $`R\le1`$, the monic polynomials on the conjugate powers $`\alpha_i^j`$ have bounded integer coefficients. Their finite set of roots contains every $`\alpha^j`$, contradicting nontorsion. Choose a prime $`5d<q<10d`$ by Bertrand's postulate. The integral power sums $`s_j=\sum_i\alpha_i^j`$ satisfy $`s_{qj}\equiv s_j\pmod q`$ by Frobenius and Fermat's theorem. If $`R^{10d^2}\le2`$, then $`|s_{qj}-s_j|\le4d<q`$ for $`1\le j\le d`$. Newton's identities would give the same root multiset for the $`\alpha_i^q`$ and the $`\alpha_i`$, despite their different houses $`R^q>R`$. Consequently $`H\ge\log R>\log2/(10d^2)`$.

## Counting the modular collisions

First assume $`\mathop{\mathrm{ord}}_p(x)>2n^2`$. A cyclotomic factor of a polynomial of degree below $`n`$ cannot supply this root. A root of $`\Phi_l`$ modulo $`p`$ has order dividing $`l`$, and $`\varphi(l)\ge\sqrt{l/2}`$ by the prime-power formula. Under the stated weaker order hypothesis, the omitted slow pairs number $`X^{\delta+o(1)}`$. Indeed there are only polylogarithmically many orders through $`2n^2`$. Their native binary collision probabilities are $`2^{-n+o(n)}=o(X^{-\delta})`$ uniformly for $`\mathop{\mathrm{ord}}_p(x)\ge ng(n)`$. Summing the cyclotomic determinant bound (6) over these orders charges a polylogarithmic total excess, while each slow mark contributes $`\gg X^{-\delta}`$. [Cyclotomic collision comparison](near-full-binary-entropy-for-prefixes-of-high-order-roots-of-unity.md#transfer-to-prime-cycles)

Fix one of the $`O_C(1)`$ widths in a dyad. Draw two independent fair binary words and take their signed difference. Ignore identical words. Trim any initial power of $`T`$ and normalize the leading sign, giving an integer polynomial $`F`$ with leading coefficient one and constant term $`\pm1`$. At a slow mark the probability of a nonidentical collision is at least $`1/|S_n(x)|-2^{-n}\gg X^{-\delta}`$. For every such collision, some nontorsion irreducible factor $`P`$ of $`F`$ vanishes at $`x`$. The degrees $`d_P`$ of the distinct factors sum to at most $`n`$. Their logarithmic Mahler measures $`H_P`$ sum to at most $`\tfrac12\log n`$, by multiplicativity, Jensen's inequality on the unit circle and Parseval's identity for the signed coefficients.

For each nontorsion $`P`$ choose a root $`\alpha`$. At a fixed $`K\ge(\log X)^4`$, sample two independent uniform multisets from the separated family constructed for that root. Its size $`V_P`$ is at least $`(1-c_{C,h}/\log X)T_{K,h}`$ because $`d_P\le n`$. Their native collision probability is exactly $`1/V_P`$. For two distinct selected multisets the difference polynomial $`D`$ has $`D(\alpha)\ne0`$, and

```math
             \log|N(D(\alpha))|\le d_P\log(2h)+(K-1)H_P .               \tag{2}
```

At a prime $`p`$, each distinct common root of $`D,P`$ costs one factor of $`p`$ in this norm. Evaluation at the roots gives independent left null vectors of multiplication by $`D`$ in $`\mathbb Z[T]/(P)`$ modulo $`p`$, and the integer Smith form gives the divisibility. Average (2) over the multiset pair and sum over $`P\mid F`$. The total excess collision probability over all factors and their marked roots in the dyad is at most $`[n\log(2h)+K\log(n)/2]/\log X`$. The sampling distributions may differ between factors because (2) holds for every distinct sampled pair.

If $`|A_{K,h}(x)|<(1-c'/\log X)T_{K,h}`$ with $`c'>c_{C,h}+1`$, each marked factor contributes excess at least $`1/|A_{K,h}(x)|-1/V_P\gg 1/(T_{K,h}\log X)`$. Average also over the binary-word difference $`F`$. Each failing slow mark is detected with probability $`\gg X^{-\delta}`$, so there are at most $`X^{\delta+o(1)}K^{h+1}`$ such pairs at this width and horizon. Use a grid of $`O((\log X)^2)`$ integer horizons from $`\lceil(\log X)^4\rceil`$ to $`\lfloor X^\kappa\rfloor`$ with successive ratios at most $`1+2/\log X`$. Monotonicity of the sumset and the corresponding $`1+O_h(1/\log X)`$ bound on the ratios of $`T_{K,h}`$ prove (1).

## Exact pair sums

There is a shorter range where every pair sum is unique, including repeated summands. Let $`\vartheta>1`$ solve $`\vartheta^3=\vartheta+1`$. If $`\delta<C\log(\vartheta)/2`$, then outside $`X^{\delta+4\kappa+o(1)}`$ prime–multiplier pairs the first $`\lfloor X^\kappa\rfloor`$ powers of every slow mark satisfy

```math
                    x^a+x^b=x^c+x^d\quad\Longrightarrow\quad
                    \{a,b\}=\{c,d\}\quad\text{as multisets}.             \tag{3}
```

Put $`K=\lfloor X^\kappa\rfloor`$. Among slow marks of order at least $`ng(n)`$, those with order at most $`2K`$ number $`X^{\delta+2\kappa+o(1)}`$ by the same cyclotomic comparison, since $`\sum_{l\le2K}\varphi(l)=O(K^2)`$. For the other marks, subtract the smallest exponent from all four in a nontrivial pair-sum equality. This gives $`O(K^3)`$ nonzero integer polynomials $`F`$ of degree below $`K`$ and coefficient one-norm at most four. For a reciprocal root $`\alpha`$, apply the relation also at $`\alpha^{-1}`$. The four signed powers $`\alpha^a,\alpha^b,-\alpha^c,-\alpha^d`$ and their inverses each sum to zero. The monic quartic on these numbers has zero linear and cubic coefficients, so the numbers pair into opposites with multiplicity. At a nontorsion $`\alpha`$ this forces equality of the two exponent multisets. At a root of unity of order $`l`$, a nontrivial equality forces $`l\le2K`$ by the same pairing. Thus no cyclotomic factor can give a remaining mark, and every nontorsion irreducible unit factor is nonreciprocal. Its measure is at least $`\vartheta`$. [Smyth's nonreciprocal measure theorem](https://doi.org/10.1112/blms/3.2.169)

For such a unit factor $`P`$ we claim $`|S_n(\alpha)|^2\ge e^{nH_P}`$ for all $`n`$. Choose arbitrarily large widths $`w>\deg F`$ along which all unit-circle roots of $`F`$ have $`w`$th powers tending to one, by simultaneous approximation. In $`\mathbb Z[T]/(T^w+1)`$ the $`w`$ shifts of $`F`$ form a real basis, since no root of $`F`$ has $`w`$th power $`-1`$ for these widths. Round the coordinates of an integral word in this basis, leaving coefficients of the basis vectors in $`[-1/2,1/2)`$. Each coordinate of the integral remainder ranges through at most four consecutive integers. The bounding real interval has length at most $`\|F\|_1\le4`$, and at least one endpoint is excluded because each row has a nonzero entry. After translating the coordinates, digits $`0,1,2,3`$ represent every coset modulo the shifts. This quotient maps onto $`\mathbb Z[\alpha]/(1+\alpha^w)`$, of size $`|N(1+\alpha^w)|=e^{wH_P+o(w)}`$. Each such digit is a bit plus twice a bit, so $`|S_w(\alpha)|^2\ge e^{wH_P+o(w)}`$ along these widths. Submultiplicativity gives the claim for every $`n`$. A primitive irreducible nonmonic or nonunit factor with nonzero constant term has all $`2^n`$ binary sums, since a nonzero trimmed binary difference is monic up to sign and has constant term $`\pm1`$.

For each eligible factor now sample two independent uniform representatives of its distinct native *binary* sums at width $`n`$. Their count exceeds $`p^\delta`$ by a fixed power of $`p`$. Every slow root contributes $`\gg X^{-\delta}`$ excess. The logarithm of the absolute Sylvester determinant for distinct sampled representatives at a primitive factor $`P`$ is at most $`d_P\log n+(n-1)H_P`$, valid also with a nonunit leading coefficient by the resultant product formula. Distinct common roots give independent null functionals by evaluating the Sylvester columns. Summing the degree and measure terms over the factors costs at most $`K\log n+n\log4`$ per fixed host. Any content of the host is at most four and cannot vanish at the dyadic primes for large $`X`$. Sum over the $`O(K^3)`$ hosts and divide by $`\log X`$ to prove (3).
