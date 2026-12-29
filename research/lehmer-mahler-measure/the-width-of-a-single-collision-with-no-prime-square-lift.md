# The width of a single collision with no prime-square lift

For a prime $`p`$ and a nonzero multiplier $`x`$, let $`J_r(p,x)`$ be the least width of a signed binary difference $`W`$ for which some $`c\in\mathbb F_p^\times`$ satisfies
```math
            W(y)=c p^{r-1}\pmod {p^r}\qquad(y\equiv x\!\!\pmod p).
```
Write $`Q=\ln p`$. At precision two this says precisely that the two ordinary subsets agree at $`x`$ and disagree at every lift. Indeed the second digit of a returning difference is affine in the lift parameter. At higher precision we prescribe a constant nonzero leading digit. [Uniform single-collision criterion](one-signed-collision-failing-at-every-lift.md)

## Counting the multipliers where one word can work

Let $`\mathcal W`$ be any finite collection of nonzero signed polynomials of width at most $`m`$. In a dyad $`X<p\le2X`$ the number of distinct pairs $`(p,x)`$ for which some $`W\in\mathcal W`$ returns at $`x`$ and fails at every lift at some precision is at most
```math
               C|\mathcal W|\,\frac{m\ln(2m)}{\ln X}.                     \tag{1}
```
Here the precision may depend on the word and the pair. Remove initial zero coefficients and normalize the sign. The resulting word is monic with unit constant coefficient. Its monic squarefree part $`D`$ has degree below $`m`$ and Mahler measure at most $`\sqrt m`$ by the coefficient two-norm. A simple reduced root of $`D`$ lifts to a root at every precision, which would also lift $`W`$. Thus each counted $`x`$ is a repeated root of $`D\bmod p`$. The number of distinct such roots is at most the nullity modulo $`p`$ of the Sylvester matrix of $`D,D'`$, and this nullity is at most $`v_p(\mathrm{disc}(D))`$ by Smith normal form. The Vandermonde bound gives $`\ln|\mathrm{disc}(D)|\le C m\ln(2m)`$. Sum over the words. Constant words contribute no pairs. [Discriminant and inherited multiplicities](when-a-slow-value-and-derivative-come-from-one-native-square.md#counting-the-failures-of-the-square-case)

At precision two the arithmetic is more specific. For an integer representative $`a`$ there is exactly one monic irreducible factor $`P`$ of the normalized word vanishing at $`x`$, and it occurs once. Two marked copies would give $`p^2\mid W(a)`$. The factor satisfies $`P'(x)=0`$ and $`v_p(P(a))=1`$. In fact, if $`e`$ is the multiplicity of the reduced root in $`P`$, the degree-$`e`$ local factor above that root becomes Eisenstein after translating by $`a`$. Hensel factorization over $`\mathbb Z_p`$ separates the two relatively prime factors $`T^e`$ and $`P(a+T)/T^e\bmod p`$ of the reduction, with the second factor understood as the quotient after reduction. Its constant coefficient is a unit. The constant coefficient of the monic degree-$`e`$ factor therefore has valuation one, while every nonleading coefficient is divisible by $`p`$.

Put $`L=\ln X`$. The dyad has $`\asymp X^2/L`$ prime-multiplier pairs of order above $`\sqrt p`$, since the lower orders at each prime account for at most $`\sqrt p\,\tau(p-1)=o(p)`$ choices. For $`m\asymp L`$ and all signed words, (1) bounds the exceptional fraction by $`O(3^m L\ln(2L)/X^2)`$. Consequently, on a density-one set of primes, a proportion tending to one of the high-order marks have **no** single signed witness at any precision up to the following width, where $`\omega(L)`$ is any fixed function tending slowly to infinity:
```math
             m=\left\lfloor
               \frac{2L-\ln L-\ln\ln L-\omega(L)}{\ln3}
               \right\rfloor .                                           \tag{2}
```
Use dyads with endpoints powers of two and discard primes whose within-prime fraction exceeds the square root of its dyadic mean. Replacing $`L`$ by $`Q`$ in the threshold changes the width by a bounded amount. For a single ordinary subset returning to zero the same calculation replaces $`\ln3`$ by $`\ln2`$. If the witness has at most $`b`$ nonzero positions, one may replace $`3^m`$ in the count by $`\sum_{j\le b}2^j\binom mj`$, and drop $`2^j`$ for ordinary subsets. In particular, for any fixed $`C`$ and $`m\le C L`$, words of weight $`o(L)`$ supply no witness at any mark outside $`X^{o(1)}`$ primes per dyad.

There is also an unconditional upper bound at every individual prime for all but few marks. For absolute constants $`A_*,C`$ and $`A\ge A_*`$ fixed, the number of $`x`$ of order above $`\sqrt p`$ with $`J_2(p,x)>A Q`$ is at most
```math
                     \exp\!\left(C Q\frac{\ln(2A)}{A}
                                   +O(\sqrt Q+\ln(2Q))\right).            \tag{3}
```
Use the mixed ring of order $`p^3`$ that records the value modulo $`p^2`$ and the derivative modulo $`p`$. Apply the local-ring estimate with slope three and error exponent $`1/4`$. If every marked nontorsion unit through degree $`\lfloor Q\rfloor`$ has log measure at least $`h=K\ln(2A)/A`$, the native atom rate is $`\gg h`$ for $`A`$ large. The ring estimate gives support greater than $`p^2`$ at width $`O(Qh^{-1}\ln(2+1/h))\le A Q`$ for a sufficiently large absolute $`K`$. Two words then agree modulo the order-$`p`$ subgroup of constant multiples of $`p`$, with distinct full outputs. The remaining marks are roots of a degree-$`\le Q`$ unit of log measure below $`h`$. Counting such polynomials by Dubickas and Konyagin, then multiplying by the degree, proves (3). Thus for each $`\delta>0`$ only $`O_\delta(p^\delta)`$ marks can require more than $`C_\delta\ln p`$ positions. [Local-ring estimate (4)](precision-two-at-every-high-order-multiplier.md#dispersion-across-consecutive-binary-blocks) · [Dubickas and Konyagin, inequality (5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=4)

## Every reduction of a fixed small unit

Let $`P`$ be the minimal polynomial of a fixed nontorsion algebraic unit $`\alpha`$, with degree $`d`$ and log measure $`H`$. Let $`s_r`$ be the limiting log cardinality per site of the native binary residues modulo $`P^r`$. The limit is an infimum by concatenation. The first $`r`$ Hasse derivatives, starting with the value, determine the native residue. For fixed $`r\ge2`$, if $`s_r>(r-1/r)H`$, then over all sufficiently large reducing primes and all their marked roots,
```math
 \frac{r-1}{H}\le\liminf\frac{J_r(p,x)}{Q}
      \le\limsup\frac{J_r(p,x)}{Q}
      \le\frac{r-1}{s_r-(r-1)H}.                                        \tag{4}
```
The condition holds for every sufficiently small $`H>0`$ at fixed $`r`$. The finite atom bound gives $`s_r\ge I(rH)=rH-O_r(H^2)`$. At $`r=2`$ the stronger squared-factor estimate gives $`s_2\ge2H-CH e^{-c/H}`$, so (4) places the relative error in the limiting width within $`O(e^{-c/H})`$ of $`1/H`$. These are limits through reductions of each fixed source. [Native atom estimate at repeated factors](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Squared-factor collision estimate (6)](when-one-uninterrupted-return-detects-a-double-root.md#the-leading-rate-at-small-measure)

Exclude the finitely many primes dividing the discriminant of $`P`$ and take its Hensel root $`\xi\bmod p^r`$ above $`x`$. The map $`\mathbb Z[\alpha]\to\mathbb Z/p^i`$ at $`\xi`$ is onto for $`1\le i\le r`$. A nonzero element in its kernel has absolute norm divisible by $`p^i`$, since its principal ideal lies in this index-$`p^i`$ kernel. A witness has $`W(\xi)=c p^{r-1}\bmod p^r`$, so $`W(\alpha)\ne0`$ and its norm is divisible by $`p^{r-1}`$. The norm has modulus at most $`m^d e^{mH}`$ at width $`m`$. This gives the lower bound in (4).

For the upper bound record $`B^{[j]}(\xi)\bmod p^{r-j}`$ for $`0\le j<r`$ and each binary word $`B`$. A fiber of this record contains at most
```math
        \prod_{i=1}^r O_{P,r}\!\left(1+
                    \frac{(1+m)^{rd} e^{mH}}{p^i}\right)                \tag{5}
```
distinct native residues. At each embedding $`\sigma`$ the $`j`$th native derivative lies in a box of radius at most $`C_{P,r}(1+m)^r\max(1,|\sigma\alpha|)^m`$. Its product of radii, counting both coordinates of every complex place, is at most $`V=C_{P,r}(1+m)^{rd}e^{mH}`$. In a fiber modulo $`p^i`$, partition each of the $`d`$ real coordinates into $`\lceil C_d\max(1,(V/p^i)^{1/d})\rceil`$ equal intervals. With $`C_d`$ large enough the norm of a difference in one product cell has modulus below $`p^i`$. Thus all derivative values in that cell and fiber coincide. Multiply the bounds for the $`r`$ coordinates to obtain (5).

Take $`m/Q`$ in the open interval from the right side of (4) to $`r/H`$, arbitrarily close to its lower endpoint. Counting the native tuples in the same boxes with $`p^i`$ replaced by one gives $`s_r\le rH`$, so $`(r-1)Q<mH<rQ`$ at this width. Formula (5) and the native lower bound $`e^{m s_r}`$ give at least
```math
   \exp\!\left(m(s_r-(r-1)H)+\frac{r(r-1)}2 Q-O_{P,r}(\ln(2m))\right)
```
distinct records. This exceeds $`p^{r(r+1)/2-1}`$. Forget only the highest scalar digit, leaving all the derivative coordinates intact. Two distinct records must then coincide after this operation. Their difference at $`\xi+pz`$ is the same nonzero multiple of $`p^{r-1}`$ modulo $`p^r`$ for every $`z`$, by Taylor expansion. This proves (4).

## When the first-width constant is exact

Let $`k`$ count the expanding conjugates of $`\alpha`$, counting both members of a complex pair. If $`r^2 k H\le\ln2`$, then $`s_r=rH`$ and at every sufficiently large reducing prime,
```math
                    J_r(p,x)=\frac{(r-1)Q}{H}
                                  +O_{P,r}(\ln(2Q)).                    \tag{6}
```
On the expanding real embedding space, including all $`r`$ jet coordinates, multiplication by $`T`$ is an invertible real operator $`D`$ of dimension $`rk`$. Its inverse is a contraction in a suitable norm with determinant of modulus $`e^{-rH}`$. The image of one is cyclic because ordinary polynomials span the full algebra modulo $`P^r`$, hence also its real expanding projection. It is cyclic for $`D^{-1}`$ as well. The determinant hypothesis in the multidimensional theorem of Hare and Sidorov now gives an attractor of positive volume for the two maps with linear part $`D^{-1}`$ and digits zero or one times this vector. At level $`m`$ the attractor is covered by translates of $`D^{-m}`$ times itself. Comparing volumes requires at least $`e^{mrH}`$ distinct translations. Reversing the digits and multiplying by $`D^{m-1}`$ gives expanding projections of native words, so there are at least this many native jet values. The box upper bound gives the opposite bound on the exponential rate. Take $`m=((r-1)Q+C_{P,r}\ln(2Q))/H`$ directly in (5), choosing the constant to absorb its polynomial factors. The lower norm bound proves the other side of (6). [Hare and Sidorov, multidimensional Theorem 1.1](https://arxiv.org/abs/1506.08714)

At $`r=2`$ the planar Jordan-block theorem also applies to every fixed Salem number $`1<\lambda<1/0.832`$, including Lehmer's degree-ten example. Here one may improve the explicit error interval. Put $`u=d-2`$ and $`H=\ln\lambda`$. Then
```math
 \frac{Q-u\ln Q}{H}-O_\lambda(1)
       \le J_2(p,x)\le
 \frac{Q+2u\ln Q}{H}+O_\lambda(1).                                      \tag{7}
```
The inverse expanding jet has eigenvalue $`1/\lambda`$ and is a single Jordan block with a cyclic digit vector. The same area comparison gives at least $`\lambda^{2m}`$ distinct native jets. The norm of a nonzero scalar difference is at most $`C_\lambda\lambda^m m^u`$, using its bounded contracting coordinate and $`O(m)`$ at each neutral coordinate. This gives the lower bound. At widths on the scale of the upper bound this norm is smaller than $`p^2`$, so within a fixed mixed record the scalar native value is unique. For a difference with the same native scalar, subtract $`mW(\lambda)/\lambda=0`$ from the expanding derivative. The remaining expanding coordinate is $`O_\lambda(\lambda^m)`$ by summing $`(m-i)\lambda^{i-1}`$. At the contracting place the original derivative is bounded and at each neutral place it is $`O(m^2)`$. Two distinct derivative values in one reduced derivative fiber thus differ at the expanding place by at least $`p/(C_\lambda m^{2u})`$, by their norm. The fiber has at most $`1+C_\lambda\lambda^m m^{2u}/p`$ distinct native jets. Hence more than $`p^2`$ mixed records occur as soon as $`\lambda^m>C'_\lambda p m^{2u}`$ on this scale. The two subsets supplied by forgetting the top scalar digit prove (7). None of the fixed-source estimates controls $`1/H`$ as the source varies. [Hare and Sidorov, planar Theorem 1.1](https://arxiv.org/pdf/1502.07330#page=2) · [Native scalar count for small Salem numbers](how-many-binary-subset-sums-does-a-small-salem-number-have.md)
