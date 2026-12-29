# One library of binary words detects and lifts slow prime multipliers

For a prime $`2^{n-1}<p\le2^n`$ and $`x\in\mathbb F_p^\times`$, measure endpoints $`A(x)`$ of binary words $`A(T)=\sum_{j=0}^{n-1}a_jT^j`$. For independent fair words put $`E_x=-\ln\Pr(A(x)=B(x))`$. For a monic irreducible unit polynomial $`P`$ put $`E_P=-\ln\Pr(P\mid A-B)`$ over the integers and write $`H(P)=\ln M(P)`$. Gcds of nonzero signed differences are monic after stripping initial powers of $`T`$. An eligible multiplier has order greater than $`\sqrt p`$.

Fix a budget $`s=s(n)`$ with $`\ln n=o(s)`$ and $`s=o(n)`$. The libraries below depend only on $`n,s`$. Sizes count input words. Constructing an algebraic list in advance may take more arithmetic work.

**Independent fair sampling.** A library of $`O(n)`$ pairs of batches, each batch containing $`\lceil e^{(s+\omega)/2}\rceil`$ independent fair words, suffices simultaneously at every eligible mark with $`E_x\le s`$. In some pair of batches, each batch supplies two distinct words with equal endpoints. The gcd $`G`$ of the two signed differences has a nontorsion factor $`P`$ with $`P(x)=0\bmod p`$, and
```math
 H(G)\le(1+o(1))E_x/n,\qquad
          \deg G\ll E_x/\ln(2+n/E_x),\qquad
 \omega=Cn\exp[-c\exp(c'n/s)]=o(s).                                    \tag{1}
```
The error is uniform over these marks. With sufficiently many batches the simultaneous conclusion holds with probability $`1-e^{-cn}`$. There is a fixed choice whose shorter prefixes of length $`\lceil e^{s/2}\rceil`$ already give these marked witnesses except at $`e^{s+o(s)}`$ prime–multiplier pairs of this width. Those prefixes also distinguish $`E_x\le s-C_0`$ from $`E_x\ge s+C_0`$ at **all** marks by the fraction of batches with an endpoint equality, for an absolute $`C_0`$.

**A prescribed library.** Set $`L=1+s^2/[n\ln(2+n/s)]`$. There is a library of $`(1+\ln\ln(3n))e^{O(L)}`$ prescribed pairs of binary words, partitioned into groups of $`O(1+\ln\ln(3n))`$ pairs. Accept a multiplier if every pair in at least one group has equal endpoints. At every prime of this width,
```math
  x\ \text{eligible and}\ E_x\le s\quad\Longrightarrow\quad
  x\ \text{accepted}\quad\Longrightarrow\quad E_x\le s+\omega+1.        \tag{2}
```
The second implication covers every order. The test in (2) uses only endpoint equalities of ordinary width-$`n`$ words.

## Which native sources the library must serve

The every-prime comparison at the measured atom supplies each eligible mark of cost $`E_x\le s`$ with a nontorsion irreducible monic unit $`P`$ reducing to zero there and satisfying
```math
 E_x\le E_P\le E_x+\omega_n(E_x),\qquad
             \omega_n(v)=Cn\exp[-c\exp(c'n/v)].
```
The first inequality holds because native collisions reduce. The constants absorb the original-width rounding. In particular $`\omega_n(s)=\omega`$ and $`\omega_n(E_x)/E_x=o(1)`$ uniformly in the eligible range. [Every-prime collision comparison (1)](when-a-modular-binary-collision-is-already-an-algebraic-collision.md#the-projection-supplied-by-the-lift)

Form the catalogue $`\mathcal P`$ of all nontorsion irreducible monic units with $`E_P\le s+\omega`$. At $`d=\deg P\ge n`$ the word map is injective, so $`E_P=n\ln2`$. At smaller degree the finite atom bound gives $`E_P\ge nI(H(P))`$, where $`I(t)=t+O(t^2)`$ near zero and $`I`$ is increasing. Disjoint consecutive power bases give $`E_P\ge(d/2)\ln(1+n/(2d))`$. These imply
```math
 d\ll s/\ln(2+n/s),\qquad H(P)\ll s/n,\qquad
                           |\mathcal P|\le e^{O(L)}.                     \tag{3}
```
For the count, Dubickas and Konyagin give $`\exp[O(jH_*+\sqrt j)]`$ at degree $`j`$ and bounded log-measure ceiling $`H_*=Cs/n`$. At a contributing nontorsion degree Dobrowolski gives $`\sqrt j\ll jH_*`$. With largest contributing degree $`d_0`$ the sum over degrees costs $`\ln(2d_0)\ll1+d_0H_*`$ in the logarithm. This proves (3) and permits enumeration by bounded coefficients and exact native counts. [Finite atom and degree bounds](how-two-original-binary-returns-isolate-their-common-algebraic-factor.md) · [Polynomial count and degree absorption](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md#one-native-witness-per-source)

Under two independent fair collisions, either both at the modular mark or both natively at its selected $`P`$, the difference words are nonzero and satisfy the two size bounds in (1) with probability at least $`9/10`$ for large $`n`$. In the native case both words are divisible by $`P`$. Indeed, for any prescribed nonzero first difference the logarithm of its divisor count is $`O(n^{2/3}\ln(2n)+\ln^5(2n))=o(E_x)`$ at these orders. The finite atom and degree bounds on its divisors give the assertion with conditioning cost $`E_x`$ or $`E_P=(1+o(1))E_x`$. The zero difference has conditional probability at most $`2^{-n}e^{E_P}`$. [Two-return divisor union (1)–(4)](how-two-original-binary-returns-isolate-their-common-algebraic-factor.md#two-observed-words-at-fair-activity)

## A marked collision at the birthday scale

Consider independent draws from any finite endpoint law $`\mu`$ with collision probability $`u=\sum_y\mu(y)^2`$. Use two independent batches and put $`m=\lfloor c_0/\sqrt u\rfloor`$ for a small absolute $`c_0>0`$. Suppose $`u\to0`$, so $`m\ge2`$. Fix in advance an unordered pair of indices within each length-$`m`$ prefix. Both pairs match with probability $`u^2`$. Conditional on these matches, the two pairs have exactly the independent bridge laws for $`\mu`$. Impose any joint event of conditional probability $`v`$, even one that observes the raw words. After revealing these four draws, the rest of each batch remains independent. The chance of any additional endpoint equality inside either prefix is at most
```math
                 4m\|\mu\|_\infty+m^2u\le4c_0+c_0^2.
```
Indeed a pair involving a revealed draw costs at most the largest atom, and a pair of other draws costs $`u`$. Taking $`4c_0+c_0^2<1/2`$, and summing over the designated pairs with uniqueness imposed, gives success probability at least $`\binom m2^2 u^2 v/2\gg v`$. The summands are disjoint because each prefix has just one matching pair. This argument allows arbitrary dependence of the good event on the four revealed words.

Apply this to the native endpoint law for each selected $`P`$, with $`v\ge9/10`$ from (1)'s size estimates. The full batch contains the required prefix since $`u=e^{-E_P}\ge e^{-s-\omega}`$. Also $`u\to0`$ uniformly at these marks by the original-window rank bound. A constant probability of success per group suffices. Among $`\lceil C_1 n\rceil`$ independent groups the failure probability at a particular mark is at most $`e^{-C_2 n}`$ with $`C_2>\ln4+1`$ by choosing $`C_1`$ large enough. There are at most $`4^n`$ choices of prime and nonzero multiplier at this width. The union bound proves (1). The mark-dependent prefixes occur only in the existence proof. At query time compare the endpoints within each entire batch, form the signed differences from distinct matching words, and try the gcds of differences in partner batches. The signed gcds can be computed from the word labels. A gcd reducing to zero at $`x`$ has at least one actual marked irreducible factor; its degree and measure can be checked on the same polynomial.

The number of stored bits for this sample is $`e^{s/2+o(s)}`$, since $`\ln n=o(s)`$. The exponent is necessary for independent sampling at a given mark to produce any matching pair with probability bounded away from zero: among $`D`$ words that probability is at most $`\binom D2 e^{-E_x}`$. In particular the probability tends to zero for $`D=o(e^{E_x/2})`$. This lower bound refers to independent fair sampling.

The shorter prefixes give a test even at multipliers of small order. Put $`m_0=\lceil e^{s/2}\rceil`$ and in each first batch of a group let $`Z`$ count its matching unordered pairs among the first $`m_0`$ words. If $`u=e^{-E_x}`$ then
```math
 \mathbb EZ=\binom{m_0}2u,\qquad
 \mathrm{Var}(Z)\le\mathbb EZ+6\binom{m_0}3 u^{3/2}.
```
Only intersecting pairs can have nonzero covariance, and a triple match costs $`\sum_y\mu(y)^3\le u^{3/2}`$. For $`E_x\ge s+C_0`$, Markov gives $`\Pr(Z>0)\le1/4`$ for large absolute $`C_0`$. For $`E_x\le s-C_0`$, the variance bound and Chebyshev give $`\Pr(Z=0)\le1/4`$ with the same choice of $`C_0`$. A majority over the independent groups and a union bound over all $`4^n`$ marks give simultaneous separation with failure probability $`e^{-cn}`$. The chance that any two stored raw binary words are identical is at most $`O(n^2e^{s+\omega}2^{-n})=e^{-(\ln2-o(1))n}`$; we can choose the library without any such duplicates.

## Exact transfer of the shorter prefixes

Apply the same unique-pair argument inside $`m_0`$-word prefixes, this time to the measured modular endpoint law. With probability $`1-e^{-cn}`$ the small-gcd witnesses exist in these prefixes at all eligible $`E_x\le s`$, before requiring a marked factor in their gcd. Fix a library satisfying this conclusion and the preceding ones. There are $`O(n^2e^s)`$ differences between words in the shorter prefixes, even comparing different groups. For every such nonzero difference $`F`$ and every $`P\in\mathcal P`$ with $`P\nmid F`$, the nonzero resultant has log absolute value at most
```math
                (\deg P)\ln n+(n-1)H(P).
```
If $`P(x)=F(x)=0\bmod p`$, each such residue contributes one to the nullity of multiplication by $`F`$ on $`\mathbb F_p[T]/(\bar P)`$, hence at least one to the $`p`$-adic valuation of the resultant. For this pair of polynomials sum over the primes of the given width, dividing its log norm by $`(n-1)\ln2`$. Summing over the differences and (3) costs at most $`n^{O(1)}e^{s+O(L)}=e^{s+o(s)}`$ prime–multiplier pairs.

Outside these pairs the **whole endpoint equality partition** of the short library agrees at $`x`$ and at each catalogue source marked there. Every native equality reduces, and the converse for each sampled difference was protected by the resultant. Thus the short-prefix modular witnesses already have a common marked factor, with the same size bounds in (1). Removing the underlying primes leaves relative density one over successive widths. [Sparse-word resultant comparison for fixed disks](when-the-zeros-in-a-fixed-disk-come-from-one-algebraic-binary-return.md#one-sieve-for-all-multipliers-and-all-radii)

## Prescribing inputs removes the birthday cost

We prove (2) with just $`O(1+\ln\ln(3n))`$ pairs per source. Fix $`P\in\mathcal P`$ and choose one nonzero signed word $`U`$ divisible by $`P`$ of width at most $`n`$. It exists since $`e^{-E_P}>2^{-n}`$. For another independent word difference conditioned to vanish modulo $`P`$, write $`\Pr_P`$ for its law. At every irreducible unit divisor $`Q\mid U`$ and at every nonzero mark $`y`$ at a prime of this width,
```math
 \Pr_P(Q\mid W)\le e^{E_P-E_Q},\qquad
                   \Pr_P(W(y)=0)\le e^{E_P-E_y}.                       \tag{4}
```
Each numerator is bounded by its unconditional probability before division by $`e^{-E_P}`$. Every sampled signed difference is realized by its two ordinary binary words.

Call a divisor $`Q`$ bad if $`E_Q>E_P+1`$. There are only $`O(\ln^4(2n))`$ distinct bad irreducible factors of $`U`$. The product of the Mahler measures of its nontorsion factors is at most $`M(U)\le\sqrt n`$, and each has log measure $`\gg1/\ln^3(2n)`$. For a cyclotomic factor $`Q`$ of degree $`j`$, all conjugates of each endpoint have modulus at most $`n`$. In its $`j`$-dimensional real embedding space, distinct integral endpoints have distance at least one in the maximum of the real or complex absolute values, by the nonzero integer norm of their difference. Disjoint balls of radius $`1/3`$ give at most $`(3n+1)^j`$ endpoints and $`E_Q\le j\ln(3n+1)`$. On the other hand $`E_P\gg n/\ln^3(2n)`$ by the same Dobrowolski lower bound and $`E_P\ge nI(H(P))`$. Each bad cyclotomic divisor therefore costs degree $`\gg n/\ln^4(2n)`$, and their degrees sum to less than $`n`$.

By (4) a list of $`C(1+\ln\ln(3n))`$ independent native $`P`$-returns has positive probability of containing, for **every** bad factor, a witness $`W_Q`$ not divisible by $`Q`$. Indeed the probability that one bad factor divides all the words is at most $`e^{-C(1+\ln\ln(3n))}`$. Fix a successful list. If a residue $`y`$ passes $`U`$ and all these tests but $`E_y>E_P+1`$, some irreducible factor $`Q`$ of the stripped $`U`$ vanishes at $`y`$. It must be bad, since reduction gives $`E_y\le E_Q`$. Then $`Q(y)=W_Q(y)=0`$ although the integer resultant $`\mathrm{Res}(Q,W_Q)`$ is nonzero. The total log resultant cost over all distinct bad factors satisfies
```math
 \sum_Q\ln|\mathrm{Res}(Q,W_Q)|
 \le (\deg U)\ln n+(n-1)\ln M(U)\le \tfrac32 n\ln n.                 \tag{5}
```
Thus only $`O(\ln n)`$ possible prime–multiplier pairs remain for this $`P`$, by the distinct-root valuation argument above. For every one with $`E_y>E_P+1`$, (4) gives probability at most $`e^{-1}`$ of passing another independent native return. A further $`C(1+\ln\ln(3n))`$ returns consequently eliminate them all with positive probability. Fix both lists together with $`U`$ as one group of prescribed binary input pairs. Identically zero differences, if drawn, can be dropped. Every reduction of $`P`$ passes the entire group. Any multiplier passing it has $`E_y\le E_P+1`$, at all orders and all primes of the width.

Place one such group in the library for each $`P\in\mathcal P`$. Equation (3) supplies its size. The inverse source for each eligible $`E_x\le s`$ guarantees acceptance, and $`E_P\le s+\omega`$ proves soundness in (2). For a wider additive margin $`C_3\ln\ln(3n)`$ in place of one, just **three** pairs per source suffice: use (4) to exclude all bad factors with one additional return and all the remaining fast prime–mark pairs with a third. In both cases the choices can be fixed before the prime is given. The construction controls the number of observations without a bound on the cost of finding the prescribed words. [Width constraints on covering many different reductions by signed tests](the-total-width-of-signed-tests-covering-many-slow-power-preimages.md)
