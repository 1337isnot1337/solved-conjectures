# One mirrored binary library for triangular products at reciprocal units

Fix a number $`0<\delta\le1`$. A single system of binary words can be chosen before the nontorsion reciprocal algebraic unit or the block boundary is known. Row $`j`$ has $`2^j`$ labels. All choices in the first $`t`$ rows give distinct ordinary subset sums whenever the enclosing window of powers has a dissociated fraction of at least $`\delta`$. Here a set of positions is dissociated when all its binary subset sums are distinct. The window uses $`O(t^2/\delta)`$ sites. The rows have disjoint supports on a list of positive and negative exponents. Multiplying by one power translates the entire list into an ordinary nonnegative interval. Its origin after translation can depend on the stopping row.

There is also one system, independent of any density parameter, that works at every nontorsion reciprocal algebraic unit. Its first $`t`$ rows occupy a window of length
```math
 O\!\left(t^2 f(t)\right),\qquad
 f(v)=\left(\frac{\log(e^e+v)}{\log\log(e^e+v)}\right)^3.
```
In both statements the count is exactly $`2^{t(t+1)/2}`$ on the allowed words. The improvement over the two-system construction is that every reciprocal source uses the same system, with a deterministic part specifying the only possible roots of each collision. Each row uses several disjoint sets of positions. [Consecutive-interval construction for general units](two-fixed-block-constructions-for-triangular-products-of-binary-sums.md)

## Where the digits go

Number the input bits in triangular order starting at one, so row $`j`$ has indices $`j(j-1)/2+1`$ through $`j(j+1)/2`$. For input bit $`k`$ put its value at both positions $`2k`$ and $`-2k`$. These even positions encode the input without any random choices. Use odd positive radii for a second encoding. Pair them in order as $`(1,3),(5,7),\ldots`$. Give successive rows disjoint consecutive groups of $`m_j`$ such pairs. A row label chooses one bit at each of its $`2m_j`$ positive odd radii. Put the complementary bit at the negative radius. All unused digits are zero. To choose the odd words, fix a binary basis in the field $`K_j=\mathbb F_{2^{2m_j}}`$ and linearly embed the row labels into it. Choose independent uniform $`a_j,b_j\in K_j`$ and give label $`v`$ the binary word for $`a_jv+b_j`$. Allow $`a_j=0`$. For any two different labels their odd words are independent uniform words, since their two images uniquely determine the two field elements. The deterministic even positions distinguish the labels in every case. The system through row $`t`$ can be specified by $`4\sum_{j\le t}m_j`$ seed bits after fixing the bases and label embeddings.

Use $`m_j=\lceil Aj/\delta\rceil`$ in the first statement, and $`m_j=\lceil A j f(j)\rceil`$ in the second, with $`A`$ a sufficiently large absolute constant. If $`R_t`$ is the largest radius through row $`t`$, its ordinary window after translation is $`[0,2R_t]`$. The radius bounds in the statements follow by summing the per-row counts.

## One polynomial determines the candidates

A test specifies the changed rows and two different labels in each. Its cost $`s`$ is the sum of their row indices. The number of tests at that cost is at most $`8^s`$, by counting compositions of $`s`$ and the at most $`4^s`$ label pairs per set of rows. The signed difference of a test, before translating, is the sum of a symmetric Laurent polynomial $`E`$ on even positions and an antisymmetric one $`B`$ on odd positions. The first is deterministic. Because two different labels differ at an input bit, $`E`$ is nonzero. Multiplication by a monomial makes it an ordinary polynomial of degree at most $`2s(s+1)`$, independently of $`A`$ and $`\delta`$.

Let $`\alpha`$ have a nontorsion reciprocal minimal polynomial. Applying the field involution taking $`\alpha`$ to $`\alpha^{-1}`$ to a vanishing test gives $`E(\alpha)-B(\alpha)=0`$ as well as $`E(\alpha)+B(\alpha)=0`$. Thus both parts vanish. The test has at most $`2s(s+1)`$ possible nonzero roots of its even part. We need to control only the second encoding at those fixed candidates.

Let $`U`$ be the starts of the odd-radius pairs in the changed rows. Suppose $`I\subseteq U`$ consists of $`r`$ starts with dissociated native powers. Write $`w_i=\alpha^i-\alpha^{-i}`$. The identity
```math
      w_{i+2}-\alpha^{-2}w_i=(\alpha^2-\alpha^{-2})\alpha^i
```
shows that the two binary linear forms with respective weights $`w_i,w_{i+2}`$ for $`i\in I`$ are jointly injective on a common input vector. The scalar on the right is nonzero. If $`X,Y`$ are individual fibers of the two forms in the binary $`r`$-cube, the map $`(x,y)\mapsto x+y`$ is injective on $`X\times Y`$. Indeed equality gives the same signed difference in both kernels and joint injectivity then forces that difference to vanish. It follows that the product of the maximum point probabilities of the two forms on independent fair inputs is at most $`(3/4)^r`$. The maximum point probability of their sum is at most the smaller of those two maxima, hence at most $`(\sqrt3/2)^r`$.

Condition on all odd digits of each second label and the odd digits of each first label outside those $`r`$ pairs. The remaining $`2r`$ bits are independent by the two-label distribution in each row, independence across rows and disjointness of the selected pairs. Consequently
```math
                   \Pr(B(\alpha)=0)\le (\sqrt3/2)^r.                 \qquad (1)
```
The choices at different tests may depend on each other. Only a union bound over tests will be used.

## Summing the tests

For the first statement fix a candidate and test. If there is a qualifying window of length $`N=2R_t+1`$ containing all its rows, translate a dissociated set of at least $`\delta N`$ sites there against $`U`$. At most $`2N-1`$ shifts suffice to cover every start exactly as often as the size of that set. Some intersection therefore has at least $`\delta |U|/2\ge As/2`$ elements. This condition on the test and candidate is independent of the random bits, and a single such intersection suffices for every qualifying horizon containing the test. Sum (1) times $`8^s 2s(s+1)`$ over $`s\ge1`$. For large enough $`A`$ the sum is less than one, proving existence.

For the second statement a root of $`E`$ has degree $`d\le 2s(s+1)`$. On every finite set $`U`$ the ordinary powers of a nontorsion algebraic unit have a dissociated subset of size at least $`c|U|/f(d)`$, with absolute $`c>0`$. This uses the uniform native estimate and Dobrowolski's degree bound, followed by translation averaging on arbitrarily long intervals. [Dissociation and translation averaging](two-fixed-block-constructions-for-triangular-products-of-binary-sums.md#an-unconditional-product-on-one-pair-of-fixed-lists) · [Dobrowolski](https://doi.org/10.4064/aa-34-4-391-401)

The distinct changed indices below $`\sqrt{s}/2`$ contribute at most half the cost. The remaining ones have $`f(j)\gg f(s)`$, since $`f`$ is increasing and $`f(\sqrt{s}/2)/f(s)`$ has a positive limit at infinity. Thus $`|U|\gg A s f(s)`$. Also $`f(2s(s+1))\ll f(s)`$, so we can use $`r\gg A s`$ in (1). The same convergent sum proves the unconditional statement.

## Consequence for a bounded window cost

If Lehmer holds, the native dissociation estimate gives a common positive $`\delta`$ for all nontorsion reciprocal units and every window, so the first system has a fixed linear cost per row. Conversely, suppose a single construction with $`2^j`$ independent choices in each row through $`t`$ uses at most $`K t^2`$ consecutive ordinary positions for every such unit, with fixed $`K`$. It gives ordinary support at least $`2^{t(t+1)/2}`$. For each fixed unit of degree $`d`$ the ordinary support at width $`N`$ is bounded by $`(CN)^d\exp(N\log M(\alpha))`$, by packing the conjugate embedding box. Letting $`t`$ grow forces $`\log M(\alpha)\ge (\log2)/(2K)`$. Smyth's theorem handles the nonreciprocal case. A common positive density or a construction of that uniformly bounded cost remains unproved. [Smyth](https://doi.org/10.1112/blms/3.2.169)

The deterministic even part alone already has collisions at every sufficiently late individual row whenever $`H_2=\log M(\alpha^2)<\log 2`$. Indeed the $`2^j`$ labels have at most $`(Cj)^d e^{jH_2}`$ ordinary evaluations on the unshifted powers of $`\alpha^2`$, by the same embedding-box bound. Thus some ordinary fiber has at least $`2^j(Cj)^{-d}e^{-jH_2}`$ labels. Equality of their ordinary values survives translation by a power, and applying the reciprocal involution gives equality on the negative exponents as well. This explains exactly where the second set of digits has to distinguish many labels, even within one row.

A marked prime reduction that preserves all binary word equalities on the translated window preserves this product. For example, at any degree-one reduction it suffices that $`p>N^d\exp((N-1)\log M(\alpha))`$, by the norm bound for a nonzero signed difference. The field involution used above is on the algebraic source. An arbitrary scalar in a prime field needs a separate transfer argument.
