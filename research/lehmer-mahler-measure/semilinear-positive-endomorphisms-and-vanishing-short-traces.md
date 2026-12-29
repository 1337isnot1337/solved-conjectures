# Positive trace endomorphisms with algebraic embedding coefficients

Let $`\alpha`$ be a reciprocal unit of degree $`2n`$ with positive logarithmic Mahler measure $`H`$. Assume distinct conjugates have nontorsion quotients. Write $`t=\alpha+\alpha^{-1}`$, $`F=\mathbb Q(t)`$, $`R=\mathbb Z[t]`$ and $`C_j(X+X^{-1})=X^j+X^{-j}`$. Consider a rational linear endomorphism $`T`$ of $`F`$ whose embedding matrix $`W`$ is nonnegative, with all row and column sums one. Thus $`T`$ preserves $`1`$ and the ordinary trace. Its coefficients lie in the trace splitting field $`L`$ and satisfy $`g(w_{il})=w_{gi,gl}`$; they can be irrational. Let $`a`$ be a positive integer with $`aT(R)\subseteq\mathcal O_F`$.

* If $`F`$ is not totally real and $`F\cap\mathbb Q^{\mathrm{tr}}=\mathbb Q`$, a nonidentity $`T`$ requires $`a\ge n^{1-o(1)}`$ below any fixed ceiling $`H\le V<\log(2)/2`$. This covers every primitive trace field that is not totally real. Here $`\mathbb Q^{\mathrm{tr}}`$ is the field of all totally real algebraic numbers.
* For every trace field that is not totally real in this same height range, the stronger lattice assumption $`aT(\mathcal O_F)\subseteq\mathcal O_F`$ excludes every nonidentity map with $`a\le4`$ in sufficiently large degree. With $`a\le2`$ the power order alone suffices. For larger $`a`$ the trace field must contain a totally real element of degree at least $`(1-o(1))\log n/\log(a+a/(b-1))`$, under maximal-order clearing and $`a<b-1`$, where $`b=n^{1-o(1)}`$ is the minimal Galois block size.
* If $`F`$ is totally real, a nonidentity $`T`$ with $`T(R)\subseteq\mathcal O_F`$ must annihilate all $`C_j(t)`$ for which $`e^{2jH}/n\to0`$ along a sequence of growing degrees. At the larger threshold $`e^{2jH}\le(1-\epsilon)n`$, all those powers must have exactly zero ordinary trace. This includes Salem trace fields. The input and output orders may differ.

For every Salem input, order-only integrality in the third statement in fact forces $`M(\alpha)\gg\sqrt n/\log^{60}(3n)`$. If a positive trace-preserving map is allowed arbitrary denominators, one power chosen independently of the map forces an exponentially large ideal denominator as in (10) below.

Together the signature cases exclude every nonidentity power-order-integral, positive, unital, trace-preserving endomorphism on a hypothetical sequence of primitive reduced reciprocal units with $`H\to0`$. Primitivity here means generation of the saturated norm-one unit line; the case of a trace field that is not totally real does not require it.

## Real coefficients and the block slope

Assume $`H`$ bounded and $`n`$ large. The Galois action on the trace labels has $`q`$ minimal blocks of size $`b`$, with the product $`U=A_b^q`$ acting independently on the blocks. Any nonempty off-diagonal orbit in the ordered pairs has at least $`c n/(H^2\log^{26}(3n))`$ labels in each row, by the two-height theorem. In particular $`q\ll H^2\log^{26}(3n)`$. [Independent alternating actions](independent-alternating-actions-on-all-blocks.md). [Off-diagonal subdegrees](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md#orbit-sizes-and-short-trace-correlations).

Every entry of $`W`$ is totally real since all its conjugates occur among its entries. Suppose $`F`$ is not totally real. Complex conjugation acts nontrivially on the trace labels and belongs to the normal subgroup $`N=\mathop{\mathrm{Gal}}(L/(L\cap\mathbb Q^{\mathrm{tr}}))`$. Its commutator with $`U`$ is nontrivial: an element centralizing $`U`$ preserves each block and centralizes its natural alternating action, so it fixes every label. Therefore $`N\cap U`$ contains a nontrivial normal subgroup of the product $`U`$. Such a subgroup contains a full simple direct factor, and conjugating under the full transitive action gives $`U\subseteq N`$. As $`N`$ fixes the numerical entries, the matrix is constant on each within-block diagonal, each within-block off-diagonal, and each rectangle between two different blocks. The constants may change between blocks under Galois conjugation.

Let $`K_0\subset F`$ be the degree-$`q`$ field fixed by the stabilizer of the block of the chosen label. In a given block let $`\gamma`$ be its diagonal entry minus its within-block off-diagonal entry. Block stabilizers fix this numerical difference, hence $`\gamma\in K_0\cap\mathbb Q^{\mathrm{tr}}`$. The other blocks give its conjugates, counted with multiplicity. Then $`T-\gamma I`$ takes values in $`K_0`$, where $`\gamma I`$ denotes multiplication by this field element.

In fact $`m=a\gamma`$ is an algebraic integer. Write $`\mathfrak j`$ for its denominator ideal in $`K_0`$. For each pair of distinct labels in the same block, the corresponding difference of the integral images of $`aT(t)`$ is $`m_B(t_i-t_l)`$, where $`m_B`$ is that block's conjugate of $`m`$. Thus each such root difference belongs to the extension of the conjugate denominator ideal to $`\mathcal O_L`$. Each block contributes $`b(b-1)`$ ordered differences. Multiplying across blocks, then including the remaining integral differences, gives
```math
 (N_{K_0/\mathbb Q}\mathfrak j)^{b(b-1)}
       \ \le\ |\mathop{\mathrm{disc}}Q|
       \ \le\ (2n)^n e^{(2n-1)H},
\tag{1}
```
where $`Q`$ is the minimal polynomial of $`t`$. The product of the extended conjugate ideals is the extension of their rational norm ideal. The upper bound follows by reciprocal factorization and Hadamard. Since $`b=n/q`$ and $`q`$ is polylogarithmic, (1) forces $`N\mathfrak j=1`$. [Reciprocal discriminant calculation](spectral-bounds-for-galois-invariant-averages-of-short-trace-powers.md#the-least-denominator-in-all-trace-degrees).

Put $`v=a-m`$. Unless $`T=I`$, every conjugate satisfies $`0<v_i\le a+a/(b-1)`$: diagonal mass cannot exceed one and each within-block off-diagonal entry is at most $`1/(b-1)`$. Equality $`v_i=0`$ makes a row deterministic on itself, forcing identity by transitivity. For every $`x\in R`$, trace preservation now gives
```math
 b\mid\mathop{\mathrm{Tr}}_{F/\mathbb Q}(v x),\qquad
 \mathop{\mathrm{Tr}}_{F/\mathbb Q}(v x)
 =b\,\mathop{\mathrm{Tr}}_{K_0/\mathbb Q}(aT(x)-mx).
\tag{2}
```
The right-hand expression uses an integral element of $`K_0`$. Let $`g`$ generate $`\mathop{\mathrm{Tr}}_{F/\mathbb Q}(R)`$. Below the stated height ceiling, $`g=n^{o(1)}`$. If $`m`$ is rational then it is integral and $`b/\gcd(b,g)\mid a-m`$, proving the near-linear clearing bound. This applies whenever $`F\cap\mathbb Q^{\mathrm{tr}}=\mathbb Q`$. [Native trace content in all signatures](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#the-prime-power-content-of-an-entire-power-order).

Under maximal-order clearing, (2) holds for every integral $`x`$. Let $`D=\mathbb Q(v)`$, $`r=[D:\mathbb Q]\le q`$, and $`c=|N_{D/\mathbb Q}v|`$. Since $`c/v`$ is integral, use $`x(c/v)`$ for each $`x\in R`$ in (2). This proves
```math
 \frac{b}{\gcd(b,g)}\ \mid\ c,\qquad
 c\ \le\ (a+a/(b-1))^r.
\tag{3}
```
In particular any nonidentity, bounded-clearing endomorphism in this class needs a totally real subfield of degree $`\gg_a\log n`$.

At $`a\le4`$, take a root $`z`$ of $`z+z^{-1}=v-2`$. It is an algebraic unit of degree at most $`2q`$. At every embedding $`-2<v-2\le2+4/(b-1)`$, giving $`\log M(z)\ll q/\sqrt b`$ by $`\cosh u\ge1+u^2/2`$. Voutier's bound excludes nontorsion at sufficiently large $`n`$, since $`q`$ is polylogarithmic. Thus $`z`$ is a root of unity of order $`h`$. For $`h>2`$, the identity $`v=(1+z)(1+z^{-1})`$ yields $`c=|\Phi_h(-1)|\le h`$, by cyclotomic evaluation at $`-1`$. Here $`\varphi(h)=2r`$ and even the elementary $`h\le2\varphi(h)^2`$ suffices. For $`h\le2`$ the only nonzero value is $`v=4`$. In every case $`c\ll q^2+1`$, contradicting (3). With only power-order clearing and $`a\le2`$, every conjugate of $`m-1`$ lies in $`[-1-2/(b-1),1]`$. If nonzero, this algebraic integer has $`\log M(m-1)\ll q/b`$, again forcing torsion. A real root of unity is $`\pm1`$, so $`m`$ is rational here and (2) suffices. For $`a\le4`$ the same power-order conclusion holds if $`F`$ contains no nontrivial totally real abelian subfield, since the field generated by a torsion trace is abelian. [Voutier's explicit estimate](https://arxiv.org/abs/1211.3110).

## Support alone in every signature

For any nonidentity positive unital endomorphism, its support includes a full off-diagonal orbit, even when the entries on that orbit differ. The available row labels number at least $`b-1`$: the individual $`A_b`$ factors act doubly transitively within blocks and transitively on the sites in another block. Let $`P`$ be the minimal polynomial of $`\alpha`$ and $`\delta_P=2n/|\mathop{\mathrm{disc}}P|^{1/(2n)}`$. Combining the support/denominator inequality with the block size gives
```math
 \delta_P\le\frac{2na}{b-1}\ll a H^2\log^{26}(3n).
\tag{4}
```
No trace-preserving condition is needed here. In particular at fixed $`a`$, a hypothetical sequence with $`H\to0`$ must have $`q\ge(1-o(1))\delta_P/(2a)`$, so it has a proper intermediate field of degree growing faster than every fixed power of $`1/H`$. With bounded block count there is a degree-independent gap. In general, inverting Matveev's $`\log\delta_P\gg H^{-1/3}\log(1/H)`$ gives $`H\gg_a(\log\log\log n/\log\log n)^3`$ at growing degree. [The semilinear support estimate and Matveev's hypothesis](fractional-positive-maps-out-of-small-reciprocal-trace-fields.md#how-many-embeddings-can-occur-in-a-row).

## An integral variance forces zero powers in a specified window

Suppose $`F`$ is totally real and $`T(R)\subseteq\mathcal O_F`$. First exclude a nonidentity deterministic matrix for $`H\le\tfrac12\log n`$ and large $`n`$: Galois transitivity would make its nonidentity row support an orbit of off-diagonal size one, contradicting the subdegree bound. Hence a nonidentity map is genuinely mixed in every row. Write $`x=C_j(t)`$ and $`y=T(x)`$. The conjugates of $`x`$ are distinct because all powers of $`\alpha`$ preserve the native field. The conditional variance
```math
 D=T(x^2)-y^2
```
is an algebraic integer, strictly positive at every embedding by row mixing. Thus $`\mathop{\mathrm{Tr}}D/n\ge1`$. The trace here and below is the ordinary trace from $`F`$. The normalized first and second moments of $`x`$ satisfy
```math
 \frac{|\mathop{\mathrm{Tr}}x|}{n}
 \ll \sqrt{\frac{\log(2n)+jH}{n}}+\frac{e^{jH}}n,
 \qquad
 \frac{\mathop{\mathrm{Tr}}x^2}{n}
 \le 2+O\!\left(\sqrt{\frac{\log(2n)+2jH}{n}}\right)+\frac{e^{2jH}}n .
\tag{5}
```
Indeed $`x^2=C_{2j}(t)+2`$. The sum of reflected roots of each powered polynomial is bounded by $`O(\sqrt{n(\log(2n)+2jH)})`$ by its integral discriminant. All exterior roots are real; at power $`j`$ the total error from reflection is at most $`2\sum_i\sinh(jg_i)\le 2\sinh(jH)`$, where the nonnegative logarithmic radii $`g_i`$ sum to $`H`$. [Reflected power sums, equation (4)](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#a-small-nonzero-relative-trace-at-a-controlled-power).

The convex function $`(|u|-2)_+`$ gives $`\sum_i(|y_i|-2)_+\le\sum_i(|x_i|-2)_+\le e^{jH}`$ by stochasticity in both directions and the same radial estimate. Let $`\beta+\beta^{-1}=y`$. This algebraic unit has absolute Weil height $`\ll\sqrt{e^{jH}/n}`$: at a real trace $`u`$ the positive log radius is at most $`\sqrt{(|u|-2)_+}`$, by the hyperbolic cosine inequality. Cauchy-Schwarz applies to the mean over all embeddings, also when the inverse quadratic splits. If $`e^{2jH}\le(1-\epsilon)n`$, this height tends to zero. Were the degree of $`y`$ unbounded along a subsequence tending to infinity, Bilu's theorem would give $`\liminf\mathop{\mathrm{Tr}}y^2/n\ge2`$. For this lower limit use a bounded continuous truncation of $`|z+z^{-1}|^2`$ on the multiplicative group that agrees on the unit circle: its Haar mean is two. But (5) and the integral variance give $`\mathop{\mathrm{Tr}}y^2/n\le2-\epsilon+o(1)`$. [Bilu, Theorem 1.1](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf).

Thus $`\beta`$ has bounded degree along such a sequence. Its height tends to zero, so Northcott and Kronecker put it eventually among a fixed finite set of roots of unity. Trace preservation and (5) show that the normalized trace of $`y`$ tends to zero, hence equals zero eventually. This proves the ordinary-trace conclusion at the fixed-margin threshold.

If $`e^{2jH}/n\to0`$, (5) improves the upper bound for $`\mathop{\mathrm{Tr}}y^2/n`$ to $`1+o(1)`$. For $`y=\zeta_h+\zeta_h^{-1}`$ its first mean is $`2\mu(h)/\varphi(h)`$ and its second is $`2+2\mu(h')/\varphi(h')`$, where $`h'=h/\gcd(h,2)`$. Vanishing first mean requires $`\mu(h)=0`$. A second mean at most one forces $`h'=2`$ or $`3`$, since $`\varphi(h')\le2`$ and its Möbius value must be negative. Their only possibility with $`\mu(h)=0`$ is $`h=4`$, giving $`y=0`$. In particular the first $`J`$ iterates are all annihilated whenever $`e^{2JH}=o(n)`$. Sequential contradiction makes this uniform for every $`1\le j\le J`$.

## A nonzero trace that no smaller Salem power can match

For **every Salem number**, including a power of a smaller unit, a nonidentity semilinear positive unital trace-preserving endomorphism with $`T(R)\subseteq\mathcal O_F`$ requires
```math
 M(\alpha)\ \gg\ \frac{\sqrt n}{\log^{60}(3n)} .
\tag{6}
```
In particular below a fixed Mahler ceiling these integral maps disappear completely in large trace degree, without requiring $`T`$ to preserve the maximal order or the input power order under iteration. We use the two-height theorem on the output at a later power. The isolated dominant real place makes its ordinary trace strictly larger in absolute value than the traces of **all smaller powers on its primitive unit line**.

Write $`L_n=\log(3n)`$, $`E=\mathbb Q(\alpha)`$. Its norm-one units modulo torsion have rank one by Dirichlet: the extension of the degree-$`n`$ totally real trace field has just one split real place. The torsion is $`\{\pm1\}`$ since there is a real embedding. Choose the positive primitive unit $`\eta>1`$ at this place; then $`\alpha=\eta^r`$ for some $`r\ge1`$. Its other conjugates, apart from its inverse, have modulus one. It generates $`E`$ because a power does, and $`\eta+\eta^{-1}`$ generates $`F`$. Thus $`h_*=\log\eta\gg L_n^{-3}`$ by Voutier. Put
```math
 s_l=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(\eta^l+\eta^{-l}),\qquad l\ge1.
```
At each $`l`$ the unique exterior contribution after the reflection in (5) is $`e^{lh_*}-e^{-lh_*}`$; its error is $`O(\sqrt{n(L_n+l h_*)})`$ with absolute constant. Take the first $`j\ge1`$ with
```math
 e^{jH}\ \ge\ \frac{C\sqrt{nL_n}}{1-e^{-h_*}},
\tag{7}
```
where $`C`$ is a sufficiently large absolute constant. Suppose $`M(\alpha)\le\sqrt n/L_n^{60}`$. First crossing and the bound for $`h_*`$ give $`e^{jH}\ll n/L_n^{56.5}`$, so all error terms for $`l\le rj`$ are $`O(\sqrt{nL_n})`$. The exterior correction at $`rj`$ exceeds that at any $`1\le l<rj`$ by at least $`e^{jH}(1-e^{-h_*})`$. Taking $`C`$ large gives
```math
 0\lt s_{rj}\ll n/L_n^{56.5},\qquad s_{rj}>|s_l|\quad(1\le l\lt rj).
\tag{8}
```

For $`x=C_j(t)`$, $`y=T(x)`$, let $`\beta+\beta^{-1}=y`$. Once more its absolute Weil height is $`O(\sqrt{e^{jH}/n})\ll L_n^{-28.25}`$. Since $`y\in F`$, the joint field of $`\beta,\alpha`$ has degree at most $`4n`$. If they were multiplicatively independent, Pontreau would give $`h(\alpha)h(\beta)\gg 1/(n L_n^{26})`$. But $`h(\alpha)=H/(2n)\le L_n/(2n)`$, contradicting that lower bound. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

If $`\beta`$ is torsion, $`\mathbb Q(y)`$ is abelian. This field cannot equal $`F`$ at large degree in the current height range. A nonidentity automorphism would supply two distinct trace conjugates inside $`F`$, giving two independent inverse-pair lifts in a field of degree at most $`4n`$, again impossible by Pontreau. Any proper subfield $`D\subset F`$ has degree $`\ll H^2 L_n^{26}`$: choose two distinct trace sites over one $`D`$-embedding, whose lifts generate a field of degree at most $`4n^2/[D:\mathbb Q]`$, and apply the same two-height bound. Thus the nonzero ordinary trace of the integral $`y`$ must have absolute value at least $`n/[\,\mathbb Q(y):\mathbb Q\,]\gg n/L_n^{28}`$, contradicting (8).

In the remaining case nonzero powers of $`\beta`$ and $`\alpha`$ agree, after clearing any torsion. Every nonzero power of $`\alpha`$ generates $`E`$. Therefore $`E\subseteq F(\beta)`$; both extensions have degree at most two over $`F`$, so they coincide and $`\beta\notin F`$. The quadratic involution takes $`\beta`$ to its other root $`\beta^{-1}`$. It is an integral unit, hence $`\beta=\pm\eta^{\pm l}`$ for some $`l\ge1`$. A mixed stochastic row has absolute output strictly less than $`e^{jH}+e^{-jH}`$, the absolute maximum of the entries of $`x`$, attained at just one site. Evaluating at the expanding real place gives $`l<rj`$. Trace preservation now contradicts (8). This proves (6).

## Several real expanding pairs on a primitive unit line

Suppose $`F`$ is totally real. A unit on the norm-one line of $`\alpha`$ means a norm-one unit with a nonzero power equal up to torsion to a power of $`\alpha`$. These units form a rank-one group modulo torsion, even if the full norm-one group has higher rank. Say $`\alpha`$ is primitive on this line when it generates that quotient. There is a real embedding because $`H>0`$ and all trace sites are real, so the only torsion is $`\{\pm1\}`$. For every sequence of these primitive inputs with a nonidentity $`T`$ as above,
```math
 \liminf_{n\to\infty} H/\log n\ \ge\ 1/2 .
\tag{9}
```

Fix $`0<\delta<1/4`$ and assume $`H\le(1/2-\delta)\log n`$. Write $`g_i\ge0`$ for the positive log radius of the $`i`$th inverse pair and $`B_j=2\sum_i\sinh(jg_i)`$. The three-range first-passage proof for totally real trace fields, applied with the auxiliary subfield $`\mathbb Q`$, produces some $`j`$ with nonzero ordinary trace and $`B_j\ll_\delta n^{1-\delta/2}\log^2(3n)`$, $`jH\ll \sqrt n\log^2(3n)`$. Explicitly, for $`\max g_i\le1`$ it gives an even crossing with $`B_j\ll n^{3/4}\log(3n)`$. Up to $`\max g_i\le(1/4-\delta/4)\log n`$ the even crossing overshoots by at most $`2e^{2\max g_i}`$. Above that threshold, one place dominates; even for the odd crossing, superadditivity of $`\sinh`$ bounds the total absolute contributions from all other sites by $`2\sinh(j(H-\max g_i))`$, smaller than the dominant term. [The three ranges and the control of total real escape](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md#height-growth-with-a-nontrivial-correspondence).

Let $`j_0`$ be the *first* index with nonzero ordinary trace of $`x=C_{j_0}(t)`$. Since $`B_{j_0}\le B_j`$, the convexity and reciprocal lift used above give $`h(\beta)\ll\sqrt{B_{j_0}/n}\ll_\delta n^{-\delta/4}\log(3n)`$ for $`y=T(x)`$. The reflected-root error at $`j_0`$ is $`O(\sqrt{n(\log(2n)+jH)})`$, so $`0<|\mathop{\mathrm{Tr}}x|=o(n/L_n^{28})`$. The joint-field argument again rules out independence and the small subfield trace rules out torsion. The same quadratic extension and the primitive line condition give $`\beta=\pm\alpha^{\pm l}`$. There is only one site attaining the maximum absolute entry of $`C_{j_0}(t)`$: two real exterior roots of the same modulus would be equal up to sign and violate the torsion-quotient hypothesis. Strict mixing at that site gives $`1\le l<j_0`$, whereas all such powers have ordinary trace zero. This establishes (9).

For a nonprimitive input in this last argument, a map integral on the maximal order can be tested on the primitive generator's trace. With only the stated power-order clearing and several exterior pairs, the primitive-generator hypothesis in (9) remains. The Salem estimate (6) avoids it by using strict records on the entire primitive line. Existence of a nonidentity map with the required integrality remains an additional condition on the field.

## A single power detects an ideal denominator

The record index chosen in (7) depends only on the input field and generator. For any nonidentity positive unital trace-preserving rational linear endomorphism, with **no clearing assumption**, put $`y=T(C_j(t))`$ and let $`\mathfrak d_y=\{u\in\mathcal O_F:uy\in\mathcal O_F\}`$. If $`M(\alpha)\le\sqrt n/L_n^{60}`$, then
```math
 \log N_{F/\mathbb Q}\mathfrak d_y\ \gg\ \frac{n}{H\,L_n^{26}} .
 \tag{10}
```
Indeed at finite places the two inverse roots of $`X^2-yX+1`$ have log radii of absolute value $`\log^+|y|`$. At the real places write $`g(y_i)`$ for their common absolute log radius. The product formula applied to $`\beta`$ and $`\beta^{-1}`$ gives the exact identity
```math
 2h(\beta)=\frac{\log N\mathfrak d_y+\sum_i g(y_i)}{n}.
```
It holds also if the quadratic splits over $`F`$. A dependent $`\beta`$ is automatically a unit because a nonzero power equals a power of the unit $`\alpha`$. The trace and unique-maximum arguments therefore exclude both torsion and dependence exactly as before. Applying Pontreau from below now forces $`h(\beta)\gg1/(H L_n^{26})`$. The archimedean contribution to the last identity is $`O(L_n^{-28.25})`$ after division by $`n`$, which is smaller by a factor tending to zero. This proves (10) simultaneously for all such maps. With a primitive unit on a totally real trace field and $`H\le(1/2-\delta)\log n`$, the first nonzero power chosen in (9) gives the same lower bound for every map once $`n`$ is sufficiently large in terms of $`\delta`$.

[Exact strict-record and torsion-moment checks](verify_semilinear_power_records.gp).
