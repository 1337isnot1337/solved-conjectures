# Near-full binary entropy for prefixes of high-order roots of unity

Let $`\zeta`$ be a primitive $`r`$th root of unity and let $`W=\sum_{j=0}^{n-1}\epsilon_j\zeta^j`$, where the bits are independent and fair. Write $`S_n(\zeta)`$ for its support. All logarithms are natural. Uniformly as $`n\to\infty`$ and $`r/n\to\infty`$,

```math
               \max_y\Pr(W=y)=2^{-n+o(n)}.                              \tag{1}
```

Consequently every Rényi entropy of order in $`[0,\infty]`$, including the logarithm of the support size, is $`n\log2-o(n)`$. For a finite bound take $`P=\lfloor\tfrac14\log(r/(2n))\rfloor`$. There are absolute constants $`K,P_0`$ such that, for $`P\ge P_0`$ and $`n\ge2`$, the largest atom is at most $`4\exp[-n(\log2-h_2(\eta))]`$, where $`h_2(t)=-t\log t-(1-t)\log(1-t)`$ and $`\eta=4/\log(P/K)`$. The bound does not require $`\varphi(r)\ge n`$.

Fix $`C,\tau,\delta>0`$ with $`\delta<C\log2`$ and $`\delta+2\tau<1`$, and any function $`g(n)\to\infty`$. Outside $`O_{C,\tau,\delta,g}(X^{\delta+2\tau}\log\log X/\log X)`$ prime–multiplier pairs over $`X\lt p\le2X`$, every $`x\in\mathbb F_p^\times`$ with $`n g(n)\le\mathop{\mathrm{ord}}_p(x)\le p^\tau`$, $`n=\lceil C\log p\rceil`$, has more than $`p^\delta`$ ordinary binary subset sums on its first $`n`$ powers.

## Choosing the phases on a short interval

For any list $`v_1,\dots,v_m`$ in a free abelian group, a character means a homomorphism from the group to the unit circle. We will interpolate complex coefficients $`c_i`$ by choosing one character with

```math
        \mathop{\mathrm{Re}}\sum_i c_i\chi(v_i)
                       \ge (1-\xi)\sum_i |c_i|.                         \tag{2}
```

We prove (2) with $`\xi\le K/P`$ for our interval. The tensor rounding and phase adjustment below follow the finite argument of the Erdős Problems project. Restricting its initial slices to an interval and mapping their small-prime coordinates into the Eisenstein integers gives the dependence on $`r/n`$. [Tensor rounding and extension, §§2–4](https://erdosproblems.ai/wiki/research/erdos_774/routes/tensor_extraction) and [summation over primes](https://erdosproblems.ai/wiki/research/erdos_774/routes/prime_tensor_extraction).

First let $`s`$ be squarefree and consider $`l`$ consecutive powers of its primitive root, starting at any exponent. Put $`M=\prod_{q\mid s,\ q\le P}q`$ and suppose $`l\le s/M`$. The integral power lattice for each prime $`q\mid s`$ is free on $`q-1`$ of its $`q`$ roots, with the only generating relation that their sum is zero. The tensor product of these prime lattices maps isomorphically to $`\mathbb Z[\zeta_s]`$ under multiplication. The image contains all powers of $`\zeta_s`$ by the Chinese remainder theorem, and the ranks agree by the cyclotomic degree formula. Fixing the coordinates for every $`q>P`$ fixes the exponent modulo $`s/M`$, so at most one of our $`l`$ sites remains.

Write $`\omega=e^{2\pi i/3}`$. At each small prime take an additive map into $`\mathbb Z[\omega]`$ that sends all $`q`$ columns to sixth roots of unity. For $`q=2`$ take $`1,-1`$. For odd $`q`$ take $`1,\omega,\omega^2`$ and $`(q-3)/2`$ pairs $`1,-1`$. Their sum is zero, so the prescribed map exists. Tensor these maps and multiply their values in $`\mathbb Z[\omega]`$ (use the element $`1`$ when there are no small primes). The compressed configuration is contained in the six base columns of $`\mathbb Z[\omega]`$ tensored with the large-prime columns. A character on its ambient group pulls back to an original character. Each fully fixed large-prime slice is empty or a singleton sixth root, whose phase can be chosen arbitrarily. This proves (2) with zero loss separately on each initial slice.

At a released $`q`$-coordinate let $`W_q=\{z\in\mathbb R^q:\sum z_i=0\}`$, the space of real phase arrays in turns, and $`A_q=W_q\cap\mathbb Z^q`$. Its integer basis $`e_i-e_q`$, $`1\le i<q`$, has successive Gram determinants $`2,3,\ldots,q`$, since its Gram matrix is $`I+\mathbf1\mathbf1^T`$. The sum of the squared Gram–Schmidt lengths is $`q-1+H_{q-1}`$, where $`H_j=\sum_{i=1}^j1/i`$. The base phase space in six coordinates has rank two. Evaluating real linear functionals on the six base columns gives the integer period basis from the two coordinate functionals on $`1,\omega`$. These two columns occur, so the basis has full integral span. Each basis vector has squared norm $`4`$, and their combined Gram–Schmidt squared length is at most $`8`$.

At a stage with released primes $`J`$, the real phase arrays lie in the tensor product of the base phase space with the $`W_q`$, $`q\in J`$. An integer period basis consists of the tensor products of the indicated bases. Indeed the entries on $`1,\omega`$ and on the first $`q-1`$ sites in every other coordinate are free, and determine all remaining entries by integer linear relations. Every character has a real lift by choosing real lifts on those free coordinates. In lexicographic order the Gram–Schmidt vectors for the tensor basis are tensor products of the individual Gram–Schmidt vectors, by orthogonality and triangular change of basis.

For any fixed real lift in turns, subtract integral multiples of the basis vectors in reverse Gram–Schmidt order. At each step round the current orthogonal coefficient to its neighboring integers with conditional mean the coefficient. The residual orthogonal coefficients are centered, mutually uncorrelated, and have variance at most $`1/4`$, since each is centered conditionally on the choices at larger indices. At any array entry the residual second moment is at most one quarter the sum of the squared Gram–Schmidt entries there. Randomly permute the sites independently in each prime coordinate before rounding. The period lattice is invariant, and transitivity makes the average sum of squares at any prime coordinate equal to the sum of its squared lengths divided by $`q`$. At each of the six base entries use the bound $`8`$. Thus every torus point has a random radian lift $`Z`$ with mean zero and, at every entry,

```math
         \mathbb E Z_i^2\le Q_J=8\pi^2\prod_{q\in J}
             \frac{q-1+H_{q-1}}q .                                      \tag{3}
```

Now release a new prime $`q`$. In a fixed remaining slice choose characters $`g_1,\ldots,g_q`$ separately for its $`q`$ children using the previous interpolation bound. A $`q`$-tuple of old characters extends to a character on the new tensor product exactly when its coordinatewise product is the identity. This follows by freely assigning the first $`q-1`$ characters and using the single sum relation. Take the lift $`Z`$ of $`(\prod_j g_j)^{-1}`$ from (3). Multiplying every $`g_j`$ by $`\exp(iZ/q)`$ makes the tuple admissible. Since $`\mathop{\mathrm{Re}}(ze^{it})\ge\mathop{\mathrm{Re}}z-t\mathop{\mathrm{Im}}z-|z|t^2/2`$, its expected total real part loses at most $`Q_J/(2q^2)`$ times the sum of the absolute coefficients. Some outcome realizes that bound. This works in every remaining slice, including those with empty children.

## Summing the losses

Set $`\beta=\log(3/2)>0`$. Convexity of $`1/t`$ gives $`H_{q-1}-1\le\int_{3/2}^{q-1/2}dt/t\le\log q-\beta`$. We use the elementary prime estimates

```math
 \sum_{q\le z}\frac{\log q}{q}=\log z+O(1),\qquad
 \sum_{q\le z}\frac1q=\log\log z+c+O(1/\log z).
```

For completeness, the binomial bound $`\binom{2k}{k}\le4^k`$ gives $`\psi(2k)-\psi(k)\le2k\log2`$, and summing at powers of two gives $`\psi(z)\le4z`$ for $`z\ge2`$. Here $`\psi(z)=\sum_{m\le z}\Lambda(m)`$. Taking logarithms of $`k!`$ gives $`\sum_{m\le k}\Lambda(m)/m=\log k+O(1)`$ since replacing $`\lfloor k/m\rfloor`$ by $`k/m`$ costs at most $`\psi(k)`$. The higher prime powers contribute a bounded amount, giving the first estimate. Partial summation gives the second. Counting primes above $`\sqrt z`$ via $`\psi(z)`$ gives $`\pi(z)\ll z/\log z`$.

The factors in (3) are at least one, so use the product over all primes in $`(P,q)`$. The prime estimates and $`\log(1+t)\le t`$ give

```math
 Q_J\ll \frac qP\left(\frac{\log P}{\log q}\right)^\beta,
 \qquad
 \sum_{q>P}\frac1{q(\log q)^\beta}\ll_\beta(\log P)^{-\beta}.           \tag{4}
```

The second inequality follows by partial summation with $`\pi(z)\ll z/\log z`$. Thus the sum of the interpolation losses is at most $`K/P`$ for an absolute $`K`$.

For arbitrary $`r`$ put $`s=\mathop{\mathrm{rad}}(r)`$ and $`k=r/s`$. The $`k`$ subspaces $`\zeta_r^a\mathbb Q(\zeta_s)`$, $`0\le a<k`$, are in direct sum: their span is the full field and $`\varphi(r)=k\varphi(s)`$. Their integral power lattices also sum directly. The sites of the prefix in each family become a consecutive interval of length $`l\le\lceil n/k\rceil`$ at $`\zeta_s`$. Singletons allow arbitrary interpolation. Whenever $`l\ge2`$, we have $`l\le2n/k`$, hence $`s/l\ge r/(2n)`$. Since $`\prod_{q\le P}q\le e^{4P}\le r/(2n)`$, the squarefree construction applies. Characters chosen independently in all the summands combine, giving (2) with $`\xi\le K/P`$.

## From phase interpolation to a bound on every fiber

On the binary cube with normalized counting measure use the Walsh character basis indexed by $`a\in\{0,1\}^n`$. For each $`a`$, apply (2) to $`c_j=(-1)^{a_j}`$, and set $`f_a(\epsilon)=\chi(\sum_j\epsilon_j\zeta^j)`$. This is a unit vector in $`L^2`$. Its squared Walsh coefficients are a product probability distribution: at site $`j`$, the probabilities for indices $`0`$ and $`1`$ are $`|1+\chi(\zeta^j)|^2/4`$ and $`|1-\chi(\zeta^j)|^2/4`$. The expected Hamming distance from $`a`$ is at most $`\xi n/2`$ by (2).

For $`\eta=4/\log(P/K)<1/2`$, the probability outside the Hamming ball $`B_a`$ of radius $`\lfloor\eta n\rfloor`$ is at most $`(eK/(2P\eta))^{\eta n}\le4^{-n}`$ for large enough $`P`$. The first inequality is the exponential-moment bound for independent indicators of total mean at most $`Kn/(2P)`$. Let $`v`$ be the indicator of a nonempty output fiber divided by the square root of its mass $`w`$. Since $`f_a`$ has a single unimodular value on the fiber, $`|\langle v,f_a\rangle|=\sqrt w`$. Orthogonally projecting to the Walsh frequencies in $`B_a`$ therefore gives $`\|\Pi_{B_a}v\|_2\ge\sqrt w-2^{-n}\ge\sqrt w/2`$ for $`n\ge2`$, using $`w\ge2^{-n}`$. Each frequency lies in the same number of balls. Summing the squared inequalities over $`a`$ gives

```math
            2^n w/4\le |B_0|\le \exp(n h_2(\eta)).
```

This proves (1) and the finite estimate. The opposite bound $`\max_y\Pr(W=y)\ge2^{-n}`$ follows by selecting a single word.

## A set of genuinely free sites

The same interval contains a dissociated subset of $`(1-o(1))n`$ sites. Here dissociated means that all binary sums on the selected sites are distinct. Take independent uniform digits in $`\{0,\ldots,Q-1\}`$, $`Q\ge3`$, with sum $`W_Q`$ and collision probability $`J_Q`$. Put $`L=\log P`$ and suppose $`3\le Q\le\sqrt L`$. In (2) prescribe arbitrary $`Q`$th root phases $`e^{2\pi i a_j/Q}`$. In the Fourier basis of $`(\mathbb Z/Q)^n`$ the squared spectrum of the resulting character of the word is again a product. If its phase error at site $`j`$ is $`t_j`$, the matching frequency has mass $`|Q^{-1}\sum_{u=0}^{Q-1}e^{iut_j}|^2`$. Since $`1-\cos(bt)\le b^2(1-\cos t)`$ for every integer $`b`$, the total expected number of mismatches is at most $`Q^2 K n/P`$. Take $`\lambda=8\log(2Q)/L`$. Uniformly for $`Q\le\sqrt L`$ and sufficiently large $`P`$, we have $`\lambda<1/2`$ and $`\log(\lambda P/(eKQ^2))\ge L/2`$. The exponential-moment bound puts mass at most $`Q^{-2n}`$ outside a ball of radius $`\lfloor\lambda n\rfloor`$. The same normalized fiber argument, now with $`Q^n`$ target frequencies and $`w\ge Q^{-n}`$, gives

```math
 \log(Q^n J_Q)\le\log(Q^n\max_y\Pr(W_Q=y))
 \le \log4+n[h_2(\lambda)+\lambda\log(Q-1)]
 \ll 1+ n\frac{(\log L)^2}{L}.                                          \tag{5}
```

The ball size bound counts the nonmatching positions and the $`Q-1`$ nonmatching symbols there.

A *signable* support is one admitting a return with each occupied coefficient $`1`$ or $`-1`$. Set $`z=1-1/Q`$. In the exact expansion of $`Q^n J_Q`$ in digit differences, each fixed signed return on a support $`T`$ contributes $`z^{|T|}`$: a difference $`0`$ has $`Q`$ ordered digit pairs, and each difference $`\pm1`$ has $`Q-1`$. Thus the sum of $`z^{|T|}`$ over signable supports, including the empty one, is at most $`Q^n J_Q`$.

Select each site independently with probability $`\theta=1-2/Q`$. Within the selection repeatedly remove disjoint nonempty signable supports until the remaining sites are dissociated. Their removed union $`T`$ is signable by adding the signed returns. The probability that any given $`T`$ is the removed union is at most $`\theta^{|T|}`$ since all its sites had to be selected. Consequently $`\mathbb E (z/\theta)^{|T|}\le Q^n J_Q`$. Jensen's inequality, (5) and $`\log(z/\theta)\ge 1/Q`$ give a selection with at least

```math
       n-2n/Q-O\!\left(Q+ n Q(\log L)^2/L\right)
```

sites left. Choosing $`Q=\lfloor\min(\sqrt n,\sqrt L/\log L)\rfloor`$ for sufficiently large $`n,P`$ shows that the discarded fraction is $`O(n^{-1/2}+\log L/\sqrt L)`$. All constants are uniform in the order.

## Transfer to prime cycles

Fix a dyadic interval and one of its $`O_C(1)`$ widths. For two independent fair words let $`F`$ be their signed polynomial difference. If $`F(\zeta_r)\ne0`$, multiplication by $`F`$ in $`\mathbb Z[T]/\Phi_r`$ has a nonzero integer determinant of absolute value at most $`n^{\varphi(r)}`$. At any prime $`p`$ each distinct root of order $`r`$ where $`F`$ vanishes modulo $`p`$ costs one factor of $`p`$ in this determinant. Indeed evaluation at the distinct common roots gives independent null functionals modulo $`p`$, and Smith normal form accounts for their multiplicity. If $`F(\zeta_r)=0`$, the same pair agrees at every mark of order $`r`$. Writing $`J_n(v)`$ for the collision probability of two fair words at $`v`$, averaging over $`F`$ gives, for any finite collection of orders $`\mathcal R`$,

```math
 \sum_{X\lt p\le2X}\ \sum_{\mathop{\mathrm{ord}}_p(x)\in\mathcal R}
       [J_n(x)-J_n(\zeta_{\mathop{\mathrm{ord}}_p(x)})]
       \le \frac{\log n}{\log X}\sum_{r\in\mathcal R}\varphi(r).        \tag{6}
```

All differences in brackets are nonnegative. On the prescribed order range (1) bounds the native collision probability by $`2^{-n+o(n)}=o(X^{-\delta})`$. A modular support of size at most $`p^\delta`$ gives $`J_n(x)\ge p^{-\delta}`$ by Cauchy–Schwarz. Taking $`r\le(2X)^\tau`$ in (6) and summing the $`O_C(1)`$ widths proves the stated count. When $`\varphi(r)\ge n`$ the native words are already distinct by degree. The phase estimate supplies the same limiting exponent for the orders with $`\varphi(r)<n`$ whenever $`r/n\to\infty`$. [A weighted resultant bound for two rationally related multipliers](weighted-binary-collisions-at-two-rationally-related-multipliers.md)

For a statement about individual bits, in each order $`r`$ and width $`n`$ fix one native dissociated set and take any $`m`$ of its sites. Every nonzero signed difference on these sites is nonzero natively. The determinant argument therefore bounds the number of prime–multiplier pairs where that *same set of sites* fails by at most

```math
      (3^m-1)\frac{\log n}{\log X}\sum_{r\in\mathcal R}\varphi(r)
```

for each width, provided the selections all have size $`m`$. Given any $`\varepsilon>2\tau`$, this supplies $`m=\min((1-o(1))n,\lfloor(\varepsilon-2\tau)\log X/\log3\rfloor)`$ free sites outside $`O_C(X^\varepsilon\log\log X/\log X)`$ prime–multiplier pairs in the same range. More precisely, use the minimum of the floor and the native mask sizes provided above for the relevant orders at that width. Taking $`\varepsilon<1`$ gives a power saving and retains every fixed fraction below $`\min(1,(1-2\tau)/(C\log3))`$. This direct transfer pays for all ternary differences, while the support estimate in (6) averages binary word pairs.

## A linear order cutoff can lose a fixed proportion

For $`n\le r`$ let $`d=\varphi(r)`$. In the Minkowski embedding of $`\mathbb Z[\zeta_r]`$, scale the real and imaginary coordinates at each complex place by $`\sqrt2`$. The squared norm is then the sum over all $`d`$ primitive embeddings and the lattice covolume is $`\sqrt{|\Delta_r|}`$. After centering the binary cube, Parseval on the *full* $`r`$-point Fourier transform bounds the radius of the embedded prefix by $`\sqrt{rn}/2`$. The half-open centered fundamental cell on the first $`d`$ powers has radius at most $`\sqrt{rd}/2`$ by the same identity for real coefficients of magnitude at most $`1/2`$. The cells around distinct sums have disjoint interiors. Dividing the volume of the enlarged ball by the covolume and using the cyclotomic discriminant formula $`|\Delta_r|=r^d\prod_{q\mid r}q^{-d/(q-1)}`$ gives

```math
 \log |S_n(\zeta_r)|\le\frac d2\left[
    \sum_{q\mid r}\frac{\log q}{q-1}
    +2\log(1+\sqrt{n/d})+\log(\pi e/2)\right].                         \tag{7}
```

For the discriminant formula one may take the norm of the derivative of $`(T^{q^a}-1)/(T^{q^{a-1}}-1)`$ at a primitive prime-power root: the denominator there has norm $`q^{q^{a-1}}`$. The embedding matrix on the product bases for coprime prime powers is a tensor product, giving the displayed formula in general. The unit $`d`$-ball has volume at most $`(2\pi e/d)^{d/2}`$, by integrating a Gaussian. Take $`r=\prod_{q\le y}q`$ and $`n\sim r/c`$ for a fixed $`c\ge1`$, with $`n\le r`$. The sum in (7) is $`\log y+O(1)`$ by the prime estimates above, and Mertens' product theorem gives $`d/r\sim e^{-\gamma}/\log y`$. Thus $`n^{-1}\log|S_n(\zeta_r)|\le c e^{-\gamma}/2+o(1)`$. At $`c=1`$ this is below $`0.281`$ per bit, compared with $`\log 2`$ in (1). The estimate leaves room for a fixed positive exponent.

The obstruction passes to prime cycles. For fixed $`C>0`$ take $`X=\tfrac12\exp((\lfloor r/c\rfloor-1)/C)`$ so that $`n_p=\lceil C\log p\rceil\le r/c`$ and $`n_p\sim r/c`$ throughout the dyad. Since $`r\asymp_{C,c}\log X`$ for fixed $`c`$, Siegel–Walfisz gives $`\gg X/(\varphi(r)\log X)`$ primes there with $`p\equiv1\pmod r`$. Each has elements of order $`r`$ and every such element satisfies the same upper bound (7) by reduction. Hence, when $`\delta>C c e^{-\gamma}/2`$, the count of primes admitting a mark of order at least $`c n_p`$ and support at most $`p^\delta`$ is $`X^{1-o(1)}`$ on these dyads. [Walfisz, *Zur additiven Zahlentheorie II*](https://doi.org/10.1007/BF01218882)
