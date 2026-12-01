# Three radicals identify almost every starting integer

**Partial theorem, working proof, 1 December 2026.** Let $`E(X)`$ be the number of positive integers $`x\le X`$ for which **some** positive integer $`y\ne x`$ satisfies $`\mathrm{rad}(x+i)=\mathrm{rad}(y+i)`$ for $`i=0,1,2`$. There is no height restriction on $`y`$. Then

```math
E(X)=o(X).
```

The proof below also gives $`E(X)\ll X/\log\log\log X`$ for sufficiently large $`X`$. This allows an infinite exceptional set of density zero. Erdős #850 asks whether even one pair exists. The earlier height-bounded pair count of Lebowitz-Lockard and the [bound by separation](bounded-difference.md) do not by themselves control the partner at arbitrary height. [Erdős #850](https://www.erdosproblems.com/850) · [Lebowitz-Lockard, Theorem 6](https://arxiv.org/abs/2507.09899)

## 1. A necessary condition involving only the given start

Write $`s_i`$ for the positive squarefree representative of $`(y+i)/(x+i)`$ modulo rational squares. It divides $`x+i`$ because the prime supports agree. The [Pell argument](pell-squareclasses.md) implies that the three $`s_i`$ are pairwise distinct. Choose an $`i`$ with $`s_i>1`$. Put $`n=x+i`$, $`s=s_i`$, and let $`h_1,h_2`$ be the differences from $`i`$ to the other two offsets. The possible unordered shift sets are $`\{1,2\}`$, $`\{-1,1\}`$ and $`\{-2,-1\}`$.

At every prime $`p\ge5`$ of $`n+h_j`$ one has $`(s/p)=1`$, where the parentheses denote the Legendre symbol. Indeed $`p\mid y-x`$ by the support equality at that neighbor, $`p\nmid n`$, and $`(y+i)/(x+i)`$ is one modulo $`p`$. We will bound the set of $`n\le X`$ admitting *any* squarefree divisor $`s>1`$ with these two residue conditions. Fixed translations of the input range and a finite union do not affect the assertion for $`E`$.

Write $`n=mv`$, where $`m=\min(s,n/s)`$ and $`v=n/m`$, so $`m\le\sqrt X`$. In the case $`m=s`$ use $`c_1=c_2=1`$. In the case $`m=n/s`$ use $`c_j=-h_j`$. At any $`p\ge5`$ of $`n+h_j`$ we have $`p\nmid mv`$ and

```math
\left(\frac{c_j m}{p}\right)=1.
```

For the second case this follows from $`ms=n\equiv-h_j\pmod p`$ and the fact that a quadratic character takes the same value on a unit and its inverse. We count both choices of the constants separately.

## 2. A simultaneous lower bound for the number of testing primes

Let $`V(n,z)`$ count the primes $`5\le p\le z`$ dividing $`(n+h_1)(n+h_2)`$. For uniformly sampled $`1\le n\le X`$ and $`z\le X^{1/4}`$,

```math
\mathbb E V(n,z)=2\log\log z+O(1),\qquad
\mathrm{Var}(V(n,z))\ll 1+\log\log z.
```

For each prime exactly two residues of $`n`$ are counted. For distinct primes $`p,q`$ there are four residues modulo $`pq`$ by the Chinese remainder theorem. Counting each residue has an error of at most one integer, so the total error in the second-moment calculation is $`O(1+\pi(z)^2/X)`$. Mertens' estimate for the reciprocal primes gives the displayed formulas.

Uniformly for $`z_0`$ sufficiently large, outside a set of $`O(X/\log\log z_0)`$ integers one has

```math
V(n,z)\ge1.95\log\log z
\quad(z_0\le z\le X^{1/4}).
```

Indeed use grid points $`\log\log z_j=(1.01)^j\log\log z_0`$, stopping before $`z_j`$ exceeds $`X^{1/4}`$. Chebyshev bounds the exceptional probability for $`V(n,z_j)<1.98\log\log z_j`$ by $`O(1/\log\log z_j)`$. The geometric series sums to $`O(1/\log\log z_0)`$. Monotonicity fills the intervals since $`1.98/1.01>1.95`$. This exceptional set is removed **once**, before summing over the possible divisors of $`n`$.

## 3. A second moment over factorizations

Take $`M\le m<2M`$ in a dyadic interval with $`M\le\sqrt X`$. Enlarge the range of $`(m,v)`$ to the rectangle $`M\le m<2M`$, $`1\le v\le\lfloor X/M\rfloor`$. It contains at most $`X`$ pairs and both side lengths are at least $`M`$. For sufficiently large $`M`$ set

```math
z=\exp\left(\frac{\log M}{100\log\log M}\right),
\qquad R=\lceil2\log\log z\rceil .
```

For each prime $`5\le p\le z`$ define a real-valued function on the rectangle by

```math
u_p(m,v)=\sum_{j=1}^2
 {\boldsymbol{1}}_{mv\equiv-h_j\pmod p}
 \left(\frac{c_jm}{p}\right).
```

It takes values $`-1,0,1`$. On the complete square of residues modulo $`p`$ its mean is **zero**. For each $`j`$ and each nonzero $`m`$ the congruence gives exactly one $`v`$, and the nontrivial quadratic character sums to zero over $`m`$. The congruences for the two shifts are disjoint, so the mean of $`u_p^2`$ is $`2(p-1)/p^2`$.

Use the real polynomial

```math
B(m,v)=\sum_{\substack{S\subseteq\{p:5\le p\le z\}\\ |S|\le R}}
 2^{-|S|}\prod_{p\in S} u_p(m,v).
```

Over the rectangle, $`\mathbb E B^2\ll (\log z)^{1/2}`$. To check this, expand the square. For subsets $`S,T`$, the summand has modulus of periodicity $`Q=\prod_{p\in S\cup T}p\le z^{2R}`$. The difference between its rectangular average and its complete average is $`O(Q/M)`$, by tiling with complete squares of side $`Q`$ and bounding the uncovered strips. Each product has absolute value at most one. There are at most $`z^R`$ possible subsets since their distinct squarefree products are integers up to $`z^R`$. Thus the total incomplete-period error is $`O(z^{4R}/M)=o(1)`$ with the chosen $`z,R`$. On the complete period the Chinese remainder theorem makes all terms with $`S\ne T`$ vanish. The diagonal terms sum to at most

```math
\prod_{5\le p\le z}\left(1+\frac{1}{4}\frac{2(p-1)}{p^2}\right)
\ll (\log z)^{1/2}.
```

For a factorization coming from a divisor $`s`$ as in Section 1, every nonzero $`u_p`$ is **positive**. For an $`n`$ retained in Section 2 there are at least $`T=\lfloor1.95\log\log z\rfloor`$ such primes, provided $`z\ge z_0`$. As $`T\le R`$, summing over all subsets of any $`T`$ of them gives $`B(m,v)\ge (3/2)^T`$. There is no cancellation in the other summands on these particular factorizations. The second-moment bound therefore counts at most

```math
O\left(X(\log z)^{1/2-3.9\log(3/2)}\right)
\ll X(\log M)^{-1.04}
```

such factorizations in the box. The last inequality follows since $`3.9\log(3/2)-1/2>1.08`$ and $`\log z=\log M/(100\log\log M)`$. The exponent exceeding one is what permits summation over **all** dyadic boxes, including boxes much smaller than a fixed power of $`X`$.

## 4. The small factor and the density conclusion

Choose a sufficiently large dyadic cutoff $`M_0`$ and let $`z_0=\exp(\log M_0/(100\log\log M_0))`$. Summing Section 3 over $`M=2^jM_0`$ contributes $`O(X/(\log M_0)^{0.04})`$. We already removed $`O(X/\log\log z_0)`$ starts. It remains to bound $`m<M_0`$.

For each fixed $`m`$ in the first case, $`m=s>1`$ is squarefree, so it defines a nonprincipal quadratic character. In the second case at least one $`c_jm`$ is a nonsquare in the rationals: otherwise $`h_1/h_2`$ would be a rational square, which fails for each of the three shift sets. Thus in either case there is a nonprincipal quadratic character and a position $`j`$ such that no inert prime $`p\ge5`$ away from its conductor can divide $`n+h_j`$. The reciprocal sum of these primes diverges by the prime number theorem in fixed progressions. Excluding that one residue for successive finite sets of primes proves density zero by the Chinese remainder theorem. For fixed $`M_0`$ the union over these $`m`$ still has density zero. Taking the upper limit in $`X`$ and then letting $`M_0`$ tend to infinity proves $`E(X)=o(X)`$.

For the claimed quantitative version take $`M_0`$ dyadic between $`\log X`$ and $`2\log X`$. For each smaller $`m`$, use the same nonprincipal quadratic character, whose conductor is $`O(m)`$. In the progression $`n=mv`$, uniformly omit one residue of $`v`$ at every inert prime between $`\exp(\sqrt{\log X})`$ and $`X/m`$. Siegel–Walfisz and partial summation give their reciprocal sum as $`(1/4)\log\log X+O(1)`$, by the argument in the [small-square-class sieve](small-squareclass-sieve.md). The upper-bound sieve thus gives $`O((X/m)(\log X)^{-1/4})`$ per $`m`$. Summing costs $`O(\log\log X)`$, and the main error from the typicality step is $`O(X/\log\log\log X)`$. The quantitative constant need not be effective.

## Remaining gap

The proof discards atypical starts and bounds the proportion of admissible factorizations. It cannot exclude every such factorization. For instance $`n=56`$, $`h_1=1`$, $`h_2=2`$ and $`s=7`$ satisfy the two character conditions. The corresponding positive primes at least five are 19 and 29, and 7 is a square modulo both. An argument for the full conjecture must use more than this one-column condition or exclude a compatible second start by other means.
