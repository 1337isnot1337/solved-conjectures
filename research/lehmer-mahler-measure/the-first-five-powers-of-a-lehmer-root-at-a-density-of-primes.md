# Binary growth at the first five powers of a Lehmer root and beyond

Let $`P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$, let $`\lambda=1.1762808\ldots`$ be its Salem root, and put $`b=\log_2\lambda=0.2342325\ldots`$. For $`x\in\mathbb F_p^\times`$ and $`n=\lfloor\log_2p\rfloor`$, write $`S_n(x)`$ for the binary subset sums of $`1,x,\dots,x^{n-1}`$. There is a set of primes of relative natural density $`63/160`$ on which every root $`x`$ of $`P`$ satisfies, simultaneously for all integers $`1\le k\le4\ln p`$,

```math
       \ln|S_n(x^k)|=\min(1,k b)\ln p+O(\ln\ln p).                       \tag{1}
```

The set consists of the primes admitting a root of this particular polynomial, after a density-zero deletion. Given any prescribed $`\eta(p)\ge0`$ tending to zero, we can also require that the order of every such root exceed $`p^{1/2+\eta(p)}`$. The set may depend on $`\eta`$.

For $`k=1,2,3,4`$ the exponents are $`b,2b,3b,4b`$. From $`k=5`$ through $`4\ln p`$, even the reciprocal of the fair collision probability is $`\gg p/(\ln p)^5`$. Thus the first four counts have product $`p^{10b+o(1)}`$. These four factors count independent choices of a sum at each multiplier. If the same binary word is read at all four multipliers, there are only $`2^n`$ words and the product does not count their joint outcomes.

For every $`x,k,n`$ with $`k,n\ge1`$, a binary word at $`x^k`$ gives a length-$`kn`$ word at $`x`$ by inserting zeros away from the multiples of $`k`$. Splitting the padded word into $`k`$ consecutive blocks of length $`n`$ expresses its value as a sum of $`k`$ scaled elements of $`S_n(x)`$. Thus $`|S_n(x^k)|\le |S_n(x)|^k`$ and
```math
             \prod_{k=1}^t |S_n(x^k)|\le |S_n(x)|^{t(t+1)/2}.
```
For $`1\le t\le4`$, (1) gives $`\tfrac12t(t+1)b\ln p+O(\ln\ln p)`$ for the logarithm of each side.

## The first four powers at every sufficiently large root prime

The conjugates of $`\lambda`$ consist of one reciprocal real pair and four complex pairs on the unit circle. The bounds $`1.176280\lt\lambda\lt1.176281`$ imply $`\lambda^4\lt2\lt\lambda^5`$. A proof from the trace polynomial and an exact arithmetic certificate are available in the [explicit primitive-root construction](a-primitive-root-with-fewer-than-a-quarter-power-of-ordinary-binary-sums.md#the-algebraic-relation-at-the-generator).

Fix $`1\le k\le4`$ and put $`t=\lambda^k`$. For two binary words of length $`n`$ their nonzero difference at $`t`$ has absolute norm in $`\mathbb Q(\lambda)`$ at most $`n^{10}\lambda^{kn}\lt p`$ for all sufficiently large $`p`$, because $`kb\lt1`$. Reduction at any root $`x`$ therefore preserves every equality between the words. The real binary sums at $`1\lt t\lt2`$ have maximum gap at most one. Indeed adjoining a translate by $`t^j`$ in the induction leaves a gap of at most one between the convex hulls, since $`t^j\le1+\sum_{i<j}t^i`$. The span gives at least $`t^n`$ sums. In the fixed Minkowski lattice the binary sums at $`t`$ lie in a box of side lengths $`O_k(t^n),O_k(1),O(n),\ldots,O(n)`$. Enlarge that box by one fixed bounded fundamental cell to bound the count by $`O_k(n^8 t^n)`$. These estimates prove (1) at the first four powers.

## All powers from five to logarithmic size on the same primes

On $`X\lt p\le2X`$ put $`L=\ln X`$. Split into the at most two possible widths. For each $`5\le k\le5L`$ every nonzero difference $`W`$ of binary words is nonzero at $`\lambda^k`$, because at its real embedding the largest differing term dominates the sum of the smaller terms. Its norm satisfies

```math
          \ln|N(W(\lambda^k))|\le10\ln n+kn\ln\lambda .
```

If $`W(x^k)=0`$ then $`p`$ divides this nonzero integer. Its dyadic prime divisors give at most $`O(k+1)`$ pairs $`(p,x)`$, since $`P`$ has at most ten roots. Now average over independent fair binary words at the fixed width, omitting the identical pairs whose total probability is $`2^{-n}`$. Write $`u_n(y)`$ for their probability of equality at $`y`$, including the identical pairs. Summing over the indicated $`k`$ and both widths gives

```math
  \sum_{X\lt p\le 2X}\ \sum_{P(x)=0}\ \sum_{5\le k\le5L}
                       (u_n(x^k)-2^{-n})\ll L^2 .
```

All terms are nonnegative. At most $`O(X/L^3)`$ primes in the dyad have any term above $`L^5/X`$. On the remaining primes $`u_n(x^k)\ll(\ln p)^5/p`$ for every $`5\le k\le4\ln p`$. Cauchy–Schwarz gives $`|S_n(x^k)|\ge1/u_n(x^k)`$, and $`|S_n(x^k)|\le p`$ gives the other side of (1). The argument also gives simultaneous injection at width eleven for the same powers after a further density-zero deletion. There are at most $`3^{11}-1`$ nonzero signed differences to test. Each now has norm with logarithm $`O(1+k)`$, so summing over $`k\le5L`$ excludes only $`O(L)`$ dyadic primes.

## The prime density and the multiplicative order

The Galois group acting on the ten roots of $`P`$ consists of all permutations of the five reciprocal pairs and every even set of flips within pairs. Among the $`16\cdot120`$ elements of this group, $`756`$ fix at least one root. For a permutation with $`f\lt5`$ fixed pairs the fraction of sign patterns fixing a root is $`1-2^{-f}`$. At the identity every even pattern fixes a root because there are five pairs. There are $`44,45,20,10,0,1`$ permutations with $`0,1,2,3,4,5`$ fixed pairs, respectively. The resulting Chebotarev density is $`756/1920=63/160`$. [Lalande, Galois group of Lehmer’s polynomial](https://matwbn.icm.edu.pl/ksiazki/aa/aa88/aa8828.pdf#page=1)

To impose the order bound, discard primes where some root has order at most $`Y=\sqrt X/L`$. Each such prime divides the product of $`|N(\lambda^j-1)|`$ for $`j\le Y`$. Its logarithm is $`O(Y^2+Y)=o(X)`$. For larger orders use that the order divides $`p-1`$. Put $`Z=(2X)^{1/2+\sup_{X<p\le2X}\eta(p)}`$. Ford's shifted-prime divisor estimate excludes $`o(X/L)`$ primes with a divisor of $`p-1`$ in $`(Y,Z]`$, since $`\ln(Z/Y)/\ln Y\to0`$. This leaves the stated density after also imposing (1). [Ford, Theorems 1(v) and 6](https://ford126.web.illinois.edu/wwwpapers/hxyz.pdf)

## Many walks with identical full spectra

Put $`L_p=\ln p`$. Among the primes $`k`$ in $`[2L_p,4L_p]`$, those dividing $`p-1`$ have total logarithmic weight at most $`\ln(p-1)`$. The prime number theorem gives total weight $`(2+o(1))L_p`$ in the interval. Thus $`\gg L_p/\ln L_p`$ such primes are coprime to $`p-1`$. Their powers $`y=x^k`$ are distinct generators of the subgroup generated by $`x`$, because its order exceeds $`4L_p`$.

On nonzero additive characters the affine bit walk is a weighted permutation with cycles the cosets of this subgroup. Each cycle has the same length and the same product of weights for every generator. This proves equality of the full eigenvalue multisets for $`x`$ and all these $`y`$. The same holds for the difference walk whose independent digits are $`B-B'`$. After deleting the physical state zero in each difference matrix, the first trace discrepancy is
```math
             \mathop{\rm Tr}(K_y^{11})-\mathop{\rm Tr}(K_x^{11})
                                =11/2^{19}.
```
Indeed the first eleven bits at $`y`$ are injective. At $`x`$, exact reduction and the degree of $`P`$ make $`\pm P`$ the only nonzero signed differences at width eleven, and both have probability $`2^{-20}`$. At all smaller widths the two return probabilities agree. The logarithmic cofactor identity then gives this first trace discrepancy with the indicated sign. At width $`n`$ the collision probability at $`x`$ exceeds the one at $`y`$ by a factor of at least $`p^{1-b}/O((\ln p)^{13})`$, using the support upper bound at $`x`$ and the collision bound at $`y`$. [Cofactor and trace calculation](a-primitive-root-with-fewer-than-a-quarter-power-of-ordinary-binary-sums.md#what-deleting-the-physical-vertex-zero-detects)

Formula (1) fixes the growth rates on this algebraic family. A uniform positive lower exponent at the original multiplier, over all the high-order multipliers required for Lehmer's conjecture, remains open.
