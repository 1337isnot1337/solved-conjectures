# A primitive root with fewer than a quarter-power of ordinary binary sums

Put $`p=39\cdot2^{10217}+1`$ and $`n=\lfloor\log_2p\rfloor=10222`$. There is a generator $`x`$ of $`\mathbb F_p^\times`$ such that

```math
 p^{0.234}
 \ <\ \left|\left\{\sum_{j=0}^{n-1}\epsilon_j x^j:\epsilon_j\in\{0,1\}\right\}\right|
 \ <\ p^{0.246}.                                                         \tag{1}
```

At this same prime all eight eighth roots of two are primitive and each has more than $`p^{0.998}`$ sums. Their affine transition matrices have exactly the same eigenvalues as the one at $`x`$.

The certificate gives the residue in hexadecimal and verifies primality, full multiplicative order and the arithmetic inequalities below using the Python standard library. The powers in (1) are consecutive. As $`p\equiv1\bmod4`$, the four distinct generators $`x,x^{-1},-x,-x^{-1}`$ all give the same count. Reversing the bits and scaling handles inversion. Complementing the bits at just the odd positions handles negation up to translation. [Exact certificate](verify_primitive_lehmer_subset_sums.py)

## The algebraic relation at the generator

Use Lehmer's polynomial $`P(T)=T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$. The three prime divisors of $`p-1`$ are $`2,3,13`$. For the supplied $`x`$, the certificate verifies $`P(x)=0\bmod p`$, $`x^{p-1}=1\bmod p`$, and
```math
                 \gcd(x^{(p-1)/q}-1,p)=1\qquad(q=2,3,13).
```
For any prime divisor $`r`$ of $`p`$, the latter congruences force the order of $`x`$ modulo $`r`$ to be $`p-1`$. Thus $`r\ge p`$, proving that $`p`$ is prime and that $`x`$ is primitive. The prime was selected from the listed exponents for the multiplier $`39`$. [OEIS A002269](https://oeis.org/A002269)

Write $`T^{-5}P(T)=Q(T+T^{-1})`$, where $`Q(v)=v^5+v^4-5v^3-5v^2+4v+3`$. The reduction of $`Q`$ modulo two has no root in $`\mathbb F_2`$, and its remainder modulo $`v^2+v+1`$ is $`v`$. A reducible quintic over $`\mathbb F_2`$ must have a factor of degree at most two, so $`Q`$ is irreducible. Set $`l=1.176280`$ and $`u=1.176281`$, both taken as exact rationals. At $`-2,-3/2,-1,0,1`$ the signs of $`Q`$ alternate starting with minus. At $`l+1/l,u+1/u`$ they are minus and plus. Thus four roots are in $`(-2,2)`$ and one is $`v_0>2`$. In the totally real field $`\mathbb Q(v_0)`$, the element $`v_0^2-4`$ has negative real conjugates, so it is not a square. The larger root $`\lambda`$ of $`T^2-v_0T+1`$ has degree ten and minimal polynomial $`P`$. It satisfies $`l<\lambda<u`$. Its conjugates consist of $`\lambda,\lambda^{-1}`$ and four pairs on the unit circle.

Reduction at $`x`$ sends the native binary sums at $`\lambda`$ onto the modular sums. In fact their equality partitions coincide. The absolute norm of a nonzero difference of two native words is at most $`n^{10}\lambda^n`$. From $`n^{20}<2^n`$ and $`\lambda<\sqrt2`$, this is strictly below $`2^n\le p`$. No nonzero difference can vanish on reduction.

## Bounding all binary sums without enumerating them

In the two real embeddings, all native sums lie in intervals of lengths at most $`\lambda^n/(\lambda-1)`$ and $`\lambda/(\lambda-1)`$, respectively. In each complex embedding translate by half the all-ones word. Each centered sum has modulus at most $`n/2`$, so both its real and imaginary parts lie in intervals of length $`n`$. The product of our ten coordinate widths is at most
```math
 V=\frac{\lambda}{(\lambda-1)^2}\lambda^n n^8 .
```

Cut each of the ten intervals into $`b=\lfloor(16V)^{1/10}\rfloor+1`$ equal pieces. Two sums in the same cell have a difference of absolute algebraic norm at most $`16V/b^{10}<1`$. The factor $`16`$ comes from bounding the squared complex modulus by twice the squared side length in each of four complex planes. The norm of a nonzero algebraic integer is a nonzero integer, so each cell contains at most one sum. Since $`(16V)^{1/10}>16`$ and $`(17/16)^{10}<2`$, the support has size at most $`b^{10}<32V`$. The certificate checks $`\lambda/(\lambda-1)^2<41`$, $`u^{10000}<2^{2343}`$ and $`(1312 n^8)^{10000}<2^{117 n}`$, proving the strict upper bound in (1).

For the lower bound, the ordered set of native sums at $`1<\lambda<2`$ has maximum gap at most one. To pass from $`r`$ bits to $`r+1`$, adjoin a translate by $`\lambda^r`$. This translate begins at most one unit past the end of the original interval because $`\lambda^r\le1+\sum_{j<r}\lambda^j`$. The two sets therefore leave no gap longer than one in their combined interval. Induction gives at least $`1+\sum_{j<n}\lambda^j\ge\lambda^n`$ distinct sums. The certificate checks $`l^{10000}>2^{2342}`$ and $`2342 n>2340(n+1)`$, so exact reduction gives more than $`p^{0.234}`$ sums.

## Primitive generators at the same prime with nearly full growth

Each of the eight solutions of $`y^8=2\bmod p`$ is primitive and satisfies $`|S_n(y)|>p^{0.998}`$. The certificate verifies that the order of $`2`$ is exactly $`(p-1)/8`$. In terms of any primitive base the exponent of $`2`$ is $`8v`$ with $`\gcd(v,(p-1)/8)=1`$. The congruence $`8b\equiv8v\bmod(p-1)`$ has eight solutions. Every such $`b`$ is coprime to $`p-1`$, since $`2,3,13`$ all divide $`(p-1)/8`$.

Use just the first $`m=10204=8\cdot1275+4`$ binary sites at $`y`$, and write $`\gamma=2^{1/8}`$. A difference of two words at $`\gamma`$ can be written $`W=\sum_{j=0}^7 a_j\gamma^j`$. The first four integers $`a_j`$ have absolute value less than $`2^{1276}`$, and the last four less than $`2^{1275}`$. Distinct words give a nonzero $`W`$ since binary positional expansion is unique on each lane and $`T^8-2`$ is Eisenstein. Parseval over the eight complex conjugates and the arithmetic-geometric mean bound give
```math
 |N(W)|\le\left(\sum_{j=0}^7 2^{j/4} a_j^2\right)^4
 <2^{10200}\left(6\sum_{j=0}^3 2^{j/4}\right)^4<2^{10220}\lt p.
```
The sum of the four weights is $`1/(2^{1/4}-1)<16/3`$. Thus every one of the $`2^{10204}`$ words is recovered exactly at each $`y`$, proving the bound.

In fact more than 97 percent of the primitive generators have over $`p^{0.998}`$ sums. For two distinct binary words their polynomial difference has degree at most $`n-1`$, giving at most $`n-1`$ roots among the $`\varphi(p-1)`$ generators. Averaging independent fair pairs, the mean collision probability is at most $`2^{-n}+(n-1)/\varphi(p-1)<34000/p`$. A support of size at most $`p^{0.998}`$ forces collision probability at least $`p^{-0.998}`$. Markov's inequality bounds its proportion by $`34000p^{-0.002}<3/100`$.

All the affine walks $`z\mapsto az+B`$, with $`a`$ primitive and $`B`$ a fair bit, have the same eigenvalues on nonconstant functions. On additive characters $`e_p(hz)`$ the transition sends $`h`$ to $`ha`$ with weight $`(1+e_p(h))/2`$. The single cycle has length $`p-1`$ and weight product $`2^{-(p-1)}`$ since $`\prod_{h=1}^{p-1}(1+e_p(h))=\Phi_p(-1)=1`$. Consequently all these transition matrices have the same spectrum on nonconstant functions $`\{\tfrac12 e^{2\pi i j/(p-1)}:0\le j<p-1\}`$. Every annular or angular count of these nonconstant eigenvalues agrees across the two growth regimes. The collision probability and the singular values of the $`n`$-step transition can distinguish them.

## What deleting the physical vertex zero detects

For the difference walk let $`D_a`$ be the transition matrix of $`z\mapsto az+B-B'`$, where the bits are independent. Let $`K_a`$ be its principal submatrix after deleting the state zero. Put $`u_j(a)=D_a^j(0,0)`$, the fair two-word collision probability. The full difference walk acts on nonzero frequencies by the squared absolute weights of the binary walk. Thus its nonconstant eigenvalues form the full circle of radius $`1/4`$ with $`p-1`$ equally spaced points, independently of the primitive generator. The physically punctured matrices have an exact distinction at the eleventh moment:
```math
 \mathop{\rm Tr}(K_y^j)=\mathop{\rm Tr}(K_x^j)\quad(1\le j\le10),
 \qquad
 \mathop{\rm Tr}(K_y^{11})-\mathop{\rm Tr}(K_x^{11})
     =11\,2^{-19}.
```

Indeed $`u_j(y)=2^{-j}`$ for $`j\le10204`$ by injection. At $`x`$ the words of widths at most ten are likewise distinct by degree and exact reduction. At width eleven the only possible nonzero differences vanishing at $`x`$ are $`P`$ and $`-P`$. Each specifies nine nonzero differences of bits and two zeros, and so has probability $`4^{-9}2^{-2}=2^{-20}`$. Hence $`u_{11}(x)-u_{11}(y)=2^{-19}`$. The cofactor identity gives
```math
 \sum_{j\ge0}u_j(a)z^j
 =\frac{\det(I-zK_a)}{\det(I-zD_a)}.
```
On taking formal logarithms, its coefficient of $`z^j`$ is $`(\mathop{\rm Tr}(D_a^j)-\mathop{\rm Tr}(K_a^j))/j`$. The full matrices have the same traces, and the two series of returns first differ at degree eleven. This proves the displayed trace formula. At the original width the return probabilities themselves differ by a factor greater than $`p^{0.752}`$: the slow support bound gives $`u_n(x)>p^{-0.246}`$, while convolution after the injective prefix gives $`u_n(y)\le2^{-10204}<p^{-0.998}`$.

The example rules out a universal $`p^{1/4}`$ bound at every primitive multiplier and prime at this width. It is compatible with a smaller positive exponent and with statements allowing exceptional primes.
