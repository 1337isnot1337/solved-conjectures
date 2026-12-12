# One binary sequence for every small reciprocal Mahler measure

For the minimal polynomial $`P`$ of an algebraic unit $`\alpha`$, let $`S_N(P)`$ be the supports of ternary words of length $`N`$ whose polynomials vanish at $`\alpha`$. Include the zero word and identify supports with binary masks. Call $`P`$ reduced if the ratio of any two distinct roots is not a root of unity. For a binary sequence $`u`$, write
```math
 D_u(P)=\liminf_{N\to\infty}\frac{1}{N}\min_{v\in S_N(P)}d_H(u_{[0,N)},v).
```
**There is one computable $`u`$ for which Lehmer's conjecture is equivalent to a uniform positive lower bound on $`D_u(P)`$ over the reduced noncyclotomic reciprocal irreducible unit polynomials of even degree.** More precisely, for every unit and every $`k=2^s`$ with $`M(\alpha^k)\ge64`$ the construction gives
```math
 D_u(P)\ \ge\ \frac{1}{512\,k(s+1)^2(s+2)}.
```
For every unit, $`D_u(P)\le\sqrt{2\log M(P)}`$ by the [uniform approximation bound](recovering-mahler-measure-from-binary-support-patterns.md#approximating-every-prescribed-support). All logarithms without a base are natural.

## Block obstructions with arbitrary surrounding digits

Consider a block of $`L=nk`$ consecutive indices starting at $`a`$. Choose the target independently and uniformly on the $`n`$ indices $`a+ki`$, $`0\le i<n`$, and give it zero elsewhere on the block. Fix a value $`z`$ for the block polynomial evaluated in coordinates starting at zero. Suppose $`M(\alpha^k)\ge64`$. For each mismatch set of size $`h`$, the signed digits off the chosen indices have at most $`2^h`$ possible assignments. After these are fixed the signed digits on the chosen indices must take a single specified value at $`\alpha^k`$. There are at most $`2^{n/2}`$ such words by the [eight-digit entropy and fiber bound](recovering-mahler-measure-from-binary-support-patterns.md#bounding-every-fiber-after-taking-a-power). The signed word and the mismatch set determine the binary target. Thus the fraction of targets at Hamming distance at most $`\delta L`$ from any word with this specified value is at most
```math
 2^{-n/2}\sum_{h\le\delta L}{L\choose h}2^h
 \le 2^{-n/2}\exp\!\left(L\delta\log(2\mathrm e/\delta)\right).
```
The binomial estimate follows by evaluating $`(1+2x)^L`$ at $`x=\delta/2`$. Take $`\delta=1/[64k(s+1)]`$. Since $`\log(s+1)\le s`$ and $`k=2^s`$,
```math
 k\delta\log(2\mathrm e/\delta)
 =\frac{\log(128\mathrm e\,2^s(s+1))}{64(s+1)}
 \le\frac{\log(128\mathrm e)}{64}<\frac{\log2}{4}.
```
The fraction for each $`z`$ is therefore at most $`2^{-n/4}`$.

For a signed relation $`\sum_{i<N}w_i\alpha^i=0`$, define $`c_b=\alpha^{-b}\sum_{i<b}w_i\alpha^i`$ for $`0\le b\le N`$. It belongs to $`\mathbb Z[\alpha]`$ since $`\alpha`$ is a unit. At an embedding with $`|\sigma\alpha|\ge1`$ the prefix gives $`|\sigma c_b|\le N`$. At a contracting embedding the equal negative suffix after division by $`\alpha^b`$ gives the same bound. In degree $`d`$ there are at most $`(1+2N_*)^d`$ possible states when $`N\le N_*`$. Two distinct states differ by a nonzero algebraic integer, whose absolute norm is at least one. Hence the states are separated by at least one in the maximum of the real absolute values and complex moduli; disjoint open balls of radius one half fit in the ball of radius $`N_*+1/2`$ in real dimension $`d`$. The block value is $`\alpha^L c_{a+L}-c_a`$. At most $`(1+2N_*)^{2d}`$ such values can arise from any relation of length at most $`N_*`$ containing the block.

## Computing the sequence

Fix an effective enumeration of all monic irreducible integer polynomials with constant coefficient $`\pm1`$. Set the first two sequence entries to zero. For each $`j\ge1`$, put $`B=2^j`$, $`N_*=4B`$ and subdivide the index interval $`[B,2B)`$. For $`0\le s\le\lfloor j/4\rfloor`$ use the interval with endpoints
```math
 B+\left\lfloor B\left(1-\frac1{s+1}\right)\right\rfloor,
 \qquad B+\left\lfloor B\left(1-\frac1{s+2}\right)\right\rfloor.
```
Use its initial length $`L`$ rounded down to a multiple of $`k=2^s`$, and write zero on unused positions. In this block test the first $`j`$ enumerated polynomials, retaining those of degree at most $`j`$ with $`M(\alpha^k)\ge64`$. This comparison is effective by real algebraic arithmetic on the conjugates. When
```math
 j(1+2N_*)^{2j}\,2^{-L/(4k)}<1,
```
choose the lexicographically first target on the specified indices whose distance exceeds $`\delta L`$ from the block support of every signed relation of length at most $`N_*`$ for every retained polynomial, considering only lengths containing the whole block. The preceding union bound guarantees a choice. To find it by a finite search, enumerate signed words of each such length, test divisibility by the retained polynomials using integer arithmetic, and collect the block supports. When the displayed test fails write zero throughout the block. This defines every entry, independently of which polynomial will later be tested.

The unrounded interval length differs from $`B/[(s+1)(s+2)]`$ by less than one and the truncation costs less than $`k`$. Since $`s\le j/4`$, for all large $`j`$ every selected length is at least $`B/[2(s+1)(s+2)]`$, and $`L/k`$ grows at least as fast as a positive constant times $`2^{3j/4}/(j+1)^2`$. This dominates the $`O(j^2)`$ logarithm of the prefactor in the union bound. For fixed $`P,s`$ satisfying the measure test, every sufficiently late epoch therefore tests $`P`$ at this spacing. Given any sufficiently large $`N`$, choose $`j`$ with $`2^{j+1}\le N<2^{j+2}`$. The completed block in that epoch has $`L\ge N/[8(s+1)(s+2)]`$ and was tested through length $`N_*=2^{j+2}`$. Every relation of length $`N`$ differs from the target on more than $`\delta L`$ of its indices. This proves the claimed bound for the liminf over all prefixes.

## Passing to reduced reciprocal units

Partition the roots of any irreducible unit polynomial into classes under ratios that are roots of unity. Galois transitivity gives a common class size $`t`$. The product in a class with representative $`\beta`$ is $`\beta^t`$ times a root of unity. Products of distinct classes cannot have torsion ratio, since that would force a torsion ratio of their representatives. The products thus form the complete distinct conjugates of a reduced algebraic unit. Their Mahler measure is exactly the original measure since moduli agree inside each class. For a reciprocal nontorsion unit, inversion pairs classes and their products, with no fixed class since that would make $`\beta^2`$ torsion. Its reduced representative is again reciprocal of even degree.

For a reduced polynomial all powers of the conjugates remain distinct, so $`\log M(\alpha^k)=k\log M(P)`$. If $`m=\log M(P)>0`$ is small, the first dyadic $`k`$ with $`km\ge\log64`$ is at most $`2\log64/m`$. The explicit bound above is consequently at least an absolute positive constant times $`m/(1+\log(1/m))^3`$ for $`0<m\le1`$. A uniform Lehmer gap allows one fixed $`k`$ across all the reduced units and hence gives a uniform positive $`D_u`$. Conversely, a failure of Lehmer gives reciprocal irreducible units with measures tending to one by Smyth's theorem and multiplicativity. Passing to their reduced representatives preserves the measures, while $`D_u(P)\le\sqrt{2m}`$ tends to zero. The uniform lower bound for this one sequence remains unproved. [Reduction to the reciprocal even-degree case](forcing-even-degree-in-lehmers-problem.md#reduction-of-the-general-gap).
