# Small Mahler measures in gcds of two bounded-coefficient polynomials

Write $`m(P)=\log M(P)`$ and define height as the largest absolute coefficient. Put $`B=5/\sqrt{18}=1.178511\ldots`$, which exceeds Lehmer's number. For every monic irreducible $`P`$ with $`1<M(P)\le B`$, there is an irreducible $`H`$ with $`1<M(H)\le M(P)`$ and two integral polynomials of height at most two whose monic rational gcd has $`H`$ as its only noncyclotomic factor, with multiplicity one. The first polynomial can have height one. One can also place this factor in a single monic unit polynomial of height at most two with exactly one other noncyclotomic irreducible factor, which is nonreciprocal. This reduces both the uniform Lehmer gap and the proposed sharp bound to this family across all signatures.

If both polynomials must have height one, one can obtain a gcd with at most two noncyclotomic factors counted with multiplicity, and total logarithmic measure less than $`5m(P)/2`$. For Salem inputs sufficiently close to one, two height-one polynomials recover the specified $`P`$ as the sole noncyclotomic factor. The degrees and numbers of terms of the presenting polynomials are unrestricted.

## Entropy of bounded-digit relations

Let $`\mathcal R_b(P)`$ be the nonzero integral multiples of $`P`$ of height at most $`b`$, and $`G_b(P)`$ their monic rational gcd. At $`M(P)<2`$ the constant coefficient of $`P`$ has absolute value one. For words $`W(X)=\sum_{j<N}w_jX^j`$ over any fixed finite integer alphabet, the distinct values at a root $`\alpha`$ number at most
```math
 C_{P,b}(N+1)^{\deg P}\exp(Nm(P)).
```
Indeed each conjugate sum is bounded by a constant times $`(N+1)\max(1,|\alpha_i|^N)`$. In the Minkowski embedding of $`\mathbb Z[\alpha]`$ count disjoint translates of a fixed bounded lattice fundamental region in the resulting box, using complex areas for conjugate pairs. Binary words therefore collide for sufficiently large $`N`$. Strip initial powers of $`X`$ from a nonzero difference and normalize its sign to obtain a monic integral unit polynomial $`U\in\mathcal R_1(P)`$. Both $`G_1(P)`$ and $`G_2(P)`$ divide $`U`$.

Use uniform digits $`0,1`$ for $`b=1`$ and $`-1,0,1`$ for $`b=2`$. Two words agree modulo $`P`$ precisely when they agree modulo $`G_b(P)`$, since every nonzero difference vanishing at $`\alpha`$ is in $`\mathcal R_b(P)`$. The discrete entropy of independent words modulo the gcd consequently has upper asymptotic rate at most $`m(P)`$.

For any monic integer unit polynomial $`F`$, including reducible inputs and repeated factors, let $`a=M(F)`$. For digit law $`\xi`$ and independent standard Gaussian $`Z`$, the lower asymptotic discrete entropy per digit modulo $`F`$ is at least
```math
 \Phi_\xi(a)=\sup_{t>0}\left(\mathsf h(ta\xi+Z)-\mathsf h(t\xi+Z)\right),
```
where $`\mathsf h`$ denotes differential entropy. This follows from the matrix argument of Breuillard and Varjú. Take $`A_0`$ to be the real companion of the factor comprising all roots of $`F`$ of modulus less than one, including multiplicities. Its absolute determinant is $`1/a`$. Vanishing modulo $`F`$ implies vanishing at $`A_0`$, hence equality of the vector sums for every similar matrix and every initial vector. Choose $`v`$ cyclic for $`A_0^\mathsf T`$ and use the positive definite norm $`\|x\|_*^2=\sum_{j\ge0}|\langle A_0^jx,v\rangle|^2`$. The series converges by the spectral radius bound. Since $`\|x\|_*^2-\|A_0x\|_*^2=|\langle x,v\rangle|^2`$, in these coordinates all but one singular value equal one, and the last equals $`1/a`$. The Gaussian smoothing and telescoping inequalities in Proposition 13 apply to this contraction for each vector. Taking the vector along its last left singular direction gives the scalar inequality. An empty stable factor yields zero. Gaussian data processing makes $`\Phi_\xi`$ nondecreasing. [Breuillard and Varjú, Proposition 13 and Lemma 14](https://arxiv.org/pdf/1510.04043#page=14).

In particular $`m(P)\ge\Phi_\xi(M(G_b(P)))`$. Below we verify
```math
 \Phi_{\rm binary}(e^x)>\tfrac25x\quad(0\lt x\le\log(5/3)),\qquad
 \Phi_{\rm ternary}(e^x)>\tfrac12x\quad(0\lt x\le\log(25/18)).
```
At $`m=m(P)\le\log B`$, monotonicity at $`x=5m/2`$ and $`x=2m`$ respectively yields $`m(G_1(P))<5m/2`$ and $`m(G_2(P))<2m`$.

## Selecting and presenting the factor

Choose $`H`$ of smallest positive logarithmic measure among the irreducible factors of the monic unit polynomial $`U\in\mathcal R_1(P)`$. It satisfies $`m(H)\le m(P)`$, and $`G_b(H)\mid U`$. Every noncyclotomic factor of $`G_b(H)`$ therefore has measure at least $`M(H)`$. The strict bounds on total logarithmic measure give at most two such factors counted with multiplicity for $`b=1`$ and exactly one copy of $`H`$ for $`b=2`$.

Two actual polynomials suffice. Take finitely many $`V_j\in\mathcal R_b(H)`$ whose gcd together with $`U`$ equals $`D=G_b(H)`$, by descending degree. For each root $`z`$ of $`U/D`$ at least one $`(V_j/D)(z)`$ is nonzero, including where $`D`$ retains a partial multiplicity. Partition consecutive nonnegative indices into disjoint intervals $`I_j`$ of lengths $`T^j`$, for $`j=1,\ldots,k`$. Define
```math
 V(X)=\sum_{j=1}^k V_j(X)\sum_{i\in I_j}X^{iL}.
```
For the torsion roots $`z`$ of $`U/D`$, choose an integer $`T`$ large enough that $`\sum_j(V_j/D)(z)T^j\ne0`$ for every such root. Require $`L`$ to be a multiple of their orders. For a nontorsion root $`z`$ the polynomial $`\sum_j(V_j/D)(z)\sum_{i\in I_j}Y^i`$ is nonzero by disjointness and hence vanishes at only finitely many distinct $`z^L`$. Choose $`L`$ satisfying these conditions and greater than every $`\deg V_j`$. Disjoint coefficient blocks give height at most $`b`$ and $`\gcd(U,V)=D`$. If $`D=U`$ take $`V=XU`$. The same construction applies to the unselected $`G_b(P)`$.

## Scalar Gaussian constants

Let $`\phi`$ be the standard normal density and $`\mathcal N`$ its cumulative distribution function. By the scalar I-MMSE identity, the derivative of $`\mathsf h(t\xi+Z)`$ with respect to $`\log t`$ is $`t^2\mathbb E\mathop{\mathrm{Var}}(\xi\mid t\xi+Z)`$. [Guo, Shamai and Verdú, Theorem 1](https://arxiv.org/abs/cs/0412108).

For binary digits translation and rescaling allow $`\xi=\pm1`$. The conditional variance is $`\mathop{\mathrm{sech}}^2(ty)`$ given output $`y`$. The density of the output is $`\phi(y)e^{-t^2/2}\cosh(ty)`$. Hence the derivative is at least
```math
 t^2 e^{-t^2/2}\mathbb E e^{-t^2 Z^2/2}
 =\frac{t^2 e^{-t^2/2}}{\sqrt{1+t^2}},
```
using $`\cosh u\le e^{u^2/2}`$. The logarithm of this bound is concave in $`t^2`$ and both endpoint values on $`[9/10,3/2]`$ exceed $`2/5`$. Integrating over a subinterval in logarithmic scale proves the binary estimate.

For uniform ternary digits write $`\phi_i(y)=\phi(y-it)`$, $`i=-1,0,1`$. The variance derivative is
```math
 \frac{t^2}{3}\int_{\mathbb R}
 \frac{\phi_{-1}\phi_0+\phi_0\phi_1+4\phi_{-1}\phi_1}
 {\phi_{-1}+\phi_0+\phi_1}\,dy.
```
On $`y\ge0`$ retain only the middle pair $`\phi_0\phi_1`$ and use $`\phi_{-1}\le e^{-t^2/2}\phi_0`$. Include the reflected half-line by symmetry. The identity
```math
 \frac{\phi_0(y)\phi_1(y)}{\phi_0(y)+\phi_1(y)}
 =\tfrac12 e^{-t^2/8}\phi(y-t/2)\mathop{\mathrm{sech}}\!\big((t/2)(y-t/2)\big)
```
and the same Gaussian lower bound on the hyperbolic secant show that the derivative is at least
```math
 f(t)g(t),\qquad f(t)=\frac{t^2e^{-t^2/8}}{3\sqrt{1+t^2/4}},\qquad
 g(t)=\frac{1-e^{-a^2/2}/(a\sqrt{2\pi})}{1+e^{-t^2/2}},\qquad
 a=\tfrac t2\sqrt{1+t^2/4}.
```
Here the integral over the half-line contributes $`\mathcal N(a)\ge1-\phi(a)/a`$ by the Gaussian tail bound. On $`[9/4,25/8]`$, $`g`$ is positive increasing and $`\log f`$ is concave in $`t^2`$. Divide at $`27/10`$ and $`57/20`$. Lower bounds for $`(\min f,\min g)`$ on the three closed intervals are respectively $`(0.580,0.870)`$, $`(0.560,0.960)`$ and $`(0.517,0.975)`$. The three products exceed one half. The [rational checks](verify_bounded_digit_relations.py) certify the endpoint bounds. The interval of scales has ratio $`25/18`$, giving the ternary estimate by integration.

## Exact recovery at height one with few contracting conjugates

Let $`r`$ count the conjugates of $`P`$ strictly inside the unit disk, including both members of each complex pair. If $`2(r+2)m(P)\le\log2`$, then $`G_1(P)`$ has $`P`$ as its sole noncyclotomic factor, of multiplicity one. This includes every Salem polynomial with $`M(P)\le2^{1/6}`$.

Take the real companion $`A`$ of any conjugation-stable sublist of the contracting roots of $`G_1(P)`$, with permitted multiplicities. Put $`s=\dim A`$ and $`w=-\log|\det A|`$. If $`sw\le\log2`$ then the binary self-affine attractor of this matrix with a cyclic digit vector has positive volume. This follows from the Hare–Sidorov interior theorem and, in dimension one, the interval calculation. The digit sets $`\{-1,1\}`$ and $`\{0,1\}`$ are related by an affine map. The attractor is covered by translates of its $`A^N`$-image, one per distinct length-$`N`$ vector sum. Thus there are at least $`\exp(Nw)`$ sums. They are determined by evaluation modulo $`G_1(P)`$, so $`w\le m(P)`$. [Hare and Sidorov, Theorem 1.1](https://arxiv.org/abs/1506.08714).

Write $`m=m(P)`$. No contracting root of $`G_1(P)`$ can have modulus at most $`2^{-1/4}`$, since binary words supported on every fourth index would give rate at least $`(\log2)/4>m`$. At such a root the first differing digit strictly dominates the rest of the finite geometric sum. For one real contraction or one complex-conjugate pair of common roots with total negative logarithm $`u`$ and dimension $`k\le2`$, this implies $`ku\le\log2`$. The volume bound gives $`u\le m`$.

Any additional positive-measure factor or a second copy of $`P`$ supplies one extra such block. Combine it with the $`r`$ contracting conjugates of $`P`$, allowing repeats in the companion. Its dimension is at most $`r+2`$, its negative log determinant is $`m+u\le2m`$, and the hypothesis gives positive volume. This forces $`m+u\le m`$, a contradiction. The two-polynomial construction now applies to the specified $`P`$.

## A degree-independent bound on excess measure

For $`q`$ equally likely digits $`0,\ldots,q-1`$ and each fixed $`A>1`$,
```math
 \Phi_q(e^x)\ge\left(1-O_A\left(\frac{\sqrt{\log q}}q\right)\right)x
 \qquad(0\le x\le\log A).
```
Thus for every monic irreducible $`P`$ with $`0<m(P)<\log2`$ and sufficiently large $`q`$,
```math
 0\le m(G_{q-1}(P))-m(P)
 \ll \frac{\sqrt{\log q}}q\,m(P).
```
The binary collision polynomial supplies a monic unit multiple. Take $`A=4`$ and use monotonicity first to bound $`m(G_{q-1}(P))<\log4`$, then apply the scalar estimate at its actual measure. This bounds the total excess measure for the prescribed input uniformly in its degree and signature.

Write $`p(y)=q^{-1}\sum_{j=0}^{q-1}\phi(y-jt)`$ and $`J(p)=\int p'^2/p`$. Gaussian differentiation gives $`p'(y)/p(y)=-\mathbb E[Z\mid t\xi+Z=y]`$. Conditional variance and I-MMSE make the scale derivative $`1-J(p)`$. For $`0<t\le1`$ and $`D=(q-1)t\ge2`$ we claim
```math
 J(p)\ll t^{-2}e^{-4\pi^2/t^2}+\frac1{qt}.
```
On $`[0,D]`$ the unnormalized density exceeds $`c/t`$ by counting grid points within unit distance. Poisson summation for the full Gaussian grid bounds its absolute derivative by $`Ct^{-2}e^{-2\pi^2/t^2}`$. The omitted tails contribute at most $`Ct^{-1}(e^{-y^2/4}+e^{-(D-y)^2/4})`$, using $`|\phi'(v)|\ll e^{-v^2/4}`$ and summing the one-sided Gaussian grid. Squaring the derivative, dividing by the density and integrating gives the claim on $`[0,D]`$. On $`y<0`$, Cauchy–Schwarz bounds $`p'^2/p`$ by $`q^{-1}\sum_j(y-jt)^2\phi(y-jt)`$. Its integral is $`O((qt)^{-1})`$ by Gaussian decay. The other half-line follows by reflection. Integrate the derivative over subintervals of $`[1/(A\sqrt{\log q}),1/\sqrt{\log q}]`$ in logarithmic scale to obtain the assertion.

A uniform lower bound on the positive measure of the bounded-height gcds would reach the target factor. These estimates establish the reduction and bound the excess measure. The lower bound itself remains open.

## One polynomial and its reversal

The two equations can be replaced by a single ordinary polynomial of height at most two with unit leading and constant coefficients. Its only noncyclotomic factor in common with its reversal is one copy of $`H`$. Thus $`H`$ is its only irreducible factor whose measure is strictly between one and the plastic number. The few-contractions case gives height one for this construction.

Indeed $`H`$ is reciprocal by Smyth's theorem. Thus the gcd $`D`$ of the pair in the single-factor conclusion is reciprocal up to sign. Strip powers of $`X`$ from $`V`$ and put $`V'=V+X^K U`$ with $`K`$ larger than both degrees. This preserves the gcd and gives $`V'`$ a unit leading coefficient and greater exponent width than $`U`$. Write $`u=U/D`$, $`v=V'/D`$. They are coprime with nonzero constant terms, and
```math
 E(X)=u(X)u(X^{-1})-v(X)v(X^{-1})
```
is nonzero since the widths differ. In $`F_N=U+X^N V'`$ the blocks are disjoint for large $`N`$ and both end coefficients are units. Any common nonzero root of $`F_N/D`$ and its reversal must annul $`E`$. For each of the finitely many nontorsion roots $`z`$ of $`E`$, the equation $`u(z)+z^N v(z)=0`$ holds for at most one integer $`N`$, by coprimality and the distinct powers of $`z`$. Exclude also the finitely many $`N`$ where this equation holds at a nontorsion root of $`D`$. All sufficiently large $`N`$ therefore give the asserted common part with the reversal, including simple multiplicity at $`H`$. The other noncyclotomic irreducible factors are nonreciprocal and satisfy Smyth's lower bound. [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169).

One can moreover require **exactly two noncyclotomic irreducible factors** in the whole polynomial. Multiply $`V'`$ by $`1+X^L`$ for a power of two $`L`$ larger than the degrees of both original blocks. The added factor is an irreducible cyclotomic polynomial of degree $`L`$, coprime to both blocks; the two copies of $`V'`$ have disjoint supports. Continue to write $`u,v`$ for the coprime quotients by $`D`$. The new $`v`$ has a simple zero at each primitive $`2L`$-th root of unity, where $`u`$ is nonzero. Apply the large-gap theorem of Schinzel to $`u+X^N v`$ with $`c(X)=X^{\deg v}v(1/X)`$, $`d(X)=u(X)`$, and gap exponent $`N+\deg v`$. The reversed $`c`$ and $`d`$ are coprime, and $`c\ne\pm d`$ by their degrees. The rational function $`-d(X)/c(1/X)`$ has a simple pole at the marked cyclotomic root, excluding every prime power and the exceptional constant times a fourth power in the theorem. For all sufficiently large $`N`$ the entire noncyclotomic part of $`u+X^Nv`$ is one irreducible polynomial. It has growing degree, since every cyclotomic divisor divides the fixed nonzero Laurent eliminant $`E`$ with its multiplicity (eliminate between the equation and its reversal). By the preceding exclusion it is nonreciprocal. Hence the host consists of the simple reciprocal $`H`$, one simple nonreciprocal factor, and cyclotomic factors. The two positive factors have strictly different measures by Smyth's bound. [Schinzel's theorem and the noncyclotomic corollary, Sawin–Shusterman–Stoll, Theorem 1.2 and Corollary 1.3](https://arxiv.org/pdf/1803.10811#page=2).

This also gives a terminating search for such a host from any input in the stated range. Enumerate bounded-height monic unit polynomials by degree, factor them, and compare the measures of the two positive factors to the input. These comparisons are exact real algebraic number comparisons using the complex algebraic roots. The reduction establishes termination without a degree bound uniform in the input.

## Bounding the degree needed to isolate the reciprocal factor

If $`n=\deg P`$, the height-two host with only one reciprocal noncyclotomic factor can be chosen of degree $`O(n\log^5(2n)/(\log\log(3n))^2)`$. The stronger conclusion of exactly one nonreciprocal factor uses the larger separation threshold of Schinzel's theorem.

For $`N\ge n`$ and digits of absolute value at most one, the lattice bound above can be made explicit:
```math
 \log \#\{W(\alpha):\deg W\lt N\}\le Nm(P)+n\log(CN)
```
for an absolute $`C`$. In the embedded power basis, a fundamental parallelepiped has radius at most $`n\max(1,|\alpha_i|^N)`$ in each coordinate and covolume $`2^{-s}|\mathop{\mathrm{disc}} P|^{1/2}\ge 2^{-s}`$, where $`s`$ is the number of complex pairs. The evaluation coordinates have radius at most $`N\max(1,|\alpha_i|^N)`$. Bounding the volume of the enlarged box proves the estimate. Since $`m(P)\le\log B<\log2`$, binary words yield a monic unit collision polynomial $`U`$ of degree $`n_0=O(n\log(2n))`$.

Choose $`H`$ of least positive measure among the irreducible factors of $`U`$, and put $`e=\deg H`$, $`h=m(H)`$. Let $`W`$ be a uniform random ternary word of length $`N`$ and $`Y=W\bmod H`$. For each noncyclotomic irreducible $`J\mid U`$, including $`J=H`$, put $`Z_J=W\bmod HJ`$. For any fixed quotient, discrete word entropies are subadditive in length by concatenation, so the length-$`N`$ entropy divided by $`N`$ is at least its asymptotic lower bound. Since $`m(HJ)\ge2h`$, the three rational interval estimates give $`\mathsf H(Z_J)\ge N(1+1/200)h`$, including modulo $`H^2`$. Meanwhile $`\mathsf H(Y)\le Nh+e\log(CN)`$. Choose $`N`$ so that $`n_0\log(CN)\le Nh/1000`$ and $`Nh\ge1000`$. By Dobrowolski's bound $`h^{-1}\ll\log^3(2e)`$, so one can take $`N=O(n_0\log(2n_0)/h)`$ greater than $`n_0`$. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

Given $`Y`$, draw an independent word $`W'`$ from the same conditional law. Write $`p_J`$ for the probability that their residues modulo $`HJ`$ differ. Conditional on $`Y`$, the two residues are independent. Revealing their equality indicator, and then the first residue when they differ, gives
```math
 \mathsf H(Z_J\mid Y)=\mathsf H(Z_J\mid Y,W'\bmod HJ)
 \le\log 2+p_J \log|\mathop{\mathrm{supp}} Z_J| .
```
In fact $`p_J`$ has an absolute positive lower bound. Write $`s=m(HJ)\ge2h`$. For $`J\ne H`$ the residue is determined by evaluation at a root of each irreducible, giving $`\log|\mathop{\mathrm{supp}} Z_J|\le Ns+O(n_0\log(CN))`$ by the lattice bound. For $`J=H`$ take the value and formal derivative of $`W`$ at a root of $`H`$. Both are integral, and the derivative's coordinate bounds are $`N^2\max(1,|\alpha_i|^N)`$. Counting these two boxes gives the same estimate. For $`s\le\log(25/18)`$, the rational intervals give $`\mathsf H(Z_J)\ge0.504Ns`$, whereas $`\mathsf H(Y)\le1.001Nh\le0.5005Ns`$. Their difference equals the conditional entropy since $`Y`$ is a function of $`Z_J`$. The log support is $`O(Ns)`$, and $`Ns\ge2000`$, proving the claim. For larger $`s`$, monotonicity gives conditional entropy at least $`0.0035N\log(25/18)`$, and the alphabet bounds the log support by $`N\log3`$.

Thus each random difference $`V_j=W-W'`$ is a height-at-most-two multiple of $`H`$ with an absolute positive probability of avoiding any specified $`HJ`$. The number of competing irreducibles, including $`H`$, is at most $`m(U)/h\le\log(n_0+1)/(2h)`$ by the circle $`L^2`$ upper bound for the height-one $`U`$. This is $`O(\log^4(2n_0))`$ by Dobrowolski. A union bound after $`k=O(\log\log(3n_0))`$ independent draws gives a list avoiding each $`HJ`$ at least once.

In the sum of these words shift the $`j`$-th block by $`j(N+n_0+1)+s_j`$, with shifts $`s_j`$ independent uniform integers from zero through $`n_0`$. For each nontorsion root $`z`$ of $`U/H`$ some $`(V_j/H)(z)`$ is nonzero, by the factor avoidance just proved. Conditional on the other shifts, at most one value of $`s_j`$ can cancel at this root, as its powers are distinct. A union bound over at most $`n_0`$ roots gives simultaneous avoidance. The blocks stay disjoint, so after stripping an initial monomial we have a second polynomial of height at most two and degree $`O(k(N+n_0))`$. If $`U/H`$ has torsion roots only, we can simply use $`V=U`$. The pair gcd has exactly the prescribed noncyclotomic part.

Use this pair in the one-polynomial construction with its actual gcd $`D`$. Take $`K`$ just above both degrees. The cleared Laurent eliminant $`E`$ has degree $`O(k(N+n_0))`$. Each nontorsion root of $`E`$ or $`D`$ forbids at most one gap exponent. The resulting host degree is $`O(n_0\log(2n_0)\log\log(3n_0)/h)=O(n\log^5(2n)/(\log\log(3n))^2)`$. The last bound uses the full Dobrowolski estimate $`h^{-1}\ll(\log(2e)/\log\log(3e))^3`$. Only the reciprocal factor must be isolated at this shorter horizon.
