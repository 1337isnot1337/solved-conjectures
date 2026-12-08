# The punctured resonance gap at roots of an odd integer

Fix an integer $`b\ge3`$. On $`\mathbb F_p`$ let $`D_x`$ be the transition matrix for $`y\mapsto xy+B-B'`$, with independent fair bits. Delete the row and column at zero to obtain $`K_x`$. Put $`t=b-1`$, $`H=\ln b`$ and
```math
 c_t=4^{-t}\binom{2t}{t}, \qquad
 s_b=\frac{-\ln c_t-H/2}{t}>0.
```
For every $`0<s<s_b`$ there are positive constants $`c,\kappa`$ depending only on $`b,s`$ with the following property. Outside $`O_{b,s}(X^{1-\kappa})`$ primes in $`X<p\le2X`$, take **any** positive integer $`k\le c\ln X/\ln\ln X`$ and either sign $`\epsilon\in\{-1,1\}`$ for which $`T^k-\epsilon b`$ is irreducible over $`\mathbb Q`$. At every $`x^k=\epsilon b\bmod p`$, exactly one eigenvalue of $`K_x`$, counted with algebraic multiplicity, has modulus at least $`e^{-s}`$. It is the simple Perron eigenvalue. The result holds also at $`x^{-1}`$. It requires no lower bound on the multiplicative order.

For every odd prime $`b`$ both signs and all degrees are covered by Eisenstein. For $`b=3`$ one has $`s_3=\tfrac12\ln(8/(3\sqrt3))`$. Thus, for instance, the disk $`|1-\lambda|<.19`$ contains exactly the Perron eigenvalue at all these roots of $`\pm3`$, on the same set of primes. At roots of doubling the exact Fourier product telescopes. For an odd base an integer moment on the torus instead bounds the largest Fourier product among all nonzero starts. [The closed and punctured spectra at roots of doubling](the-outer-resonances-at-growing-roots-of-doubling.md)

## A moment with no nonconstant term contributing to its integral

Write $`w(y)=\cos^2(\pi y)`$ on $`\mathbb R/\mathbb Z`$. Since $`w^t`$ has degree $`t`$, its constant coefficient is $`c_t`$. More generally, for every $`\delta\ge0`$ put $`c_{t,\delta}=\int_0^1(w(y)+\pi\delta)^t\,dy`$. Take $`T`$ sites and split them among $`k`$ lanes of lengths $`m_i=\#\{0\le j<T:j\equiv i\bmod k\}`$, with $`0\le i<k`$. For torus coordinates $`y_0,\ldots,y_{k-1}`$ the normalized Haar integral is exactly
```math
 \int_{\mathbb T^k}\prod_{i=0}^{k-1}\prod_{j=0}^{m_i-1}
       (w((\epsilon b)^j y_i)+\pi\delta)^t\,dy=c_{t,\delta}^{\,T}.       \tag{1}
```
In a lane a vanishing harmonic would require $`\sum_j a_j(\epsilon b)^j=0`$ with $`|a_j|\le b-1`$. The largest occupied term exceeds the sum of the smaller absolute values, since $`(b-1)\sum_{j<J}b^j=b^J-1`$. Thus only the constant term at every site survives. Induction using $`c_{t+1}/c_t=(2t+1)/(2t+2)`$ gives $`(2\sqrt t)^{-1}\le c_t\le(2t+1)^{-1/2}`$. In particular $`0<s_b<(\ln2)/2`$.

## A common exceptional set for all degrees and roots

Fix the sign and degree. For every reducing prime in the dyad and every $`l\in\mathbb F_p^\times`$ consider the torus point
```math
                     y(p,x,l)=\big(lx^i/p\bmod1\big)_{0\le i\lt k}.
```
These points are separated in sup distance by at least $`(2X)^{-2/k}/(b\sqrt k)`$. To see this, take the centered difference of two points, write it as $`v/d`$ with integer vector $`v`$ and choose $`d=pp'`$ for different primes and $`d=p`$ otherwise. Distinct triples give distinct points: the first coordinate recovers the reduced fraction, the second recovers $`x`$ when $`k\ge2`$, and at $`k=1`$ the marked root is unique. On column vectors let $`A(v_0,\ldots,v_{k-1})=(v_1,\ldots,v_{k-1},\epsilon b v_0)`$. Its characteristic polynomial is irreducible, so the integer determinant with columns $`v,Av,\ldots,A^{k-1}v`$ is nonzero. At distinct primes these columns modulo either prime span at most one dimension, since each point's numerator is an eigenvector of $`A`$ modulo its own prime. The determinant is divisible by $`(pp')^{k-1}`$. At one prime the columns span at most two dimensions, giving the divisor $`p^{\max(k-2,0)}`$. Each column has Euclidean norm at most $`b\sqrt k\,\|v\|_\infty`$. Hadamard's bound now proves the separation in both cases.

Choose $`s<a<s_b`$, then a sufficiently small fixed $`\delta>0`$ so that $`\Gamma=-\ln c_{t,\delta}-ta>H/2`$. Put $`Q=\ln X`$ and take the integer
```math
      T=\left\lceil
       \frac{2\ln(2X)+k\ln(4b\sqrt k)}{H}\right\rceil .
```
Cubes of radius $`\delta b^{-\lceil T/k\rceil}`$ about the torus points are disjoint if $`\delta<1/4`$. For the start $`l`$, let $`F_T(l)=\prod_{j<T} w(lx^j/p)`$. Inside its cube, each corresponding factor $`w((\epsilon b)^j y_i)+\pi\delta`$ dominates the unperturbed weight at the center by the derivative bound for $`w`$. Every center with $`F_T(l)>e^{-aT}`$ therefore contributes at least $`(2\delta b^{-\lceil T/k\rceil})^k e^{-taT}`$ to (1). The number of such triples is at most
```math
       (b/(2\delta))^k\exp[(H-\Gamma)T].                               \tag{2}
```
At $`T=(2Q+O_b(k\ln(2k)+1))/H`$, the logarithm of (2) is at most $`(2-2\Gamma/H)Q+O_{b,\delta}(k\ln(2k)+1)`$. The coefficient of $`Q`$ is strictly below one. Choose $`c`$ sufficiently small, then sum over both signs and all eligible degrees. Off the stated prime exception every nonzero start satisfies $`F_T(l)\le e^{-aT}`$ simultaneously.

## From a Fourier block to the eigenvalues of the physical puncture

Let $`u_j=D_x^j(0,0)`$ and $`v_j=u_j-1/p`$. Fourier inversion gives $`v_j=p^{-1}\sum_{l\ne0}F_j(l)`$. The sequence is nonnegative and decreasing, and the block bound gives $`v_{hT+j}\le e^{-haT}v_j`$ for every $`h,j\ge0`$. The norm of $`D_x^T`$ on the nonconstant Fourier space is at most $`e^{-aT}`$.

Choose $`\eta>0`$ with $`(2+\eta)s<(1-\eta)\ln2`$ and reduce $`c`$ further if necessary. Up to $`J=\lfloor(1-\eta)Q/H\rfloor`$ all binary sums are distinct modulo $`p`$. Indeed at a complex root $`\alpha`$ of $`Z^k-\epsilon b`$, a nonzero signed difference $`G`$ cannot vanish: dividing its exponents into lanes gives coefficients in the rational basis $`1,\alpha,\ldots,\alpha^{k-1}`$, and the scalar signed base-$`\epsilon b`$ digits admit no nonzero relation. Every conjugate has modulus $`b^{1/k}`$, giving
```math
      1\le|N(G(\alpha))|\le (C_b k)^k b^j\lt p
                     \qquad(\deg G\lt j\le J).
```
The reduction is consequently nonzero. Thus $`v_j=2^{-j}-1/p`$ through $`J`$. We also have $`T\le(2+\eta)Q/H`$. On $`|z|\le e^s`$ the series $`V(z)=\sum_{j\ge0}v_jz^j`$ tends uniformly to $`(1-z/2)^{-1}`$ as $`X\to\infty`$. The short prefix discrepancy costs at most $`(J+1)e^{sJ}/p=o(1)`$. From $`J`$ to $`T`$ the cost of the reduced terms is at most $`T2^{-J}e^{sT}=o(1)`$. The omitted native geometric tail tends to zero. Beyond $`T`$ the total cost is bounded by the uniformly bounded first-block absolute sum times $`e^{-(a-s)T}/(1-e^{-(a-s)T})`$.

The closed nonconstant determinant is zero-free on this disk by the block norm. The cofactor for the physical deletion, after dividing by that determinant, is $`J_p(z)=p^{-1}+(1-z)V(z)`$. On the boundary it converges uniformly to $`(1-z)/(1-z/2)`$, which has one simple zero inside. Rouché's theorem counts precisely one reciprocal punctured eigenvalue there. The Perron eigenvalue belongs to this group since $`V(z)\ge1-1/p`$ on the positive real segment beyond one and $`J_p(1)=1/p`$. Reversing every binary word preserves its collision law at the inverse multiplier, and the nonzero Fourier cycles keep the same products, proving the inverse assertion. [Physical zero-entry cofactor](how-many-nonreal-eigenvalues-a-slow-punctured-affine-walk-forces.md#a-marked-vertex-and-the-positive-real-eigenvalues)
