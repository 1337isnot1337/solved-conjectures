# Small reciprocal measures with unbounded pure crossing denominator

For each prime $`d\ge7`$, consider the reciprocal polynomial
```math
 S_d(X)=X^{2d}-X^{d+1}-X^d-X^{d-1}+1.
```
It is irreducible. It has one positive real root above one and exactly $`2\lfloor d/6\rfloor`$ nonreal roots outside the unit circle. Its Mahler measure converges to a constant strictly between one and the plastic number. Nevertheless its least cyclic denominator at a pure norm-two crossing of a maximal negative plane for a normal metric equals $`d`$. This rules out a degree-independent bound for this denominator over the whole interval below the nonreciprocal threshold. The family has positive limiting logarithmic measure. [Crossing convention and denominator formula](pure-crossings-in-every-reciprocal-signature.md). [Smyth's threshold](https://doi.org/10.1112/blms/3.2.169).

## The trace field and the crossing cost

Use the monic Chebyshev polynomial $`D_d`$ normalized by $`D_d(X+X^{-1})=X^d+X^{-d}`$. The trace polynomial is $`p_d(Y)=D_d(Y)-Y-1`$. Modulo $`d`$ the defining identity gives $`D_d(Y)=Y^d`$. The reduction $`Y^d-Y-1`$ is irreducible over $`\mathbb F_d`$. Indeed Frobenius sends any one of its roots $`a`$ to $`a+1`$, giving an orbit of length $`d`$. Thus $`p_d`$ is irreducible over the rationals. It has a root in $`(-2,2)`$ by the sign change from $`p_d(-2)=-1`$ to the adjacent Chebyshev maximum at $`Y=-2\cos(\pi/d)`$, where $`p_d=1-Y>0`$. In this real embedding $`Y^2-4`$ is negative. Hence the reciprocal quadratic is irreducible over the trace field and $`S_d`$ is irreducible over the rationals.

The root count below shows that the trace field has nonreal embeddings. Since its degree is prime, its largest totally real subfield is $`\mathbb Q`$. The derivative $`p'_d`$ has leading coefficient $`d`$ and reduces modulo $`d`$ to minus one. Its content is one. The pure crossing formula therefore gives the exact minimum $`d`$. The minimum negative index for the reciprocal representation is $`1+2\lfloor d/6\rfloor`$, since each complex place of the trace field contributes two and the single real trace outside the interval contributes one. [Pure crossings in every signature](pure-crossings-in-every-reciprocal-signature.md).

## Exact count of the nonreal roots

On $`(1,2]`$ the trace polynomial is strictly negative. On $`[2,\infty)`$ it increases strictly from minus one to infinity. In fact $`D'_d(2\cosh t)=d\sinh(dt)/\sinh t\ge d^2`$, including the limiting value at zero. Oddness of $`D_d`$ gives the same derivative bound below minus two. Since $`p_d(-2)=-1`$, there is exactly one real root outside $`[-2,2]`$, and it exceeds two. The endpoint $`Y=1`$ is excluded since $`2\cos(d\pi/3)=1`$ for these primes.

Write $`k=\lfloor d/6\rfloor`$ and $`b`$ for the number of nonreal trace roots, counted individually. At $`Y_j=2\cos(j\pi/d)`$ with $`\lfloor d/3\rfloor+1\le j\le d`$, the values $`2(-1)^j-Y_j-1`$ alternate strictly in sign. This gives at least $`d-\lfloor d/3\rfloor-1`$ compact roots. Including the root above two yields $`b\le\lfloor d/3\rfloor`$. Because $`b`$ is even and $`d=6k+1`$ or $`6k+5`$, this gives $`b\le2k`$.

For the converse, consider the derivative
```math
 p'_d(2\cos\theta)=d\,\frac{\sin(d\theta)}{\sin\theta}-1 .
```
At $`\theta_i=(i+1/2)\pi/d`$ for $`0\le i<2k`$, its signs alternate from positive to negative. These angles lie below $`\pi/3`$. For a final positive value take $`\theta_{2k}=\pi/3`$ when $`d=6k+1`$, and $`\theta_{2k}=(2k+1/2)\pi/d`$ when $`d=6k+5`$. The derivative has at least $`2k`$ roots in $`(1,2)`$. There are $`d-b-1`$ distinct compact roots below one, so Rolle's theorem gives at least $`d-b-2`$ more derivative roots below one. Its degree $`d-1`$ forces $`b\ge2k-1`$. Evenness now gives $`b=2k`$. Each nonreal trace has exactly one exterior root in its reciprocal pair, proving the stated count.

## The limiting measure

Write $`m=\log M`$ and $`H(X,Y)=Y+Y^{-1}-X-X^{-1}-1`$. Then $`S_d(X)=X^d H(X,X^d)`$. Lawton's theorem gives $`m(S_d)\to m(H)`$. Changing the sign of $`Y`$ and multiplying by minus one identifies the latter with the logarithmic measure of the conductor-fifteen polynomial studied by Rogers and Zudilin. [Lawton's specialization theorem](https://doi.org/10.1016/0022-314X(83)90063-X). [Rogers and Zudilin](https://doi.org/10.1093/imrn/rns285).

Jensen's formula in $`Y`$ at $`X=e^{i\theta}`$ gives
```math
 0\lt m(H)=\frac1\pi\int_0^{\pi/3}
       \mathop{\mathrm{arcosh}}(1/2+\cos\theta)\,d\theta
       \le\frac{\pi}{12}<\log\theta_0 ,
```
where $`\theta_0`$ is the positive root of $`X^3-X-1`$. Indeed $`\cosh u\ge1+u^2/2`$ and concavity gives $`\sin(\theta/2)\ge3\theta/(2\pi)`$ on this interval. Hence the integrand is at most $`\sqrt{1-9\theta^2/\pi^2}`$, whose integral divided by $`\pi`$ is $`\pi/12`$. Finally $`\pi/12<11/42<10/37<\log(21/16)`$, using $`\log x>2(x-1)/(x+1)`$ for $`x>1`$. Substitution in the defining cubic gives $`21/16<\theta_0`$.

This family also has house tending to one. Every exterior root of modulus $`r`$ has $`r<2`$ by the monic coefficient bound and satisfies $`r^d-r^{-d}\le 1+r+r^{-1}<7/2`$. Thus $`r^d<4`$. Its positive limiting Mahler measure comes from contributions spread over a number of exterior roots growing linearly with the degree. [Exact sample checks](verify_small_reciprocal_crossing_family.gp).

For the vector of positive conjugate logarithms $`\ell_i=\log|\alpha_i|`$ counted with multiplicity, the preceding bounds give
```math
 \frac{m(S_d)}{\sqrt{1+2\lfloor d/6\rfloor}}
 \ \le\ \|\ell\|_2
 \le\ \sqrt{\frac{\log 4}{d}\,m(S_d)}.
```
Thus the Euclidean norm of the expanding logarithms is of order $`d^{-1/2}`$ even though their sum has a positive limit.

## The same individual measure requires growing numbers of expanding places

Set $`U_d=M(S_d)`$ and count an expanding place as one real exterior root or one conjugate pair of nonreal exterior roots. For every sufficiently large prime $`d`$, **every integer polynomial of measure exactly $`U_d`$ has an irreducible factor with at least $`1+\lfloor d/6\rfloor`$ expanding places**. The polynomial $`S_d`$ attains the bound. In particular these individual subplastic measures admit no Salem representative. This conclusion concerns exact values, and a gap for Salem numbers alone leaves the possible accumulation at one for other signatures open.

Let $`L`$ be the splitting field of $`S_d`$ and $`G`$ its Galois group. The inverse pairs of roots give $`d`$ labels, permuted transitively. Their pointwise permutation kernel in $`G`$ is an elementary abelian two-group since it can only flip the pairs. By Cauchy's theorem $`G`$ contains an element $`\tau`$ of order $`d`$, which must act on the labels as a full cycle. Choose one oriented root $`\alpha_i`$ per pair by following this cycle, so $`\tau\alpha_i=\alpha_{i+1}`$ cyclically.

On $`V=\mathbb Q^d`$ use the signed permutation action, sending $`e_i`$ to $`\pm e_j`$ according to the orientation of the image root. For the subgroup generated by $`\tau`$, the only nonzero proper rational invariant subspaces are the constant line and its orthogonal complement. Indeed the rational regular representation of this prime cycle has the two distinct irreducible factors $`X-1`$ and $`\Phi_d(X)`$, each with multiplicity one. Complex conjugation $`c`$ fixes the real exterior label with positive sign and a compact real trace label with negative sign. Thus it cannot preserve the constant line. It acts orthogonally, so it cannot preserve its orthogonal complement either. This proves that $`V`$ is rationally irreducible for $`G`$.

Send $`e_i`$ to the class of $`\alpha_i`$ in $`L^\times\otimes_{\mathbb Z}\mathbb Q`$, written additively. This nonzero equivariant map is injective. The class of $`U_d`$ belongs to its image because the nonreal exterior factors occur in conjugate pairs and the exterior real root is positive. Since $`U_d>1`$, its conjugates span the entire copy of $`V`$. In particular the $`U_d`$ for distinct primes $`d\ge7`$ are multiplicatively independent. In any common finite Galois splitting field these constituent representations remain irreducible and have distinct dimensions. Their sum is therefore direct.

In a finite Galois field inside $`\mathbb C`$, the map $`[u]\mapsto\log|u|`$ on the rationalized multiplicative group is injective on the space fixed by $`c`$. Indeed clearing denominators represents a rational vector by an element $`u`$. If $`c`$ fixes its class, $`c(u)/u`$ is torsion, so a positive power of $`u`$ is real. If also $`|u|=1`$, that power is plus or minus one. On the whole group the logarithm factors through the projection $`(1+c)/2`$. Thus the rational span of the real numbers $`\log|\sigma U_d|`$ has dimension $`\dim V^c`$. The real exterior label contributes one, the compact labels contribute zero, and each pair of nonreal traces contributes one. The dimension is exactly $`1+\lfloor d/6\rfloor`$.

Finally let $`P`$ be an integer polynomial with $`M(P)=U_d`$ below the plastic number. Its leading coefficient has absolute value one and every irreducible factor of positive logarithmic measure is reciprocal by Smyth. Choose a root $`\beta_j`$ for each such factor and take a common finite Galois splitting field containing $`L`$. Let $`W_j`$ be the rational span of the classes of the conjugates of $`\beta_j`$. Since each factor measure is, up to sign, a product of its exterior roots, the sum of these $`W_j`$ contains our irreducible copy of $`V`$. Complete reducibility gives an equivariant projection from the sum onto $`V`$. At least one $`W_j`$ maps onto $`V`$, and averaging with $`c`$ shows that its fixed subspace maps onto $`V^c`$. Its fixed dimension equals the rank of the conjugate absolute logarithms just computed by projection. For a reciprocal factor those logarithms come, up to sign and zeros, from its expanding places. Hence that factor has at least $`\dim V^c`$ expanding places, as claimed. [Related general criterion](the-exact-number-of-hyperbolic-factors-in-every-signature.md).

The argument applies more generally to any irreducible reciprocal polynomial of degree twice an odd prime whose trace polynomial has both a root in $`(-2,2)`$ and a real root outside $`[-2,2]`$. If its measure lies below the plastic number, the least possible maximum number of expanding places among the factors of an integer polynomial realizing that measure is exactly the number of expanding places of the original polynomial. Indeed the prime cycle and the two opposite signs at fixed labels give the same irreducibility proof. Its complex-conjugation fixed dimension counts the real exterior places and the pairs of complex exterior places. The sign of the product of the real exterior roots disappears in the rationalized multiplicative group.
