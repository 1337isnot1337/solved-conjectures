# Testing short geodesics by their full Mahler measure

For the multiplier of a hyperbolic translation with totally real reciprocal trace, one can account separately for every finite denominator and every expanding archimedean conjugate. This gives a test for a geometric counterexample to Lehmer, including when the physical dimension is fixed. The compact short-geodesic family below fails this test despite having exactly one expanding conjugate.

## An exact place-by-place test

Let $`t`$ be a totally real algebraic number, $`F=\mathbb Q(t)`$, and let $`X^2-tX+1`$ be irreducible over $`F`$. Fix a root $`\lambda`$. Use the positive denominator ideal $`\mathfrak a=\{x\in O_F:xt\in O_F\}`$. For the usual Mahler measure of the primitive integral minimal polynomial one has
```math
 \log M(\lambda)=\log N\mathfrak a+
  \sum_{\substack{\sigma:F\hookrightarrow\mathbb R\\|\sigma t|>2}}
       \mathop{\mathrm{arcosh}}(|\sigma t|/2).                       \tag{1}
```
Indeed the monic rational minimal polynomial is the field norm of $`X^2-tX+1`$, since $`t=\lambda+\lambda^{-1}`$ and the degree over $`F`$ is two. Over each real embedding the two roots are reciprocal. Their product contribution to the measure is one for $`|\sigma t|\le2`$, and its logarithm is the displayed term otherwise. At a finite prime the Gauss norm of the monic quadratic is $`\max(1,|t|)`$. Multiplicativity of the nonarchimedean Gauss norm, applied to all conjugate factors over $`\overline{\mathbb Q}_p`$, shows that the $`p`$-part of the primitive leading coefficient is $`p^{\sum_{\mathfrak p\mid p} f_{\mathfrak p}\max(0,-v_{\mathfrak p}(t))}`$. This is the $`p`$-part of $`N\mathfrak a`$. This also proves the denominator assertion for ramified primes.

Thus a sequence of such multipliers has $`M\to1`$ exactly when the traces eventually are integral and the **sum** of the positive translation lengths tends to zero. The sum is over embeddings of the minimal trace field. Repeating a field of definition can otherwise repeat the same algebraic multiplier.

## Closed hyperbolic manifolds whose short geodesic passes every archimedean test

Belolipetsky and Thomson give compact manifolds with systole
```math
 \ell_j=2\mathop{\mathrm{arcosh}}\left(\frac{j^2+\sqrt5}{j^2-\sqrt5}\right).
```
Their equation (4.1) computes the distance between the walls. Their doubling construction identifies twice this distance as the systole. [Belolipetsky–Thomson, section 4.2](https://arxiv.org/pdf/1008.2646#page=9).

Put $`a=5^{1/4}`$ and $`z_j=(j+a)/(j-a)`$ for integers $`j\ge3`$. Direct evaluation of $`(z_j+z_j^{-1})/2`$ gives the displayed hyperbolic cosine, so $`e^{\ell_j}=z_j^2\to1`$. The conjugates of $`z_j`$ are $`z_j,z_j^{-1}`$ and the two unit-circle values obtained by replacing $`a`$ by $`\pm i a`$. Its primitive integral polynomial is
```math
 \frac{j^4(X-1)^4-5(X+1)^4}{g_j},\qquad g_j=\gcd(j^4-5,40).
```
The Möbius inverse recovers $`a`$ from $`z_j`$, and $`X^4-5`$ is Eisenstein at five. Taking the gcd of the leading and cubic coefficients gives the displayed content, since the middle coefficient is six times the leading one. The conjugate squares are still distinct: the two nonreal conjugates have arguments $`\pm2\arctan(a/j)`$ of absolute value strictly less than $`\pi/2`$. Thus the degree stays four after squaring, and $`M(z_j^2)=M(z_j)^2`$ by the height power identity. In particular
```math
 M(e^{\ell_j})=\left(\frac{j^4-5}{g_j}z_j\right)^2
        \asymp j^8 .
```
Here the Mahler measure diverges entirely through the primitive leading coefficient while the archimedean product tends to one.

## A varying-field construction which guarantees integral holonomy

Conversely suppose a totally real algebraic integer $`u`$ has one conjugate $`u_0>4`$ and all remaining conjugates in $`(0,4)`$, with degree at least two. Over $`F=\mathbb Q(u)`$ take the form with Gram matrix
```math
 \begin{pmatrix}2&-u\\-u&2u\end{pmatrix}\ \oplus I_{n-1},
 \qquad n\ge2 .
```
The determinant of the block is $`u(4-u)`$. The form has signature $`(n,1)`$ at the physical place and is positive definite at every other real place. The reflections in its first two basis vectors are integral. On their span they have matrices
```math
 \begin{pmatrix}-1&u\\0&1\end{pmatrix},\qquad
 \begin{pmatrix}1&0\\1&-1\end{pmatrix}.
```
Their product has determinant one and trace $`t=u-2`$. It acts trivially on the other coordinates. The usual arithmetic orthogonal group therefore gives a compact finite-volume hyperbolic $`n`$-orbifold containing the closed translation of length $`\mathop{\mathrm{arcosh}}((u_0-2)/2)`$. Compactness follows from anisotropy over $`F`$, which follows from a positive definite conjugate. The polynomial $`X^2-tX+1`$ is irreducible over $`F`$ because its discriminant is negative at that conjugate. Equation (1) gives $`M(\lambda)=\lambda=e^\ell`$. This construction concerns a closed geodesic. Douba and Huang also construct a closed arithmetic manifold with this exact *systole* for every prescribed Salem number, in each fixed dimension $`n\ge2`$. [Arithmetic realization](https://arxiv.org/abs/1506.03727). [Douba–Huang, Theorem 2](https://arxiv.org/pdf/2404.15927#page=1).

As an integral check take the largest root $`t`$ of
```math
 Q(T)=T^5+T^4-5T^3-5T^2+4T+3,\qquad u=t+2 .
```
There is one root in each of $`(-2,-3/2),(-3/2,-1),(-1,0),(0,1),(2,9/4)`$ by the endpoint signs. Modulo two, $`Q`$ has no linear factor and leaves remainder $`T`$ modulo $`T^2+T+1`$. A reducible quintic has a factor of degree at most two, proving irreducibility. The resulting $`X^5Q(X+X^{-1})`$ is Lehmer's degree-ten polynomial, so the construction reproduces the known multiplier $`1.1762808\ldots`$. An infinite family of these $`u`$ with $`u_0\downarrow4`$ would disprove Lehmer in the Salem case. No such family is obtained here.

## Two restrictions on changing the field

For any integral reciprocal trace $`t`$ of Salem type write $`b=t/2`$ and $`\mathfrak b=\{x\in O_F:xb\in O_F\}`$. All nonphysical values of $`b`$ have absolute value below one. The ideal $`(b^2-1)\mathfrak b^2`$ is integral and nonzero. Taking norms gives
```math
 N\mathfrak b^{-2}\le|N_{F/\mathbb Q}(b^2-1)|
      \le b_0^2-1=\sinh^2\ell .
```
Consequently the denominator ideal of the half-trace must have norm tending to infinity in a counterexample, even though $`t`$ itself must be integral. This denominator is supported above two. For a family with $`N\mathfrak b\le B`$ the explicit length gap is $`\mathop{\mathrm{arsinh}}(1/B)`$.

There is also a restriction even if the degrees grow. Let $`K\subseteq\mathbb Q(\lambda)`$ be any subfield abelian over $`\mathbb Q`$, $`m=[\mathbb Q(\lambda):\mathbb Q]`$, and $`r=m/[K:\mathbb Q]`$. Theorem 1.1 of Amoroso and Zannier with base $`\mathbb Q`$ and abelian extension $`K`$, multiplied by $`m`$, gives an absolute constant $`c>0`$ such that
```math
 \log M(\lambda)\ge c[K:\mathbb Q]
           \left(\frac{\log\log(5r)}{\log(2r)}\right)^{13}.
```
In particular abelian trace fields, and trace fields of uniformly bounded degree over an abelian subfield, cannot give a counterexample by this construction. At bounded measure the abelian subfield degree is at most a fixed power of the logarithm of the full degree. This uses the cited theorem and does not restrict a general varying nonabelian trace field in the same way. [Amoroso–Zannier, Theorem 1.1](https://www.numdam.org/item/ASNSP_2000_4_29_3_711_0/).
