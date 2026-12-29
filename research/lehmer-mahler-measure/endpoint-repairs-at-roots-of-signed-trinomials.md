# Endpoint repairs at roots of signed trinomials

There is an absolute constant $`K`$ with the following property. Let $`\alpha`$ be any nontorsion root of
```math
             P(T)=T^L-a-bT^m,\qquad 0\lt m\lt L,\qquad a,b\in\{-1,1\}.       \tag{1}
```
A repair of the first power is a finite set $`A`$ of positive exponents admitting signs with $`1=\sum_{j\in A}\pm\alpha^j`$. Assign nonnegative weights $`\lambda_A`$ with $`\sum_{A\ni j}\lambda_A\le1`$ for each site. Then $`\sum_A\lambda_A\le K`$, independently of both exponents in (1) and of the lengths or sizes of the repairs. In particular there are at most $`K`$ disjoint repairs. The same bound holds for the last power of any finite window, by reversing (1). A single pair of equal-valued binary words with opposite endpoint bits is enough to furnish a repair.

At a prime $`p`$, consider $`1,x,\ldots,x^{n-1}`$ with $`P(x)=0`$ and $`\mathop{\mathrm{ord}}_p(x)>6\gcd(L,m)`$. The same constant bounds both endpoint packings whenever
```math
                       3^{(n-1)/2}n^{L/2}\lt p.                            \tag{2}
```
At $`n=\lceil\log_2p\rceil`$ this includes all $`L\le(2-\log_2 3-\delta)\ln p/\ln\ln p`$ for fixed $`\delta>0`$ and sufficiently large $`p`$. There is also a simultaneous bound for larger exponents. Fix $`C,\kappa,\epsilon>0`$. Outside $`O_{C,\kappa,\epsilon}(X^{3\kappa+\epsilon})`$ primes in $`X\lt p\le2X`$, every such multiplier for **any** signed trinomial of span $`L\le p^\kappa`$ has both packing totals bounded by $`K_{C,\epsilon}`$ at all $`n\le C\ln p`$. In particular the exceptional set has density zero for $`\kappa\lt1/3`$ upon taking $`\epsilon`$ sufficiently small. Spans $`L\le X^{o(1)}`$ cost $`O_{C,\epsilon}(X^\epsilon)`$ exceptional primes.

## A summable observation of the powers

It suffices to find a real linear observation of the power-basis vectors whose values $`u_i`$ satisfy $`u_0=1`$ and $`\sum_{i\ge1}|u_i|\le K`$. Indeed every repair then requires $`\sum_{j\in A}|u_j|\ge1`$, and the site weights can be summed in either order. We will average evaluations at contracting conjugates. All noncyclotomic roots of (1) are conjugate whenever any exist, by the signed-trinomial factorization theorem. Thus averaging even a selection of its contracting roots and taking the real part gives a valid observation. [Ljunggren, Theorem 3](https://tidsskrift.dk/math/article/view/10593)

Write $`d=\gcd(L,m)`$, $`N=L/d`$, $`M=m/d`$ and $`s=m/L`$. We first construct smooth contracting roots on part of a phase grid. For every $`s\in[0,1]`$ there is an open arc of $`\theta`$ on which the equation
```math
                       e^v=1+e^{i\theta}e^{s v}                        \tag{3}
```
has a smooth solution with $`\Re v\lt-c`$, for some $`c>0`$. For $`s>0`$ take $`\theta=\pi`$ and the unique negative real solution of $`e^v+e^{s v}=1`$. The derivative with respect to $`v`$ of the left side of the latter equation is strictly positive. At $`s=0`$ take $`\theta=3\pi/4`$ and a logarithm of $`1+e^{i\theta}`$, whose modulus lies strictly between zero and one before taking the logarithm. The implicit function theorem gives the claimed branch on an arc and a neighborhood of the original $`s`$. Shrinking the neighborhoods first and then covering $`[0,1]`$ by finitely many of them, we can use a uniform $`c>0`$ and uniform bounds on $`v`$ and its first two $`\theta`$ derivatives. Fix for each of the finitely many arcs a nonnegative smooth bump $`w`$ supported in it and having positive integral.

Put $`t_j=(2\pi j+\arg a)/L`$ for $`0\le j\lt L`$, and $`\theta_j=mt_j+\arg(b/a)`$ modulo $`2\pi`$. Whenever the bump for the chosen parameter $`s`$ is nonzero, set $`z_j=\exp(it_j+v(\theta_j)/L)`$. Substitution of (3) gives $`z_j^L=a+bz_j^m`$ and $`|z_j|\lt1`$. The $`\theta_j`$ form a translated regular $`N`$-point grid, each point repeated $`d`$ times. For all sufficiently large $`N`$ the total bump weight is at least $`c_0L`$ for an absolute $`c_0>0`$, by uniform convergence of the Riemann sums for the finitely many bumps. Let $`u_i`$ be the real part of the normalized weighted average of $`z_j^i`$.

The repeats make $`u_i=0`$ unless $`d\mid i`$, since their arguments $`t_j`$ are spaced by $`2\pi/d`$ at fixed $`\theta_j`$. Write $`i=qL+r`$, $`0\le r\lt L`$. If $`d\mid r`$, on the $`N`$-point grid the phase $`e^{\mathrm{i}\,i t_j}`$ is a constant of modulus one times $`e^{ih\theta_j}`$, where $`h\equiv(r/d)M^{-1}\pmod N`$. The other factor is the restriction of the periodic smooth function
```math
                     w(\theta)\exp\big((q+r/L)v(\theta)\big).
```
Its supremum and that of its second derivative are at most $`C(1+q)^2e^{-cq}`$, including on the zero extension off the bump. For a normalized sum of such a function against $`e^{ih\theta}`$ on a grid, taking two successive first differences multiplies the Fourier coefficient by $`(1-e^{2\pi i h/N})^2`$ and introduces the second difference of the function, of size at most $`(2\pi/N)^2`$ times the second derivative bound. Together with the supremum bound at frequency zero this gives
```math
           |u_{qL+r}|\le
           \frac{C'(1+q)^2e^{-cq}}{1+\mathop{\mathrm{dist}}(h,N\mathbb Z)^2}.       \tag{4}
```
As $`r`$ runs over the multiples of $`d`$ in $`[0,L)`$, the frequency $`h`$ visits each residue modulo $`N`$ once. Summing (4) first over $`r`$ and then over $`q`$ gives the desired absolute bound.

There are only finitely many reduced trinomials $`Y^N-a-bY^M`$ when $`N`$ is below the grid threshold. If one has a nontorsion root, its monic unit factor has a conjugate $`\beta`$ of modulus strictly less than one by Kronecker's theorem. All $`d`$-th roots of $`\beta`$ are contracting conjugates of $`\alpha`$ by the same trinomial factorization theorem applied to (1). Their uniform average has moments zero off the multiples of $`d`$, and moment $`\beta^j`$ at $`dj`$. The geometric series costs at most $`|\beta|/(1-|\beta|)`$ in positive degrees. Taking a maximum over the finite list completes the argument.

## Transfer to modular repairs

Every cyclotomic factor of (1) divides $`T^{6d}-1`$. Indeed if $`z`$ is a root of unity in (1), $`|a+bz^m|=1`$ gives $`z^m+z^{-m}=-ab`$, so $`z^m`$ is a sixth root of unity and so is $`z^L=a+bz^m`$. Bézout gives $`z^{6d}=1`$. The order condition therefore excludes roots of any such factor after reduction, even at primes where factors might coincide.

Let $`F`$ be any signed repair polynomial of degree $`e\le n-1`$ and weight $`w\le n`$, including its constant term. Set $`G=\gcd_{\mathbb Q[T]}(P,F)`$ monic. In the coefficient space of dimension $`L+e`$ the $`e`$ shifts of $`P`$ and the $`L`$ shifts of $`F`$ of degree below $`L+e`$ have rank $`L+e-\deg G`$. Indeed all linear dependencies are obtained by multiplying the pair $`(F/G,-P/G)`$ by a polynomial of degree less than $`\deg G`$. An integer minor of that rank is nonzero and, by Hadamard, has magnitude at most $`3^{e/2}w^{L/2}`$. Under (2) it survives modulo $`p`$. Since $`G`$ divides both inputs over the integers, if $`P(x)=F(x)=0`$ and $`G(x)\ne0`$ the reduced row space would be divisible by $`(T-x)G`$, dropping its rank. Hence $`G(x)=0`$ and the noncyclotomic factor divides $`F`$. All modular repairs thus transfer to the same native root. Reversing the list amounts to replacing $`x`$ by $`x^{-1}`$ and (1) by the normalized reciprocal trinomial; its span and the gcd of its exponents are unchanged.

For the dyadic assertion put $`n_* =\lceil C\ln(2X)\rceil`$. Suppose a fractional packing has weight greater than $`R>2K`$. Its mass on sets of size greater than $`2n_*/R`$ is at most $`R/2`$, because the sum of the sizes weighted by their loads is at most $`n_*`$. The smaller sets alone exceed the native bound. The number of signed words on such sets with constant term one through width $`n_*`$ is at most $`\exp(O(n_*\ln R/R))`$. There are $`O_\kappa(X^{2\kappa})`$ possible trinomials on the dyad. For each, take its unique noncyclotomic factor when present. Its Mahler measure is at most $`\sqrt3`$ by Jensen and Parseval. For every short word $`F`$ not vanishing on this factor, its resultant with the factor is a nonzero integer of absolute logarithm at most $`L\ln n_*+(n_*-1)\ln\sqrt3`$, by multiplying the conjugate bounds. A bad dyadic prime divides this resultant and costs at least $`\ln X`$. Choosing $`R`$ sufficiently large in terms of $`C,\epsilon`$ gives the stated exceptional count and rules out the proposed packing on all remaining marks. The same count with $`L=X^{o(1)}`$ proves the last assertion.
