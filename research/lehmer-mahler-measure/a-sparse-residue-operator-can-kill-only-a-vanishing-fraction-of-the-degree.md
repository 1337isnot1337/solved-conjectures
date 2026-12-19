# A sparse residue operator can kill only a vanishing fraction of the degree

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$, let $`K=\mathbb Q(\alpha)`$, and put $`h=\log M(\alpha)`$. For a rational prime $`p`$, write $`A`$ for multiplication by $`\alpha`$ on the $`d`$-dimensional space $`O_K/pO_K`$. Choose a nonzero Laurent polynomial $`F`$ over $`\mathbb F_p`$ with at most $`s\ge2`$ nonzero coefficients in an interval of width $`E`$. The following bound holds for every prime, including ramified primes:

```math
 \frac{\dim_{\mathbb F_p}\ker F(A)}d
       \le 256s\left(\frac{E h}{d}\right)^{1/(12s+6)}.                 \tag{1}
```

In particular, on any sequence with $`M(\alpha)\to1`$, every such operator with fixed $`s`$ and $`E=O(d)`$ has rank $`d-o(d)`$, uniformly in its coefficients, exponents and prime. On **every** $`A`$-invariant subquotient of dimension at least $`\delta d`$, the same short powers are linearly independent as operators as soon as the right side of (1) is less than $`\delta`$. Indeed if $`F(A)U\subset V\subset U`$, the nullity of its restriction to $`U`$ is at least $`\dim U-\dim V`$. This is an exact nullity estimate over finite fields.

There is a test using only an input polynomial. Let $`P\in\mathbb Z[X]`$ be monic of degree $`d>0`$, with no zero or root-of-unity roots, and let $`F\in\mathbb F_p[X]`$ have degree $`E`$ and at most $`s`$ terms. Then

```math
 \frac{\deg\gcd(\bar P,F)}{d}
       \le 256s\left(\frac{E\log M(P)}{d}\right)^{1/(12s+6)}.         \tag{2}
```

Thus a sparse modular polynomial of degree at most $`Cd`$ sharing even $`\delta d`$ degrees with $`\bar P`$, counted with multiplicity, gives the uniform gap $`\log M(P)\ge C^{-1}(\delta/(256s))^{12s+6}`$. The rest of the reduced polynomial may be arbitrary. Full modular dependence requires all $`d`$ directions to be killed and has a better constant from the [short-power basis theorem](every-fixed-number-of-short-powers-extends-to-an-integral-basis.md). Silverman's theorem treats modular divisibility by a full geometric sum of degree proportional to $`d`$. Such a sum divides a binomial, so it gives an example of the overlap in (2). [Silverman, *Lehmer’s conjecture for polynomials satisfying a congruence divisibility condition*](https://doi.org/10.5802/jtnb.820).

## The norm of a partially vanishing relation

Translate the support to start at zero. This preserves nullity since $`A`$ is invertible. A single monomial has trivial kernel, so assume at least two terms. Lift the coefficients to integers, retaining their support, and write $`f=F(\alpha)`$ for this lifted evaluation. The ideal $`I=(p,f)`$ in $`O_K`$ has absolute norm $`p^k`$, where $`k=\dim\ker F(A)`$. Indeed the quotient by $`I`$ is the cokernel of $`F(A)`$, whose dimension equals its nullity. For any $`m\ge1`$, the norm of $`I^m`$ is $`p^{mk}`$. This uses the maximal order and includes the nilpotent part of the residue algebra.

Suppose $`k/d\ge\delta>0`$. Put $`u=s/\delta`$, $`m=\lceil(64u)^2\rceil`$ and $`B=(m^3+1)^s`$. The [sumset construction](every-fixed-number-of-short-powers-extends-to-an-integral-basis.md#a-polynomial-divisible-at-the-selected-unit) gives a nonzero integer polynomial $`G`$ of degree at most $`m^3 E`$, with at most $`B`$ terms and coefficients of absolute value at most $`p-1`$, such that $`G=HF^m+p^mJ`$ over the integers, using the chosen lift of $`F`$. The construction depends only on its support and its leading coefficient being a unit modulo $`p`$. Specifically, the sets of sums of $`jm`$ exponents for $`0\le j\le m^2`$ have size at most $`B`$. At some step from $`N'`$ to $`N`$ their growth satisfies $`m(N-N')<N`$ since $`\log_2 B<m/2`$. The $`N'`$ translates of $`F^m`$ with distinct leading terms then identify two different $`p`$-digit coefficient words modulo their span over $`\mathbb Z/p^m\mathbb Z`$. Their difference gives $`G`$. Its evaluation lies in $`I^m`$, even when $`F(\alpha)`$ is nonzero modulo $`pO_K`$.

Write $`L=Eh/d`$. If $`G(\alpha)=0`$, the [coefficient correlation inequality](a-coefficient-correlation-bound-for-every-multiple-of-a-small-measure-factor.md) gives $`L\ge (64m^3B^2)^{-1}`$, since the largest absolute coefficient is at least $`1/B`$ of the sum of their absolute values. Otherwise $`(G(\alpha))\subset I^m`$, giving

```math
 p^{m\delta}\le |N_{K/\mathbb Q}G(\alpha)|^{1/d}
                 \le(p-1)B\exp(m^3 L).
```

Here $`m\le8192u^2`$ and $`\log_2B\le s(40+6\log_2u)<m\delta/2`$ for $`u\ge2`$. Thus $`m^3L>(m\delta/2-1)\log2>1`$ in this branch. Both branches give $`L\ge(64m^3B^2)^{-1}`$. Since $`B\le(2m)^{3s}`$ and $`2m\le(128u)^2`$, one has $`64m^3B^2\le(256u)^{12s+6}`$. Take $`\delta=k/d`$ to prove (1) when $`k>0`$.

## Reading the mass from a factor modulo a prime

For irreducible monic $`P`$, its reduction is the characteristic polynomial of $`A`$. At an irreducible modular factor $`D`$, let $`b_j`$ be the exponents of the primary blocks of $`A`$ and let $`a`$ be the multiplicity of $`D`$ in $`F`$. The contribution to the nullity is $`\deg(D)\sum_j\min(a,b_j)`$. This is at least $`\deg(D)\min(a,\sum_j b_j)`$, the contribution to the gcd degree. Splitting a primary block can increase the nullity, so the gcd test also applies at primes dividing the power-basis index.

For reducible $`P=\prod_i P_i^{v_i}`$, the gcd degree is at most $`\sum_i v_i\deg\gcd(\bar P_i,F)`$. If $`|P(0)|=1`$, apply the irreducible bound with $`L_i=E\log M(P_i)/\deg P_i`$, and average with weights $`v_i\deg(P_i)/d`$. Concavity of $`x^{1/(12s+6)}`$ gives (2) with the same constant. If $`|P(0)|\ge2`$, then $`\log M(P)\ge\log2`$ and the gcd fraction is at most $`\min(1,E/d)`$, which already gives (2). A nonzero constant $`F`$ has gcd degree zero.

For example, suppose that at a fixed prime $`p`$ a polynomial with at most $`s`$ terms occurs as a nonconstant factor $`R`$ of $`\bar P`$ with multiplicity $`e`$, and $`e\deg R\ge\delta d`$. Raise $`R`$ to the smallest power of $`p`$ at least $`e`$. The resulting polynomial still has at most $`s`$ terms, has degree at most $`pd`$, and shares at least $`\delta d`$ degrees with $`\bar P`$. Formula (2) gives a gap uniform in degree and multiplicity. It remains open whether every putative sequence approaching measure one admits a sparse test capturing a fixed positive fraction of its degree in a degree-proportional window.

## How much of the spectrum can have short Frobenius orbits

Fix a positive integer $`J`$, set $`s=J+1`$ and $`\beta=1/(12s+6)`$. Over an algebraic closure of $`\mathbb F_p`$, count the dimensions of all Jordan blocks whose eigenvalues have degree at most $`k`$ over $`\mathbb F_p`$, truncating the height of each block at $`J`$. For the operator $`A`$ in (1) the resulting dimension $`D_{k,J}`$ satisfies

```math
 \frac{D_{k,J}}d\le \frac{256s}{1-2^{-\beta}}
             \left(\frac{Jp^k h}{d}\right)^\beta.                     \tag{3}
```

For each $`1\le j\le k`$ use $`F_j=(X^{p^j}-X)^J`$. It has at most $`J+1`$ terms and width at most $`Jp^j`$. Every eigenvalue of degree exactly $`j`$ is a simple root of $`X^{p^j}-X`$, so the corresponding kernel includes the first $`J`$ layers of every block at that eigenvalue. Apply (1) and sum. The bounds form a geometric progression whose sum is at most its last term divided by $`1-p^{-\beta}`$. This summation keeps the constant uniform even when $`k`$ grows.

If the minimal polynomial is squarefree modulo $`p`$, take $`J=1`$. All blocks then have height one. Along any hypothetical sequence with $`h\to0`$, whenever $`p^k h/d\to0`$, the irreducible modular factors of degree at most $`k`$ together occupy $`o(d)`$ degrees. In particular one can take $`k=\lfloor\log_p(d/\sqrt h)\rfloor`$. In this squarefree case these factor degrees are exactly the Frobenius cycle lengths on the conjugates. For arbitrary reduction (3) also controls bounded Jordan layers at ramified primes. The [local discriminant estimates](the-local-degree-on-small-residue-spectra.md) give complementary bounds on whole generalized eigenspaces.

[Exact integral-basis and norm checks](verify_sparse_residue_kernel.gp).
