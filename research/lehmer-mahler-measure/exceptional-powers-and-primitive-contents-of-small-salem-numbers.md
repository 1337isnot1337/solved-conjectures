# Exceptional powers and primitive contents of small Salem numbers

Let $`\theta`$ be the real root of $`X^3-X-1`$ and $`\phi=(1+\sqrt5)/2`$. Given any finite set of positive exponents, there are infinitely many Salem numbers $`\lambda<\theta`$ for which every selected powered endpoint has content one for **every** shortest interlacer. These examples have an integral strict interlacer of leading coefficient at most two. In another subplastic family, a shortest interlacer has unit numerator. One can also arrange for a shortest interlacer to have both primitive contents and exact uniform-circle moments through one third of the trace degree, rounded down as below. With the ceiling $`\phi`$ in place of $`\theta`$, one can require the stronger condition that every selected $`\lambda^k-1`$ be a global unit.

Here $`t=\lambda+\lambda^{-1}`$, $`p`$ is its minimal polynomial, $`R=\mathbb Z[t]`$ and $`C_k(t)=\lambda^k+\lambda^{-k}`$. For an integral strict interlacer $`A`$ of positive leading coefficient $`K`$, let $`q_A(k)`$ be the positive coefficient content of $`A(Y)(C_k(Y)-2)^2\bmod p(Y)`$. Write $`I=I(p)`$ for the least possible $`K`$. The element $`A(t)/p'(t)`$ is totally positive in the trace dual of $`R`$ and has trace $`K`$. [Divisibility and residue rank of a shortest interlacer](prime-divisibility-and-the-residue-rank-of-a-shortest-salem-interlacer.md).

Silverman studied how frequently powers of small Salem numbers are exceptional units. Zaïmi proved that any finite set of powers can simultaneously be exceptional for infinitely many Salem numbers, in each of infinitely many degrees. The construction below puts a uniform upper bound on the Salem numbers in that statement. Stewart treats bounds on the length of a consecutive sequence of exceptional powers in terms of the degree. [Silverman, Section 4](https://doi.org/10.1216/rmjm/1181072040). [Zaïmi, Theorem 2](https://arxiv.org/pdf/2309.07723#page=2). [Stewart, *Exceptional units and cyclic resultants, II*](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/exceptional_units-5_0.pdf).

## Avoiding specified primes below the plastic number

Fix positive integers $`L,M`$. Take $`T`$ divisible by $`6`$ and $`L`$ and put $`N=1+MT`$. One can enlarge $`T`$ through these multiples. For $`a=X^3-X-1`$ and its reciprocal $`a^*=1-X^2-X^3`$, set

```math
 D_N=X^N a-a^*,\qquad D_1=(X-1)(X+1)(X^2+X+1),\qquad E_N=D_N/D_1.
```

Since $`D_1\mid X^T-1`$ the following is an identity of integral polynomials:

```math
 E_N=1+Xa\,\frac{X^T-1}{D_1}
                    \sum_{j=0}^{M-1}X^{Tj}.
```

In particular $`E_N=1`$ in $`(\mathbb Z/M\mathbb Z)[X]/(X^L-1)`$. For every prime $`\ell\mid M`$ the polynomials $`E_N`$ and $`X^L-1`$ are coprime modulo $`\ell`$, including when $`\ell\mid L`$.

The polynomial $`a`$ has one real root $`\theta>1`$, and its other roots are a nonreal conjugate pair of modulus $`\theta^{-1/2}`$. Each $`D_N`$ has at most one root strictly outside the unit circle, counted with multiplicity. Indeed for $`0<u<1`$ Rouché's theorem on the circle gives $`X^Na-u a^*`$ the same interior root count as $`X^Na`$. Letting $`u`$ increase to one gives the assertion by continuity of roots. Now $`D_N(1)=0`$, $`D_N'(1)=7-N`$, and $`D_N(\theta)=-a^*(\theta)>0`$. Thus for $`N>7`$ there is a unique exterior root $`1<\lambda_N<\theta`$. Its inverse is a root by anti-reciprocity. The minimal polynomial of $`\lambda_N`$ has constant coefficient of absolute value one since it divides the monic unit polynomial $`D_N`$. The product of the moduli of its conjugates then forces it to contain the only interior root $`\lambda_N^{-1}`$. Its degree exceeds two, since a positive reciprocal quadratic unit larger than one is at least $`(3+\sqrt5)/2`$. Hence $`\lambda_N`$ is Salem. For any $`1<x<\theta`$ one has $`x^N a(x)-a^*(x)<0`$ eventually. This puts $`\lambda_N`$ arbitrarily close to $`\theta`$ from below. Distinct large $`N`$ give distinct roots since a common exterior root of two sections would be a common root of $`a,a^*`$.

The exact congruence for $`E_N`$ holds for every $`T`$ above. One may also arrange that $`E_N`$ itself is the Salem minimal polynomial. The curve $`Y a(X)-a^*(X)=0`$ has only finitely many points with both coordinates roots of unity. Indeed it is irreducible, by coprimality of $`a,a^*`$ and linearity in $`Y`$. The quotient $`a^*/a`$ has a zero and a pole on the nonzero complex torus, so its graph is not a one-dimensional torsion coset. Apply the cyclotomic-points theorem of Beukers and Smyth. Make $`T`$ divisible by all first-coordinate orders in this finite set. Every root of unity $`\zeta`$ of $`D_N`$ now satisfies $`\zeta^N=\zeta`$, and hence is a root of $`D_1`$. These roots are simple for sufficiently large $`N`$, since the derivative in angle of the argument of $`z^N a(z)/a^*(z)`$ is $`N+O_a(1)`$ uniformly on the circle. All other factors besides the Salem minimal polynomial are cyclotomic by Kronecker's theorem. This proves the assertion and gives

```math
             \deg\lambda_N=N-1,\qquad
             |p(2)|=|E_N(1)|=(N-7)/6 .
```

For any fixed monic irreducible nonreciprocal Pisot seed $`b`$ with nonzero constant term, the same finite-torsion argument bounds the cyclotomic factors of $`X^N b-b^*`$ independently of $`N`$. For large $`N`$ their roots are simple. After removing $`X-1`$ their values at one belong to a fixed finite set of nonzero integers. The derivative at one is $`(N-\deg b)b(1)+2b'(1)`$. Consequently the absolute value at one of the Salem factor in such a section grows linearly in $`N`$. [Beukers and Smyth, *Cyclotomic points on curves*, main theorem](https://webhomes.maths.ed.ac.uk/~chris/preprints/beukers_smyth.pdf).

There is an interlacer of trace two for $`E_N`$ in the progression with precisely the padding $`D_1`$. Use the signed circle weights for the Pisot association $`D_N`$. Their total mass is one and their nonconstant moments of orders $`1,\ldots,N-1`$ vanish by the expansion of $`1-2z^Na(z)/D_N(z)`$ at zero and inversion symmetry. Projection to $`y=z+z^{-1}`$ and multiplication by $`1-y/2`$ gives positive integral moments with positive weight at every Salem trace. The padding traces are $`2,-2,-1`$, and the factor $`1-y/2`$ already removes the first. Multiplication by $`g(y)=(y+2)(y+1)^2`$ removes the others and preserves integral moments and strict positivity on the Salem traces. Since $`N>7`$, its total mass is the same as for the projection of uniform circle measure, the arcsine probability $`\omega`$ on $`[-2,2]`$. Explicitly it is

```math
          \frac12\int (4-y^2)(y+1)^2\,d\omega(y)=2,
```

using symmetry and the second and fourth moments two and six. The resulting rational generating function with denominator $`p`$ has integral numerator by its integral moment expansion at infinity. Its positive residues give a strict interlacer with leading coefficient two. Thus $`I(p)\le2`$. [Positive weights and integral moments from a Pisot association](pisot-association-level-and-the-integral-trace-interlacer.md#a-positive-measure-from-a-pisot-association).

## Simultaneous content one for every minimizing interlacer

For any primitive interlacer numerator $`A`$ and every $`k\ge1`$, the total positivity and dual integrality of $`A(t)(C_k(t)-2)^2/(q_A(k)p'(t))`$ give

```math
        q_A(k)\,\frac{I}{K}
          \le \max\{16,(\lambda^k+\lambda^{-k}-2)^2\}.
```

Indeed the normalized positive trace weights sum to one and every compact squared multiplier is at most 16. Every minimizing numerator is primitive, since a common coefficient factor would divide it to a strictly smaller integral interlacer.

Fix $`H\ge1`$ and a real bound $`B\ge1`$ for $`K/I`$. Take $`L`$ divisible by every integer from one to $`H`$. In the preceding construction make $`M`$ divisible by every prime up to

```math
                B\max\{16,(\theta^H+\theta^{-H}-2)^2\}.
```

At any prime $`\ell\mid M`$ the endpoint $`C_k(t)-2`$ is a unit in $`R/\ell R`$ for all $`k\mid L`$. Otherwise some root of $`p`$ in an algebraic closure of $`\mathbb F_\ell`$ has the form $`z+z^{-1}`$ with $`z^k+z^{-k}=2`$, hence $`z^k=1`$ in every characteristic. The reciprocal lift gives a common root of the Salem polynomial and $`X^L-1`$, contradicting the congruence. Multiplication by this unit preserves nonzero reduction of every primitive numerator. None of these primes divides $`q_A(k)`$, whereas every possible prime divisor for $`k\le H`$ belongs to this list. Therefore

```math
         q_A(1)=\cdots=q_A(H)=1
             \qquad\text{for every primitive }A\text{ with }K\le B I .
```

This is simultaneous over all shortest interlacers. The exact integer endpoint norm in the preceding section can grow without contributing a single prime to the contents in this entire list.

## A shortest interlacer with unit numerator

There is a second progression of the same below-Pisot sections. With $`d`$ the trace degree, a monic strict interlacer in this progression has numerator a **unit** in $`R`$. In particular multiplying it by any primitive integer polynomial of degree less than $`d`$ keeps the coefficient content one. This holds for multipliers whose degree grows with the field.

Indeed $`D_8/(X-1)`$ is Lehmer's irreducible degree-ten polynomial. Its trace polynomial is $`Y^5+Y^4-5Y^3-5Y^2+4Y+3`$. Its reduction modulo two is irreducible, and the trace field has a compact real place, so its reciprocal lift is irreducible as well. The only root of unity in $`D_8`$ is one. Take $`N\equiv 8`$ modulo an even common multiple of the finite torsion orders above. For all sufficiently large such $`N`$ the full cyclotomic factor of $`D_N`$ is the simple factor $`X-1`$. The Salem minimal polynomial is now $`S=D_N/(X-1)`$ of degree $`2d=N+2`$. [Lehmer's trace polynomial and a trace-one interlacer](where-shortest-salem-interlacers-carry-their-mass.md#finite-bounds-and-an-explicit-test-for-descent).

The positive trace measure from the same Pisot association has integral moments, total mass one, and its sole padding trace two has zero weight. Write its trace-dual element as $`U(t)/p'(t)`$. Its numerator $`U`$ is a monic strict interlacer. To determine it at a root $`z`$ of $`S`$, put $`y=z+z^{-1}`$. Before the projection, the signed circle weight at $`z`$ is $`z^{N-1}a(z)/D_N'(z)`$, equal to the weight at its inverse. Projection and multiplication by $`1-y/2`$ give

```math
 U(y)=(2-y)\frac{z^{N-1-d}a(z)}{(z-1)(1-z^{-2})}
                  =-\frac{z^{d-2}a(z)}{z+1}.
```

Here we used $`S(z)=z^dp(y)`$ and differentiated it at a root. Now $`S(-1)=1`$ since $`N`$ is even, so $`z+1`$ is a unit. Also $`a^*\equiv-X(X+1)\pmod a`$ has absolute resultant one with $`a`$, as $`a(0)=a(-1)=-1`$. Thus $`a(z)`$ is a unit because $`|\mathop{\mathrm{Res}}(D_N,a)|=1`$. The formula makes $`U(t)`$ an algebraic unit in the trace field. Its inverse belongs to $`\mathbb Z[U(t)]\subset R`$ by its monic minimal polynomial. Multiplication by $`U(t)`$ is consequently an integral lattice automorphism of $`R`$. In particular every primitive $`G\in\mathbb Z[Y]`$ of degree less than $`d`$ has $`U(t)G(t)`$ of content one in the power basis. Applied to the squared endpoint, this gives $`q_U(k)=1`$ whenever $`2k<d`$. At $`N=8`$ the formula gives $`U(Y)=Y^4-4Y^2-Y+2`$ of resultant one with the displayed trace polynomial.

The unit numerator also produces shortest interlacers with many exact uniform-circle moments. For $`1\le j\le d`$ the polynomial $`f_j(Y)=(2-C_j(Y))/(2-Y)`$ is monic of degree $`j-1`$ and is strictly positive at every Salem trace, including the exterior one. Multiplication by $`f_j(t)`$ changes the weight relative to the original signed trace measure from $`1-y/2`$ to $`1-C_j(y)/2`$. That signed measure integrates $`C_s`$ to zero for $`1\le s<N`$, and integrates one to one. Thus the new interlacer still has total mass one. Its weighted $`C_r`$-moment is zero whenever $`1\le r<j`$ and $`r+j<N`$, by $`C_j C_r=C_{j+r}+C_{j-r}`$. This agrees exactly with the projection of uniform circle measure.

Take $`r_0=\lfloor(d-1)/3\rfloor`$ and $`j=r_0+1`$. For **one and the same shortest interlacer** the first $`r_0`$ weighted Chebyshev moments vanish and the first $`r_0`$ powered contents all equal one: the monic product $`f_j(C_k-2)^2`$ has degree $`j-1+2k\le 3r_0<d`$, before multiplication by the unit $`U(t)`$. The exterior trace still has positive weight. When $`r_0\ge1`$ this weight is at most $`2\lambda_N^{-r_0}`$ by the vanishing $`C_{r_0}`$-moment and the compact bound two. Thus even exact agreement with uniform-circle moments on a linearly growing range can coexist with complete absence of divisibility on that range.

## Global exceptional powers below the golden ratio

For any prescribed $`L\ge1`$ let $`m=2^{v_2(L)}`$ and put

```math
 a_m=X^m(X^2-X-1)+(X^2-1),\qquad
                       a_m+a_m^*=-X(X^m+1).
```

On $`|z|=1`$ one has $`|z^2-z-1|^2-|z^2-1|^2=1`$. Rouché's theorem gives $`a_m`$ exactly one root outside the unit circle, and none on it. This root $`\beta_m`$ lies in $`(1,\phi)`$ by the signs at these endpoints. Take $`N`$ a multiple of $`2L`$ with $`N\ge m+2`$. The roots of $`X^m+1`$ all have order $`2m`$, which does not divide $`L`$. The two monic polynomials are relatively prime over the rationals. Both divide $`X^N-1`$ over the integers, so their product divides it. Hence

```math
 \frac{X^N a_m+a_m^*}{X^m+1}
    = -X+a_m\frac{X^N-1}{X^m+1}
    \equiv -X \pmod {X^L-1} .
```

The absolute resultant is one. Every monic factor has the same property individually. The sign-plus section has at most one exterior root by the Rouché argument used above. It is negative at $`\beta_m`$ by the displayed reciprocal identity and positive at $`\phi`$ since its value there is $`\phi(\phi^N-\phi^m-2)>0`$. Its exterior root $`\lambda`$ therefore lies in $`(\beta_m,\phi)`$ and is Salem by the unit and reciprocity argument. For fixed $`m`$ these roots tend to $`\beta_m`$ as $`N`$ grows and are distinct, since $`a_m`$ is nonzero at every such root. In particular the resultant gives infinitely many Salem numbers below $`\phi`$ with $`\lambda^k-1`$ a global unit for every $`k\mid L`$.

In this family $`C_k(t)-2=(\lambda^k-1)^2/\lambda^k`$ is a unit of $`R`$ itself for the selected powers: it belongs to $`R`$ and its integral field norm has absolute value one, so its inverse is an integral polynomial in it. In particular $`|p(2)|=1`$ and the corresponding contents are one for **every** primitive numerator, of any leading coefficient. If $`L`$ is divisible by $`1,\ldots,H`$, the same argument gives units $`C_j(t)-C_i(t)`$ for $`0\le i<j\le\lfloor H/2\rfloor`$, by factoring this difference as $`\lambda^{-j}(\lambda^{j-i}-1)(\lambda^{j+i}-1)`$.

For a consecutive list choose $`L=\mathop{\mathrm{lcm}}(1,\ldots,H)`$, $`N=4L`$. The degree is at most $`4L+m+2`$. As $`H\to\infty`$ also $`m\to\infty`$ and $`\beta_m\to\phi`$, because for each fixed $`x\in(1,\phi)`$ the leading summand of $`a_m(x)`$ tends to minus infinity. Thus these numbers tend to $`\phi`$ from below; their degrees tend to infinity by finiteness at bounded degree and height. The prime number theorem in the form $`\log L\sim H`$ gives a consecutive list of length at least $`(1-o(1))\log\deg\lambda`$ along this sequence.

The two constructions give obstructions to arguments relying on a prescribed finite set of exponents, even with an upper bound on the Salem number. They leave open whether powers selected in terms of $`\log\lambda`$ necessarily supply a nontrivial content along a hypothetical sequence converging to one.
