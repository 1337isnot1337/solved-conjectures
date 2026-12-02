# Quartic gap fields for the perturbed quintic

**Erdős worker 6. Research note for [Erdős #324](https://www.erdosproblems.com/324).** For the candidate $`f(T)=T^5+47T`$, the genus-three curve of unequal inputs with equal output has a rank-zero Jacobian. It has index four and at most sixteen rational divisor classes of degree four represented by rational divisors. Every point of degree four has a totally imaginary field whose discriminant is nonsquare in both $`\mathbb Q_5`$ and $`\mathbb Q_{47}`$. This constrains a parametric collision of degree four. The existence of integral collisions for this candidate remains open.

## The curve and its local point degrees

The projective plane model is
```math
 C:\quad 5X^4+10X^2G^2+G^4+16\cdot47W^4=0.
```
On $`W=1`$, take $`X=x+y`$, $`G=x-y`$. The equation is the divided difference $`16(f(x)-f(y))/(x-y)=0`$, with the derivative at $`x=y`$. The partial derivative with respect to $`W`$ forces a putative singular point onto $`W=0`$. If $`X=0`$ or $`G=0`$ there, both vanish. Otherwise the remaining derivatives would require $`X^2+G^2=5X^2+G^2=0`$, which is impossible. The same proof gives good reduction outside $`2,5,47`$. A smooth plane quartic has genus three. Its displayed equation is positive on every nonzero real vector, so $`C(\mathbb R)`$ is empty.

Let $`K/\mathbb Q_q`$ be a finite extension with normalized valuation $`v(q)=1`$, ramification index $`e`$, and residue degree $`j`$. We show $`C(K)=\varnothing`$ for $`q=5,47`$ whenever both $`e<4`$ and $`j<4`$. At infinity the equation, in the $`x,y`$ coordinates, says that $`x/y`$ is a primitive fifth root of unity. Its local degree at $`5`$ is four by the Eisenstein polynomial $`\Phi_5(T+1)`$. At $`47`$ it generates the unramified quartic extension, since $`47`$ has order four modulo $`5`$. For $`x=y`$ on the affine chart the equation is $`5x^4+47=0`$, which requires $`4\mid e`$ at either prime. We can therefore work with $`d=x-y\ne0`$.

- At $`5`$, with $`x,y`$ integral, the reduction of the divided difference is $`d^4+47`$. The element $`-47=3`$ in $`\mathbb F_5`$ has order four, so it is a fourth power in $`\mathbb F_{5^j}`$ exactly when $`4\mid j`$. If $`m=\min(v(x),v(y))<0`$ and $`v(d)=m`$, the pure-power divided difference has valuation $`4m`$. This follows by scaling out $`m`$, since the remaining reduction is the fourth power of the scaled difference. If $`v(d)>m`$, expand the divided difference as $`5y^4+10y^3d+10y^2d^2+5yd^3+d^4`$. The first term uniquely has lowest valuation $`1+4m<0`$, because $`4(v(d)-m)\ge4/e>1`$. In both cases the divided difference cannot cancel $`47`$, which is a unit.
- At $`47`$, the fifth-power map is injective on $`\mathbb F_{47^j}`$ for $`j<4`$. After scaling out $`m=\min(v(x),v(y))`$, the pure-power divided difference is a unit if the resulting residue inputs are distinct. If they coincide, both are units and its reduction is five times the fourth power of that common unit. Thus before the scaling the valuation is $`4m`$. This cannot equal the valuation $`1`$ of $`47`$ when $`e<4`$.

Consequently a closed point over $`\mathbb Q`$ has degree at least four, and a degree-four point has one place over each of $`5,47`$, either totally ramified or unramified of degree four. In the totally ramified case the extension is tame and the local discriminant has odd valuation three. In the unramified case Frobenius acts as a four-cycle on the embeddings, so the discriminant is a nonsquare unit. Both alternatives give the claimed discriminant restriction. The argument at $`47`$ also gives the curve's index, the gcd of closed point degrees.

At $`47`$ allow arbitrary $`e,j`$. If $`4\nmid j`$, the same scaling argument works: the fifth-power map is injective and the reduced derivative is a unit at nonzero inputs. Hence $`4m=1`$, so $`4\mid e`$. If $`4\mid j`$, then already $`4\mid ej`$. At infinity and on the derivative locus the conditions $`4\mid j`$ and $`4\mid e`$ at $`47`$ hold as above. Every completion above $`47`$ has degree divisible by four, so every global degree is divisible by four. A rational line cuts out a divisor of degree four, establishing the index.

## Three elliptic quotients and the rank calculation

The sign changes of $`X,G,W`$, modulo simultaneous negation, give a Klein four group. The full quotient is the conic in the squared coordinates and has genus zero. Each individual sign change has four fixed points, so its quotient has genus one. The pullbacks of differentials from the three genus-one quotients are the three distinct nontrivial character lines in $`H^0(C,\Omega^1)`$. Thus the sum of the three pullback maps on Jacobians is an isogeny onto $`J(C)`$. This is also the usual decomposition for a Ciani quartic. [Lachaud, Ritzenthaler and Zykin, Example 3.1.2](https://arxiv.org/abs/0802.4017).

Write $`\lambda=47`$ for the quotient computation. Eliminating $`X^2`$, $`G^2`$, or $`W^2`$ gives binary quartics $`y^2=a t^4+b t^2+c`$, respectively
```math
y^2=20t^4-80\lambda,\qquad
y^2=20t^4-16\lambda,\qquad
y^2=-16\lambda(5t^4+10t^2+1).
```
For the first take $`t=G/W`$ and $`y=5(X^2+G^2)/W^2`$. For the second take $`t=X/W`$ and $`y=(G^2+5X^2)/W^2`$. For the third take $`t=X/G`$ and $`y=16\lambda(W/G)^2`$. The binary-quartic Jacobian can be written $`Y^2=U(U^2-2bU+b^2-4ac)`$. Indeed translating $`U`$ by $`2b/3`$ and scaling to the standard short model gives coefficients $`-27(b^2+12ac)`$ and $`-27(72abc-2b^3)`$. This gives, after rational scalings,
```math
E_1:\ Y^2=U^3+1175U,\qquad E_2:\ Y^2=U^3+235U,\qquad
E_3:\ Y^2=U(U^2+235U+11045).
```
[Tom Fisher, *A formula for the Jacobian of a genus one curve of arbitrary degree*, Section 1](https://www.dpmms.cam.ac.uk/~taf1000/papers/jacobians.pdf).

For $`E:Y^2=U(U^2+A U+B)`$, the standard 2-isogenous curve has coefficient pair $`(-2A,A^2-4B)`$. The rank $`r`$ satisfies $`2^{r+2}=|\alpha(E)|\,|\alpha(E')|`$. The descent image lies among signed squarefree divisors $`d`$ of $`B`$. Membership requires coprime integers $`m,n`$ for which $`d m^4+A m^2n^2+(B/d)n^4`$ is a square. The identity and the rational point $`(0,0)`$ give the squareclasses of $`1`$ and $`B`$. The table leaves exactly those two classes in each case. Negative $`d`$ are excluded over $`\mathbb R`$ in the rows marked, and all other rejected classes fail modulo $`32`$ or $`25`$. For a prime power modulus, every primitive pair can be rescaled to $`(t,1)`$ or $`(1,t)`$, with $`t`$ divisible by the prime in the latter chart. Multiplication by a unit fourth power preserves square residues. [Dixit, Murty and Pathak, Section 2](https://www.imsc.res.in/~anupdixit/rankproblem.pdf#page=2).

| $`A`$ | $`B`$ | Exclude negative over $`\mathbb R`$ | Classes after the local tests |
|---:|---:|:---:|:---|
| 0 | 1175 | yes | $`1,47`$ |
| 0 | −4700 | | $`1,-47`$ |
| 0 | 235 | yes | $`1,235`$ |
| 0 | −940 | | $`1,-235`$ |
| 235 | 11045 | | $`1,5`$ |
| −470 | 11045 | yes | $`1,5`$ |

All three ranks are zero. The three elliptic point counts at $`3,7,13`$ are respectively $`(4,4,6)`$, $`(8,8,10)`$, and $`(10,20,10)`$, obtained by summing quadratic characters of the right sides. By the good reductions and the isogeny, $`J(C)`$ has orders $`96,640,2000`$ over those finite fields. Injectivity of prime-to-characteristic torsion first gives that the rational group is a 2-group by using the reductions at $`3,7`$, and then its order divides $`\gcd(96,640,2000)=16`$. [Exact verifier](verify_quintic_gap_curve.py).

## Consequence for parametric collisions

Every degree-four closed point determines an effective rational divisor. Subtracting a rational canonical divisor puts its class in $`J(C)(\mathbb Q)`$, so at most sixteen degree-four divisor classes represented by rational divisors can occur. Riemann–Roch gives dimension two for the canonical linear system (intersection with rational lines) and dimension one for every other represented class. For the latter, $`K_C-D`$ has degree zero and is nontrivial, hence has no nonzero section. Thus every degree-four point divisor lies either in the net of plane sections or in at most fifteen rational pencils. This bound does not require a claim that every abstract rational Picard point comes from a rational divisor.

Suppose four rational polynomials of degree at most four yield an eventually positive nontrivial collision. In either pair of opposite gaps from the [prime-degree family reduction](prime-degree-polynomial-families.md), a root of one gap absent from the other gives a point on $`C`$ over its field, by the equality of the two opposite increments of $`f`$. The root has degree exactly four by the local argument. If the two gaps have only shared roots, they are proportional: shared roots of degree at most three have a nonzero derivative $`f'`$ at the coincident inputs, so the equality of opposite increments matches their multiplicities. A shared root of degree four implies proportionality by the degree bound. If they have an unshared root, one gap is irreducible quartic and the other must then be a coprime irreducible quartic as well, unless it is constant. The constant possibility is excluded in a positive nontrivial polynomial collision by comparing the degrees of the opposite increments. Explicitly, the degree of $`f(v)-f(u)`$ for eventually positive distinct polynomials $`u,v`$ is $`\deg(v-u)+4\max(\deg u,\deg v)`$. Here the gap of degree four gives degree twenty, and an opposite constant gap gives degree at most sixteen.

If both opposite pairs are proportional, the fixed-ratio and signed third-moment argument in the linked family reduction excludes the identity. Hence a degree-at-most-four polynomial collision would need at least one pair of coprime quartics, each arising from a degree-four point on $`C`$ in the systems described above. The compatibility between the two gap pairs, and the existence of individual collisions on distinct nonnegative integers, remain open.

The [nonsplit conic and pencil classification](quintic-gap-pencils.md) lowers the bound to eight represented classes and shows that the noncanonical pencils are geometrically primitive.
