# Cross ratios and a Frey curve check for pure powers

[Erdős #324 research](README.md) · [Issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

A positive pure power collision produces a cross ratio that is a rational $`p`$-th power. An elliptic curve with rational 3-torsion places multiplicative reduction at its zero and pole, as desired for level lowering modulo $`p`$. It also has additive reduction of inertia order 3 at variable primes unless a cross difference has valuation divisible by three. This is a surviving conductor factor in this particular construction.

## Cross ratio and discriminant

Write $`A=a^p,B=b^p,C=c^p,D=d^p`$ for a collision $`A+B=C+D=S`$ at an odd prime exponent $`p\geq5`$. The ordered list of branch points $`0,A,S,C`$ has
```math
\frac{(A-0)(S-C)}{(C-0)(S-A)}=\frac{AD}{BC} .
```
Write this ratio in lowest terms as $`L/M`$, so both $`L`$ and $`M`$ are positive integral $`p`$-th powers. The ratio is not one: $`AD=BC`$ would give $`a/b=c/d`$, which with the equality of the positive power sums gives identical pairs. Put $`\delta=L-M\ne0`$.

The family $`y^2+3xy+(1-t)y=x^3`$ has multiplicative fibres at $`t=0,1`$ and potentially good reduction at infinity. Substituting $`t=L/(L-M)`$ and clearing denominators gives
```math
E:\quad y^2+3\delta xy-M\delta^2y=x^3,
\qquad
\Delta=-27LM^3\delta^8,\quad c_4=9\delta^3(9L-M).
```

At a prime $`q\notin\{2,3,p\}`$ dividing $`L`$ or $`M`$, $`c_4`$ is a unit and the discriminant valuation is a positive multiple of $`p`$. These are the multiplicative primes where the residual inertia of the Tate curve is trivial modulo $`p`$. At a prime $`q\notin\{2,3,p\}`$ with $`j=v_q(\delta)>0`$, both $`L,M`$ are units and the displayed model has $`v_q(\Delta)=8j`$. Dividing its $`a_1,a_3`$ by the first and third powers of a uniformizer to exponent $`\lfloor 2j/3\rfloor`$ keeps them integral and leaves minimal discriminant valuation $`0,8,4`$ when $`j\equiv0,1,2\bmod3`$, respectively. These valuations are all less than 12, so they are minimal. The corresponding reduction is good, IV*, or IV. The latter two have tame inertia of order three. That order survives reduction of the representation modulo $`p`$ because $`p\ne3`$. Thus the prime stays in the residual conductor. [Dokchitser and Dokchitser, Theorem 1 and the tame degree-three cases](https://arxiv.org/abs/1209.1414).

The invariant formulas and local types were also checked in PARI/GP at $`q=7`$, $`p=5`$, taking $`L=(1+7^j)^5,M=1`$ for $`j=1,2,3`$, and with $`7^5`$ in either the numerator or denominator for the multiplicative cases.

## Changing the ordering

One can also use the ratios $`AB/(CD)`$ and $`AC/(BD)`$, up to inversion. On the plane $`A+B=C+D=S`$ the three unsimplified numerator differences are
```math
AB-CD=(A-C)(B-C),\qquad
AC-BD=-S(B-C),\qquad AD-BC=S(A-C).
```
Hence different orderings have different additive divisors. In particular, at the generic point of $`A=C`$, with the other displayed factors and the four coordinates units, the first and third curves have type IV*, whereas the second has good reduction. The roles rotate at the other two factors. There is no isogeny between the corresponding generic elliptic curves even over an algebraic closure of the function field. Indeed they are non-CM since they have multiplicative divisors. An isogeny between non-CM elliptic curves over an algebraic closure is defined over an extension of degree at most two, since Galois acts on their rank-one geometric homomorphism group by a sign. Such an extension cannot remove tame inertia of order 3, so their local inertia at $`A=C`$ is incompatible with an isogeny. The problem in applying this comparison to an integer collision is controlling the prime factors of the differences, whose valuations at the positive integer specializations are not determined by $`p`$.
