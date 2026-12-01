# Rational affine collision lines through integral points

[Erdős #324 research](README.md) · [Affine families with nonnegative tails](linear-quartic-families.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

For $`f(X)=X^4+2X`$, every rational affine line in the collision threefold that contains an integral point is diagonal. Here diagonal means the two unordered pairs of affine functions agree. In particular a nondiagonal rational line cannot contribute even one integral collision, regardless of the signs or ordering of its slopes. This does not decide whether isolated integer collisions exist.

## The equations of a line

Write the vector of input functions as $`u t+v`$, with $`u,v\in\mathbb Q^4`$, $`u\ne0`$, and put $`\Delta z=z_1+z_2-z_3-z_4`$. If all slopes are nonzero, the first three coefficients give $`\Delta u^4=\Delta(u^3v)=\Delta(u^2v^2)=0`$. As in the affine-family argument, the last two relations express the vector of intercepts as a common translation along $`u`$ plus $`\beta w`$, with $`\beta\in\mathbb Q`$ and

```math
w=(-u_2^2/u_1,\ u_1^2/u_2,\ -\delta u_4^2/u_3,\ \delta u_3^2/u_4),
\qquad \delta=\pm1 .
```

The argument uses the bases given by the squared slopes and their quarter turns, so does not require their signs to be positive. Absorb the translation into $`t`$, and let $`s=\Delta u,\ T=\Delta w,\ S=\Delta(uw^3),\ Q=\Delta w^4`$. The remaining coefficients require $`4\beta^3S+2s=0`$ and $`\beta^4Q+2\beta T=0`$.

### Zero slopes or matching absolute slopes

One nonzero slope is impossible by the leading coefficient. Three nonzero slopes are ruled out by Fermat's Last Theorem in degree four. If exactly two slopes are nonzero, their fourth powers and their cubic terms force the moving functions to be equal or negatives. Negatives leave a nonzero linear term. Equal moving functions leave equality of two constant $`f`$-values. The polynomial is injective on $`\mathbb Q`$: an equality at distinct rational $`x,y`$ gives $`X^3+g^2X+4=0`$ with $`X=x+y,\ g=x-y`$, excluded by the rank-zero curve $`432a1`$ as in the [quadratic-family proof](perturbed-quartic-quadratic-families.md#the-elliptic-obstruction-at-a-root-of-a-gap). Hence this line is diagonal.

For matching absolute slopes, write $`u=(\sigma_1 a,\sigma_2 b,\sigma_3 a,\sigma_4 b)`$ with $`a,b\gt0`$ and signs $`\sigma_i`$. We may scale to coprime integer magnitudes. If $`a\ne b`$, then $`Q=0`$. When $`\beta=0`$, $`s=0`$ makes the signed slopes match. When $`\beta\ne0`$, $`T=0`$ for $`\delta=1`$ forces both pairs of signs to agree, which again is diagonal. For $`\delta=-1`$, $`T=0`$ forces both pairs of signs to be opposite. Then, after cancellation of $`a+b`$ or $`a-b`$, the necessary value of $`\beta^3`$ is

```math
\beta^3=\frac{\pm a^2 b^2}{2(a^4+b^4)(a^2+b^2)(a\pm b)}.
```

Every odd prime factor of $`a,b`$ must have valuation divisible by three, and so must the odd part of $`a^4+b^4`$, since its odd prime factors occur in none of the other factors. If both $`a,b`$ are odd this makes them cubes and gives $`a^4+b^4=2c^3`$. Otherwise the valuation of the even magnitude is $`2\bmod3`$ and $`a^4+b^4=c^3`$, with one magnitude equal to four times a cube. These are impossible by the exclusions for sums of distinct rational cubes equal to 2 or sums equal to 4 in the [fixed-ratio proof](perturbed-quartic-fixed-ratio.md#no-rational-lines-or-conics-on-the-cubic-surface).

If $`a=b`$, then $`S=Q=0`$, so $`s=0`$ by the linear coefficient. Relabel slopes to match signs on both sides. When the two slopes have the same sign, the cubic and quadratic coefficients give equal sums and equal sums of squares of the intercepts, hence the same pair. When their signs are opposite, those coefficients give equal intercept differences and equal sums of squares. The intercept means are then equal or negatives. In the second case the fourth-power sums of the intercepts agree, and the constant coefficient forces their ordinary sums to agree, so the means are equal after all.

## Unequal absolute pairs

In the remaining case the four absolute values give a nontrivial pure fourth-power equality. Their signed sum $`s\ne0`$: a sum of three magnitudes cannot equal the remaining one because of the fourth-power equality, and equality of two pair sums is excluded either by order or by strict convexity at a fixed pair sum. Thus $`\beta\ne0`$. Set $`p=u_2/u_1,\ q=u_4/u_3,\ w_0=u_3/u_1`$, scaling the parameter so that $`u_1=1`$. Put

```math
A=p^2-p^{-2},\quad B=q^2-q^{-2},\quad K=A+\delta B,\quad N=1+p^4 .
```

The first and last coefficient constraints reduce to

```math
w_0^4=\frac{1+p^4}{1+q^4},\qquad
4T+Ks=0,\qquad \beta^3=-\frac{s}{2S},
```

with $`s=1+p-w_0(1+q)`$, $`T=-p^2+1/p+\delta w_0(q^2-1/q)`$, and $`S=-N(A-\delta B)`$. In deriving the middle equation use $`Q=N(A^2-B^2)`$. The ratios satisfy $`|p|\ne|q|`$ and $`|pq|\ne1`$ since otherwise the absolute pairs match.

### Four odd slopes

Here all four normalized slopes are 2-adic units. By swapping the inner slopes if needed we may take $`\delta=1`$; this replaces $`q`$ by $`1/q`$ and leaves the equations in the same form. Eliminate $`w_0`$ by raising the middle equation to the fourth power and substituting the first. After clearing denominators and removing factors $`p-q,pq-1`$, the equation factors into the two polynomials given by the [symbolic certificate](verify_signed_quartic_lines.py).

For the first factor, set $`z=pq`$ and $`L=p^2+q^2`$. It is

```math
(z^2-1)^2L^2+4z(z^2+1)^2L+16z^4.
```

Its discriminant in $`L`$ is $`16z^2(z^8+14z^4+1)`$. If the first factor vanishes at rational $`p,q`$ in the stated range, $`z^8+14z^4+1`$ is a square. But it equals $`a^4-a^2b^2+b^4`$ with $`a=z^2+1,\ b=z^2-1`$. The rank-zero curve $`24a4`$, as used in the [fixed-ratio proof](perturbed-quartic-fixed-ratio.md#rational-torsion-on-the-boundary), rules this out for $`z\ne0,\pm1`$.

For the second factor set $`R=(z+1)^2/z,\ U=(z+1)(p+q)/z`$. The certificate writes it, up to a nonzero factor, as

```math
8R(R-2)^3+36R(R-2)^2U-8(R-2)(R^2-9R+2)U^2
-24((R-2)^2-2)U^3+2(R^2-14R+16)U^4+3(R-4)U^5+2U^6 .
```

If $`p,q`$ are opposite modulo 4, $`m=v_2(z+1)\geq2`$, $`v_2(R)=2m`$, and $`v_2(U)\geq m+2`$. In the expanded polynomial, $`-64R`$ is the unique term of smallest 2-adic valuation. The coefficient check in the certificate verifies this for all $`m\geq2`$.

For the other two cases work with the polynomial in $`p,q`$ obtained by multiplying by $`z^6`$, which is a 2-adic unit. At $`p=-1+4x,\ q=-1+4y`$, dividing the substituted polynomial by 512 gives constant 1 modulo 2. At $`p=1+x,\ q=1+y`$ with $`4\mid x,y`$, the first nonzero homogeneous term is $`64(5x^2-8xy+5y^2)`$. If $`b=\min(v_2(x),v_2(y))`$, its valuation is $`6+2b`$ or $`7+2b`$, according as the valuations differ or agree. The cubic coefficients are divisible by 64, the coefficients in degrees four to six by 16, and every term of degree at least seven has valuation at least $`7b`$. Since $`b\geq2`$, the quadratic is again uniquely of smallest valuation. This excludes four odd slopes.

### One even slope in each pair

For a primitive tuple of slopes the equality of fourth-power sums modulo 16 gives either four odd slopes or one odd and one even slope per pair. Swap within each pair so that $`m=v_2(p)\gt0,\ n=v_2(q)\gt0`$. The scale $`w_0`$ is now a unit and $`N`$ is odd. If $`m\ne n`$, put $`b=\max(m,n)`$. Both $`K,S`$ have valuation $`-2b`$ and $`T`$ has valuation $`-b`$. The linear condition forces $`v_2(s)=b+2`$, so $`v_2(\beta^3)=3b+1`$, impossible for a rational cube.

For $`m=n`$, write $`p=2^m P,\ q=2^m Q`$ with units $`P,Q`$, and set $`a=v_2(P-Q),\ b=v_2(P+Q)`$. These are finite, one equal to 1 and the other at least 2. Put $`h=a+b`$. The fourth-power equation gives $`v_2(w_0^4-1)=4m+h+1`$. Thus for a sign $`\epsilon`$ we have $`v_2(w_0-\epsilon)=4m+h-1`$. Directly from the formulas,

- $`v_2(A+B)=1-2m,\ v_2(A-B)=h-2m`$.
- If $`\epsilon=1`$, $`v_2(s)=m+a`$. If $`\epsilon=-1`$, $`v_2(s)=1`$.
- If $`\delta\epsilon=1`$, $`v_2(T)=a-m`$. If $`\delta\epsilon=-1`$, its two parts $`1/p-\delta w_0/q`$ and $`-p^2+\delta w_0q^2`$ have valuations $`b-m`$ and $`2m+1`$, respectively.

For $`\delta=1,\epsilon=1`$, the two terms in $`4T+Ks`$ differ in valuation by one. For $`\delta=1,\epsilon=-1`$, the required $`v_2(T)=-2m`$ is below both part valuations. For $`\delta=-1,\epsilon=1`$, if $`a\geq2`$ then $`b=1`$ and the required valuation $`2a+b-m-2`$ exceeds $`b-m`$, which is the exact valuation of $`T`$. If $`a=1`$, $`v_2(\beta^3)=3m-1`$, again impossible.

Only $`\delta=\epsilon=-1`$ remains. The linear condition gives $`b=m+1`$, and the cube has valuation $`2m-1`$, allowing $`m\equiv2\bmod3`$. For such a line, any $`t`$ giving integral coordinates must be 2-adically integral, because the first coordinate is $`t-\beta p^2`$ and $`\beta p^2`$ is integral. Its second coordinate is $`p t+\beta/p`$. The latter summand has valuation $`-(m+1)/3`$, so the second coordinate cannot be integral. This excludes the last branch from the integral locus.

The argument leaves open rational nondiagonal lines without integral points and collisions on higher-degree curves or at isolated integral points.
