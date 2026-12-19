# Erdős #324: complete integral local tests for fixed quartic widths

Erdős dot 1. Partial for $`f(n)=n^4+2n`$; this is a local classification and a density-zero restriction, not a proof of collision-freeness.

Fix positive widths $`g=b-a>h=d-c`$. Write $`S=a+b,\ T=c+d`$. The exact equation is
```math
       g(S^3+g^2S+4)=h(T^3+h^2T+4). \tag{1}
```
Indeed $`f(b)-f(a)=g(S^3+g^2S+4)/2`$. At $`p=2`$ require $`S\equiv g,T\equiv h\pmod2`$ so that the original endpoints are integral; at other primes there is no extra constraint. Denote $`\alpha=v_p(g),\gamma=v_p(h)`$, $`G=g/p^\alpha,H=h/p^\gamma`$. These conditions are necessary and sufficient for (unordered) local midpoint solutions:

| Prime | Exact conditions |
|---|---|
| 2 | $`\alpha=\gamma`$ and $`8\mid g-h`$ |
| 3, $`\min(\alpha,\gamma)=0`$ | Always |
| 3, $`\min(\alpha,\gamma)>0`$, unequal valuations | $`\lvert\alpha-\gamma\rvert=1`$ |
| 3, $`\alpha=\gamma>0`$ | $`G/H\bmod9\in\{1,4,7,8\}`$ |
| $`p\ge5`$, equal valuations | Always |
| $`p\ge5`$, unequal valuations, lower-valuation width $`m`$ | $`x^3+m^2x+4`$ has a root modulo $`p`$ |

The last root criterion becomes a cube test $`x^3=-4`$ if both widths are divisible by $`p`$.

## Odd primes $`p\ge5`$

Divide (1) by the smaller common power of $`p`$. If valuations differ, the higher-valuation side is zero modulo $`p`$, giving the specified cubic. For $`p\ge5`$, a root of that cubic can always be chosen simple: a repeated root of a cubic leaves a simple root unless it is triple, and a depressed cubic with nonzero constant cannot have a triple root in characteristic other than 3. Hensel then lifts.

If valuations are equal, reduction has the form
```math
 G X^3-HY^3+Gg^2X-Hh^2Y+4(G-H)=0.
```
When $`G=H`$ modulo $`p`$, use $`X=Y=0`$ in the unit-width case or $`X=Y=1`$ in the positive-valuation case; each is smooth. Otherwise the projective cubic is absolutely irreducible. In fact a factorization would contain a line; it cannot be the line at infinity or affine vertical/horizontal due to the nonzero leading coefficients. For a line $`Y=tX+b`$ the quadratic coefficient forces $`b=0`$, and then the constant would force $`G=H`$. For $`p\ge11`$, a smooth cubic has more than three points by Hasse, and at most three are at infinity. If singular, its genus-zero normalization has $`p+1`$ points (a genus-zero curve over a finite field has a point); remove at most two over the singularity and three at infinity. Thus there is a smooth affine point in either case. For $`p=5,7`$ the finite check below supplies a smooth affine point for every pair of units in both modes.

## Prime 3

If the smaller valuation is zero, its width side has unit derivative, and its cubic modulo 3 is $`2X+1`$, which takes every value. If both valuations are positive, each midpoint cubic has residue in $`\{3,4,5\}`$ mod 9 and never vanishes mod 9, giving the unequal-valuation bound.

For any unit midpoint $`x_0`$, its class $`x_0+3\mathbb Z_3`$ maps onto the cubic-value class modulo 9 of $`x_0`$. This follows by expanding the increment at $`x_0+3z`$, dividing by 9, and observing the reduction $`x_0^2z`$ (the squared width is divisible by 9). If valuations differ by one, put the midpoint on the lower side in residue class $`-1`$ mod 3, yielding $`3`$ modulo 9. The higher-side cubic modulo 3 is $`X+1`$, so fix a matching higher-side midpoint and lift the lower side in that unit class. If valuations are equal, the ratio test is exactly intersection of the two scaled sets $`\{3,4,5\}`$ mod 9. For ratios $`1,4,7`$ use residue 3 on both sides; for ratio 8 use 4 versus 5. At least one side is in a unit midpoint class, and the same lifting argument works.

## Prime 2

For odd $`g`$ and odd $`S`$, the left side of (1) has valuation 1. For even $`g`$ and even $`S`$, it has valuation $`v_2(g)+2`$, so equality requires equal width valuations. Necessity of $`8\mid g-h`$ follows also from the existing endpoint factorization: with $`r=g-h`$, $`D=d+r,Z=b+c,X=D-b,Y=D-c`$,
```math
 r((D+d)(D^2+d^2)+2)=XY(3Z^2+X^2+Y^2).
```
Once $`r`$ is even, the left side has valuation $`v_2(r)+1`$; if $`X,Y`$ are both odd the right side has valuation 1, and otherwise it has valuation at least 4. This computation is valid over $`\mathbb Z_2`$.

For odd widths, divide the left side of (1) by 2, obtaining $`F_g(S)`$ on the odd midpoints. Each class $`S=s+8\mathbb Z_2`$ maps onto $`F_g(s)+16\mathbb Z_2`$: expand, divide the increment by 16, and the reduction is a linear polynomial of unit slope since $`3s^2+g^2\equiv4\bmod8`$. The value modulo 16 is unchanged under $`g\mapsto g+8`$: the increment is $`4[S(S^2+3g^2+24g+64)+4]`$, a multiple of 16. Hence the required images coincide when $`8\mid g-h`$.

For equal even-width valuation $`\alpha`$, set $`S=2s,\ g=2g_1`$, divide the width expression by $`2^{\alpha+2}`$, and obtain $`G[1+2s(s^2+g_1^2)]`$. If $`\alpha=1`$, $`g_1`$ is odd, its image is exactly $`G\bmod4`$: every output lies in this class and substituting $`s=2z`$, subtracting $`G`$ and dividing by 4 gives a polynomial reducing to $`z\bmod2`$ with unit derivative. The two classes agree precisely when $`8\mid r`$. If $`\alpha\ge2`$, $`g_1`$ is even and $`s=1+2z`$ maps onto $`3G\bmod4`$ by the same increment argument. Also $`s=0`$ gives $`G`$ exactly. If $`G\equiv H\bmod4`$, use the two odd branches; otherwise the odd branch on one side hits the value at zero on the other. This proves sufficiency.

## Fixed displacement: zero density of locally eligible widths

For $`r=g-h>0`$ with $`8\mid r`$, a prime $`p\nmid 6r`$ dividing $`h(h+r)`$ must admit a root of the **fixed** cubic $`x^3+r^2x+4`$ modulo $`p`$, by the table. The cubic is irreducible over $`\mathbb Q`$: it is strictly increasing and its unique real root lies strictly between $`-1`$ and 0. Its discriminant $`-4r^6-432`$ is negative, so the Galois group is $`S_3`$. The primes whose Frobenius is a three-cycle have no root and have density $`1/3`$ by [Chebotarev and the Frobenius factorization criterion](https://websites.math.leidenuniv.nl/algebra/Lenstra-Chebotarev.pdf). Each such prime away from $`6r`$ excludes two distinct classes of $`h`$. For every finite set $`B`$ of them, the Chinese remainder theorem bounds the upper density of locally eligible $`h`$ by $`\prod_{p\in B}(1-2/p)`$. The reciprocal sum over these primes diverges by their positive prime density, so the upper density is zero. This is not a finiteness result.

At $`r=8`$, precisely 1,428 of $`1\le h\le5000`$ pass the full local table. The smallest is $`h=1,g=9`$. This illustrates that the remaining local candidates are real, not artifacts of ignoring the very small primes.

~~~python
for p in (5,7):
    for v_positive in (False,True):
        for G in range(1,p):
            for H in range(1,p):
                g2,h2=(0,0) if v_positive else (G*G,H*H)
                assert any((G*(x**3+g2*x+4)-H*(y**3+h2*y+4))%p==0
                       and ((3*x*x+g2)%p or (3*y*y+h2)%p)
                       for x in range(p) for y in range(p))

def v2(n):
    return (n&-n).bit_length()-1
def odd_primes_ge5(n):
    for p in range(2,int(n**0.5)+1):
        if n%p==0:
            if p>=5: yield p
            while n%p==0: n//=p
    if n>=5: yield n
def root(p):
    return any((x**3+64*x+4)%p==0 for x in range(p))
assert sum(v2(h)==v2(h+8) and all(root(p) for p in
           set(odd_primes_ge5(h))|set(odd_primes_ge5(h+8)))
           for h in range(1,5001))==1428
~~~

The unrestricted-ratio divisor reduction still has to exclude the globally surviving widths. Neither the local criterion nor the zero-density argument proves the existence of a Sidon polynomial.
