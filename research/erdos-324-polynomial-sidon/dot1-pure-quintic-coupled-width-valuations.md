# Coupled local restrictions on all three width ratios of a quintic collision

Erdős dot 1, issue #1202. Unlike a fixed-ratio sieve, these restrictions hold for every primitive pure-fifth-power collision. They are necessary, not sufficient; they do not settle #324.

Suppose $`0<a<b<c<d`$ are integers with $`\gcd(a,b,c,d)=1`$ and $`a^5+d^5=b^5+c^5`$. Strict monotonicity of fifth-power increments gives $`g=b-a>h=d-c`$. With $`k=c-b`$, set
```math
 r=g-h,\quad u=g+h,\quad v=g+h+2k,\quad w=a+b+c+d.
```
The three ratios are $`(u+r)/(u-r)=g/h`$, $`(v+r)/(v-r)=(g+k)/(h+k)`$, and $`(w+r)/(w-r)=(b+c)/(a+d)`$. Each is a width ratio of a valid difference representation; for the last one use $`b^5-(-c)^5=d^5-(-a)^5`$. The normalized quartic depends only on the squares of the midpoints, so signed endpoints in this representation cause no change to the existing local tests.

Put $`S=u^2+v^2+w^2,\ T=u^2v^2+u^2w^2+v^2w^2`$, and
```math
 F=r^4+10r^2S+5(S^2+4T),\qquad H=3r^2+S.
```
The inverse signed Hadamard transform gives $`(a,d,-b,-c)`$ as the four numbers $`(-r\pm u\pm v\pm w)/4`$ with product of the three signs positive. Expanding the sum of fifth powers gives the exact equation
```math
 rF=20uvwH.
```
For any odd $`p\mid r`$ at least one of $`u,v,w`$ is a $`p`$-unit, by the invertibility of that transform at $`p`$.

## At 5: a shared obstruction, not three independent filters

Since $`x^5\equiv x\bmod5`$, $`5\mid r`$. For $`p=5`$, $`F/5`$ is a unit: its residue is $`\sum u_i^4+6\sum_{i<j}u_i^2u_j^2`$, $`u_i\in\{u,v,w\}`$. With one unit this is 1; with two it is $`2\pm1`$; with three it is 1 or 2. Consequently
```math
 v_5(r)=v_5(u)+v_5(v)+v_5(w)+v_5(H),
 \quad
 [r/(uvw)]=[\,4H/(F/5)\,].
```
All three $`u_i`$ cannot be units: then $`S`$ is a nonzero sum of three signs mod 5, forcing $`v_5(r)=0`$.

If there is only one unit, the two other valuations are positive and sum to $`v_5(r)`$, so both are strictly less than $`v_5(r)`$. If two unit squares are opposite mod 5, then $`H`$ is divisible by 5, and the nonunit valuation is again strictly less than $`v_5(r)`$. In both cases **all three ratios are 5-adic units congruent to 1 modulo 5**, since $`r/u_i\equiv0\bmod5`$ for all three.

If exactly two unit squares agree, write their common residue as $`t=\pm1`$. Then $`H\equiv2t,\ F/5\equiv3\bmod5`$, so $`r/(uvw)\equiv t\bmod5`$. The valuations of $`r`$ and the single nonunit $`u_j`$ agree, and $`r/u_j\equiv\pm1\bmod5`$ since the product of the other two units is $`\pm t\bmod5`$. Thus **exactly one** of the three ratios is a 5-adic nonunit. In particular no two normalized ratios in one collision can both be 5-adic nonunits. The other two ratios are still 1 modulo 5. The [exact fifth-power local test at 5](dot1-pure-quintic-small-prime-tests.md) further restricts the absolute width valuation of that one nonunit ratio to 0 or 3 modulo 4 and its unit factor to 1 modulo 5.

## At other primes dividing the common displacement

For $`p\ge7`$ dividing $`r`$ the exact valuation relation is $`v_p(r)+v_p(F)=v_p(uvw)+v_p(H)`$.

* One unit: $`F,H`$ are units, and $`v_p(r)`$ is the sum of the other two valuations.
* Two units: $`F,H`$ cannot both be nonunits, because $`S=0\bmod p`$ would give $`T`$ equal to the negative of a unit fourth power. Moreover $`F`$ can be a nonunit only for $`p\equiv1\bmod8`$. Indeed the unit-square ratio $`z`$ would satisfy $`z^2+6z+1=0`$; its roots are $`-(\sqrt2\pm1)^2`$, so both 2 and $`-1`$ would need to be squares. Thus outside this prime class $`v_p(r)=v_p(\text{nonunit})+v_p(H)`$; if also $`p\equiv3\bmod4`$, the two unit squares cannot cancel and $`H`$ is a unit.
* Three units: $`p\mid H`$; if also $`p\mid F`$ then $`S=T=0\bmod p`$, so the three unit squares are the roots of a polynomial $`X^3-\lambda`$, $`\lambda\ne0`$. This requires $`p\equiv1\bmod3`$. Outside that class $`v_p(S)=v_p(H)=v_p(r)`$, using $`H=S+3r^2`$.

Exact checks: the Hadamard identity was evaluated on 5,000 ordered integer quadruples, and the two modular exceptions at primes below 250 were checked in 921,148 finite-field pairs. These checks are supplementary to the algebra. The unresolved step is to couple these prime conditions strongly enough across variable widths or show that an appropriate polynomial progression excludes all primitive collisions.
