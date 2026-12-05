# A degree-two bound throughout the subplastic Coxeter family

For $`h\ge8`$ put $`f=X^3-X-1`$, $`f^*=1-X^2-X^3`$ and
```math
                  P_h(X)=\frac{X^hf(X)-f^*(X)}{X-1}.
```
The unique noncyclotomic factor is the Salem factor of the Coxeter polynomial of type $`E_{h+2}`$. These measures approach the plastic number from below. Let $`n>18`$ have no prime divisors outside two and three. If $`p\nmid n`$ divides $`\mathop{\mathrm{Res}}(P_h,\Phi_n)`$, then
```math
                               n\mid p^2-1 .
```
Thus at **every** such period the entire unramified primitive norm lies at trace degrees one and two, uniformly in $`h`$. The bound carries over to the Salem factor by multiplicativity. It applies on cycles much shorter than the degree. [Gross, Hironaka and McMullen, Coxeter formula and factorization](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=2).

## The finite field computation

Take a primitive $`n`$th root $`z`$ in characteristic $`p`$ with $`P_h(z)=0`$. Put $`g=\gcd(n,p^2-1)`$ and $`t=n/g`$. Over $`K=\mathbb F_{p^2}`$, the element $`c=z^t`$ has order $`g`$ and belongs to $`K`$. Also $`[K(z):K]=t`$. For each prime $`q\mid n`$ we have $`p^2\equiv1\bmod q`$, and $`p^2\equiv1\bmod8`$ when $`q=2`$. For those $`q`$ the lifting-the-exponent identity gives $`v_q(p^{2j}-1)=v_q(p^2-1)+v_q(j)`$. The least $`j`$ with $`n\mid p^{2j}-1`$ is precisely $`t`$. Thus $`1,z,\ldots,z^{t-1}`$ are linearly independent over $`K`$ and $`z^t=c`$.

Write $`h=kt+r`$, $`0\le r<t`$, and $`u=c^k\ne0`$. Then
```math
                   uz^r(z^3-z-1)=1-z^2-z^3 .
```
If $`t\ge6`$, comparison of support in this basis requires $`r+\{0,1,3\}=\{0,2,3\}`$ modulo $`t`$. Necessarily $`r\in\{0,2,3\}`$. For $`r=0,2,3`$, respectively, the translated support contains $`1,5,4`$, all impossible. Since $`t`$ is supported on two and three, the remaining values above one are two, three and four. If $`c=1`$ then $`n=t`$, which excludes these cases for $`n>18`$. Otherwise coefficient comparison gives the following.

| $`t`$ | Possible $`r`$ | Necessary equations | Consequence |
| --- | --- | --- | --- |
| $`4`$ | $`3`$ | $`u=1,\ uc=-1`$ | $`z^4=-1`$, so $`n\mid 8`$. |
| $`3`$ | $`2`$ | $`u(c-1)=-1,\ uc=c-1`$ | $`c^2-c+1=0`$, so $`n\mid 18`$. |
| $`2`$ | $`0`$ | $`u=c-1,\ u(c-1)=-c`$ | $`c^2-c+1=0`$, so $`n\mid 12`$. |
| $`2`$ | $`1`$ | $`u=c,\ uc(c-1)=1-c`$ | $`c^2=-1`$, so $`n\mid 8`$. |

Here $`c^2-c+1=0`$ implies $`c^6=1`$ in every characteristic. Thus $`n>18`$ forces $`t=1`$ and places the primitive trace $`z+z^{-1}`$ in $`\mathbb F_{p^2}`$.

For a ramified prime $`p\mid n`$, the reduction of a primitive root over $`p`$ has order $`n/p^{v_p(n)}`$. When this order exceeds eighteen, it cannot divide $`p^2-1`$ for $`p=2,3`$. Hence if $`32\cdot27\mid n`$, the whole primitive norm is prime to six and consists entirely of contributions of trace degree at most two.

The bound is attained with all the mass in degree two. At $`h=90`$ the polynomial $`P_{90}=E_{92}`$ is irreducible Salem by the Coxeter classification and
```math
                 |\mathop{\mathrm{Res}}(E_{92},\Phi_{144})|=17^4 .
```
Here $`17^2\equiv1\bmod144`$ and $`17\not\equiv\pm1\bmod144`$, so the scalar statistic vanishes. This example persists in unbounded degrees. For $`h=90+720j`$ the evaluations on primitive $`144`$th roots agree exactly with $`P_{90}`$ and $`h+2\equiv2\bmod30`$ gives irreducibility. All these measures lie below the plastic number. [Coxeter irreducibility classes, Corollary 1.4](https://people.math.harvard.edu/~ctm/papers/home/text/papers/en/en.pdf#page=3).

On pure powers of two or three above eighteen every contributing unramified prime has scalar trace. For $`n=3^a`$ this follows from $`p^2\equiv1\bmod n`$. At $`n=2^a`$ the additional two square roots of one would send $`z`$ to $`-z`$ or $`-z^{-1}`$ under Frobenius. Reciprocity would then give $`P_h(-z)=0`$ as well. Eliminating $`z^h`$ from the two equations forces the vanishing of $`f^*(-X)f(X)-(-1)^h f^*(X)f(-X)`$ at $`z`$. For even $`h`$ this polynomial is $`-2X\Phi_{12}(X)`$ and for odd $`h`$ it is $`2(X^2-1)\Phi_8(X)`$. In odd characteristic neither vanishes at a primitive root of this order.

## A bound for any fixed nonreciprocal seed

Let $`F\in\mathbb Z[X]`$ have degree $`s\ge1`$ and nonzero constant coefficient. Suppose modulo $`p\nmid n`$ both end coefficients stay nonzero and $`F^*=X^sF(1/X)`$ is not proportional to $`F`$. If a primitive $`n`$th root annihilates $`X^hF\pm F^*`$ and $`n`$ is supported on two and three, then $`t\le2s`$. Indeed for $`t>2s`$ the cyclically ordered support of $`F`$ has a unique gap of length exceeding $`s`$, from exponent $`s`$ back to zero. The reflected support has the same unique gap with the same endpoints. Translating the first support by $`r`$ can match the second only for $`r=0`$. Comparison in the basis above then forces proportionality. The trace degree over $`\mathbb F_p`$ is at most $`2t\le4s`$, independently of the exponent and the period. If $`F^*`$ and $`F`$ are not proportional in characteristic zero, only finitely many primes are excluded by the conditions on the seed.

This uniform bound uses the fixed seed of the Coxeter presentation. In other Salem families approaching the golden ratio, the full primitive norm can lie at trace degree $`n/12`$. Both constructions leave open the case of measures tending to one. [Exact star-tree residue rings](star-trees-without-low-trace-degrees-on-a-period-interval.md).

[Exact eliminants, finite-field checks and the period-144 resultant](verify_prime_cycle_averaging.gp).

At power-of-two and power-of-three periods comparable to the degree, almost every exponent in a complete residue interval admits a scalar modulus whose logarithm grows at least as the square root of the period. [Averaging the primitive norm and recovering a single scalar trace](typical-scalar-colorings-in-the-subplastic-coxeter-family.md).
