# How long until one signed return shares only roots of unity with its reversal?

Let $`p`$ be an odd prime and $`x\in\mathbb F_p^\times`$. A nonzero signed word $`F`$ on the first $`m`$ powers has coefficients in $`\{-1,0,1\}`$ and degree below $`m`$. It returns if $`F(x)=0`$, an equality between two ordinary subset sums. Strip initial powers of $`T`$ and normalize the leading sign when taking polynomial gcds. Write $`F^*(T)=T^{\deg F}F(1/T)`$. Let $`C(F)`$ be the monic noncyclotomic part of $`\gcd(F,F^*)`$ over the rationals, with multiplicities. Thus $`C(F)=1`$ asks that any nonzero complex roots of $`F`$ occurring in inverse pairs be roots of unity. Test the reversal over the integers and impose the modular return at $`x`$.

Define $`L(p,x)`$ to be the first width admitting a returning $`F`$ with $`C(F)=1`$. The following are equivalent.

1. Lehmer's positive Mahler-measure gap holds.
2. There is an absolute $`A`$ such that $`L(p,x)\le A\ln p`$ for all sufficiently large primes and all nonzero $`x`$.
3. The same bound holds on a set of primes of relative density one for every $`x`$ of order greater than $`\sqrt p`$.

At **every** prime and every nonzero multiplier, one has the unconditional asymptotic bound
```math
 L(p,x)\ll (\ln p)
       \left(\frac{\ln\ln p}{\ln\ln\ln p}\right)^3                     \tag{1}
```
for sufficiently large $`p`$. An integer gcd and a modular polynomial power suffice to verify a candidate. If $`D`$ is the squarefree part of $`\gcd(F,F^*)`$ and $`J=\mathop{\mathrm{lcm}}(1,\ldots,2m^2)`$, check $`T^J=1\pmod D`$, with the constant gcd passing automatically. Indeed $`\varphi(k)\ge\sqrt{k/2}`$ bounds the order of any root of unity of degree below $`m`$. Conversely every root of a divisor of $`T^J-1`$ is a root of unity. Squaring modulo $`D`$ uses $`O(\log J)`$ multiplications, polynomially many in $`m`$. This verification does not require estimating a Mahler measure.

## Turning two collisions into one without keeping accidental inverse pairs

For **any** two nonzero signed returns $`U,V`$ at $`x`$ of width at most $`m`$, one can explicitly construct a single signed return $`F`$ of width at most $`7m`$ such that
```math
                      C(F)=\gcd(C(U),C(V)).                              \tag{2}
```
This keeps the common multiplicities. After both words are trimmed, set $`V_1=(1+T^m)V`$ and try $`F_k=U+T^k V_1`$ for $`m\le k<5m`$. The three blocks are disjoint, so all coefficients are signed digits and the modular return is preserved. The two copies of $`V`$ ensure $`\deg V_1>\deg U`$ and introduce only roots of unity. Let $`D=\gcd(U,V_1)`$ and write $`u=U/D`$, $`v=V_1/D`$, $`b=\deg v`$. These have nonzero constant coefficients, are coprime and satisfy $`\deg u<b`$. The polynomial
```math
 R(T)=T^b\big(u(T)u(1/T)-v(T)v(1/T)\big)
```
has degree $`2b`$ and is nonzero by the extreme coefficients of $`v`$. If $`z,z^{-1}`$ are zeros of $`u+T^kv`$, multiplying their two equations gives $`R(z)=0`$. For a fixed nontorsion $`z`$ at most one integer $`k`$ can have $`u(z)+z^kv(z)=0`$, since $`u,v`$ have no common zero and the powers of $`z`$ are distinct. Exclude also the roots and inverse roots of $`D`$ that are not roots of unity. There are at most $`2b+2\deg D=2\deg V_1<4m`$ forbidden shifts in all. At every other shift the new factor has no nontorsion inverse pair and is disjoint from the roots and inverse roots of $`D`$ off roots of unity. Thus $`C(F_k)=C(D)`$, which equals the right side of (2). Trying $`m\le k<9m`$ instead gives at least $`4m`$ successful shifts and width at most $`11m`$.

## Bounding the length at the prescribed prime

There is a nonzero signed return $`U`$ of width $`n=\lceil\log_2p\rceil`$, since $`2^n>p`$. Fix any such $`U`$. If $`C(U)\ne1`$, let $`j`$ be its number of distinct irreducible factors and $`a`$ their least log Mahler measure. Then
```math
 L(p,x)\le7m,\qquad
 m=\max\left(n,\left\lceil\frac{\ln(4p(j+1))}{I(a)}\right\rceil\right),
 \quad I(a)=v\mathop{\mathrm{arctanh}}v-a,\quad v=\sqrt{1-e^{-2a}}.        \tag{3}
```
If $`C(U)=1`$ then $`L(p,x)\le n`$ immediately. For (3), let $`V`$ be the difference of two independent fair length-$`m`$ words, conditioned on returning at $`x`$. The unconditional return probability is at least $`1/p`$ by Cauchy–Schwarz. For each $`Q\mid C(U)`$ irreducible, the probability of native divisibility before conditioning is at most $`e^{-mI(a)}`$ by the finite largest-atom bound for a monic integral unit polynomial and monotonicity of $`I`$. Divisibility of the zero polynomial is included. After conditioning the union of all these events has probability at most $`jp e^{-mI(a)}<1/4`$. Outside it the nonzero $`V`$ has $`\gcd(C(U),C(V))=1`$. Apply (2). Here $`0<I(a)<\ln2`$ for $`a>0`$, and $`I(a)/a\to1`$ at zero. [Finite binary atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

Each candidate $`Q`$ in (3) is a nontorsion unit of degree at most $`n`$. Dobrowolski's lower bound gives $`a\gg(\ln\ln n/\ln n)^3`$ for large $`n`$, including bounded degrees by adjusting the constant. Since $`j\le n`$, (1) follows. Under Lehmer the same proof has $`a\ge a_0>0`$ and gives assertion 2. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Conversely suppose Lehmer fails and fix any proposed $`A>0`$. There is a nontorsion unit $`\alpha`$ with $`H=\ln M(\alpha)<1/A`$ whose minimal polynomial $`P`$ is reciprocal. Indeed we may take the measure below the nonreciprocal lower bound of Smyth. For every fixed $`c<1/H`$ and sufficiently large primes with $`P(x)=0\bmod p`$, **every** signed return of width $`m\le c\ln p`$ vanishes at $`\alpha`$. Otherwise its nonzero integral norm is divisible by $`p`$ but has magnitude at most $`m^{\deg P}e^{(m-1)H}<p`$. Hence it also vanishes at $`\alpha^{-1}`$, and none passes the reversal test. The fixed unit has reductions of order greater than $`\sqrt p`$ at a positive proportion of primes in each sufficiently large dyadic interval, by the split-prime, norm and shifted-prime divisor estimates. Taking $`c=A`$ contradicts assertion 3 for any density-one prime set. In particular, for each fixed reciprocal nontorsion unit the first passing width at its reducing marks has lower limit at least $`1/H`$ after division by $`\ln p`$. [Smyth's nonreciprocal gap](https://doi.org/10.1112/blms/3.2.169) · [High-order reductions of a fixed unit](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)

## What a long run of failed tests proves

There is also a sharp leading coefficient going in the inverse direction. Suppose $`p\to\infty`$, $`m/\ln p\to\infty`$, and $`L(p,x)>m`$. With probability tending to one, a fair difference of two width-$`m`$ words conditioned on returning at $`x`$ is nonzero and exhibits a nontorsion pair of inverse complex roots, **all** such pairs having log Mahler measure at most
```math
                         (1+o(1))\frac{\ln p}{m}.                       \tag{4}
```
For $`0<t\le t_0`$ the unconditional probability of even one inverse pair of measure at least $`t`$ in a nonzero word is at most $`C\exp[-m(t-Ct e^{-c/t})]`$. Put $`b=(\ln p)/m`$ and choose $`t=b(1+\max\{(\ln p)^{-1/2},e^{-c/(4b)}\})`$. Then $`m(t-Ct e^{-c/t})-\ln p\to\infty`$. Conditioning multiplies an upper probability by at most $`p`$ and the zero-word event costs at most $`p2^{-m}`$. All other words contain an inverse pair by hypothesis. For large $`p`$ these pairs come from reciprocal irreducibles by Smyth's bound. [Integer inverse-pair probability, (3)](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#the-rate-for-a-random-word-over-the-integers)

## What all collisions must have in common

Take a nonzero return $`U`$ of width at most $`m`$ and let $`t`$ count the distinct irreducible factors of $`C(U)`$. For any integer $`k\ge2`$, if $`L(p,x)>14km`$, then $`t\ge1`$ and some irreducible $`Q\mid C(U)`$ satisfies
```math
 \Pr\big(\mathop{\mathrm{lcm}}(Q,Q^*)\mid W\;\big|\;W(x)=0\big)
                       \ge t^{-1/(k-1)} .                                \tag{5}
```
Here $`W`$ is the fair difference word of width $`m`$. If $`k>t`$, one such inverse pair divides **every** returning word of width $`m`$. Also $`t\le C\ln^4(2m)`$ since $`M(U)\le\sqrt m`$ and each nontorsion divisor has log measure $`\gg1/\ln^3(2m)`$. [Divisor count for a signed word](how-two-original-binary-returns-isolate-their-common-algebraic-factor.md#two-observed-words-at-fair-activity)

In fact any $`k`$ nonzero returns $`U_1=U,U_2,\ldots,U_k`$ of width $`m`$ give one return of width at most $`14km`$ whose $`C`$ is the gcd of their respective $`C`$'s. Build a word $`B`$ out of $`U_2,\ldots,U_k`$ in successive disjoint blocks of width $`m+t`$. Put the first word at the start of its block. For each subsequent word $`U_i`$ and block start $`a`$, choose an offset $`j`$ between zero and $`t`$. For every $`Q\mid C(U)`$ irreducible, the multiplicity of $`Q`$ in $`B+T^{a+j}U_i`$ can be made the smaller of its two current multiplicities. If these differ, equality is automatic. If equal to $`e`$, evaluate after dividing both summands by $`Q^e`$ at one root of $`Q`$. Both remaining evaluations are nonzero and its powers are distinct, so at most one $`j`$ is forbidden for this $`Q`$. All $`t`$ conditions can be met in the same block. The resulting width is at most $`(k-1)(m+t)`$. Apply (2) to $`U,B`$, using $`t\le m`$. The list of factors of $`C(U)`$ is closed under reciprocation up to leading sign. Taking the smaller of the multiplicities at $`Q`$ and its reciprocal proves the claimed gcd with all multiplicities.

Under the failure assumption in (5), every family of up to $`k`$ nonzero returns including $`U`$ therefore has a common factor in its $`C`$'s. Repeat $`U`$ to fill unused slots. Sample $`k-1`$ further independent returns. A zero sample imposes no divisibility condition. A union bound over the $`t`$ candidate factors, followed by independence, proves (5). If every factor of $`C(U)`$ could be excluded by some returning word, choosing one excluding word per factor would give a family of size at most $`t+1`$ with gcd one.

## Growth already forced by one passing word

At $`n=\lceil\log_2p\rceil`$ put $`h=-n^{-1}\ln\Pr(W_n(x)=0)`$, with $`W_n`$ the ordinary difference of two fair words. Suppose $`x`$ has order greater than $`\sqrt p`$. A single returning $`F`$ of width $`m`$ and weight $`w`$ (the number of nonzero coefficients) with $`C(F)=1`$ forces
```math
 h\gg \min\!\left(1,\frac nm,\frac{\ln(2+\ln w)}{\ln(2w)}\right).       \tag{6}
```
In particular a bounded-weight passing word of width $`O(n)`$ proves exponential binary growth at that multiplier. Even without a restriction on its weight, a passing word of width $`O(n)`$ gives $`h\gg\ln\ln n/\ln n`$. The support has at least $`e^{nh}`$ distinct sums by Cauchy–Schwarz.

For sufficiently small $`h`$ the every-prime inverse theorem supplies a marked nontorsion unit $`\alpha`$ of degree $`d\ll nh/\ln(2+1/h)`$ and log measure $`H\ll h`$. Its minimal polynomial is reciprocal by Smyth. Thus $`F(\alpha)\ne0`$, or else $`F`$ would vanish at the inverse too. Its norm is divisible by $`p`$ and has magnitude at most $`w^d e^{(m-1)H}`$. Consequently $`1\ll h[(m/n)+\ln(2w)/\ln(2+1/h)]`$. Either $`h\gg n/m`$, or $`h\ln(2w)\gg\ln(2+1/h)`$. With $`v=\ln(2w)`$ the latter implies $`h\gg\ln(2+v)/v`$: when $`h\le1/\sqrt v`$, use $`\ln(2+1/h)\gg\ln(2+v)`$, and otherwise the conclusion follows directly. Bounded $`v`$ is included by changing constants. This proves (6). [Every-prime inverse estimate and reciprocal source](what-a-reciprocal-root-pair-costs-at-a-slow-prime-multiplier.md#one-native-factor-controls-all-its-residue-roots)

At $`x=2`$ the minimum width is **exactly** $`n`$ for every odd prime. Before that width every nonzero signed binary integer has absolute value between one and $`2^{n-1}-1<p`$. For the upper bound let $`U`$ be the binary expansion polynomial of $`p`$, so $`U(2)=p`$ and $`d=\deg U=n-1`$. The base-two case of the Brillhart–Filaseta–Odlyzko extension of Cohn's theorem says $`U`$ is irreducible. If its digits are not palindromic, $`U`$ and $`U^*`$ are therefore coprime. If they are all ones, $`U`$ divides $`T^n-1`$. Both words pass. [Irreducibility of the base digits of a prime, Corollary 2](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F1644BDFD66CFC166841810C29CBA91A/S0008414X00034581a.pdf/on-an-irreducibility-theorem-of-a-cohn.pdf#page=4)

It remains to handle a palindrome with a zero. Read from the constant term and let $`j+1`$ be the first zero. Both end coefficients are one, so symmetry gives $`1\le j+1\le d/2`$. Replace the two digits at $`j,j+1`$ from $`(1,0)`$ to $`(-1,1)`$, giving $`V=U+T^j(T-2)`$ with $`V(2)=p`$ and the same width. If $`z\ne0`$ were common to $`V,V^*`$, using $`U^*=U`$ and subtracting the two equations would give
```math
                    z-2=z^{d-1-2j}(1-2z).
```
The exponent is nonnegative. For $`|z|>1`$, $`|1-2z|^2-|z-2|^2=3(|z|^2-1)>0`$, so this equation is impossible. A noncyclotomic common irreducible factor would be a monic unit polynomial with some conjugate outside the unit circle, by Kronecker's theorem. Thus $`C(V)=1`$. Substituting $`-T`$ gives the same exact minimum at $`-2`$. Reversal also preserves width and the test, giving the same answer at the inverses of these two multipliers.

The inverse pairs in (4) and (5) need not be marked at $`x`$ in the arguments above. Establishing a uniform fixed multiple of $`\ln p`$ in assertion 3 remains open.
