# Turning an integer relation into one signed binary collision

Let $`p`$ be an odd prime, $`x\in\mathbb F_p^\times`$ and $`n=\lceil\log_2 p\rceil`$. Let $`L(p,x)`$ be the first width admitting a nonzero polynomial with coefficients $`0,\pm1`$ that vanishes at $`x`$ and whose nonzero complex roots contain no inverse pair of infinite multiplicative order. Each such polynomial records an equality between two ordinary binary subset sums. An integer relation on at most three sites, with coefficients bounded by $`B`$ and exponent span at most $`m-1`$, gives $`L(p,x)\ll_B m+n`$ at **every** multiplier. At order greater than $`\sqrt p`$ it also gives a positive original binary growth rate whenever $`B`$ and $`m/n`$ are bounded. [Definition and signed-word splicing](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md#turning-two-collisions-into-one-without-keeping-accidental-inverse-pairs)

## Converting integer coefficients to signed digits

Let $`R`$ be any nonzero integer polynomial returning at $`x`$. Translate its support $`J`$ into $`[0,m-1]`$, and put $`B=\max_i|r_i|`$, $`s=\lceil\log_2(B+1)\rceil`$, $`D=(1+|J-J|)/2`$. Start with $`b=\lfloor\log_2p\rfloor`$. One may instead use $`b=\lfloor E/\ln2\rfloor`$ whenever $`BDb<n`$, where $`E`$ is minus the logarithm of the collision probability of two independent fair binary words at $`x`$ on the first $`n`$ sites. With either choice put $`M=m+BDb`$. There exist at most $`s+1`$ nonzero signed returns of width at most $`M`$ for which every common inverse pair of infinite order consists of algebraic units and is also an inverse pair of $`R`$. In particular, if $`R`$ has no such pair of units, then

```math
                       L(p,x)\le 14(s+1)M .                         \tag{1}
```

Choose $`Bb+1`$ nonnegative translation indices greedily in increasing order, keeping their translates of $`J`$ disjoint. Each index removes itself and at most $`D-1`$ larger integers, so the last index is at most $`BDb`$. On this list of powers of $`x`$, remove a maximal dissociated sublist, and repeat $`B`$ times on the remainder. A dissociated sublist of length $`v`$ has $`2^v`$ distinct binary subsums, hence $`v\le\lfloor\log_2p\rfloor`$. When the indices lie in $`[0,n-1]`$, conditioning on all other bits bounds the largest probability of an endpoint by $`2^{-v}`$, which also bounds the collision probability. This proves $`v\le\lfloor E/\ln2\rfloor`$ in the second case. Some index $`j`$ survives. By maximality its power is a signed sum from each removed sublist. Write those sums as $`H_\ell(x)=x^j`$ for $`1\le\ell\le B`$. Their supports are disjoint and omit $`j`$.

Set $`P_\ell=\sum_{|r_i|\ge\ell}\mathop{\mathrm{sgn}}(r_i)T^i`$. For $`0\le a<s`$ let $`e_{a,\ell}`$ be bit $`a`$ of $`\ell`$ minus bit $`a`$ of $`\ell-1`$. Form

```math
 \begin{gathered}
 V=\sum_{\ell=1}^B P_\ell H_\ell,\qquad
 U_a=\sum_{\ell=1}^B e_{a,\ell}P_\ell(T)(T^j-H_\ell(T)),
 \\ V+\sum_{a=0}^{s-1}2^a U_a=T^jR .
 \end{gathered}                                                     \tag{2}
```

All these words return at $`x`$, using $`\sum P_\ell=R`$ for $`V`$. Away from $`j+J`$ every coefficient uses at most one translation index from one sublist. At $`j+i`$ the coefficient of $`U_a`$ telescopes to $`\mathop{\mathrm{sgn}}(r_i)`$ times bit $`a`$ of $`|r_i|`$. Thus the words have signed digits. The identity follows from $`\sum_a2^a e_{a,\ell}=1`$. Discard identically zero words. A nonzero signed word, once trimmed and given positive leading sign, is monic with unit constant term. Its nonzero roots are algebraic units. Evaluating (2) at both members of a common inverse pair proves the assertion. The signed splicing theorem turns $`k`$ such words into one of width at most $`14kM`$ retaining exactly their common noncyclotomic inverse factors. This gives (1), including the one-word case. All choices can be made by finite search. [Splicing a family of signed returns, (5)](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md#what-all-collisions-must-have-in-common)

In particular $`D\le 1+|J|(|J|-1)/2`$. For bounded $`B`$ and $`m\le Cn`$, (1) still gives a word of width $`O_{B,C}(n)`$ when the support grows, provided $`BD\lfloor E/\ln2\rfloor<n`$. The converse conversion for existence simply takes a signed word itself as an integer relation of height one, with its actual support.

## Removing inverse pairs of known measure

Write $`H(z)=\ln M(z)`$ for the logarithmic Mahler measure of the minimal polynomial of an algebraic unit $`z`$. Suppose every infinite-order inverse pair of units in $`R`$ has $`H(z)\ge H_0>0`$. With $`v=\sqrt{1-e^{-2H_0}}`$ and $`I(H_0)=v\mathop{\mathrm{arctanh}}v-H_0>0`$, one has

```math
 L(p,x)\le 14(s+2)\max\left\{M,
               \left\lceil\frac{\ln(4p(m+1))}{I(H_0)}\right\rceil\right\}.       \tag{3}
```

There are at most $`m`$ distinct minimal polynomials of these units. Choose a difference of two fair words at the second width on the right, conditioned to return at $`x`$. Conditioning costs at most $`p`$ by Cauchy–Schwarz. The finite binary atom bound gives unconditional probability at most $`e^{-jI(H_0)}`$ of divisibility by each candidate at width $`j`$, including the zero word. Hence, if there are any candidates, some nonzero signed return avoids all of them. Add it to the words in (2) and splice. With no candidates use (1). [Finite binary atom estimate](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

For a trinomial $`R=A T^i+B' T^j+C T^k`$ with distinct exponents and nonzero integer coefficients, one can always take $`H_0=\ln\varphi`$, where $`\varphi=(1+\sqrt5)/2`$. Indeed, multiplying its equations at $`z,z^{-1}`$ after isolating the last term gives

```math
          z^{i-j}+z^{j-i}=\frac{C^2-A^2-(B')^2}{AB'} .              \tag{4}
```

For a nontorsion algebraic unit $`z`$ the right side must be an integer of absolute value at least three. For an integer of absolute value at most two the two roots of the corresponding reciprocal quadratic are roots of unity. Thus $`w=z^{i-j}`$ generates a real quadratic field $`K`$. Its relative norm $`\nu=N_{\mathbb Q(z)/K}(z)`$ is a unit with $`\nu^{i-j}=w^{[\mathbb Q(z):K]}`$, so it has infinite order. Any such real quadratic unit has measure at least $`\varphi`$: after inversion and sign take the larger absolute conjugate $`u>1`$ positive, and use the integer trace $`u\pm u^{-1}`$. Multiplying conjugates in each norm fiber gives $`H(\nu)\le H(z)`$. The constant in this argument is attained by $`z=\varphi`$ in $`T^4-3T^2+1`$. A binomial with distinct exponents can only have an inverse pair when the corresponding power equals $`\pm1`$, and a monomial has no nonzero root. This proves the asserted width bound also when collecting coefficients leaves fewer than three terms.

## A signed midpoint and the original growth rate

Suppose $`2x^a=\sigma x^b+\tau x^c`$ with integer exponents and $`\sigma,\tau\in\{-1,1\}`$. Exclude the integral identity $`a=b=c,\ \sigma=\tau=1`$. Write $`m=1+\max(a,b,c)-\min(a,b,c)`$. The resulting Laurent polynomial has no infinite-order inverse pair, even without restricting to algebraic units. Such a pair would give $`u=\sigma z^{b-a},\ v=\tau z^{c-a}`$ with $`u+v=u^{-1}+v^{-1}=2`$, whence $`uv=1`$ and $`u=v=1`$. At infinite order this forces the excluded identity. This argument concerns exact midpoint equality; the finite-field counting result for three distinct jumps in a short progression also allows other rational ratios. [Three power jumps](three-power-jumps-in-one-short-arithmetic-progression.md#inverting-a-triple)

With three distinct sites a two-word construction gives $`L(p,x)\le7(m+3\lfloor\log_2p\rfloor)`$. Translate the minimum exponent to zero. Choose $`\lfloor\log_2p\rfloor+1`$ indices in $`[0,3\lfloor\log_2p\rfloor]`$ avoiding the two positive differences $`|b-a|,|c-a|`$ between indices, using the same greedy count. Some nonzero signed word $`U`$ on these indices returns at $`x`$. Choose an occupied site $`j`$ and subtract $`\mathop{\mathrm{sgn}}(U_j)T^j R`$ from $`T^a U`$, where $`R=2T^a-\sigma T^b-\tau T^c`$. The central sign flips, and both other changed positions were vacant. These two nonzero signed returns have no common infinite-order inverse pair since their difference is a monomial times $`R`$. Apply the two-word $`7M`$ splicing bound. If $`b=c\ne a`$, opposite signs are impossible and equal signs give a signed binomial after dividing by two. If just one of $`b,c`$ equals $`a`$, the resulting relation is a signed binomial or $`3x^a=\pm x^j`$; (1) applies in the latter case with $`B=3,D=2`$. If all sites coincide, odd characteristic permits only the excluded identity.

Finally let $`q=\mathop{\mathrm{ord}}_p(x)>\sqrt p`$. For any nonzero integer relation of width $`m`$ and coefficient one-norm $`W`$ satisfying the hypothesis of (3), the original fair collision rate $`h=E/n`$ satisfies

```math
 h\gg_{H_0}\min\left\{1,\frac nm,
                  \frac{\ln(2+\ln W)}{\ln(2W)}\right\}.             \tag{5}
```

For sufficiently small $`h`$ the every-prime inverse theorem supplies a marked reciprocal nontorsion unit $`\alpha`$ of degree $`d\ll nh/\ln(2+1/h)`$ and $`H(\alpha)\ll h`$. Take $`h`$ small enough that $`H(\alpha)<H_0`$. Then $`R(\alpha)\ne0`$ by reciprocity, and its nonzero integral norm is divisible by $`p`$. The conjugate product gives $`\ln p\le d\ln W+(m-1)H(\alpha)`$. Hence either $`h\gg n/m`$ or $`h\ln(2W)\gg\ln(2+1/h)`$. In the latter case split at $`h=(\ln(2W))^{-1/2}`$ to obtain (5). Changing the constant covers the remaining $`h`$. In particular a bounded-coefficient trinomial in the first $`Cn`$ sites forces $`E\gg_{B,C}n`$ and at least $`e^E`$ distinct original binary sums at every high-order mark. A fixed measure threshold for arbitrary integer relations is a hypothesis in (3) and (5); (4) supplies it unconditionally for three terms. [Every-prime inverse and norm estimate](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md#growth-already-forced-by-one-passing-word)
