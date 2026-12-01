# Primitive collision shapes and a stronger height bound

[Erdős #324 research](README.md) · [issue #1202](https://github.com/1337isnot1337/solved-conjectures/issues/1202)

**Scope.** These are unconditional constraints on the progression construction. The possible collision patterns remain unbounded.

## Shapes and their rational root

Write any primitive positive collision in increasing order as $`a<b<c<d`$. The pairing is $`a^e+d^e=b^e+c^e`$. Let $`G`$ be the gcd of all coordinate differences. The normalized pattern has the form

```math
(a,b,c,d)=(a,a+Gu,a+Gv,a+Gw),\qquad
0\lt u\lt v\lt w,\qquad \gcd(u,v,w)=1.
```

Primitivity gives $`\gcd(a,G)=1`$. Put $`D_j=w^j-v^j-u^j`$. The collision is equivalent to $`t=a/G`$ being a positive rational root of

```math
F_{e,u,v,w}(T)=\sum_{j=1}^{e}\binom{e}{j}D_j T^{e-j}.
```

Conversely, any positive rational root $`a/G`$ in lowest terms yields a primitive positive collision, with the displayed $`G`$ as its gcd of coordinate differences. The real numbers $`D_j/w^j`$ increase strictly with $`j`$. If $`D_1\geq 0`$ all the coefficients are nonnegative and some are positive. If $`D_e\leq 0`$ the opposite applies. In the other case, the coefficients in descending degree order have one change of sign after zero coefficients are ignored, and the signs at zero and large positive $`T`$ are opposite. Descartes' rule and continuity give exactly one positive root. Thus every normalized integer pattern contributes either zero or one primitive collision.

The rational root theorem gives $`a\mid D_e`$ and $`G\mid eD_1`$. The second conclusion can be strengthened by inspecting all the coefficients together.

## Squared gap divisibility

Put $`\sigma=a+d-b-c=GD_1`$. Then $`G^2\mid\sigma`$ except possibly when $`e`$ is even and $`v_2(G)=1`$. In that case $`G^2/2\mid\sigma`$. In particular, for odd $`e`$ the positive primitive height is greater than $`G^2`$. If $`e=\ell`$ is an odd prime, Fermat's little theorem also gives $`\ell\mid\sigma`$, so the height is greater than $`\mathop{\mathrm{lcm}}(G^2,\ell)`$.

For the proof, fix any prime $`p\mid G`$ and write $`k=v_p(G)`$ and $`s=v_p(e)`$. For $`3\leq j\leq e`$, the identity $`j\binom ej=e\binom{e-1}{j-1}`$ and the inequality $`v_p(j)\leq j-2`$ give

```math
v_p\!\left(\binom ej G^j\right)\geq s+jk-v_p(j)\geq s+2k.
```

Expansion of the power equality about $`a`$ has linear term $`ea^{e-1}\sigma`$. Its quadratic term is $`\binom e2 a^{e-2}G^2D_2`$. Since $`p\nmid a`$, the linear term has valuation $`s+v_p(\sigma)`$. If $`p`$ is odd, the quadratic term also has valuation at least $`s+2k`$. The same is true if $`p=2`$ and $`e`$ is odd. These cases give $`v_p(\sigma)\geq 2k`$. When $`p=2`$ and $`e`$ is even the quadratic term has valuation at least $`s+2k-1`$, giving $`v_2(\sigma)\geq 2k-1`$. If $`k\geq 2`$, this implies $`D_1=\sigma/G`$ is even. Since $`D_2\equiv D_1\pmod 2`$, the quadratic term gains one more power of two and yields $`v_2(\sigma)\geq 2k`$.

The possible loss at $`p=2`$ is real in degree two. The collision $`1^2+17^2=11^2+13^2`$ has $`G=2`$ and $`\sigma=-6`$. An exact enumeration cross-checked this divisibility on 4,979 primitive collisions with bases below 180 in degrees two through eight. For all degrees the strict-convexity argument in the [first checkpoint](README.md#the-exact-obstruction-for-a-progression-of-powers) gives $`0\lt |\sigma|\lt H`$.

## Prime support of the gap ratio

For an odd prime exponent $`\ell`$, the two positive gaps $`g=b-a`$ and $`h=d-c`$ satisfy $`g>h`$. Put $`r=\gcd(a,b)`$ and $`s=\gcd(c,d)`$. Define $`A=r^{\ell-1}g`$ and $`B=s^{\ell-1}h`$.

The ratio $`A/B`$, in lowest terms, has prime factors only at $`\ell`$ and at primes congruent to $`1`$ modulo $`\ell`$. If $`\ell\nmid rs`$, the prime $`\ell`$ is absent too. In particular, if both pairs are coprime, and $`q=\gcd(g,h)`$, then $`\ell q\mid g-h`$. Every positive integer larger than one supported on primes congruent to $`1`$ modulo $`\ell`$ is at least $`2\ell+1`$. Consequently $`g/q\geq 2\ell+1`$ in the coprime-pair case.

To see this, divide one pair by its gcd and call the reduced bases $`x<y`$. For any prime $`p\ne\ell`$ dividing $`(y^\ell-x^\ell)/(y-x)`$, both bases are units modulo $`p`$. If $`y=x\bmod p`$, the quotient reduces to $`\ell x^{\ell-1}`$, a unit. Otherwise $`y/x`$ has order exactly $`\ell`$ in the multiplicative group modulo $`p`$, so $`p\equiv 1\pmod\ell`$. At $`p=\ell`$, the quotient has valuation zero when $`\ell\nmid y-x`$. If $`\ell\mid y-x`$, expansion of $`y^\ell=(x+(y-x))^\ell`$ shows that the quotient has valuation exactly one. Restoring the gcd gives, for all primes $`p\not\equiv 1\pmod\ell`$,

```math
v_p(b^\ell-a^\ell)=v_p(A)+\mathbf{1}_{\{p=\ell,\ \ell\mid g/r\}}.
```

Apply the same formula to the other pair and use equality of the two power gaps. When $`\ell\nmid rs`$, the correction at $`p=\ell`$ depends on $`j=v_\ell(A)`$ through the injective function $`j\mapsto j+\mathbf{1}_{\{j>0\}}`$, proving the assertion. In the coprime-pair case, $`g/q`$ and $`h/q`$ are both $`1`$ modulo $`\ell`$, and $`g/q>h/q`$. The valuation formula was cross-checked by 477,160 direct prime valuations over small pairs and six odd prime exponents.

These constraints still permit arbitrarily large offsets and height. The remaining arithmetic problem is to exclude rational roots for all patterns whose primitive denominator is a multiple of one fixed modulus. Counting or bounding the smallest candidates at each pattern does not supply this uniform exclusion.
