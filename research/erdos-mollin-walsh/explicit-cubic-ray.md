# An explicit cyclic cubic extension and its conductor

**Partial theorem for Erdős #364.** Let $4\mid n$, $n>0$, $n^3-n=Dw^2$ with $D$ squarefree. Put $\alpha=\sqrt{2\sqrt3-3}>0$, $H=\mathbb Q(\alpha)$, and $H_D=H(\sqrt{3\alpha^3 D})$. The splitting field over $H_D$ of

```math
U^3-3(1+\alpha n)U-2(1+\sqrt3\alpha n)
```

is cyclic of degree three. Every prime above two and above each $p\ge5$ dividing $n^3-n$ splits completely. All primes away from three are unramified. If $27\mid n^3-n$ then three also splits completely. If $v_3(n^3-n)=2$, the local conductor exponent at each prime above three is exactly two.

Thus a powerful triple requires a nontrivial cubic ray class quotient in this field of degree eight, even when $3\nmid D$. Its modulus divides the square of the product of the primes above three, and is trivial in the case $27\mid n^3-n$. The forced splitting includes primes in the square multiplier $w$ outside $D$. The earlier [torsion-field criterion](torsion-point-fields.md) used a level supported on $D$. This explicit extension is available at level three for every center. The allowed class groups and the extra splitting conditions may still occur.

## Irreducibility from the primitive congruent-number point

The discriminant of the cubic at an indeterminate $t$ is $108\alpha^3(t^3-t)$ by the [sextic-cover identity](sextic-cover.md). In particular it becomes a square over $H_D$ at $t=n$. To prove irreducibility, solve the generic equation for $t$:

```math
t=R(U)=\frac{(U-2)(U+1)^2}{\alpha(3U+2\sqrt3)}.
```

It has degree three; the denominator has no common zero with the numerator. On the elliptic curve $E:W^2=t^3-t$ pull back this rational function cover and take the smooth projective normalization. The result $E'$ is a genus-one curve over $H$. Indeed each finite fiber at $t=0,1,-1$ has one double and one simple point, by the simple discriminant zeros. At infinity one pole is simple and one double. Therefore the double cover $W^2=R(U)^3-R(U)$ of the $U$-line has exactly four branch points, one from each simple preimage. The point above the simple pole $U=-2/\sqrt3$ is rational and maps to the identity on $E$. Designating it as origin makes the resulting map $E'\to E$ an isogeny of degree three.

Suppose the cubic had a root over $H$ at $t=n$. Then $P_0=(n,\sqrt{n^3-n})$ has a preimage under this isogeny over $H(\sqrt D)$. The fiber is smooth since $n\ge4$. Apply all conjugations of $H$, keeping both choices of $W$ available by negation. The resulting dual kernel lines in $E[3]$ include at least two distinct lines. Otherwise their common line would be Galois invariant over $\mathbb Q$, whereas the three-division polynomial $3t^4-6t^2-1$ has no rational root and hence $E$ has no rational order-three subgroup. All the preimages and all of $E[3]$ can be taken over a Galois extension $K/\mathbb Q$ of degree a power of two: the conjugates of $\alpha$, the abscissae of $E[3]$, their ordinates and $\sqrt D$ are obtained by successively taking square roots and their conjugates.

Over $K$, the Kummer class of $P_0$ modulo three is a homomorphism into the constant group $E[3]$. Its image lies in the dual kernel line of each isogeny giving a preimage: divide that preimage through the dual isogeny to get a third of $P_0$, whose Galois differences lie in the line. Two distinct lines have zero intersection. Hence $P_0\in3E(K)$. Transport this to $E_D:Y^2=X^3-D^2X$ over $K$. The rational point $(Dn,D^2w)$ would be divisible by three over $K$, and then over $\mathbb Q$ by taking the trace and using $3\nmid[K:\mathbb Q]$. This contradicts the [primitivity theorem](elliptic-primitivity.md). The cubic is irreducible over $H$, remains so upon a quadratic extension, and with square discriminant has cyclic splitting field of degree three over $H_D$.

## Kummer generator and splitting

Let $M=H_D(\zeta_3)$, which contains $b=\sqrt{-\alpha^3D}$. The element

```math
\beta=1+\sqrt3\alpha n+bw
```

multiplied by the expression with $b$ negated equals $(1+\alpha n)^3$. Consequently over $M$ the cubic splitting field is $M(\sqrt[3]{\beta})$: a root is $\sqrt[3]{\beta}+(1+\alpha n)/\sqrt[3]{\beta}$, and the other roots follow by multiplying the cube root by $\zeta_3$. Irreducibility over the tower of quadratic extensions also shows $\beta$ is a noncube.

At every prime above two, $\alpha$ is a unit, $4\mid n$, and $bw$ has positive valuation. Thus $\beta$ is congruent to one and is a local cube by Hensel lifting. At $p\ge5$ dividing the triple take $`a\in\{0,1,-1\}`$ congruent to $n$ modulo $p$. Here $bw$ has positive valuation. The units $X_a=1+\alpha a$ and $Y_a=1+\sqrt3\alpha a$ satisfy $Y_a^2=X_a^3$, so $Y_a=(Y_a/X_a)^3$ is an exact cube. The units follow from $`\mathop{\mathrm{Norm}}_{H/\mathbb Q}(1\pm\alpha)=4`$. As $\beta\equiv Y_a$ at the prime, $\beta$ is a local cube here as well.

Away from $2,3$ and the triple, $bw$ is a unit. The two factors with signs $\pm b$ differ by $2bw$, hence cannot both have positive valuation. Their product is a cube, so each valuation is a multiple of three. At residue characteristic different from three, adjoining a cube root of such an element over $M$ is unramified, by removing the uniformizer power and reducing the separable unit equation. Complete splitting or absence of ramification descends from $M$ to $H_D$ in this cubic extension since the intervening degree divides two. At real places a cyclic cubic extension preserves reality.

## The wild prime

For $`a\in\{0,1,-1\}`$ with $3\mid n-a$ put $e=v_3(n^3-n)=v_3(n-a)$. Normalize the local valuation here by $v(3)=1$. Since $\alpha^4+6\alpha^2-3$ is Eisenstein at three, $v(\alpha)=1/4$. We have

```math
v(\sqrt3\alpha(n-a))=3/4+e,\qquad
v(bw)=3/8+e/2.
```

The second is strictly smaller, so $v(\beta/Y_a-1)=3/8+e/2$; $Y_a$ is a unit cube as above. If $e\ge3$, this exceeds $3/2$. The local logarithm divided by three is then in the convergence domain of the exponential, proving complete splitting.

For $e=2$ the valuation is $11/8$. The absolute ramification index of $M$ at three is eight: $H$ has index four, adjoining $\sqrt{3\alpha^3 D}$ doubles it by its odd valuation in $H$ (the contributions of rational factors have valuation divisible by four). Adjoining $\zeta_3$ amounts to adjoining $i$ since $\sqrt3\in H$, and gives at most an unramified quadratic extension at three. This also proves the asserted degree eight for $H_D$ globally.

Use now the integer-valued normalization on $M$. The unit $\beta/Y_a$ differs from one at valuation eleven. It cannot be a cube: if the root is $1+x$, then for $v_M(x)<4$ the leading valuation in $(1+x)^3-1$ is $3v_M(x)$; for $v_M(x)\ge4$ it is at least twelve. The residue root must be one. In the degree-three Kummer extension write its root $1+x$. The same valuation calculation gives $v_M(x)=11/3$ in the extended normalization, so the extension is totally ramified. In the integer normalization upstairs $x$ has valuation eleven and a uniformizer $\pi$ downstairs has valuation three. Hence $x^2/\pi^7$ is a uniformizer upstairs. For a generator $\gamma$ acting by $1+x\mapsto\zeta_3(1+x)$ one has $v(\gamma(x)/x-1)=12-11=1$. Squaring the ratio preserves that valuation. The difference of the uniformizer and its conjugate therefore has valuation two. The single lower and upper break is one and the conductor exponent is two. The unramified base change from $H_D$ preserves these breaks.

## A consequence for units when the triple contains exactly two factors of three

Let $S$ consist of any subset of the primes of $H_D$ above two or above primes $p\ge5$ dividing the triple. When $e=2$, every $S$-unit $v$ satisfies

```math
v^2\equiv1\pmod{\mathfrak p_3^2},
```

where $\mathfrak p_3$ is the unique prime of $H_D$ over three. Indeed its residue field is $\mathbb F_3$, since it has absolute ramification index eight. The local cubic character is nontrivial on $(1+\mathfrak p_3)/(1+\mathfrak p_3^2)$ of order three, and trivial on $1+\mathfrak p_3^2$. Global reciprocity on the principal idele $v$ gives trivial local character at three: primes of $S$ split completely, at every other finite prime the element is a unit in an unramified extension, and the infinite characters are trivial. As $v^2\equiv1\pmod{\mathfrak p_3}$, faithfulness on the order-three group gives the stated congruence. A single $S$-unit violating it excludes this valuation pattern for the given $D$.

As checks of the conductor computation, PARI's relative discriminant calculation on the displayed cubic gave local discriminant exponents $4,0,12$ at three for $n=8,28,4$, respectively. The norms of the relative discriminants were $81,1,531441$ with no other prime factor. These examples represent triple valuations $2,3,1$.
