# Which spans of the weighted four-term relation force binary growth?

Fix an odd prime $`q`$ and a positive odd integer $`B`$. Let $`0\lt a\lt N/2`$, $`s,\epsilon\in\{-1,1\}`$, and set

```math
 W(T)=T^N+2sT^{N-a}+2s\epsilon T^a+\epsilon .
```

If the odd part of $`N/\gcd(a,N)`$ divides $`Bq^j`$ for some $`j\ge0`$, every nontorsion root $`\alpha`$ satisfies $`\log M(\alpha)\ge c(q,B)>0`$. The bound is uniform in the span, its power of two, the step $`a`$, and the common exponent divisor. In particular it applies to every dyadic span. This eliminates an infinite family of the weighted four-term obstructions to exponential growth for the directed walk with steps $`z\mapsto xz`$ and $`z\mapsto xz+1`$. [The cost-six reduction](which-relations-of-cost-six-can-occur-at-a-slow-multiplier.md)

## A norm bound for part of the reduction modulo two

Let $`f`$ be the monic irreducible polynomial of a nontorsion algebraic unit $`\alpha`$, let $`d=\deg f`$, and put $`H=\log M(\alpha)`$. For places $`P`$ of $`\mathbb Q(\alpha)`$ over two, write $`e_P,f_P`$ for the ramification index and residue degree and normalize $`v_P(2)=1`$. For an odd integer $`T\ge1`$, let $`\rho(T)`$ be the sum of $`e_P f_P/d`$ over the places at which the residue order of $`\alpha`$ divides $`T`$. If $`\rho(T)>0`$, let $`E_T`$ be the least power of two at least the maximum $`e_P`$ over those places. For every integer $`h\ge0`$,

```math
 H\ \ge\ \frac{d\log 2}{2^h E_T T}
                    \big((h+1)\rho(T)-1\big)_+.                         \tag{1}
```

Indeed $`v_P(\alpha^T-1)\ge 1/e_P`$ at each place counted. Squaring sends a lower bound $`v>0`$ for this valuation to at least $`\min(2v,v+1)`$. After the exponent reaches $`E_TT`$ the valuation is at least one, and $`h`$ more squarings give at least $`h+1`$. The nonzero integral norm of $`\alpha^{2^h E_TT}-1`$ consequently has logarithm at least $`(h+1)d\rho(T)\log2`$. Its archimedean upper bound is $`d\log2+2^h E_T T H`$. This proves (1), also when there are other places above two. Congruences with binomials give related height bounds for factors of integral polynomials. [Samuels, *The Weil height in terms of an auxiliary polynomial*](https://www.impan.pl/shop/en/publication/transaction/download/product/83140)

## Full ramification at a residue order

For now assume $`\gcd(a,N)=1`$, write $`N=eL`$ with $`e`$ a power of two and $`L`$ odd, and take an irreducible factor $`f`$ of $`W`$. Its constant and leading coefficients are units. All its residue orders divide $`L`$ since $`\bar W=(T^L-1)^e`$. At a place with residue order $`t`$, multiplicity in this reduction gives $`e_P\le e`$. Indeed the local monic factor of $`f`$ over $`\mathbb Q_2`$ reduces to a power of the irreducible polynomial of the residue. The multiplicity equals $`e_Pf_P/\mathop{\mathrm{ord}}_t(2)\ge e_P`$. Use the convention $`\mathop{\mathrm{ord}}_1(2)=1`$.

In this completion let $`\zeta`$ be the unique root of unity of odd order $`t`$ lifting the residue of $`\alpha`$. It exists by Hensel's lemma. As $`\zeta^N=1`$, the residue of $`W(\zeta)/2`$ is

```math
          \mathbf{1}_{\epsilon=1}+\bar\zeta^a+\bar\zeta^{-a}.                 \tag{2}
```

For $`\epsilon=-1`$ this can vanish only at $`\bar\zeta^a=1`$, and for $`\epsilon=1`$ only at a primitive cube root. Thus (2) is nonzero whenever $`t>3`$. Put $`u=\alpha-\zeta`$. The constant coefficient of $`W(\zeta+U)`$ then has valuation one, the coefficients in degrees $`1,\ldots,e-1`$ have valuation at least one, and the coefficient at degree $`e`$ is a unit. The last two assertions follow from the exact multiplicity $`e`$ in $`\bar W`$ and integrality in the unramified field of $`\zeta`$. Since $`v_P(u)>0`$, cancellation forces $`e v_P(u)=1`$. In particular

```math
            e_P=e,\qquad d\ge e\mathop{\mathrm{ord}}_t(2)
                \quad\text{whenever }t>3 .                               \tag{3}
```

Assume $`L\mid Bq^j`$ and absorb the $`q`$-part of $`B`$ into $`q^j`$. Among the residue orders of $`f`$ choose one with largest $`q`$-part $`q^k`$. Every residue order divides $`T=Bq^k`$, so $`\rho(T)=1`$. If $`q^k>3`$, the chosen order satisfies (3). Also $`E_T\le e`$. Formula (1) with $`h=1`$ gives

```math
 H\ge\frac{\log2}{2B}
          \frac{\mathop{\mathrm{ord}}_{q^k}(2)}{q^k}.
```

For $`k\ge1`$ the ratio is at least $`c_q=r/q^w`$, where $`r=\mathop{\mathrm{ord}}_q(2)`$ and $`w=v_q(2^r-1)`$. Indeed $`v_q(2^{ru}-1)=w+v_q(u)`$ for odd $`q`$, by the binomial theorem. If $`q^k\le3`$, then $`T\le3B`$ and $`E_T\lt2d`$, giving $`H\ge\log2/(12B)`$. This proves an explicit floor $`c_0=(\log2/B)\min(c_q/2,1/12)`$ for primitive exponents. If $`L=1`$, (1) directly gives $`H\ge\log2/4`$ with $`T=1`$ even before normalizing the exponents.

## Returning to the original powers

For general $`g=\gcd(a,N)`$ take $`\beta=\alpha^g`$. It satisfies the primitive four-term equation with span $`N'=N/g`$, lower interior exponent $`a'=a/g`$, and $`b'=N'-a'`$. Put $`d'=\deg\beta`$, $`H'=\log M(\beta)`$, and let $`h(\beta)=H'/d'`$ denote absolute logarithmic height. The primitive argument gives $`H'\ge c_0`$ and $`M(\beta)\le6`$ by the coefficient length of its monic host. Some conjugate has modulus $`R`$ with $`d'\log R\ge(\log2)/4`$. The top term in the equation gives $`R^{a'}\le5`$, hence $`a'\le10d'`$. Also

```math
        \beta^{b'}=-\epsilon\frac{2s\beta^{a'}+1}{\beta^{a'}+2s}.
```

The denominator is nonzero by the equation. The projective height of the pair on the right is at most $`a'h(\beta)+\log3`$, by the triangle inequality at every place. Consequently $`(b'-a')h(\beta)\le\log3`$ and $`N'h(\beta)\le20\log6+\log3`$. The sparse division-line theorem bounds the ratio of $`H'`$ to the smallest positive log measure on the rational line through $`\beta`$ by a constant $`J`$ depending only on the term count and $`N'h(\beta)`$. Thus there is an absolute $`J_0`$ for these four-term relations such that $`\log M(\alpha)\ge H'/J_0`$, uniformly in the common exponent divisor. This proves the claimed gap with $`c(q,B)=c_0/J_0`$. [Dimitrov's house bound](https://arxiv.org/abs/1912.12545) · [Division-line bound in terms of height times width](a-sparse-division-line-gap-without-field-torsion-bounds.md#exponent-bounds-in-terms-of-height-times-width)

At $`n=\lceil C\log p\rceil`$, let $`x\in\mathbb F_p^\times`$ have order at least $`\kappa n`$ and satisfy one of these relations with $`N\le Dn`$. Then for all sufficiently large $`p`$, the number of endpoints from zero at time $`n`$ is at least $`\exp(cn)`$, with $`c>0`$ depending only on $`q,B,C,D,\kappa`$. Indeed the observed-atom lift in the cost-six reduction would otherwise give a nontorsion unit specializing to the same $`x`$, satisfying the same relation with arbitrarily small log measure. [Transfer at the original prime and width](which-relations-of-cost-six-can-occur-at-a-slow-multiplier.md#transfer-at-the-original-prime-and-width)

## A restriction involving several residue orders

More generally, keep primitive exponents and let $`t_1,\ldots,t_k`$ be the distinct divisibility-maximal residue orders of the particular factor. Suppose every maximal order $`t_i>3`$ satisfies $`\mathop{\mathrm{ord}}_{t_i}(2)\ge\eta t_i`$, with $`0\lt\eta\le1`$. There is an absolute implied constant in

```math
             H\gg \frac{\min(\eta,1/6)}{k\log(2k)}.                       \tag{4}
```

Choose a maximal $`t`$ with $`\rho=\rho(t)\ge1/k`$. Such a choice exists since the sets of places cover all places over two. Put $`m=E_t t`$. If $`t>3`$, one place counted in $`d\rho`$ has local degree at least $`e\mathop{\mathrm{ord}}_t(2)`$ by (3), so $`d\rho/m\ge\eta`$. If $`t\le3`$, then $`E_t\lt2d\rho`$ by the definition of $`E_t`$, giving $`d\rho/m\ge1/6`$.

For an integer $`b\ge2`$, use the product $`V_b(Z)=\prod_{j=1}^{b-1}(1-Z^j)^{b-j}`$, of degree $`D_b=(b^3-b)/6`$. On the unit circle its modulus is that of the Vandermonde determinant on $`1,Z,\ldots,Z^{b-1}`$. Hadamard's inequality gives $`|V_b(Z)|\le b^{b/2}`$ there. By the maximum principle and reciprocity, the bound everywhere is $`b^{b/2}\max(1,|Z|)^{D_b}`$. At each of the chosen places $`v_P(\alpha^m-1)\ge1`$, hence all the factors at $`Z=\alpha^m`$ have valuation at least one. The integral norm is nonzero, giving

```math
       \binom b2 d\rho\log2
          \le \tfrac b2 d\log b + D_b m H .                              \tag{5}
```

Take $`b=\lceil K\log(2/\rho)/\rho\rceil`$ with an absolute $`K`$ large enough that the first term on the right is at most half the left. Then $`H\gg(d/m)\rho^2/\log(2/\rho)`$. The lower bounds for $`d\rho/m`$ give (4).

## A finite set of odd prime divisors

Suppose the odd part of the primitive span has all prime divisors in a fixed finite nonempty set $`S`$ of size $`s_0`$. Such an $`\eta=\eta_S>0`$ is automatic. For $`t=\prod_{\ell\in S}\ell^{m_\ell}`$, the order of two modulo $`t`$ is divisible by the mutually coprime powers $`\ell^{\max(0,m_\ell-v_\ell(2^{\mathop{\mathrm{ord}}_\ell(2)}-1))}`$. Their product is at least a fixed multiple of $`t`$. From (3), every maximal $`t>3`$ is at most $`d/\eta_S`$. In the exponent vectors of the maximal orders, fixing any $`s_0-1`$ coordinates leaves at most one vector, by incomparability. Thus $`k\ll_S(\log(2d))^{s_0-1}`$.

One can remove the logarithmic loss in (4) in this setting. In primitive exponents, every circle of radius $`R>1`$ contains at most two distinct roots of $`W`$. Write $`b=N-a`$. For a root $`z`$ on this circle, put $`u=z^a`$. The equation fixes

```math
 R^{2b}=\frac{4|u|^2+1+4s\Re u}{|u|^2+4+4s\Re u}.
```

At fixed $`|u|>1`$ the right side is strictly monotone in $`\Re u`$ where the denominator is positive. Hence $`u`$ is determined up to conjugation. The equation then determines $`z^b`$, and $`\gcd(a,b)=1`$ determines $`z`$ from $`z^a,z^b`$. For any positive integer $`m`$, write $`\gamma=\alpha^m`$, where $`\alpha`$ here is a root of the primitive host. An expanding embedding of $`\gamma`$ extends to $`[\mathbb Q(\alpha):\mathbb Q(\gamma)]`$ distinct conjugates of $`\alpha`$ on one such circle. It follows that $`D=[\mathbb Q(\gamma):\mathbb Q]\ge d/2`$.

For the selected $`m=E_t t`$ above, at least $`D\rho`$ conjugates of $`\gamma`$ in an algebraic closure of $`\mathbb Q_2`$ satisfy $`v_2(\gamma_i-1)\ge1`$. Indeed the $`d`$ local embeddings give the $`D`$ distinct conjugates with equal multiplicity. Differences between any two selected conjugates have valuation at least one. If $`D\rho\ge1`$, taking the discriminant of the minimal polynomial and using Hadamard's inequality for its archimedean Vandermonde gives

```math
 (D\rho)(D\rho-1)\log2
      \le D\log D+2D(D-1)\,mH/d.                                        \tag{6}
```

The lower bound counts ordered pairs. The upper bound uses $`h(\gamma)=mH/d`$. Since $`D\ge d/2`$ and $`\rho\ge1/k`$, the polylogarithmic bound for $`k`$ gives $`D\rho^2/\log D\to\infty`$ as $`d\to\infty`$. Thus (6) yields $`H\gg(d/m)\rho^2\gg_S\rho`$. Finitely many small degrees are covered by Northcott's theorem and the measure ceiling six. Combining with the absolute division-line bound gives, at arbitrary common exponent divisor,

```math
 \log M(\alpha)\gg_S\frac{1}{(\log(2d'))^{s_0-1}},
 \qquad d'=\deg\big(\alpha^{\gcd(a,N)}\big).                              \tag{7}
```

At the marked prime and logarithmic width of the transfer above, $`d'\le N\le Dn`$. The atom lift gives $`\log M(\alpha)\ll_C E/n`$ for $`E`$ the negative logarithm of the largest binary atom, whenever $`E/n`$ is sufficiently small. Therefore at every eligible prime,

```math
 \log|\{z:\ z\text{ is reached at time }n\}|
      \ \ge\ E\ \gg_{C,D,\kappa,S}\ \frac{n}{(\log(2n))^{s_0-1}} .        \tag{8}
```

In particular two fixed odd primes cost a single logarithm. The number of incomparable residue orders and the relative order of two at these orders remain unrestricted for general spans.
