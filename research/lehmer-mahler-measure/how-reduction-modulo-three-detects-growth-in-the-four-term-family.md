# How reduction modulo three detects growth in the four-term family

Consider the four-term relation

```math
 W(T)=T^{a+b}+2sT^b+2s\epsilon T^a+\epsilon,
 \qquad 0\lt a\lt b,\qquad s,\epsilon\in\{-1,1\}.
```

Put $`g=\gcd(a,b)`$, let $`B`$ be the part of $`b/g`$ coprime to three, and set $`\eta_3=\mathop{\mathrm{ord}}_{2B}(3)/(2B)`$. For every $`\delta>0`$ every nontorsion root satisfies

```math
                   \ln M(\alpha)\gg_\delta \eta_3^{1+\delta}.             \tag{1}
```

In particular, fixing a finite set of primes containing the prime divisors of $`b/g`$ other than three gives a uniform positive gap, with unrestricted span $`a+b`$. For $`n=\lceil C\ln p\rceil`$, suppose $`W(x)=0`$ in $`\mathbb F_p`$, $`a+b\le Dn`$, and $`\mathop{\mathrm{ord}}_p(x)\ge\kappa n`$. At every sufficiently large prime the negative log largest atom of the ordinary fair binary sum is $`\gg_{C,D,\kappa,\delta}n\eta_3^{1+\delta}`$. The corresponding endpoint count is exponential in $`n`$ in the fixed prime set case. Together with the result modulo two, the larger of $`\eta_3`$ and the analogous ratio for the odd part of $`(a+b)/g`$ can be used in both bounds. [Span criterion and transfer to the original width](which-spans-of-the-weighted-four-term-relation-force-binary-growth.md)

## Two branches at three

First take $`g=1`$. Write $`d=[\mathbb Q(\alpha):\mathbb Q]`$, $`H=\ln M(\alpha)`$, $`N=a+b`$, $`w=3^{v_3(b)}`$, so $`b=wB`$. We use the established estimates $`a\le10d`$, $`NH/d\ll1`$, $`d/N\ll H`$, and $`N\ll d^2`$, all with absolute constants. Every power $`\alpha^m`$ has degree at least $`d/2`$, since an expanding embedding extends to at most two roots of the primitive host on its circle. [Native height and width bounds](which-spans-of-the-weighted-four-term-relation-force-binary-growth.md#returning-to-the-original-powers) · [Degree of a powered root](which-spans-of-the-weighted-four-term-relation-force-binary-growth.md#the-discriminant-of-every-powered-root) · [Span and degree comparison](which-spans-of-the-weighted-four-term-relation-force-binary-growth.md#summing-over-the-divisors-of-the-normalized-span)

For a place $`P`$ above three normalize $`v_P(3)=1`$, and assign it weight $`e_P f_P/d`$, using its ramification index and residue degree. The weights sum to one. If a collection of weight $`\rho`$ satisfies $`v_P(\alpha^m-c)\ge1`$ for one rational integer $`c`$, then

```math
         \rho\ll A_d+\sqrt{mH/d},\qquad A_d=\sqrt{\ln(2d)/d}.            \tag{2}
```

Indeed if $`D_m=\deg(\alpha^m)`$, at least $`D_m\rho`$ distinct conjugates of this power in $`\overline{\mathbb Q}_3`$ are congruent to $`c`$ with valuation at least one. Restriction counts each conjugate with the same multiplicity. Each ordered pair of distinct such conjugates contributes a factor of three to the discriminant. Its archimedean log absolute value is at most $`D_m\ln D_m+2D_m(D_m-1)mH/d`$ by the Vandermonde determinant. Comparing the bounds and using $`d/2\le D_m\le d`$ proves (2), including $`D_m\rho<1`$.

The useful factorization is the integer identity

```math
 W(T)=(T^a-s)(T^b-s\epsilon)+3s(T^b+\epsilon T^a).                      \tag{3}
```

Let $`t`$ be the order of the residue of $`\alpha`$. At $`t>2`$ the two factors in (3) cannot both vanish in the residue field. That would imply $`t\mid 2a`$ and $`t\mid2b`$, contrary to coprimality. On the branch $`\bar\alpha^a=s`$, the other factor is a unit, whence $`v_P(\alpha^a-s)\ge1`$. By (2) and $`a\le10d`$, the entire weight on this branch at $`t>2`$ is $`O(A_d+\sqrt H)`$.

The places with $`t\le2`$ also have small total weight. If that weight is $`\rho>0`$, take $`E`$ to be the least power of three at least the largest of their $`e_P`$, so $`E<3d\rho`$. At these places $`v_P(\alpha^2-1)\ge1/e_P`$. Cubing increases a valuation lower bound $`v>0`$ for a difference from one to at least $`\min(3v,v+1)`$ by the binomial formula. Thus $`v_P(\alpha^{2E}-1)\ge1`$. Using (2) at $`m=2E`$ gives $`\rho\ll A_d+\sqrt{\rho H}`$, hence $`\rho\ll A_d+H`$.

## Ramification on the branch of large weight

It remains to treat $`t>2`$ with $`\bar\alpha^b=s\epsilon`$. Here $`t\mid2B`$. The unique root of unity $`\zeta`$ of order $`t`$ reducing to $`\bar\alpha`$ satisfies $`\zeta^b=s\epsilon`$ exactly, because roots of unity of order coprime to three have distinct reductions. Thus

```math
            W(\zeta)/3=\epsilon(s\zeta^a+1).
```

This is a unit. A zero residue would give $`\bar\zeta^a=-s`$ and hence again $`t\mid\gcd(2a,2b)=2`$. In characteristic three the root $`\bar\zeta`$ has multiplicity exactly $`w`$ in $`\bar W`$ by (3). In the expansion of $`W(\zeta+U)`$, the constant has valuation one, the coefficients in degrees between one and $`w-1`$ are divisible by three in the unramified field of $`\zeta`$, and the coefficient in degree $`w`$ is a unit. Substituting $`U=\alpha-\zeta`$ forces $`v_P(U)=1/w`$ by comparing the smallest valuations. Therefore $`e_P\ge w`$. Conversely the local minimal polynomial reduces to a power of the residue's irreducible polynomial with multiplicity $`e_P f_P/\mathop{\mathrm{ord}}_t(3)\ge e_P`$. This multiplicity cannot exceed $`w`$. We obtain

```math
          e_P=w,\qquad d\ge w\mathop{\mathrm{ord}}_t(3).                 \tag{4}
```

Choose the divisibility-maximal residue orders on this branch. For each such $`t`$ let $`\rho_t`$ be the weight of the places on the branch whose orders divide $`t`$. At all of these places $`v_P(\alpha^{wt}-1)\ge1`$ by (4) and cubing. Write $`u=2B/t`$. Formula (2) gives $`\rho_t\ll A_d+u^{-1/2}`$ since $`2bH/d\ll1`$. The reduction homomorphism from units modulo $`2B`$ to units modulo $`t`$ has kernel of order at most $`2B/t`$, so $`\mathop{\mathrm{ord}}_t(3)/t\ge\eta_3`$. By (4) and $`d/N\ll H`$, each cofactor satisfies

```math
            u\ge 2b\eta_3/d\gg\eta_3/H .                                \tag{5}
```

There are at most $`\tau(2b)\le d^{o(1)}`$ such orders since $`N\ll d^2`$, so the total $`A_d`$ error vanishes uniformly as $`d\to\infty`$. Their cofactors are distinct divisors of $`2B`$. For $`0<\sigma<1/2`$, put $`A_\sigma(L)=\prod_{\ell\mid L}(1-\ell^{-\sigma})^{-1}`$ with the product over primes. The sum of $`u^{-1/2}`$ over divisors $`u\ge U`$ of $`L`$ is at most $`A_\sigma(L)U^{\sigma-1/2}`$. Including the other two sets of places already estimated gives

```math
 1\ll_\sigma o(1)+\sqrt H+H+A_\sigma(2B)(H/\eta_3)^{1/2-\sigma}.
```

At bounded degrees the unit polynomials of measure at most six give a fixed positive floor by Northcott's theorem. Thus $`H\gg_\sigma\eta_3 A_\sigma(2B)^{-1/(1/2-\sigma)}`$ in all degrees. At $`\sigma=1/4`$, listing the distinct primes in increasing order gives $`\ln A_{1/4}(2B)\ll(1+\omega(2B))^{3/4}`$. Every odd prime-power divisor contributes an even Euler totient, so the least common multiple of the local orders is at most $`2B\cdot 2^{2-\omega(2B)}`$. This bound allows the local order at the power of two to be odd. Hence $`\omega(2B)\ll\ln(2/\eta_3)`$, which proves (1) for primitive exponents. For general $`g`$, the uniform division-line bound for this host gives $`\ln M(\alpha)\ge (\ln M(\alpha^g))/J_0`$ for an absolute $`J_0`$. The observed-atom lift gives the asserted prime-field implication. [Common divisor and original-width transfer](which-spans-of-the-weighted-four-term-relation-force-binary-growth.md#returning-to-the-original-powers)

Finally, at any fixed prime $`\ell>3`$ put $`r=\mathop{\mathrm{ord}}_\ell(3)`$. The order at $`\ell^j`$ is divisible by $`\ell^{\max(0,j-v_\ell(3^r-1))}`$ by the odd-prime binomial valuation formula. At $`2^j`$ the order is exactly $`2^{j-2}`$ for $`j\ge3`$, since $`v_2(3^{2^h}-1)=h+2`$ for $`h\ge1`$ by successive squaring. These powers for the different primes are coprime and all divide $`\mathop{\mathrm{ord}}_{2B}(3)`$. Their product is $`\gg_S2B`$ at fixed prime support $`S`$, proving the uniform gap asserted above.
