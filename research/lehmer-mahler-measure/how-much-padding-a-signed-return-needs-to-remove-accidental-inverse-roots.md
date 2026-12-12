# How much padding a signed return needs to remove accidental inverse roots

A signed word has coefficients in $`\{-1,0,1\}`$. Strip the initial power of $`T`$ and normalize its leading sign. Its width is one plus its degree. For a nonzero word let $`C(U)`$ be the monic noncyclotomic part of $`\gcd(U,U^*)`$, where $`U^*(T)=T^{\deg U}U(1/T)`$. A return at $`x\in\mathbb F_p^\times`$ satisfies $`U(x)=0`$. Let $`L(p,x)`$ be the least width of a return with $`C(U)=1`$. [The finite reversal test](one-signed-return-and-its-reversal-at-a-high-order-multiplier.md)

## Counting the excluded shifts by irreducible factor

Let $`U,V`$ be two returns of widths $`u,v`$, and set $`N=u+v`$. Unless their Laurent polynomials $`U(T)U(1/T)`$ and $`V(T)V(1/T)`$ agree, at most $`O(\ln^4(2N))`$ integers $`k\ge u`$ fail
```math
                     C(U+T^k V)=\gcd(C(U),C(V)).                         \tag{1}
```
In particular a signed return realizing this gcd has width at most $`u+v+O(\ln^4(2N))`$. In the equal case $`u=v`$ by the extreme coefficients. Then width $`3u+O(\ln^4(2N))`$ suffices: replace $`U`$ by $`(1+T^u)U`$. Its width doubles, its new roots are roots of unity, and its autocorrelation now has different degree from that of $`V`$.

Write $`D=\gcd(U,V)`$, $`U=DA`$ and $`V=DB`$. Nontorsion $`z,z^{-1}`$ can both vanish on $`A+T^kB`$ only if $`z`$ is a root of the integral polynomial
```math
                 T^N[U(T)U(1/T)-V(T)V(1/T)].                              \tag{2}
```
Multiplying their two equations gives equality of the products for $`A,B`$, hence for $`U,V`$. Also exclude shifts for which $`A+T^kB`$ vanishes at a nontorsion root of $`D`$ or $`D^*`$. For each irreducible factor involved it suffices to fix one root, since vanishing is invariant under conjugation. Coprimality of $`A,B`$ and distinct powers of that root exclude at most one shift per irreducible.

When nonzero, (2) has degree at most $`2N`$ and coefficient one-norm at most $`u^2+v^2`$. Its nontorsion irreducibles other than $`T`$ therefore number $`O(\ln^4(2N))`$. Their logarithmic Mahler measures sum to $`O(\ln(2N))`$, and each is $`\gg\ln^{-3}(2N)`$ by Dobrowolski for monic units. A primitive irreducible with leading or nonzero constant coefficient of absolute value at least two has measure at least two. The same factor count applies to $`D,D^*`$ since $`D\mid U`$ and $`M(U)\le u`$. At every remaining shift the new factor adds no inverse pair and preserves all common multiplicities. This gives (1) and its width bound. [Dobrowolski's lower bound](https://doi.org/10.4064/aa-34-4-391-401)

For $`k\ge3`$ returns of widths $`u_1,\ldots,u_k`$ and total $`N=\sum_i u_i`$, a single return realizes their common $`C`$ with width
```math
                         N+O(k\ln^4(2N)).                                 \tag{3}
```
Choose a shortest word as $`U_1`$. Let $`t=O(\ln^4(2N))`$ count the distinct irreducibles of $`C(U_1)`$. Concatenate the other words in a signed word $`B`$, allowing each start zero to $`t`$ places beyond the previous end. At a fixed $`P\mid C(U_1)`$, unequal multiplicities in the partial word and the new block leave the smaller multiplicity in the sum. If both equal $`e`$, divide by $`P^e`$ and evaluate at a root of $`P`$. At most one offset cancels, so the $`t+1`$ offsets allow one choice preserving all minima. The final $`B`$ contains at least two disjoint blocks of width at least $`u_1`$, so its width exceeds $`u_1`$. Apply (1) to $`U_1,B`$. The factors of $`C(U_1)`$ are closed under reversal, so the minimum multiplicities give exactly the requested common $`C`$. Since $`k\le N`$, the logarithm of the width used in (1) is $`O(\ln(2N))`$.

Fix a return $`U`$ of width $`u`$ for which $`C(U)`$ has $`t>0`$ distinct irreducibles and least positive logarithmic measure $`a`$. Put $`I(s)=v\,\mathop{\mathrm{arctanh}}v-s`$ where $`v=\sqrt{1-e^{-2s}}`$. A fair difference of width $`m=\lceil\ln(4p(t+1))/I(a)\rceil`$, conditioned on returning at $`x`$, has probability below $`1/4`$ of divisibility by any of those factors. Conditioning costs at most $`p`$, and each unconditional divisibility probability is at most the largest native binary atom $`e^{-mI(a)}`$. Thus $`V`$ can be chosen with $`\gcd(C(U),C(V))=1`$, giving
```math
             L(p,x)\le\max(m+u,3u)+O(\ln^4(2+m+u)).                      \tag{4}
```
If (2) vanishes, the trimmed $`V`$ has width $`u`$. Choose $`u\le\lceil\log_2 p\rceil`$ by pigeonhole. Along any sequence where the least height $`a`$ of these factors tends to zero, (4) gives $`L(p,x)\le(1+o(1))(\ln p)/a`$. Indeed $`t=O(\ln^4(2u))`$, $`I(a)/a\to1`$ and $`a\gg\ln^{-3}(2u)`$. [Largest native atom](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber)

## The first return outside a fixed reciprocal factor

Let $`P`$ be the minimal polynomial of a fixed reciprocal nontorsion algebraic unit $`\alpha`$. Assume it has a signed multiple $`U`$ with $`C(U)=P`$. At any prime and root $`P(x)=0\bmod p`$, let $`\tau(p,x)`$ be the least width of a signed return which fails at $`\alpha`$. Put $`H=\ln M(P)`$ and $`s=\lim_m m^{-1}\ln |S_m(\alpha)|`$, where $`S_m(\alpha)`$ consists of the native binary sums. Submultiplicativity gives this limit as an infimum, and the largest-atom bound gives $`s\ge I(H)>0`$. For all sufficiently large reducing primes, uniformly in the choice of root,
```math
 \tau(p,x)\le L(p,x)\le\tau(p,x)+O_U(\ln^4(2\tau(p,x))),\qquad
 \frac1H\le\liminf\frac{L(p,x)}{\ln p}\le\limsup\frac{L(p,x)}{\ln p}\le\frac1s .        \tag{5}
```
Any passing word fails at $`\alpha`$ by reciprocity. A first return $`V`$ failing there has nonzero integral norm divisible by $`p`$ and bounded by $`\tau^{\deg P}e^{(\tau-1)H}`$. Hence $`\tau\to\infty`$ and its lower limit after normalization is at least $`1/H`$. For $`m>(\ln p)/s`$, the native support has more than $`p`$ points. Two different native values then yield a signed return at the marked prime. Finally $`U,V`$ have different widths for large $`p`$ and their $`C`$'s are coprime. Apply (1).

For example, assume $`\alpha\in(1,2)`$ is a Salem number of degree $`d`$ whose minimal polynomial is signed. Take $`U=P`$. The real binary sums run from zero to $`(\alpha^m-1)/(\alpha-1)`$ with successive gaps at most one. Indeed adjoining their translate by $`\alpha^m`$ preserves this bound since $`\alpha^m-(\alpha^m-1)/(\alpha-1)\le1`$. Thus $`|S_m(\alpha)|\gg_\alpha e^{mH}`$, with $`H=\ln\alpha`$. The two real conjugates contribute at most $`O_\alpha(e^{mH})`$ to the integral norm and each of the remaining $`d-2`$ conjugates contributes at most $`m`$. With (5) this gives
```math
                    L(p,x)=\frac{\ln p}{\ln\alpha}+O_\alpha((\ln\ln p)^4).                \tag{6}
```
In particular at every sufficiently large prime reducing Lehmer's degree-ten Salem polynomial $`T^{10}+T^9-T^7-T^6-T^5-T^4-T^3+T+1`$, each residue root has limiting quotient $`1/\ln(1.176280818\ldots)`$. Some such roots have order exceeding $`\sqrt p`$ at a positive proportion of primes in every sufficiently large dyad. The worst constant over all high-order multipliers is at least $`1/H`$ for every fixed reciprocal nontorsion unit of height $`H`$, by the same norm argument regardless of whether it admits a signed isolating word. Identifying the exact worst constant from the global Mahler infimum remains open. [The classical Salem polynomial](when-two-geometric-walks-have-the-same-dyadic-relation-code.md#an-explicit-pair-and-a-certificate-for-its-true-returns) · [High-order prime reductions](when-small-strongly-connected-affine-graphs-lift-to-characteristic-zero.md#the-exact-limit-at-fixed-reductions-and-over-high-order-marks)
