# Weighted binary collisions in multiplicative cosets of a prime cycle

Write $`Y_n(x)`$ for the number of binary subset sums of $`1,x,\ldots,x^{n-1}`$ in $`\mathbb F_p`$. At the original width $`n=\lceil\log_2 p\rceil`$, a multiplier with few sums forces many ordinary sums at its multiplicative twists. The bounds below use the positions $`0,\ldots,n-1`$ at each multiplier.

For example, outside $`O(X/\ln^3 X)`$ primes on $`(X,2X]`$, the following inequality holds simultaneously for all $`x,y\ne0`$. Put $`b=\mathrm{ord}_p(y/x)`$. If $`\varphi(b)>(n-1)^2`$ or some prime divisor of $`b`$ exceeds $`n`$, then

```math
        Y_n(x)Y_n(y)\gg \frac{p}{b^2(\ln p)^5}.                      \qquad (1)
```

If $`\varphi(\mathrm{ord}_p x),\varphi(\mathrm{ord}_p y)\ge n`$, the prime-divisor threshold improves to $`(n+1)/2`$. The implicit constant is absolute. Thus all twists in these ranges with $`b=p^{o(1)}`$ have $`Y_n(y)\ge p^{1-o(1)}`$ whenever $`Y_n(x)=p^{o(1)}`$. At fixed $`\delta,\tau>0`$, $`Y_n(x)\le p^\delta`$ and $`b\le p^\tau`$ give exponent at least $`1-\delta-2\tau-o(1)`$. In every coset of a subgroup of size at most $`p^\tau`$ and least prime divisor greater than $`n`$, at most one mark has fewer than $`p^{1/2-\tau}/(\ln p)^3`$ sums for sufficiently large $`p`$. The same conclusion holds among the eligible marks of a coset at the smaller threshold. These conclusions concern relative orders and so apply also to cosets of high-order multipliers.

## Which torsion quotients can short words have?

A nonzero difference of two binary words of width $`m`$, after trimming its initial zero coefficients and normalizing its leading sign, is monic with constant term of absolute value one. Its roots are units of modulus strictly less than two by leading-term dominance, and its Mahler measure is at most $`\sqrt m`$ by Jensen and Parseval. A constant host has no roots. Let $`\alpha,\beta`$ be roots of hosts of widths $`m,n`$ respectively and set $`N=\max(m,n)`$. If $`\beta/\alpha`$ is a primitive $`b`$th root of unity, then

```math
          \varphi(b)\le(m-1)(n-1),\qquad
          \ell\le N\quad\text{for every prime }\ell\mid b.           \qquad (2)
```

The degree of $`\mathbb Q(\alpha,\beta)`$ gives the first bound. For the second, raise both roots to $`b/\ell`$ to obtain $`v,v'`$ whose quotient has order $`\ell`$ and whose $`\ell`$th powers are equal. Put $`E=\mathbb Q(v^\ell)`$. The degree $`e=[\mathbb Q(v):E]`$ is at most $`\ell`$. If $`1<e<\ell`$, put $`z=N_{\mathbb Q(v)/E}v`$ and choose integers $`a,c`$ with $`ae+c\ell=1`$. Since $`z^\ell=(v^\ell)^e`$, the element $`z^a(v^\ell)^c\in E`$ has $`\ell`$th power $`v^\ell`$. Its ratio with $`v\notin E`$ is a primitive $`\ell`$th root of unity in $`\mathbb Q(v)`$. The same alternatives apply to $`v'`$. When $`\ell>N`$ a full degree drop $`e=\ell`$ is impossible, and the partial drop would require degree at least $`\ell-1\ge N`$. Both fields would therefore equal $`E`$, putting the primitive quotient in the same field of degree below $`N`$. This proves (2).

When both roots are nontorsion and $`N`$ is sufficiently large, every prime divisor satisfies $`\ell\le (N+1)/2`$. Otherwise a full drop would force degree at least $`2\ell`$ since $`v^\ell`$ is a nontorsion unit and thus generates a field of degree at least two. A partial drop or two degree-preserving powers put $`\mu_\ell`$ in one original root field, of degree at most $`N-1<2(\ell-1)`$. This field must equal $`K=\mathbb Q(\mu_\ell)`$, with $`d=\ell-1`$. For the original unit $`u`$ in this field, $`\sigma:\zeta_\ell\mapsto\zeta_\ell^2`$ satisfies $`\sigma(u)\equiv u^2\bmod 2O_K`$ because $`O_K=\mathbb Z[\zeta_\ell]`$ and $`\ell`$ is odd. Consequently $`u^4-\sigma(u)^2\in4O_K`$. It is nonzero: an equality would force the house of $`u`$ to be one, as conjugation preserves the house, and then Kronecker's theorem makes $`u`$ torsion. Taking the norm and bounding each archimedean factor gives $`4^d\le 2^d M(u)^6\le 2^d N^3`$, impossible for $`d>(N-1)/2`$ at large $`N`$. Here $`M(u)`$ is the Mahler measure of its minimal polynomial, bounded by that of the original host.

## The finite incidence inequality

Let $`E_m(x)`$ be the probability that two independent fair binary words of width $`m`$ are **distinct as words** and agree at $`x`$. Let $`U_m(x)`$ indicate the existence of such a pair. Write $`Z_{m,0}=E_m`$ and $`Z_{m,1}=U_m`$. For $`X\ge2`$, $`b\ge2`$, and $`i,j\in\{0,1\}`$,

```math
 \sum_{X\lt p\le2X}
 \sum_{\substack{x,y\in\mathbb F_p^\times\\\mathrm{ord}_p(y/x)=b}}
 Z_{m,i}(x)Z_{n,j}(y)
 \le 3^{i(m-1)+j(n-1)}
       \frac{(m-1)(n-1)\varphi(b)\ln4}{\ln X}.                        \qquad (3)
```

This holds whenever $`b`$ violates either restriction in (2). For pairs with $`\varphi(\mathrm{ord}_p x)\ge m`$ and $`\varphi(\mathrm{ord}_p y)\ge n`$, it also holds if some prime $`\ell\mid b`$ exceeds $`(N+1)/2`$ and $`N`$ is sufficiently large.

To prove (3), take two fixed trimmed hosts $`F,G`$. In the eligible case first remove their cyclotomic factors. This preserves vanishing at the marks under consideration since a root of a reduction of $`\Phi_v`$ has order dividing $`v`$ and thus has order totient at most $`\deg\Phi_v`$. In a constant case there is no incidence. Otherwise for a primitive complex $`b`$th root $`\zeta`$ the algebraic integer $`R=\mathrm{Res}_T(F(T),G(\zeta T))`$ is nonzero by the preceding section. The root product bounds each conjugate of $`R`$ by $`4^{(m-1)(n-1)}`$ since $`|\zeta|=1`$, the host roots have modulus less than two, and the leading coefficients have modulus one.

Only primes $`p\equiv1\bmod b`$ can contribute. They split completely in $`\mathbb Q(\zeta)`$. Each residue $`z`$ of exact order $`b`$ specifies a separate prime ideal. At that ideal every common root $`x`$ of $`F(T),G(zT)`$ contributes one to the lower bound for the valuation of $`R`$. Indeed evaluations at distinct roots are linearly independent functionals annihilating the image of the Sylvester matrix over the residue field. Lifting the resulting rank deficiency to the discrete valuation ring bounds the determinant valuation. Taking the absolute norm therefore charges $`\ln p`$ for each ordered pair $`(x,zx)`$. [Sylvester determinant count for marked collisions](weighted-binary-collisions-at-two-rationally-related-multipliers.md#a-finite-prime-root-inequality)

For a probability factor in (3), sample two fair independent words and ignore identical strings before trimming; their event contributes zero to $`E_m`$. The word pairs for the two host polynomials are independent. For an indicator factor take the union bound over the at most $`3^{m-1}`$ different normalized hosts of width $`m`$, and likewise for $`n`$. This proves (3); the order condition $`b\ge2`$ excludes diagonal marked pairs.

## Exceptional primes and short first returns

On a dyad the width $`n=\lceil\log_2p\rceil`$ takes at most two values. Apply (3) for each width and sum over the allowed $`2\le b\le2X`$ with weight $`1/b^2`$. Since $`\sum_{b\le2X}\varphi(b)/b^2\ll\ln X`$, the weighted sum of all excess products is $`O((\ln X)^2)`$. By Markov, outside $`O(X/\ln^3 X)`$ primes every such product satisfies $`E_n(x)E_n(y)\le b^2(\ln X)^5/X`$. Cauchy–Schwarz gives $`1/Y_n(x)\le E_n(x)+2^{-n}`$ and $`2^{-n}\le1/p`$. Multiplying these inequalities adds at most $`3/p`$ to the excess product and proves (1).

The weighted sum also controls each individual coset, simultaneously. Let $`H`$ be any subgroup of size $`B`$ and $`1\le Z\le p/2`$. Write $`S`$ for the number of marks with $`Y_n(x)\le Z`$ in a given coset of $`H`$, restricting to eligible marks if using the smaller prime-divisor threshold. Let $`D_0`$ be one plus the sum of $`\varphi(b)`$ over the inadmissible divisors $`b>1`$ of $`B`$. Then

```math
                 S\le D_0+O\!\left(\frac{BZ(\ln p)^{5/2}}{\sqrt p}\right).  \qquad (4)
```

In fact Markov bounded the whole weighted sum at this prime by $`(\ln X)^5/X`$. Each of the $`S`$ marks has at most $`D_0`$ neighbors of inadmissible order including itself. On the remaining ordered pairs both excesses are at least $`1/(2Z)`$ and $`b\le B`$. Thus $`S(S-D_0)\ll B^2 Z^2(\ln p)^5/p`$. Uniformly $`D_0\le n^{4+o(1)}`$, since every inadmissible order has $`\varphi(b)\le(n-1)^2`$ and $`\varphi(b)\ge b^{1-o(1)}`$ by its prime product. In particular every coset of every subgroup of size at most $`p^{1/2-\delta}`$ contains at most $`(\ln p)^{4+o(1)}`$ marks with $`Y_n(x)\le p^\delta`$, for fixed $`0<\delta<1/2`$. If all nontrivial divisors of $`B`$ are admissible, then $`D_0=1`$.

A different tradeoff gives polynomially few exceptional primes. At fixed $`0<\delta,\gamma<1`$ and $`0\le\tau<1`$, the number of admissible triples $`(p,x,y)`$ with $`p\le X`$, $`b\le p^\tau`$, $`Y_n(x)\le p^\delta`$ and $`Y_n(y)\le p^\gamma`$, is

```math
                       O_{\delta,\gamma,\tau}
                       (X^{\delta+\gamma+2\tau}\ln(2X)).            \qquad (5)
```

Indeed each triple on a large dyad contributes $`\gg X^{-\delta-\gamma}`$ to the sum in (3), and $`\sum_{b\le(2X)^\tau}\varphi(b)\ll X^{2\tau}`$. Summing the dyads proves (5). For a prescribed subgroup size $`B`$ on a dyad, summing over just its admissible divisor orders costs at most $`\sum_{b\mid B}\varphi(b)=B`$ in (3). In particular for every $`\epsilon>\delta+\gamma+2\tau`$, outside $`O_{\epsilon,\delta,\gamma,\tau}(X^\epsilon)`$ primes no such pair of slow marks occurs. For instance, choosing $`\delta=\gamma=\tau=\epsilon/8`$ for $`0<\epsilon<1`$ gives an exceptional count $`O_\epsilon(X^\epsilon)`$. This statement retains the original word width even for the slower of the two marks.

If $`x`$ already has a nontrivial collision at width $`s=o(\ln p)`$, the indicator version is stronger. Simultaneously for $`1\le s\le n`$ weight the $`(i,j)=(1,0)`$ bound by $`3^{1-s}/(s^2 b^2)`$ and sum over $`s,b`$. Its total on each dyad is $`O(\ln X\ln\ln(3X))`$. Outside $`O(X/\ln^3 X)`$ primes every admissible twist of such an $`x`$ therefore satisfies

```math
          Y_n(y)\gg \frac{p}{3^s s^2 b^2(\ln p)^5}.                   \qquad (6)
```

In particular every admissible $`b=p^{o(1)}`$ gives $`p^{1-o(1)}`$ original binary sums at $`y`$, with no assumption on the full-width support at $`x`$.

The constant one half in the eligible prime-divisor threshold has a characteristic-zero obstruction. For any prime $`\ell`$, fix $`\alpha^\ell=(1+\sqrt5)/2`$. Every twist $`\alpha\zeta_\ell^j`$ is a root of the signed polynomial $`T^{2\ell}-T^\ell-1`$ at width $`2\ell+1`$. Choosing split primes realizes the entire coset of collisions in the prime field. For each fixed $`\ell`$, all its marks have order above $`(\ln p)^2`$ outside a density-zero subset of those primes, by removing the divisors of the nonzero norms of the relevant powers minus one. This example fixes the width before choosing the prime; the incidence bounds above also apply when the width grows with the prime.
