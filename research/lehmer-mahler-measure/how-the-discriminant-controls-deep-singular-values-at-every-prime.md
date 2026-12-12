# How the discriminant controls deep singular values at every prime

Put $`Q=\ln p`$, $`n=\lceil\log_2p\rceil`$, and suppose $`x\in\mathbb F_p^\times`$ has order greater than $`\sqrt p`$. Let $`b_j(x)`$ be the maximum number of sites in the first $`j`$ powers with distinct binary subset sums. For the difference walk $`D`$ induced by $`a\mapsto xa+\xi-\xi'`$ with independent fair bits, let $`N_x(t)`$ count the singular values of $`(3/4)I-D`$ at most $`t`$, with multiplicity. Define the discriminant deficit of a monic irreducible polynomial $`P`$ of degree $`d`$ by

```math
             \Delta(P)=d\ln d-\ln|\mathrm{disc}\,P|.
```

At every sufficiently large prime with $`b_n(x)\le\delta Q`$, the rank inverse supplies a marked polynomial $`P(x)=0\bmod p`$ of a nontorsion unit $`\alpha`$ with $`d\le C b_n(x)`$ and $`H=\ln M(P)\le C b_n(x)/Q`$, for absolute constants and sufficiently small fixed $`\delta>0`$. Suppose one such source satisfies $`\Delta(P)\le A d`$ for fixed $`A\ge0`$. Take the first power of two $`k`$ for which $`\ln M(\alpha^k)\ge1/4`$, and put $`d_k=[\mathbb Q(\alpha^k):\mathbb Q]`$. Then

```math
 \begin{aligned}
 k&\le d/(2H), \qquad N_x(p^{-k})\le p\exp[-c_AQ/\sqrt{\ln(2Q)}],
 \\ d_k\ln(2d_k)\le LQ
 &\quad\Longrightarrow\quad N_x(p^{-k})\le p^{1-c_{A,L}} .
 \end{aligned} \tag{1}
```

There are no exceptional primes. If squaring preserves the field through this stride, then $`k\le1/(2H)`$. This includes Salem numbers, since their unique conjugate outside the unit disk precludes any multiplicity after powering. The second estimate permits any fixed $`L`$. The first also applies when $`d_k\ln(2d_k)/Q\to\infty`$. A near-full count at this cutoff forces a second source whose deficit divided by $`Q`$ tends to infinity, as quantified in (5). [All-prime rank inverse](how-many-algebraic-sources-can-explain-a-small-dissociated-rank.md) · [Cutoff from a dissociated sublist, (2)](how-deep-a-singular-value-cutoff-forces-a-power-saving.md#a-witness-tested-beyond-the-original-binary-width)

## A common residue root and two discriminants

Let $`P_1,P_2`$ be distinct monic irreducible integer polynomials with nonzero constant terms, degrees $`d_1,d_2`$, and log measures $`H_1,H_2`$. For any real $`s\ge1`$ put

```math
 L_i(s)=2(d_i-1)H_i-\ln|\mathrm{disc}\,P_i|
       +d_i\ln\!\frac1{1-e^{-1/s}}+\frac{d_i(d_i-1)}{2s}.
```

If the polynomials share a root modulo $`p`$, then

```math
 Q\le d_1H_2+d_2H_1+\frac{d_1d_2}{2s}+\sqrt{L_1(s)L_2(s)} .       \tag{2}
```

Reflect each root $`a`$ of modulus above one to $`1/\bar a`$ and keep the other roots in place. Denote the resulting point by $`w_a`$ and put $`U_{i,j}=\sum_{P_i(a)=0}w_a^j`$. For each pair $`a,b`$ one has $`|a-b|\le\max(1,|a|)\max(1,|b|)|1-w_a\overline{w_b}|`$. Also $`|1-\rho v|\ge\sqrt{\rho}\,|1-v|`$ on the closed unit disk for $`0<\rho<1`$. Multiply over the ordered pairs of distinct roots of one polynomial and retain its discriminant. Expanding the logarithm with $`\rho=e^{-1/s}`$ and adding the diagonal terms gives

```math
              \sum_{j\ge1}\frac{\rho^j}{j}|U_{i,j}|^2\le L_i(s).
```

For pairs with one root in each polynomial the same inequalities bound the log of the nonzero absolute resultant by $`d_1H_2+d_2H_1+d_1d_2/(2s)`$ minus the real part of $`\sum_{j\ge1}\rho^j U_{1,j}\overline{U_{2,j}}/j`$. Cauchy–Schwarz bounds this contribution in either direction. The resultant is an integer divisible by $`p`$, proving (2) even at ramified primes.

In particular, if $`d_1=d`$, $`d_2=D`$, $`H_1,H_2\le1`$ and $`\Delta(P_1)\le A d`$, take $`s=d`$. The first energy is $`O_A(d)`$ and the integer discriminant of the second polynomial gives $`L_2(d)\ll D\ln(2d)+D^2/d`$. Thus

```math
             Q\le d H_2+C_A\big[D+\sqrt{dD\ln(2d)}\big].             \tag{3}
```

This estimate allows one discriminant to be entirely unknown.

## Following the source through squaring

Decrease $`\delta`$ so that $`H<1/4`$. In a degree-preserving squaring the inclusion $`\mathbb Z[\alpha^2]\subseteq\mathbb Z[\alpha]`$ multiplies the discriminant by the square of the index. In a degree-halving squaring the original polynomial is $`R(T^2)`$, where $`R`$ is the new minimal polynomial. Taking the product of the derivatives $`2a R'(a^2)`$ over the original roots gives $`|\mathrm{disc}\,P|=2^d|\mathrm{disc}\,R|^2`$, since $`\alpha`$ is a unit. These are the only possibilities. Thus the deficit per degree never increases. The log measure doubles in a degree-preserving step and stays fixed when the degree halves. Only finitely many halvings are possible. At the stopping stride the minimal polynomial $`P_k`$ therefore satisfies

```math
       1/4\le H_k=\ln M(P_k)\lt1/2,\qquad
       kH=(d/d_k)H_k,\qquad \Delta(P_k)\le A d_k .
```

A marked reduction of $`\alpha`$ gives the root $`y=x^k`$ of $`P_k`$ at the same prime. Dobrowolski's bound at $`d=O(Q)`$ gives $`1/H\ll(\ln(2Q))^3`$, so $`k=O(Q\ln^3(2Q))`$ and the order of $`y`$ still exceeds $`(\log_2p)^2`$ for large primes. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401)

Put $`m=k(n-1)+1`$ and $`b=b_m(x)`$. Both $`b_n(x)`$ and $`b_n(y)`$ are at most $`b`$. If $`b`$ exceeds a sufficiently small absolute multiple of $`Q`$, it already supplies the full power saving in (1). Otherwise apply the all-prime rank inverse to $`y`$. It supplies a marked polynomial $`R`$ of degree $`D\ll b`$ and log measure $`H_R\ll b/Q<1/8`$. The strict gap from $`H_k`$ gives $`R\ne P_k`$. Apply (3) to this pair at $`y`$. Since $`d_k\le d\ll b\le Q/\ln2`$, this gives

```math
                    Q\ll_A b+\sqrt{d_k b\ln(2d_k)}.                   \tag{4}
```

In particular $`b\gg_A Q/\sqrt{\ln(2Q)}`$. Under $`d_k\ln(2d_k)\le LQ`$ one has $`b\gg_{A,L}Q`$. For $`g=\ln(4/3)`$ one has $`gm+\ln12\le kQ`$ at large primes, because $`g<\ln2`$. The finite cutoff bound gives $`N_x(p^{-k})\le2mp\exp(-b/144)`$. Here $`\ln(2m)=O(\ln(2Q))`$, proving (1).

Finally suppose along such a sequence that $`N_x(p^{-k})=p^{1-o(1)}`$. The same cutoff bound forces $`b=o(Q)`$. To see the necessary size of the second deficit, take $`s=\max(d_k,D)`$ in (2). For either polynomial of degree $`t\le s`$ its energy bound is at most $`\Delta+t\ln(s/t)+O(t)`$. The two degree–measure terms and the smoothing term in (2) are $`o(Q)`$, since $`s=o(Q)`$. Thus the second label must satisfy

```math
             \Delta(R)\gg_A
             \frac{Q^2}{d_k(1+\ln(s/d_k))}.                          \tag{5}
```

Indeed the first energy is $`O_A(d_k(1+\ln(s/d_k)))`$ and the second is at most $`\Delta(R)+O(s)`$. Since $`d_k(1+\ln(s/d_k))\le s=o(Q)`$, the lower bound dominates $`Q`$ and absorbs the $`O(s)`$ error. This conclusion concerns the polynomial actually marked at the powered multiplier, even when both degrees exceed the range where a norm bound on every binary word would lift the full word partition.
