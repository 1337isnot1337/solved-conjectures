# Counting polynomials of small log Mahler measure

Let $`N(d,H)`$ count positive-leading integer polynomials of degree at most $`d`$ and log Mahler measure at most $`H`$. Uniformly for $`0\lt H\le1`$ and $`d\ge3`$,

```math
 \ln N(d,H)\ll
     H\ln(e/H)\frac{d}{\ln d}+d^{11/16}\sqrt{\ln(2d)}.                 \tag{1}
```

Multiplicities are unrestricted and the implied constant is absolute. In particular the coefficient of $`d/\ln d`$ tends to zero with $`H`$ in the limit with $`H`$ fixed first.

The paper by Dubickas and Konyagin gives an exponential-in-degree upper bound for fixed positive log-measure caps. The proof here uses discriminant energy and Newton identities to obtain the subexponential expression (1). [Dubickas and Konyagin, 1998, p. 327](https://matwbn.icm.edu.pl/ksiazki/aa/aa86/aa8643.pdf#page=3)

## Keep the height in the count of exterior roots

For a polynomial with leading coefficient $`a`$ and roots $`\alpha`$, its measure is $`M(P)=|a|\prod_\alpha\max(1,|\alpha|)`$. First fix one degree and one leading coefficient, and assume the polynomial is squarefree. Use the filter estimate and angular sampling with the single cap $`M=e`$, so that every analytic and rounding constant is absolute. For sufficiently large exact degree $`d`$, put $`T=\lfloor(\ln d)/16\rfloor`$, $`D=d/T`$, and choose the integer $`L`$ uniformly from $`T,\ldots,2T-1`$. For a root $`\alpha`$ above the folding radius $`e^{L/d}`$ put $`\Delta=d\ln|\alpha|-L`$. Group the roots in the dyadic intervals of widths comparable to $`2^{-i}T`$ down to width one, including a terminal interval reaching zero. For a nonterminal group with upper endpoint $`t_i=2^{-i}T`$, take angular step $`t_i/d`$ in the sampling estimate. Its kernel-width hypothesis holds since $`1-e^{-(1+\Delta)/d}\gg t_i/d`$. In the terminal interval $`1\le t_i\lt2`$ the same bound follows from the sampling radius $`e^{-1/d}`$. Use angular step $`T/d`$ and a far group for $`\Delta>T`$. The total sum of positive log moduli is at most $`H`$. Only $`HD`$ roots can ever enter these groups. Any such root enters the group of index $`i`$ for $`O(2^{-i}T)`$ integer choices of $`L`$. With $`r_i`$ the group population and $`J_i`$ the number of its base angular intervals, this gives

```math
     \mathbb E r_i\ll HD\,2^{-i},\qquad J_i\ll D\,2^i,
     \qquad r_{\mathrm{far}}\le HD,\qquad J_{\mathrm{far}}\ll D .
```

For each fixed tuple of group sizes the logarithm of the number of joint records is bounded by the sum of the bounds for its individual groups. At angular tolerance $`\eta_i=\eta_*/(i+1)^2`$ the logarithmic classification cost for population $`r`$ is

```math
            O\big(x\ln(2+J_i/x)+x\ln(2+1/\eta_i)\big),
                  \qquad x=r/\eta_i .
```

Here $`\eta_*`$ is the absolute constant from the proof with cap $`e`$. The first term is increasing and concave in $`x`$. Substituting $`x_*=C HD\,2^{-i}(i+1)^2`$ after Jensen's inequality gives expected cost

```math
           O\big(HD\,2^{-i}(i+1)^2[i+1+\ln(1/H)]\big).
```

Choose $`\eta_*`$ so small that $`e^2\eta_*(1+\sum_{i\ge0}(i+1)^{-2})\le\epsilon(e)`$. Telescoping the group products then gives the powered-filter precision, since each partial product is bounded by the product of its exterior moduli, at most $`e`$. The far group, with tolerance $`\eta_*`$, costs $`O(HD\ln(e/H))`$. Consequently some $`L`$ gives total logarithmic cost $`O(HD\ln(e/H))`$. Recording $`L`$ and the group sizes costs $`O((\ln d)^2)`$, and the powered trace encoding costs $`O(d^{11/16}\sqrt{\ln(2d)})`$ with the fixed cap $`e`$. Both estimates are independent of $`H`$. Sum over the two possible leading coefficients and over degrees up to $`d`$, absorbing the cost in the last term of (1). Enlarging the absolute constant covers small $`d`$. [Adaptive classification and powered trace encoding](the-filter-and-angular-encoding-for-the-mahler-census.md)

## Allowing repeated factors

For arbitrary multiplicities write $`P=c\prod_{j\ge1}Q_j^j`$, where $`c`$ is the positive content and each $`Q_j`$ is the squarefree product of all distinct primitive factors occurring exactly $`j`$ times, normalized to positive leading coefficient. Put $`e_j=\deg Q_j`$. There are at most two possible contents and $`\sum_j j e_j\le d`$.

The degree vectors have logarithmic cost $`O(\sqrt d)`$ by the ordinary partition bound. For fixed degrees each nonconstant $`Q_j`$ has log measure at most $`H`$, and the squarefree estimate counts its possibilities.

Put $`\gamma=11/16`$. The sum of the residual terms fits the one in (1), since Hölder gives

```math
       \sum_j e_j^\gamma
        \le d^\gamma
        \left(\sum_{j\ge1} j^{-\gamma/(1-\gamma)}\right)^{1-\gamma}
        \ll d^\gamma .
```

For $`e_j\ge d^{1/4}`$, the sum of $`e_j/\ln(2e_j)`$ is at most $`4d/\ln d`$. The degrees below this threshold sum to $`O(d^{5/8})`$: for $`j\le d^{3/8}`$ use $`e_j\lt d^{1/4}`$, and for larger $`j`$ use $`\sum j e_j\le d`$. Since $`H\ln(e/H)\le1`$, the latter cost is absorbed by the residual. Bounded positive degrees obey the same estimates by enlarging their absolute constant. This proves (1) for all polynomials. For each fixed $`\varepsilon>0`$, the residual in (1) can also be replaced by $`O_\varepsilon(d^{1/2+\varepsilon})`$, allowing the leading implied constant to depend on $`\varepsilon`$. It suffices to take $`0\lt\varepsilon\lt1/4`$. Take $`T=\lfloor c_\varepsilon\ln d\rfloor`$ with $`c_\varepsilon`$ sufficiently small, and decrease the coefficient of $`\ln d`$ in the powering exponent so that the factor $`e^{2T} C_e^s\sqrt{\ln(2d)}`$ is $`O_\varepsilon(d^{\varepsilon/2})`$. A smaller fixed grid precision still yields Newton injectivity. In the multiplicity argument use $`\gamma=1/2+\varepsilon/2`$. For its leading term split at $`e_j=d^b`$, with $`0\lt b\lt 2\gamma-1`$. The smaller degrees sum to $`O(d^{(1+b)/2})`$ by splitting at $`j=d^{(1-b)/2}`$.

## Consequence for the number of slow multipliers

Fix $`C>0`$, put $`n=\lfloor C\ln p\rfloor`$, and form the sum of independent fair bits times the successive powers of a multiplier, starting with one. Let $`N_p(C,\delta)`$ count multipliers of order at least $`(\log_2p)^2`$ whose largest fair binary atom at width $`n`$ is at least $`p^{-\delta}`$. Write $`F(v)=v^{3/2}/\sqrt{\ln v}`$ for $`v\ge3`$. For sufficiently small fixed $`\delta>0`$, at every sufficiently large prime the available lift at $`N=\lceil C\ln p\rceil`$ gives a nontorsion algebraic unit whose minimal polynomial vanishes at the multiplier modulo $`p`$. Its degree satisfies $`d_0\ll \delta\ln p`$, its log Mahler measure satisfies $`H\ll_C\delta`$ and its negative log largest atom is at most $`O_C(\delta\ln p)`$. Indeed one extra bit reduces the peak by at most two, and the inverse with exponent $`2\delta`$ loses $`NE((\ln2)/(16\delta))=o_C(\delta\ln p)`$ in the native peak as $`\delta\downarrow0`$ after the prime limit. Its bound using $`I(H)`$ gives the stated height. The native all-unit estimate for that peak exponent is at least $`c d_0 F(\ln(N/d_0))`$ once $`N/d_0`$ is sufficiently large. Consequently

```math
       d_0\ll_C \frac{\delta\ln p}{F(\ln(1/\delta))}.
```

[Every-prime lifting and the height bound](lifting-a-large-prime-field-binary-atom.md) · [All-unit lower bound for the native peak](logarithmic-width-and-the-largest-binary-atom-of-an-algebraic-unit.md)

The lifting proof also applies at order at least $`\kappa n`$ for any fixed $`\kappa>0`$, with the small-rate range and constants depending on $`C,\kappa`$. Each possible minimal polynomial is squarefree and contributes at most $`d_0`$ roots. As the logarithm of this degree cutoff is asymptotic to $`\ln\ln p`$ at each fixed $`\delta>0`$, applying (1) at the displayed degree cutoff, with $`H=C'\delta`$, and taking $`p\to\infty`$ first gives

```math
 \limsup_{p\to\infty}
      \frac{\ln(1+N_p(C,\delta))\,\ln\ln p}{\ln p}
     \ll_C \frac{\delta^2\ln(1/\delta)}{F(\ln(1/\delta))}
     =\delta^2\sqrt{\frac{\ln\ln(1/\delta)}{\ln(1/\delta)}}.             \tag{2}
```

In particular, take sufficiently small fixed $`\eta>0`$. At every sufficiently large prime, each collection of at least $`\exp(\eta\ln p/\ln\ln p)`$ eligible multipliers contains one whose binary support has size at least

```math
       p^{\,c_C\sqrt{\eta}\,[\ln(1/\eta)/\ln\ln(1/\eta)]^{1/4}} .
```

Indeed take the exponent on the right as $`\delta`$ with $`c_C>0`$ sufficiently small. A support of size at most $`p^\delta`$ has a peak at least $`p^{-\delta}`$, and $`\ln(1/\delta)\sim\frac12\ln(1/\eta)`$ as $`\eta\downarrow0`$.

Breuillard and Varjú give a finite-field criterion for the uniform Mahler gap. The logarithmic counting target asks for a bound of order $`\ln p`$ at some fixed positive exponent, outside a density-zero set of primes. Estimate (2) permits more than this many exceptional multipliers. The uniform Mahler gap in [issue #359](https://github.com/1337isnot1337/solved-conjectures/issues/359) remains open. [Breuillard and Varjú, Theorem 4](https://arxiv.org/pdf/1810.13363#page=3)
