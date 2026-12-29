# Which discriminants control the joint parity resultant?

At a degree-preserving square of an algebraic unit, the resultant bound for the coprime parity quotient can be evaluated in the field after squaring. Pulling a cofactor back to the original word increases its squared multiplicity count and its discriminant by exactly compensating amounts. This gives a bound in terms of two intrinsic discriminant deficits. It also gives a necessary condition for the coprime quotients at bounded effective strides to have a linear total log size when the source deficit is at most proportional to the width divided by the degree.

## The discriminant of a lifted polynomial

For a nonconstant monic integer polynomial $`B`$ with constant term $`\pm1`$, write $`m_z`$ for the multiplicity of a distinct complex root. Set

```math
 k(B)=\sum_z m_z^2,\qquad
 \Delta_w(B)=\prod_{z\ne v}|z-v|^{m_zm_v},\qquad
 \chi(B)=\ln k(B)-k(B)^{-1}\ln\Delta_w(B).
```

Pairs in the product are ordered. For squarefree $`B`$ this is its absolute polynomial discriminant, so $`\chi(B)=\ln(\deg B/|\mathrm{disc}(B)|^{1/\deg B})`$. For every positive integer $`m`$,

```math
 \begin{aligned}
 k(B(T^m))&=m k(B),
\\ \Delta_w(B(T^m))&=m^{m k(B)}\Delta_w(B)^m,
\\ \chi(B(T^m))&=\chi(B).
 \end{aligned} \tag{1}
```

Indeed the $`m`$ distinct roots above $`z`$ have multiplicity $`m_z`$ each. Their absolute discriminant before weighting is $`m^m |z|^{m-1}`$, by evaluating the derivative of $`T^m-z`$ on its roots. The absolute resultant between two different fibers is $`|z-v|^m`$. The remaining radial product is one. For each monic irreducible factor of $`B`$, the conjugates have equal multiplicity and the product of their moduli is one because its constant term is a unit. These statements prove (1), including repeated factors.

There is an exact angular identity behind the same cancellation. Fold a root to $`b(z)=z`$ for $`|z|\le1`$ and $`b(z)=1/\bar z`$ otherwise. Let $`p_l(B)=\sum_zm_z b(z)^l`$ and $`A_\rho(B)=\sum_{l\ge1}\rho^l|p_l(B)|^2/l`$ for $`0\lt \rho\lt 1`$. The $`m`$ folded lifts form the full fiber over $`b(z)`$. Thus $`p_l(B(T^m))=0`$ unless $`m\mid l`$, and $`p_{ma}(B(T^m))=m p_a(B)`$. In particular $`A_\rho(B(T^m))=m A_{\rho^m}(B)`$.

For $`P=\mathrm{minpol}(\alpha)`$, set $`F=\mathrm{minpol}(\alpha^m)`$ and $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^m)]`$. Each conjugate of $`\alpha^m`$ occurs $`e`$ times, so $`p_{ma}(P)=e p_a(F)`$. Consequently the signed real cross term for $`P,B(T^m)`$ is exactly $`e`$ times the cross term for $`F,B`$ with damping $`\rho^m`$. Here the cross term is $`-\sum_{l\ge1}\rho^l\mathrm{Re}(p_l(P)\overline{p_l(B(T^m))})/l`$. With monic inputs and the convention $`\mathrm{Res}(P,V)=\prod_{P(z)=0}V(z)`$, the same reduction gives the signed arithmetic identity below.

```math
 \mathrm{Res}(P,B(T^m))=\mathrm{Res}(F,B)^e. \tag{2}
```

## The intrinsic bound at a parity quotient

Let $`M=2dR`$ be the physical word width for a unit $`\alpha`$ of degree $`d`$. Write $`E`$ for its fair binary collision entropy, $`h=E/M`$ and $`L=\ln(2+1/h)`$. Use the coprime levels from the joint resultant bound, with bounded effective stride $`r_j=2^j/e_j\le s`$ and $`e_j=[\mathbb Q(\alpha):\mathbb Q(\alpha^{2^j})]`$. Assume logarithmic Mahler measure $`H(P)`$ is bounded and $`sh`$ is sufficiently small. Constants below may depend on these two fixed bounds, namely $`s`$ and the bound for $`H(P)`$. At a retained degree-preserving square put $`m=2^{j+1}`$, $`F=P_{j+1}=\mathrm{minpol}(\alpha^m)`$, $`\delta=d/e_j`$. Let $`U=U_j`$ be the common even–odd cofactor and $`K_j=Q_j/U(\bar y_j)Q_j`$ the quotient of the parity ring. If $`U=1`$ then $`|K_j|=1`$ and we omit that level. Write

```math
 \theta=\frac dM,\qquad \eta_j=\frac{e_j k(U)}{M},\qquad
 g_{j+1}=\ln\!\left(\frac{\delta}{|\mathrm{disc}(F)|^{1/\delta}}\right).
```

The full multiplicity estimate applied to the small-entropy host gives $`\eta_j\ll_s h/L`$. Also $`\theta\ll_s h/L`$ whenever there is a retained level, by the degree bound on the host containing $`P_j`$. With $`a^+=\max(a,0)`$, the following bound retains both intrinsic deficits. [Joint resultant and squared multiplicity estimates](a-joint-resultant-bound-for-several-parity-quotients.md)

```math
 \frac{2e_j\ln|K_j|}{M}
 \ll_s \theta+\eta_j+
 \sqrt{\big[\theta(1+g_{j+1}^+)+\eta_j\big]\,
              \big[\eta_j(1+\chi(U)^+)+\theta\big]}.                  \tag{3}
```

The quotient-size divisibility and (2) give $`2\ln|K_j|\le\ln|\mathrm{Res}(F,U)|`$ with no extra field-degree factor. Put $`v=\deg U`$, $`k=k(U)`$ and $`N=\max(2,\delta,v)`$. Use damping $`\sigma=\exp(-1/N)`$ in the joint paper's folded cross-term estimate, now in the variable after squaring. It gives the upper bound

```math
 vH(F)+\delta H(U)+\frac{\delta v}{2N}
       +\sqrt{A_\sigma(F)A_\sigma(U)}.
```

Here $`H(F)=2r_j H(P)`$ and $`H(U)\ll_s h`$. For either polynomial $`D=F,U`$ with degree $`b\le N`$ and $`k_D=k(D)\ge b`$, the weighted discriminant estimate gives
$`A_\sigma(D)\le k_D[\ln(4N)-\ln\Delta_w(D)/k_D+2H(D)]`$.
Indeed $`(1-e^{-1/N})^{-1}\le 2N`$ and $`b^2/(2N)\le k_D/2`$. Since $`\delta\ln^+(N/\delta)\le 2+k`$ and $`k\ln^+(N/k)\le2+\delta`$, we obtain the two bounds
$`A_\sigma(F)\ll_s\delta(1+g_{j+1}^+)+k`$ and $`A_\sigma(U)\ll_s k(1+\chi(U)^+)+\delta`$.
The radial and smoothing terms are $`O_s(v+\delta)`$. Multiplying by $`e_j/M`$ proves (3). The exact order-index identity gives $`g_{j+1}=g_j-2\ln|Q_j|/\delta`$ at this square and $`g_{j+1}=g_j`$ at a degree drop. Thus the full common-lattice index already reduces the native deficit entering (3). [Discriminants at degree preservation and degree drop](how-much-entropy-the-complete-parity-rings-can-supply.md)

## Which arithmetic terms remain

Along a sequence with $`h\to0`$ and $`g_0^+=O(R)`$, the first bracket of (3) is bounded uniformly since $`g_{j+1}\le g_0`$. There are at most $`1+\lfloor\log_2 s\rfloor`$ charged levels. If their total $`\sum_j e_j\ln|K_j|`$ is at least a fixed positive multiple of $`M`$ along a subsequence, there must be a retained level on that subsequence with
$`\eta_j\chi(U_j)^+\gg1`$, in particular $`\chi(U_j)\gg_s L/h`$. The constants also depend on the positive multiple and on the bound for $`g_0^+/R`$. Conversely, the coprime total is $`o(M)`$ when all these normalized cofactor deficits tend to zero under the same source hypothesis. With unrestricted $`g_0`$, (3) still gives the product criterion displayed there.

For an explicit factorization of the remaining deficit, write $`U=\prod_i F_i^{a_i}`$ with distinct monic irreducibles of degrees $`d_i`$. Put $`\omega_i=a_i^2d_i/k(U)`$, where $`\sum_i\omega_i=1`$. Factoring the weighted discriminant into absolute discriminants and pairwise resultants gives exactly

```math
 \begin{aligned}
 \chi(U)={}&\sum_i\omega_i\chi(F_i)
     -\sum_i\omega_i\ln\omega_i+2\sum_i\omega_i\ln a_i
\\ &-\frac{2}{k(U)}\sum_{i\lt j}a_i a_j\ln|\mathrm{Res}(F_i,F_j)|.
 \end{aligned}                                                        \tag{4}
```

This includes the internal discriminants of both torsion and nontorsion factors, together with every cross resultant, even if several resultants use the same rational prime. For squarefree $`U`$ the multiplicity logarithms vanish, while the discriminants, degree weights and cross resultants remain. The fair-word multiplicity bound controls $`\eta_j`$. A uniform bound of the required strength for $`\eta_j\chi(U_j)^+`$ on the actual cofactors is open. These estimates concern the sizes of the coprime parity quotients. The conditional native collision loss after common-lattice membership is a separate term.
