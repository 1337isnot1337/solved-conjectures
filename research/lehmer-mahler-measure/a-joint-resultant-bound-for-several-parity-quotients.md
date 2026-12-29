# A joint resultant bound for several parity quotients

Let $`\alpha`$ be an algebraic unit with monic minimal polynomial $`P`$ of degree $`d`$. Let $`E`$ be the collision entropy of one fair word on its first $`M`$ powers and write $`h=E/M`$. At a degree-preserving split of the dyadic telescope put $`\beta_j=\alpha^{2^j}`$, $`e_j=[\mathbb Q(\alpha):\mathbb Q(\beta_j)]`$, $`r_j=2^j/e_j`$, $`w_j=M/2^{j+1}`$ and $`P_j=\mathrm{minpol}(\beta_j)`$. Write $`Q_j`$ for the finite parity ring and $`\bar y_j`$ for the image of $`\beta_j^2`$ in that ring. The effective strides $`r_j`$ at the degree-preserving splits are distinct powers of two, even when intervening squares decrease the degree. [Dyadic splitting of the original word](dyadic-collision-losses-add-above-the-terminal-prediction-bound.md) · [The integral parity rings](how-much-entropy-the-complete-parity-rings-can-supply.md).

Fix $`s\ge1`$ with $`sh`$ sufficiently small. At each such split with $`r_j\le s`$, let $`C_j`$ be the monic unit multiple of $`P_j`$ supplied by the common-factor theorem. Write $`C_j(T)=C_{j,0}(T^2)+TC_{j,1}(T^2)`$ and $`U_j=\gcd(C_{j,0},C_{j,1})`$, taken monic. Keep any set $`\mathcal J`$ of these levels where $`(-1)^{\deg P_j}P_j(-T)\nmid C_j(T)`$. Define $`W(T)=\prod_{j\in\mathcal J}U_j(T^{2^{j+1}})`$, $`u=\deg W`$ and $`K_j=Q_j/U_j(\bar y_j)Q_j`$. The full product retains all factor multiplicities. Write $`H(B)=\ln M(B)`$ for logarithmic Mahler measure and $`m_2(B)=\sum_z\mathrm{mult}_B(z)^2`$ over distinct roots. Then $`P`$ and $`W`$ are coprime and

```math
\begin{gathered}
 2\sum_{j\in\mathcal J}e_j\ln|K_j|\le \ln|\mathrm{Res}(P,W)|,
\\ u\le m_2(W)\ll_s\frac{E}{\ln(2+1/h)},\qquad H(W)\ll_s h.
\end{gathered}                                                        \tag{1}
```

At each retained level the common-factor theorem gives $`|K_j|^2\mid |N_{\mathbb Q(\beta_j)/\mathbb Q}U_j(\beta_j^2)|`$ and the norm is nonzero. Taking the norm from $`\mathbb Q(\alpha)`$ raises that integer in absolute value to $`e_j`$. Multiplication over the retained levels gives the first bound in (1), including repeated rational prime divisors across different levels. [Common factors and the remaining quotient](which-part-of-a-parity-ring-can-hide-in-a-slow-binary-word.md).

For the multiplicity estimate the same construction gives a width $`t_j\ge2w_j=M/(e_jr_j)`$ with $`E_{t_j}(C_j)\ll E_{2w_j}(P_j)\le E/e_j`$ and $`H(C_j)\ll r_jh`$. For any monic integral unit polynomial $`C`$, if $`A=E_t(C)`$ and $`A/t`$ is sufficiently small, the fair-word multiplicity theorem gives $`m_2(C)\ll A/\ln(2+t/A)`$. Applying it here yields $`m_2(C_j)\ll E/[e_j\ln(2+1/(r_jh))]`$. Since $`U_j(T^2)\mid C_j(T)`$ and all roots are nonzero, substitution $`T\mapsto T^b`$ multiplies $`m_2`$ by $`b`$. Consequently $`m_2(U_j(T^{2^{j+1}}))\le2^j m_2(C_j)`$, and $`2^j=e_jr_j`$ cancels the field index. The multiplicity vectors add in the product. Cauchy–Schwarz costs at most $`|\mathcal J|\le1+\lfloor\log_2s\rfloor`$. Substitution by a monomial preserves Mahler measure and every monic integral factor has nonnegative logarithmic measure. Summing the bounds on $`H(C_j)`$ proves (1). [All root multiplicities on the original sites](how-every-root-multiplicity-affects-the-entropy-of-a-binary-word.md).

## Folded angular energy of both factors

For each root $`z`$ put $`b(z)=z`$ if $`|z|\le1`$, and $`b(z)=1/\overline z`$ otherwise. For $`0\lt\rho\lt1`$ set $`\mathcal A_\rho(B)=\sum_{a\ge1}\rho^a|\sum_{z:B(z)=0} b(z)^a|^2/a`$, counting multiplicities in the inner sum. For any coprime monic unit polynomials $`P,W`$ of degrees $`d,u`$,

```math
 \ln|\mathrm{Res}(P,W)|\le uH(P)+dH(W)+\tfrac12du\ln(1/\rho)
                      +\sqrt{\mathcal A_\rho(P)\mathcal A_\rho(W)}.     \tag{2}
```

For each pair of roots $`z,v`$, reflection in the circle gives $`|z-v|\le\max(1,|z|)\max(1,|v|)\,|1-b(z)\overline{b(v)}|`$. When both points lie in the disk one uses $`|z-v|\le|1-z\overline v|`$. Also $`|1-\rho a|\ge\sqrt{\rho}\,|1-a|`$ for $`|a|\le1`$. Multiply these inequalities over the two sets of roots, expand $`\ln|1-\rho a|`$ in its convergent power series and apply Cauchy–Schwarz to obtain (2).

For monic integral $`B`$ of degree $`b`$, write its distinct roots as $`z_i`$ with multiplicities $`m_i`$ and put $`\Delta_w(B)=\prod_{i\ne j}|z_i-z_j|^{m_i m_j}`$. This quantity is at least one. After factoring $`B`$ over the integers, each irreducible discriminant occurs in absolute value to the square of its multiplicity, and each distinct pair's resultant to twice the product of their multiplicities. For monic integral unit $`B`$ one has

```math
 \mathcal A_\rho(B)\le m_2(B)\ln\frac{1}{1-\rho}-\ln\Delta_w(B)
                +2bH(B)+\tfrac12[b^2-m_2(B)]\ln(1/\rho).                \tag{3}
```

The energy is the full ordered sum of $`-\ln|1-\rho b(z)\overline{b(v)}|`$. The terms with the same root are at most $`m_2(B)\ln[1/(1-\rho)]`$. On distinct roots the reflection and damping estimates give the remaining terms in (3). For squarefree $`B`$ one has $`m_2(B)=b`$, $`\Delta_w(B)=|\mathrm{disc}(B)|`$ and the radial term improves to $`2(b-1)H(B)`$.

Put $`L=\max(2,d,u)`$ and $`\rho=\exp(-1/L)`$. Along a native slow family $`d\ll E/\ln(2+1/h)`$ and $`H(P)\ll h`$ by the native rank and height estimates. Equations (1)–(3), even after discarding both discriminants, give $`\ln|\mathrm{Res}(P,W)|\ll_s E\ln(2L)/\ln(2+1/h)`$. In particular the retained quotients contribute $`o(M)`$ whenever $`h\ln(2L)=o(\ln(2+1/h))`$. The bound still permits an extensive contribution at faster-growing degrees. [Native rank and height estimates](which-part-of-a-parity-ring-can-hide-in-a-slow-binary-word.md#choosing-the-source-at-a-constant-cutoff).
