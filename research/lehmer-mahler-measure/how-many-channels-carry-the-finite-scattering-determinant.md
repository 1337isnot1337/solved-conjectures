# How many channels carry the finite scattering determinant?

Let $`P`$ be a squarefree monic integer unit polynomial, with degree $`d`$, roots $`\alpha_i`$, and $`H=\ln M(P)`$. Put $`b_i=\alpha_i`$ for $`|\alpha_i|\le1`$ and $`b_i=1/\overline{\alpha_i}`$ otherwise. For $`0\lt\rho\lt1`$ set $`a_i=\rho b_i`$, $`f(z)=\prod_i(1-\overline{a_i}z)`$, $`s=\overline f/f`$ on the circle, $`H_s=(\widehat s(u+v+1))_{u,v\ge0}`$, and $`W=H_sH_s^*`$. Put $`W_k=Q_kWQ_k`$, where $`Q_k`$ retains coordinates of index at least $`k`$. For $`\Delta(t)=N_W(t)-N_{W_k}(t)`$, counting eigenvalues strictly above $`t`$, the Borodin–Okounkov–Geronimo–Case identity gives $`I=\int_0^1\Delta(t)\,dt/(1-t)=\ln\det(I-W_k)-\ln\det(I-W)`$. At $`\rho=e^{-1/d}`$, $`k=d`$, this lies between $`\ln D_d(P)-2dH-d`$ and $`\ln D_d(P)-2dH`$, where $`D_d`$ is the Gram determinant of the first $`d`$ coefficient shifts. [Finite scattering identity, (11)–(12)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#retaining-the-spectral-cancellation).

## Two exact weights on the same spectral shift

In the Hardy space of square-summable Taylor coefficients let $`S`$ be the unilateral shift and set $`B(z)=\prod_i(z-a_i)/(1-\overline{a_i}z)`$, $`K=H^2\ominus BH^2`$, $`A=S^*|_K`$. Write $`J`$ for the isometric inclusion. Multiplication by $`B`$ is an isometry and $`S(BH^2)\subset BH^2`$, hence $`S^*K\subset K`$. Splitting the Fourier convolution for $`|B|^2=1`$ into nonnegative and negative input indices gives $`H_BH_B^*=I-T_BT_B^*=JJ^*`$, where $`T_B`$ is the Toeplitz operator. On the circle $`s=z^{-d}B`$, so $`H_s=(S^*)^dH_B`$. Identifying the tail with the full Hardy space gives

```math
 W=JA^d(A^*)^dJ^*,\qquad (S^*)^kW_k S^k=JA^{d+k}(A^*)^{d+k}J^*.     \tag{1}
```

The space $`K`$ consists of $`v=p/f`$ with $`\deg p\lt d`$. Multiplying by $`\overline B`$ gives $`p(z)/\prod_i(z-a_i)`$ with only strictly negative Fourier modes by Laurent expansion at infinity. This proves inclusion. For equality, $`K`$ has dimension $`d`$ because a simple Blaschke factor maps the Hardy space onto the codimension-one subspace vanishing at its zero, and $`K_{UV}=K_U\oplus U K_V`$ for inner factors. The first $`d`$ samples in this recurrence space can be prescribed freely since $`f(0)=1`$. In sample coordinates $`A`$ acts by left shift, with characteristic polynomial $`z^df(1/z)=\prod_i(z-\overline{a_i})`$. It is invertible even at repeated folded nodes. Both lists in (1) have exactly $`d`$ positive eigenvalues, strictly below one since no nonzero member of $`K`$ has its first $`d`$ samples zero.

Write $`\lambda_i,\mu_i`$ for the two lists in decreasing order. Compression interlacing gives $`\lambda_i\ge\mu_i>0`$. Integrating the intervals from $`\mu_i`$ to $`\lambda_i`$ gives

```math
 \begin{aligned}
 \int_0^1\Delta(t)\,\frac{dt}{t}
  &=\sum_i\ln(\lambda_i/\mu_i)=-2k\ln|\det A|=2k(2H-d\ln\rho),
 \\ \int_0^1\Delta(t)\,\frac{dt}{1-t}
  &=\sum_i l_i,\qquad l_i=\ln[(1-\mu_i)/(1-\lambda_i)]\ge0 .
 \end{aligned}                                                       \tag{2}
```

Here $`\sum_i|\ln|\alpha_i||=2H`$ since $`|P(0)|=1`$. At $`\rho=e^{-1/d}`$, $`k=d`$ the first integral is $`2d(1+2H)`$. Its weight controls shifts close to zero. The ratio of the second weight to the first is $`t/(1-t)`$, unbounded at one. If $`A`$ were normal, each deficiency ratio would be at most $`(d+k)/d`$ since $`(1-u^{d+k})/(1-u^d)\le(d+k)/d`$ for $`0\le u\lt1`$. In particular $`I\le d\ln(1+k/d)`$ in the normal case.

## A single channel cannot carry the whole lower bound

At $`\rho=e^{-1/d}`$ put $`L=-\ln(1-\rho)`$, $`U=dL+2(d-1)H+(d-1)/2`$. For $`p_j=\sum_i b_i^j`$ we have $`\sum_{j\ge1}\rho^j|p_j|^2/j\le U`$. The series equals $`-\sum_{i,l}\ln|1-\rho b_i\overline{b_l}|`$. Each diagonal costs at most $`L`$. Off the diagonal use $`|1-\rho w|\ge\sqrt\rho|1-w|`$ for $`|w|\le1`$, and $`|1-b_i\overline{b_l}|\ge|\alpha_i-\alpha_l|/[\max(1,|\alpha_i|)\max(1,|\alpha_l|)]`$. Multiplying over ordered pairs pays the remaining two terms of $`U`$ since $`|\mathrm{disc}(P)|\ge1`$. Cauchy–Schwarz on the logarithm series for $`f`$ yields $`\sup_{|z|=1}|\ln|f(z)||\le\sqrt{LU}`$. [Folded discriminant estimate](what-matching-to-a-finite-grid-controls-in-the-scattering-determinant.md).

The Toeplitz product $`T(s)=T(\overline f)T(1/f)`$ has an inverse of norm at most $`\|f\|_\infty\|1/f\|_\infty\le\exp(2\sqrt{LU})`$. Since $`I-W=T(s)T(s)^*`$, this gives

```math
 0\le l_i\le-\ln(1-\lambda_i)\le C_d,\qquad C_d=4\sqrt{LU}.          \tag{3}
```

In particular $`C_d\ll_B\sqrt d\ln(2d)`$ if $`H\le B`$. For any $`k\ge1`$ and $`v>0`$ summation gives

```math
 \#\{i:l_i\ge v\}\ge(I-dv)_+/C_d.                                   \tag{4}
```

Each counted pair has $`\lambda_i\ge1-e^{-v}`$ and $`1-\mu_i\ge e^v(1-\lambda_i)`$. The latter retains the cancellation from the finite section. The pairing uses ordered singular values, which need not share eigenvectors.

Let $`E_m w`$ give the first $`m`$ Taylor coefficients of $`w\in K`$, and put $`T=E_d A^d E_d^{-1}`$. This maps the first $`d`$ samples to the next $`d`$. Since $`E_m^*E_m=I-(A^*)^m A^m`$, (1) gives $`I=\ln\det(E_{2d}^*E_{2d})-\ln\det(E_d^*E_d)=\ln\det(I+T^*T)`$ at $`k=d`$. The last equality uses $`E_{2d}w=(E_dw,TE_dw)`$. By (3), $`E_d^*E_d\succeq e^{-C_d}I`$, whereas $`E_{2d}^*E_{2d}\preceq I`$. Thus each $`\ln(1+\sigma_i(T)^2)`$ lies in $`[0,C_d]`$, and their sum is $`I`$. There is a subspace of dimension at least $`(I-dv)_+/C_d`$ on which every sequence satisfies

```math
 \sum_{j=d}^{2d-1}|w_j|^2\ge(e^v-1)\sum_{j=0}^{d-1}|w_j|^2.            \tag{5}
```

The subspace admits a basis orthonormal in the Euclidean norm of the initial $`d`$ samples. A second subspace, of dimension at least $`(I-d\ln2-dv)_+/C_d`$, has second-block energy at most $`e^{-v}`$ times first-block energy. To see this put $`y_i=\ln\sigma_i(T)`$, $`D=-\ln|\det A^d|`$. Then $`\sum_i y_i^-=D+\sum_i y_i^+`$, while $`I\le d\ln2+2\sum_i y_i^+`$. Let $`r`$ count $`y_i\le-v/2`$. As $`A^d`$ contracts, every exterior power of $`A^{-d}`$ has norm at most $`e^D`$. Using $`T^{-1}=E_dA^{-d}E_d^{-1}`$, $`\|E_d\|\le1`$ and $`\|E_d^{-1}\|\le e^{C_d/2}`$, the sum of $`-y_i`$ over the counted indices is at most $`D+rC_d/2`$. The remaining negative parts sum to at most $`dv/2`$. Combining the bounds gives the stated dimension, and the corresponding right singular subspace supplies the energy estimate. Both statements concern the damped, folded recurrence.

## Consequence for an arithmetic near-counterexample

Suppose power-stable nontorsion units have log measures $`H_0\to0`$ and respective degrees $`d`$. Fix $`h>0`$. For each source take $`2^s\asymp1/[H_0\ln(1/H_0)]`$ and $`a=\lceil h/(2^{s-1}H_0)\rceil`$. The minimal polynomial $`P`$ of its power $`a2^{s-1}`$ has the same degree and $`H\to h`$. The Sylvester estimate for consecutive dyadic powers and the even-column embedding give $`\ln D_d(P)\ge sd\ln(2)/2`$. Thus $`I/d\ge(1/2-o(1))\ln(1/H_0)`$. For fixed $`0\lt\kappa\lt1/2`$ and sufficiently small $`H_0`$, the channel count (4) and each of the expanding and contracting dimensions following it are at least

```math
 c_{\kappa,h}\frac{\sqrt d\ln(1/H_0)}{\ln(2d)}                          \tag{6}
```

at $`v=\kappa\ln(1/H_0)`$. This tends to infinity, as bounded-degree Northcott forces $`d\to\infty`$. Every selected pair in (4) changes its deficiency by a factor at least $`H_0^{-\kappa}`$. Every sequence of the expanding subspace gains an energy factor at least $`H_0^{-\kappa}-1`$ in its next sample block. An arbitrary sequence of nontorsion units tending to measure one has a power-stable normalization of the same log measure by the norm to the stable power field. [Power congruences and normalization, (3)–(4)](how-binary-occupancy-in-one-interval-controls-mahler-measure.md#congruences-between-powers-and-their-binary-zonotopes).

For a Salem source, let $`\zeta_i`$ range over the $`d-2`$ neutral conjugates of the selected power. The damped packets $`w_j=\rho^j z_j`$, $`z_j=\sum_i c_i\zeta_i^j`$, form a codimension-two subspace of $`K`$ in sample coordinates. Indeed the neutral roots are distinct and closed under conjugation, while the two real roots fold to one repeated root. Intersecting with (5) loses at most two dimensions. Undoing the damping multiplies the second-to-first energy ratio by at least $`\rho^{-2}`$, by comparing the boundary indices $`d`$ and $`d-1`$. Thus on a subspace of dimension at least (6) minus two, the undamped neutral sums gain a factor at least $`G=H_0^{-\kappa}-1`$. For all sufficiently small $`H_0`$ this exceeds one. The two positive definite block forms on the neutral coefficient space have reciprocal generalized eigenvalues with multiplicity: the antilinear involution $`z_j\mapsto\overline{z_{2d-1-j}}`$ preserves each frequency $`\zeta_i`$ and swaps the two forms. Their positive definiteness follows from the Vandermonde matrix on the first $`d-2`$ positions of either block. Reversal therefore supplies a contracting subspace of the same dimension with energy ratio at most $`1/G`$. These directions use only the actual neutral conjugates. Excluding them at the selected powers remains an open estimate.

Cohen–Dyatlov’s Theorem 1.4 assumes two Ahlfors–David regular sets on the stated scale interval and a phase with $`\partial_x\partial_y\ln|\partial_x\partial_y\Theta|\ne0`$. This vanishes for $`\Theta=-xy`$. Badalucco–Franchi’s finite theorem assumes porosity of both cutoffs in the digit tree of $`\mathbb Z/p^n\mathbb Z`$, with constants depending on $`p`$ and the porosity parameter. The original prime field has $`n=1`$ with $`p`$ varying. Jin–Zhang–Zhang use iterated two-dimensional alphabets with conditions on their rows and columns. The operator $`E_d`$ observes consecutive times. Applying these uncertainty estimates would require additional hypotheses on the cutoffs and phase. [Cohen–Dyatlov, (1.9) and Theorem 1.4](https://arxiv.org/pdf/2609.30261) · [Badalucco–Franchi, Theorem 1.4](https://arxiv.org/pdf/2607.11534) · [Jin–Zhang–Zhang, Theorem 1.2](https://arxiv.org/pdf/2606.23160).
