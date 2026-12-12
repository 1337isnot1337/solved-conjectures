# Comparing the native shift with the original finite cycle

Let $`a_0,\ldots,a_m`$ be successive power-basis columns of a monic integral unit polynomial $`D`$ of degree $`d`$, with unimodular shift $`M`$. Assume $`m>d`$. Write
```math
 A=[a_0\ \cdots\ a_{m-1}],\quad G=AA^*,\quad V=G^{-1/2}A,\quad
 v_j=G^{-1/2}a_j,\quad B=G^{-1/2}MG^{1/2}.
```
Then $`VV^*=I`$ and $`Bv_j=v_{j+1}`$. Suppose $`\|v_j\|^2\le\eta\le1/4`$ for $`0\le j\le m`$, including the first column beyond the word. At every sufficiently slow high-order mark of the original binary problem one can take $`\eta=Ch`$, where $`h`$ is fair collision entropy divided by $`m`$. For the extra column this follows from $`1+\|v_m\|^2=\det G_{m+1}/\det G_m`$ and the decreasing determinant ratios. If $`x`$ is a marked root modulo $`p`$, then $`B`$ preserves $`\Lambda=G^{-1/2}\mathbb Z^d`$ and its index-$`p`$ evaluation kernel $`\Gamma`$, acting as $`x`$ on $`\Lambda/\Gamma`$. [The all-site leverage bound](biased-packets-inside-the-support-of-one-original-binary-word.md#a-leverage-bound-for-every-site-of-the-geometric-word)

## Trace and signed frequency tests

Let $`T e_j=e_{(j+1)\bmod m}`$, $`P=V^*V`$, $`C=VTV^*`$ and $`\omega_l=\exp(2\pi i l/m)`$. Choose orthonormal Fourier eigenvectors $`f_l`$ of $`T`$ with eigenvalues $`\omega_l`$. The weights $`w_l=\|Vf_l\|^2`$ satisfy $`0\le w_l\le1`$ and $`\sum_lw_l=d`$. For an absolute constant $`C_0`$ the same weights give
```math
 \left|\mathop{\mathrm{Tr}} M^k-\sum_{0\le l\lt m}w_l\omega_l^k\right|
 \le C_0 |k|\eta\exp(C_0|k|\eta)\qquad(k\in\mathbb Z).                \tag{1}
```
For an integral Laurent polynomial $`Q`$ real and nonnegative on the full grid, sum the right side of (1) against $`|Q_k|`$ over its coefficients. If the result is strictly less than one, then $`0\le\mathop{\mathrm{Tr}} Q(M)\le\sum_lQ(\omega_l)`$. Both quantities used in rounding are integers, since the grid sum is $`m`$ times the sum of coefficients with index divisible by $`m`$. Also $`P=A^*(AA^*)^{-1}A`$ is rational. Hence $`\tau(w_l)=w_{rl}`$ whenever $`\tau(\omega_1)=\omega_1^r`$.

Indeed $`BB^*=I-v_0v_0^*+v_mv_m^*`$. All singular values off one consist of at most one reciprocal pair $`\sigma,\sigma^{-1}`$, since $`|\det B|=1`$. Set $`\sigma=1`$ if there is no such pair. One has $`\sigma^2\le1+\eta`$. Put $`u=v_m-v_0`$. Then $`BV-VT=u e_{m-1}^*`$ and $`B-C=u v_{m-1}^*`$. For $`k>0`$, telescoping gives
```math
 B^k-VT^kV^*=\sum_{a=0}^{k-1} B^a u v_{(m-k+a)\bmod m}^* .
```
Each trace has modulus at most $`2\eta\sigma^a`$. For negative powers use $`B^{-1}V-VT^{-1}=-B^{-1}u e_0^*`$, whose exceptional column has norm at most $`2\sigma\sqrt\eta`$. The same telescoping with $`\|B^{-1}\|=\sigma`$ proves (1).

## Distinct grid points for all roots

Counting every root $`\alpha_i`$ of $`D`$ with its algebraic multiplicity, there are $`d`$ distinct indices $`l_i`$ such that
```math
 \sum_i|\alpha_i-\omega_{l_i}|^2\le C_1\eta.                           \tag{2}
```
There is also a possibly different injection satisfying
```math
 \sum_i|\alpha_i-\omega_{l_i}|
 \le C_2\big(\sqrt\eta+\eta\ln(2d)\big).                               \tag{3}
```
The constants $`C_1,C_2`$ are absolute.

Decompose the cycle space into the range of $`P`$ and its orthogonal complement, identifying the former with $`\mathbb C^d`$ by $`V`$. The top-left block of $`T`$ is $`C`$. Its top-right block has squared Hilbert–Schmidt norm $`\delta=(1-\|v_{m-1}\|^2)\|u\|^2\le4\eta`$, by multiplying $`BV-VT=u e_{m-1}^*`$ on the right by $`I-P`$. Both off-diagonal blocks have squared Hilbert–Schmidt norm $`d-\mathop{\mathrm{Tr}} CC^*`$. Both have rank at most one since $`I-CC^*`$ and $`I-C^*C`$ have the same eigenvalues. For the bottom-right block $`W`$, the matrix $`I-W^*W`$ is positive semidefinite of rank at most one and trace $`\delta`$. Its unitary polar completion $`W_0`$ therefore satisfies $`\|W-W_0\|_{\mathrm{HS}}^2\le\delta`$ and $`\|W-W_0\|_1\le\delta`$, by $`1-s\le1-s^2`$ at the exceptional singular value $`s\in[0,1]`$. Here $`\|\cdot\|_1`$ is the trace norm.

In a unitary Schur basis of $`B`$, let $`N`$ retain only the diagonal $`\alpha_i`$. Then $`N`$ is normal and
```math
 \|B-N\|_{\mathrm{HS}}^2=\mathop{\mathrm{Tr}} BB^*-\sum_i|\alpha_i|^2
 \le\sigma^2+\sigma^{-2}-2\le C_3\eta^2,
```
since $`\prod_i|\alpha_i|=1`$. Also $`\|C-B\|_{\mathrm{HS}}=\|C-B\|_1\le2\eta`$. Thus $`T`$ and the normal matrix $`N\oplus W_0`$ have squared Hilbert–Schmidt distance $`O(\eta)`$. For two normal matrices this squared distance equals the sum of squared eigenvalue differences weighted by the doubly stochastic matrix of squared eigenbasis overlaps. Its decomposition into permutation matrices gives a permutation of no greater cost. Restrict to the top $`d`$ eigenvalues to obtain (2).

For (3), $`B-N`$ is the strict upper part of $`B-(B^*)^{-1}`$ in Schur coordinates, since the second term is lower triangular. The latter difference has trace norm at most $`2(\sigma-\sigma^{-1})=O(\eta)`$ by singular value decomposition. The strict upper projection has trace-class operator norm at most $`C_4\ln(2d)`$. Conjugate by the diagonal matrices with entries $`1,e^{it},\ldots,e^{i(d-1)t}`$ and integrate against the appropriate one-sided sum of $`d-1`$ characters. The kernel has normalized $`L^1`$ norm $`O(\ln(2d))`$ by integrating $`\min(d,1/|\sin(t/2)|)`$. Let $`N_0`$ replace each diagonal value $`\alpha_i`$ of $`N`$ by $`\alpha_i/|\alpha_i|`$. The sum of positive log root moduli is at most $`\ln\sigma`$ by taking the exterior power corresponding to the expanding eigenvalues, of operator norm at most $`\sigma`$. The contracting roots have the same total negative logarithm. All root moduli lie between $`\sigma^{-1}`$ and $`\sigma`$, so $`\|N-N_0\|_1=O(\eta)`$. Thus $`T`$ and $`N_0\oplus W_0`$ are unitaries at trace-norm distance $`O(\sqrt\eta+\eta\ln(2d))`$.

Two unitaries at trace-norm distance $`L`$ admit an eigenangle pairing of total circular arc length at most $`\pi L/2`$. Write $`U_1=\exp(iK)U_0`$ with $`K`$ Hermitian of spectrum in $`[-\pi,\pi]`$, so $`\|K\|_1\le\pi L/2`$. Follow the eigenangles of $`\exp(itK)U_0`$. At simple eigenvalues the derivatives are diagonal entries of $`K`$ in an orthonormal eigenbasis, with summed absolute value at most $`\|K\|_1`$. One may perturb $`U_0`$ to have simple spectrum at $`t=0`$, keeping $`K`$ fixed. The analytic discriminant then has only finitely many zeros on $`[0,1]`$, and the eigenangle branches join continuously. Let the perturbation tend to zero along a fixed permutation. Chord length is at most arc length. Adding the total radial cost proves (3).

For an angular arc $`J`$, let $`n_D(J)`$ count actual root arguments with multiplicity and $`n_m(J)`$ count all original $`m`$-grid points in $`J`$. Enlarging $`J`$ by $`r`$ at each end adds at most $`O(1+mr)`$ grid points. Roots matched outside the enlargement cost at least a constant times $`r^2`$ individually in (2) when $`0<r\le1`$, since $`|\alpha_i|\ge\sigma^{-1}`$. Optimizing gives
```math
 n_D(J)\le n_m(J)+O\big(1+(m^2\eta)^{1/3}\big).
```
From (3) the additive error is also at most $`O(1+\sqrt{m(\sqrt\eta+\eta\ln(2d))})`$, using trivial counting when the optimal enlargement exceeds one. These estimates compare against the full $`m`$-grid count. Whether a matching supplies a Galois-invariant grid subset would require a separate argument. Uniform exponential growth of the original binary support remains open.
