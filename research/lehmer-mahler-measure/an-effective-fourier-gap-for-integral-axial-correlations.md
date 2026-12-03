# An effective Fourier gap for integral axial correlations

Suppose $`\lambda>1`$, $`A\ne0`$ is real, and $`\nu`$ is a finite complex measure on the circle such that
```math
       A\lambda^k+\widehat\nu(k)\in\mathbb Z\qquad(k\ge0).
```
Write $`s=\|\nu\|_{\mathrm{TV}}`$. Then
```math
 \log\lambda\ \ge
 \frac{1}{32\pi\bigl(\lceil |A|\rceil+\lceil4\exp(4\pi s)\rceil\bigr)}.       \tag{EF1}
```
Timothy Alec Salem's November 2026 preprint proves a qualitative gap for the bounded-variation class of Salem numbers and describes its constant as ineffective. The explicit estimate here requires only the displayed integer sequence. The preprint also treats limit points away from one, a separate question. [*Salem's construction at a bounded level: limit points and the gap at 1*, definition of tameness and gap theorem](https://doi.org/10.5281/zenodo.24662700).

Put $`E_k=\exp(2\pi i A\lambda^k)`$. On the nonnegative indices this is the Fourier transform of the convolution exponential
```math
          \omega=\sum_{d\ge0}\frac{(-2\pi i)^d}{d!}\nu^{*d},
          \qquad \|\omega\|_{\mathrm{TV}}\le \exp(2\pi s),
```
where the zeroth power is the point mass at one. In particular for any two lists of nonnegative integer times $`k_i,t_j`$, the matrix $`E_{k_i+t_j}`$ is an integral of outer products of unit-modulus vectors. If $`F`$ is a Fourier matrix of order $`N`$ with unit-modulus entries, possibly conjugated or multiplied by unit row and column factors, its operator norm is $`\sqrt N`$. The two vectors in each outer product have Euclidean norm $`\sqrt N`$, so
```math
     \left|\sum_{i,j} E_{k_i+t_j}\overline{F_{ij}}\right|
                     \le e^{2\pi s}N^{3/2}.                               \tag{EF2}
```

Let $`m=\lceil|A|\rceil`$, $`N=\lceil4e^{4\pi s}\rceil`$ and $`h=\log\lambda`$. For $`i=m+1,\ldots,m+N`$ and $`j=0,\ldots,N-1`$ take the nearest integers to $`\log(i/|A|)/h`$ and $`\log(1+j/N)/h`$, respectively, for $`k_i,t_j`$. Both are nonnegative. Then $`|A|\lambda^{k_i+t_j}=i(1+j/N)e^\delta`$ with $`|\delta|\le h`$. If $`h<1/(32\pi(m+N))`$, the deviation from $`i(1+j/N)`$ is at most $`2(m+N)(e^h-1)\le4(m+N)h<1/(8\pi)`$. Thus each entry $`E_{k_i+t_j}`$ is within $`1/4`$ of $`F_{ij}=\exp(2\pi i\,\mathop{\mathrm{sgn}}(A)ij/N)`$. Taking real parts in its pairing with $`F`$ gives at least $`3N^2/4`$. This contradicts (EF2) since $`\sqrt N\ge2e^{2\pi s}`$ and proves (EF1).

## A boost and arbitrary compact rotations

Let $`C`$ be an integral Lorentz lattice isometry whose restriction to an invariant real plane is a boost of length $`h=\log\lambda`$, with orthogonal positive definite complement on which $`C`$ acts by an orthogonal map $`U`$. For a lattice mark $`a`$, let $`z\ne0`$ be the signed squared norm of its plane projection, $`r=|z|`$, and $`s`$ the squared norm of its compact projection $`b`$. The integer correlations are
```math
 J(a,C^k a)=z\cosh(kh)+\langle b,U^kb\rangle .
```
The second term is the Fourier transform of a positive discrete measure of mass $`s`$, by the real orthogonal decomposition or the spectral theorem. The same pairing estimate (EF2) applies to the phases of $`z\cosh(kh)`$. One may keep the decaying boost term outside the measure. More explicitly,
```math
 h\ \ge
 \frac{1}{64\pi\bigl(\lceil\max(r/2,8\pi r^2)\rceil+
                       \lceil4\exp(4\pi s)\rceil\bigr)} .                 \tag{EF3}
```
Use the preceding matrix with $`|A|=r/2`$, $`m=\lceil\max(r/2,8\pi r^2)\rceil`$. If (EF3) fails, put $`Y=(r/2)\lambda^{k_i+t_j}`$ and $`Y_*=i(1+j/N)`$. The estimates give $`|Y-Y_*|<1/(16\pi)`$ and $`r^2/(4Y)\le e^h r^2/(4i)<1/(16\pi)`$. The phase argument $`z\cosh((k_i+t_j)h)`$ equals $`\mathop{\mathrm{sgn}}(z)(Y+r^2/(4Y))`$. Its error from the Fourier target is less than $`1/(8\pi)`$, as required. There is no restriction on the number or orders of the rotations.

For a nonzero future null integral vector $`e`$, write $`q=-J(e,Ce)>0`$. Its plane component is timelike, of squared norm $`-w`$ where $`w`$ equals the squared compact norm. Indeed a null projection in both summands would put $`e`$ on an eigenline of the boost; an integral lattice automorphism cannot multiply a nonzero rational ray by $`\lambda^{\pm1}\ne1`$. Use $`a=(C-I)e`$. Its boost norm and compact norm are both nonnegative and satisfy
```math
      z=2w(\cosh h-1)>0,\qquad
      s=2(w-\langle e_{\mathrm{c}},Ue_{\mathrm{c}}\rangle),\qquad z+s=2q.           \tag{EF4}
```
Therefore (EF3) gives a gap depending only on the first cusp pairing, even when the compact rotations have unrestricted periods. In the pure irreducible Salem model much stronger discriminant estimates are available. The pairing consequence here also allows unrelated rotation spectra. [Matveev bounds along a Salem axis](matveev-bound-along-the-salem-axis.md).

## What survives the universal index-two construction

In the [index-two realization for every Salem polynomial](matrix-cusp-completion.md#a-single-unit-pairing-in-index-two-is-universal) the starting Lorentz mark $`v`$ has integer correlations $`F_k=J(v,C^k v)`$, and $`F_1>F_0`$. This forces its signed boost norm $`z`$ to be positive: the compact contribution to $`F_1-F_0`$ is nonpositive. Write $`s_i`$ for the squared norm of the projection to the rotation plane with angle $`\theta_i`$, and $`s=\sum_i s_i`$. Then
```math
 F_k=z\cosh(kh)+\sum_i s_i\cos(k\theta_i).
```
The added positive sign line and negative fixed line change this expression by $`-F_0-\delta\,\mathbf{1}_{k\ \mathrm{odd}}`$, where $`\delta=1+F_1-F_0`$ is an integer. Their combined contribution disappears from the exponential phase **at every time**. At even times these lines contribute the constant $`-F_0`$. More generally any constant real shift merely multiplies the phase matrix by a unit scalar. The rotation measure for the displayed sequence, assigning $`s_i/2`$ to each conjugate frequency, has total variation exactly $`s`$, also after passing to even times, because its weights are all positive.

For the universal null vector $`e=v+u+b_0`$ in that construction put $`a=(\widetilde C-I)e=(C-I)v-2u`$. The fixed line drops out. Its sign-line correlation is $`2\delta(-1)^k`$, an integer, so it too disappears in the phase. The signed boost norm of the remaining mark $`(C-I)v`$ is $`-r'`$; its compact variation $`s'`$ and its boost magnitude satisfy the exact identities
```math
 \begin{split}
 s'&=2\sum_i(1-\cos\theta_i)s_i,\qquad
 r'=2z(\cosh h-1),
 \\ r'-s'&=2(F_1-F_0)=2(\delta-1),\qquad
 J(a,a)=-r'+s'+2\delta=2 .                                              \tag{EF5}
 \end{split}
```
Thus (EF3) applies to the Salem-source terms with $`r',s'`$ after deleting both added lines. The norm two and first cusp pairing one do not bound these costs. Scaling the original source mark by an integer $`m`$ multiplies $`r',s'`$ by $`m^2`$, while the additional lines are chosen anew to keep the same unit cusp pairing. The rotational variation is positive for an irreducible Salem source of degree greater than two: every nonzero rational mark is cyclic, and none of the compact Salem eigenvalues is one. If all original correlations have a common divisor, they can of course be divided by it before applying the test. For primitive source optimization, the earlier pure-lattice discriminant theorem already gives stronger growth of total absolute mass. [Minimum over pure Salem marks](matveev-bound-along-the-salem-axis.md#the-discriminant-bound-in-the-geometric-inequality).

For arbitrary rotations, bounded compact variation rules out even boost costs growing as a fixed power of $`1/h`$ along a gap-closing sequence. To see this, apply a fixed forward difference of order $`d`$ to the integer correlation sequence. The two boost coefficients become $`(z/2)(\lambda-1)^d`$ and $`(z/2)(\lambda^{-1}-1)^d`$. The compact Fourier measure is multiplied by a power of $`\zeta^{\pm1}-1`$, of absolute value at most $`2^d`$. The decaying term $`B\lambda^{-k}`$ is itself the Fourier transform for $`k\ge0`$ of $`B`$ times the Poisson probability measure of parameter $`1/\lambda`$. If $`r=O(h^{-K})`$, take one integer $`d>K`$. Both boost coefficients are bounded, the growing one remains nonzero, and the total variation in (EF1) is bounded whenever $`s`$ is. Equation (EF1) excludes $`h\to0`$. The same argument works for a one-sided tame sequence with a leading coefficient growing polynomially. No argument here produces uniformly bounded cost for all Salem numbers.
