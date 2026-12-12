# Squareclass symmetry of the joint period spectrum

Use the even-degree, finite-split Salem family, positive norm squareclasses $`\mathcal S`$, map $`s:\mathcal S\to H`$, and kernel of order $`k\le2`$ in the [genus-mean character bound](character-spaces-of-the-genus-mean-period-operator.md). The joint coefficient space is the probability space on $`C_E\times I`$, where $`I`$ is the proper genus of the quaternion norm lattice, weighted by reciprocal proper automorphism orders. Let $`\mathcal T`$ be the full synthesis in AC6 and put $`\mu_1=hL\|\mathcal T\|^2`$. The full input Gram commutes with a simultaneous permutation of both sets of coefficients for every $`\alpha\in\mathcal S`$. [Proper genus and packet](joint-binary-quaternion-packet.md). [Full synthesis AC6](all-binary-genus-covariance.md#4-the-full-tensor-domain-and-its-centered-part).

## A permutation of proper quaternion classes

Choose a representative $`\alpha`$ and the fractional ideal $`\mathfrak t_0`$ with $`\mathfrak t_0^2(\alpha)=O_F`$. The reduced norm theorem supplies $`b_0\in B^\times(F)`$ of reduced norm $`\alpha`$ since $`\alpha`$ is totally positive. For a quaternion lattice $`M`$ set
```math
                    \sigma_\alpha[M]=[\,b_0\mathfrak t_0 M\,].       \tag{1}
```
At a finite place take a generator $`t_0`$ of the ideal. Left multiplication by $`v=t_0b_0`$ has unit norm multiplier $`e=\alpha t_0^2`$ and determinant $`e^2`$. The local lattice is properly isometric to the split maximal order $`M_2(O_v)`$. Left multiplication by $`\mathrm{diag}(e,1)`$ on that order gives a stabilizing similitude of multiplier $`e`$ and determinant $`e^2`$. Transporting it back to the given lattice and composing its inverse with left multiplication by $`t_0b_0`$ gives a proper isometry onto $`t_0b_0M_v`$. This proves genus membership at all finite places. Conjugation by the rational similitude $`b_0`$ preserves the proper rational isometry group, and scalar ideal multiplication commutes with every rational linear map. Hence (1) respects the proper rational equivalence relation and preserves automorphism orders.

Two choices of $`b_0`$ differ on the left by a rational norm-one quaternion. For $`\alpha z^2`$ one can use $`zb_0`$ and $`z^{-1}\mathfrak t_0`$. Products of chosen quaternions have the required product norm. Thus (1) defines a group action of $`\mathcal S`$ preserving the original probability on $`I`$. [Reduced norm theorem and split order model](brandt-mixing-for-realized-rank-one-returns.md).

## The action on the physical theta functions

Use the Haar-preserving map $`J`$ in the genus-mean note for this $`\alpha`$ and a finite idèle $`t_0`$ generating $`\mathfrak t_0`$. Its real coordinates are $`\alpha_j\tau_j`$ and its finite part is $`m(t_0^{-1})D_e g_f D_e^{-1}`$, where $`D_e=\mathrm{diag}(e,1)`$. At the finite places use $`v=t_0b_0`$ acting by left multiplication, $`L_v f(x)=f(vx)`$, and the quaternion norm Weil representation $`\rho`$. Then
```math
 L_v\rho(g_f)=\rho(D_e g_f D_e^{-1})L_v,\qquad
 L_v^{-1}1_{2\widehat M}=1_{2v\widehat M}.                         \tag{2}
```
The upper unipotent and diagonal identities follow by quadratic scaling. For the Fourier generator use $`\langle vx,vy\rangle=e\langle x,y\rangle`$, the unit Jacobian and the trivial discriminant character of the quaternion norm space. The indicator identity includes the dyadic places.

In the theta sum for $`M`$ at $`J(g)`$ replace the rational vector by $`x'=b_0^{-1}x`$. Its real norm times $`\alpha_j`$ at each embedding is the old norm of $`x`$. The invariant weight-two factor changes by $`N_{F/\mathbb Q}\alpha`$, the compact angle stays fixed and the finite rank-four diagonal contributes $`|t_0|_f^{-2}`$. These scalars cancel by the ideal relation. Equation (2) and $`v t_0^{-1}x'=x`$ identify the finite summand with the old Weil action at $`g_f`$ on $`1_{2v\widehat M}`$, including $`x=0`$. In particular $`\Theta_{M,0}(J(g))=\Theta_{\sigma_\alpha M,0}(g)`$. The binary factor transforms by translation through $`s(\alpha)`$ and one common unit phase. Substitution into AC6 and probability invariance give
```math
 (\mathcal T u)(J(g))=z_\alpha(\mathcal T U_\alpha u)(g),\qquad
 (U_\alpha u)(a,i)=u(s(\alpha)^{-1}a,\sigma_\alpha^{-1}i),
 \qquad |z_\alpha|=1.                                               \tag{3}
```
Haar invariance and polarization prove commutation of $`hL\mathcal T^*\mathcal T`$ with $`U_\alpha`$. [Source phases and scalar quaternion theta AC1, AC6](all-binary-genus-covariance.md). [Binary covariance on the adelic quotient](character-spaces-of-the-genus-mean-period-operator.md#the-symmetry-on-the-physical-quotient).

## Which character spaces can contain large eigenvalues?

For a character $`\chi`$ of $`\mathcal S`$ write $`\mu_{j,\chi}`$ for the decreasing eigenvalues of the joint scaled Gram on its input character space. If $`\chi`$ is trivial on $`\ker(s)`$, let $`\omega`$ be its uniquely determined character on $`H`$. For all available $`j`$, extending the mean eigenvalues by zero,
```math
 0\le\mu_{j,\chi}-\lambda_j(A_\omega)\le\mu_1D^{-1/2+o_B(1)},
 \qquad \mu_{1,\chi}\ge k\Lambda_0.                                 \tag{4}
```
If $`\chi`$ is nontrivial on the kernel, its entire spectrum is bounded above by $`\mu_1D^{-1/2+o_B(1)}`$. Indeed the constant quaternion subspace and its orthogonal complement are both invariant under $`U_\alpha`$. The mean part of the given character space is $`X_\omega\otimes1`$ for a descending character and is zero otherwise. The output covariance for the restriction to this character space is the sum of the two positive covariances because their input spaces are orthogonal. The centered summand has norm at most the full centered bound in EC5. Eigenvalue monotonicity, the variational norm bound, and equality of nonzero input and output eigenvalues give (4). Its lower bound holds on the first-frequency direction in the mean subspace. [Centered error EC5](covariance-outside-the-unit-return-sector.md#relative-error-for-removing-an-entire-class-of-coefficients). [First-frequency bound and finite matrices for the mean blocks](character-spaces-of-the-genus-mean-period-operator.md).

By global EGM1 and EC5, $`\mu_1\le C_B^d\Lambda_0`$. The error in (4) relative to the top of any descending space is therefore at most $`D^{-1/2+o_B(1)}`$. The finite pure-row matrix for that character approximates the top joint eigenvalue to fixed relative precision using $`\exp(O_{B,\epsilon}(d))`$ projected rows, where $`\epsilon`$ is the precision. The degree dependence of the absolute top eigenvalue remains essential to the Salem gap problem.
