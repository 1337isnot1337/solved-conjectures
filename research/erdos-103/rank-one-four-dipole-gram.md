# An exact Gram reduction for the rank-one four-dipole support

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This analyzes exact **bar** motions in the remaining rank-one case of the [four-dipole lift](four-dipole-diagonal-lift.md). It does not replace the inequality motion problem by a bar problem.

Fix a nonnegative equilibrium with four matching positive diameters and signed dipole matrix of rank one, $`\kappa rr^{\mathsf T}`$, $`\kappa>0`$. Its signed stress is PSD by the [four-dipole positivity theorem](four-dipole-positivity.md). Its scalar zero-energy data on the support are the unique minimizing extensions at differences in $`r^\perp`$, together with constants. Thus the scalar null space is four-dimensional. Choose a vector realization $`\phi_v\in\mathbb R^3`$ whose coordinate lists give the three minimizing extensions for an orthonormal basis of $`r^\perp`$; write $`\chi_i=\phi_{a_i}-\phi_{b_i}`$. In this basis the $`\chi_i`$ are the projected coordinate vectors of $`\mathbb R^4`$ onto $`r^\perp`$. The original positions can be written $`x_v=L_0\phi_v+c_0`$ with $`L_0`$ a rank-two $`2`$-by-$`3`$ matrix.

If a new planar placement preserves every positive unit and cable length exactly, its full signed energy remains zero (the original energy is zero by equilibrium). PSD then puts both new scalar coordinate lists in the null space. So it has the same form $`L\phi_v+c`$, and its Gram matrix $`G=L^{\mathsf T}L`$ satisfies precisely
```math
 G\succeq0,\quad \mathop{\mathrm{rank}}G\le2,\qquad
 (\phi_u-\phi_v)^{\mathsf T}G(\phi_u-\phi_v)=|x_u-x_v|^2
```
on every positive edge. Conversely every such $`G`$ gives a planar placement after factorization. Near $`G_0=L_0^{\mathsf T}L_0`$ a smooth rank-two Gram curve can be factored smoothly with the initial factor $`L_0`$, up to rigid motion.

## The four cables alone give a transverse Gram plane

The four matrices $`\chi_i\chi_i^{\mathsf T}`$ are independent. Indeed, if a diagonal form on $`\mathbb R^4`$ vanishes on $`r^\perp`$, its matrix is $`r w^{\mathsf T}+w r^{\mathsf T}`$ for some $`w`$. The off-diagonal conditions at any three nonzero entries of $`r`$ force all three ratios $`w_i/r_i`$ to vanish, and pairing with them forces the other components of $`w`$ to vanish as well. There are at least three nonzero entries of $`r`$ because $`\sum r_i d_i=0`$ and $`d_i=x_{a_i}-x_{b_i}`$ are pairwise nonparallel. Thus the four cable equalities in $`\mathop{\mathrm{Sym}}_3`$ define an affine plane.

Let $`z\ne0`$ span the kernel of $`G_0`$. The plane of cable-compatible Gram variations is not contained in $`z^{\mathsf T}Hz=0`$. Otherwise $`zz^{\mathsf T}`$ would be a linear combination of the four $`\chi_i\chi_i^{\mathsf T}`$, with coefficients $`\alpha_i`$. Viewed on $`r^\perp`$, this diagonal form kills each position-coordinate difference list. Hence $`\mathop{\mathrm{diag}}(\alpha)`$ applied to each of those two lists lies in $`\mathop{\mathrm{span}}(r)`$. Equivalently $`\alpha_i d_i=r_i u`$ for a common planar vector $`u`$. Nonparallelism of the $`d_i`$ and at least two nonzero $`r_i`$ give $`u=0`$ and all $`\alpha_i=0`$, a contradiction. Therefore the rank-two PSD locus locally cuts the cable Gram plane transversely in a smooth curve, since the derivative of $`\det G`$ at $`G_0`$ is a nonzero multiple of $`z^{\mathsf T}Hz`$.

## What a nonrigid null tangent implies

Suppose a non-Euclidean zero-energy velocity makes all the positive edge lengths stationary. It is of the form $`v_x=A\phi_x+c`$, so its Gram derivative $`H=L_0^{\mathsf T}A+A^{\mathsf T}L_0`$ is nonzero. If $`H=0`$, in coordinates with $`L_0=(B,0)`$, $`B`$ invertible, the last column of $`A`$ is zero and its first block describes an infinitesimal planar rotation of $`B`$; this would give a Euclidean velocity. We have $`z^{\mathsf T}Hz=0`$. In fact $`Hz\ne0`$: otherwise the velocity comes from an affine planar map of the original coordinates, and its symmetric strain vanishes on the four different cable line directions, hence is zero.

There are two possibilities for the affine metric space preserving all the positive edges:
- If all contact Gram equations are consequences of the four cable equations, the smooth rank-two metric curve gives an exact bar motion in this tangent direction.
- Otherwise the metric space is the affine line $`G_0+\mathbb R H`$, because it is a proper affine subspace of the two-dimensional cable plane and contains the nonzero allowed variation $`H`$. In a basis where $`G_0`$ has positive $`2`$-by-$`2`$ block $`B_0`$ and zero last row and column, $`H`$ has last diagonal zero and off-block column $`b\ne0`$ (since $`Hz\ne0`$). For every small nonzero $`\tau`$, the Schur complement of $`G_0+\tau H`$ is $`-\tau^2 b^{\mathsf T}(B_0+\tau H_{11})^{-1}b<0`$. There is no nearby nonidentical PSD Gram on that line. The exact bar framework is then locally rigid despite the nonrigid zero-energy tangent.

This gives a precise obstruction to treating all null unit contacts as length equalities in the remaining rank-one case. The actual packing can open some unit contacts, and then its stress energy need not stay zero; its coordinates need not stay in this three-dimensional null realization. Determining whether that extra freedom always supplies a lift is still open.
