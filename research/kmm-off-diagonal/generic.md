# The generic half-gap threshold

This argument gives the local estimate needed in the
[common proof](proof.md) for a general self-adjoint perturbation.
Here the normalized bound is $`\|V\|=v<1/2`$. We allow nonzero
diagonal blocks in both spectral parts.

Work in the bounded case and choose a selected interval of center
$`c`$ and radius $`r`$. Write $`S=A-cI`$, and let $`F_t`$ denote the
spectral projection of $`S+tV`$ onto $`[-r-1/2,r+1/2]`$.
It is norm continuous in $`t`$ by the spectral inclusion in the main
proof. Set $`\mathcal Y_t=\mathrm{ran}\,F_t`$.

Use the following weight on the whole space,
```math
K=I_{\mathcal H_0}\oplus g_r(A_1-cI).
```
Thus the opposite spectral part has weight one, the selected
interval has weight minus one, and the other selected intervals
have the positive weights of the main proof.

**Claim.** For every $`t\in[0,1]`$ and $`x\in\mathcal Y_t`$,
```math
\langle Kx,x\rangle\le0.
\tag{1}
```
This implies both conclusions of the local estimate. Indeed
$`K\ge P_0-P_1`$, so $`\|P_0x\|\le\|P_1x\|`$. Also
$`\langle g_r(A_1-cI)P_1x,P_1x\rangle\le-\|P_0x\|^2`$.

## Scalar inequality

Let $`s`$ be a spectral value of $`S`$, with weight $`k`$ in $`K`$.
For all complex $`w,w'`$ we have
```math
|sw-w'|^2+\frac{k}{2r+1}|w'|^2
\ge\left(\frac14+\frac{2r+1}{4}k\right)|w|^2.
\tag{2}
```

On the opposite spectral part we have $`|s|\ge r+1`$ and $`k=1`$.
Completing the square gives the coefficient
$`s^2/(2r+2)\ge(r+1)/2`$, as required. On the selected part apply
[the scalar inequality (5)](local.md#the-weighted-estimate-on-the-selected-component)
with $`k=g_r(s)`$. Its right side exceeds or equals the one here
since the difference of the two coefficients is $`(1+k)/2\ge0`$.
Only the scalar square completion and its factorization are used in
this step. They do not require an off-diagonal perturbation.

## Continuation

Suppose (1) holds at a given $`t`$. For $`x\in\mathcal Y_t`$ put
$`x'=(S+tV)x`$, which again belongs to $`\mathcal Y_t`$. Integrating
(2) by spectral calculus for the two vectors $`x,x'`$ gives
```math
\begin{aligned}
\frac14\|x\|^2+\frac{2r+1}{4}\langle Kx,x\rangle
&\le \|Sx-x'\|^2+\frac1{2r+1}\langle Kx',x'\rangle
\\ &\le v^2\|x\|^2 .
\end{aligned}
```
Here the second term on the first right side is nonpositive by (1).
Thus $`\langle Kx,x\rangle\le-(1-4v^2)\|x\|^2/(2r+1)`$.
This strictly negative margin on the range proves that the set of
parameters where (1) holds is open. Indeed $`F_t`$ varies in norm
and $`K`$ is bounded, so the same projection argument as in the
[off-diagonal continuation](local.md#continuation) applies.
The set is closed by norm continuity of $`F_t K F_t`$, and contains
zero because $`K=-I`$ on the original interval. This proves (1).

Together with the sum over intervals and bounded truncations in
the [common proof](proof.md#summing-over-the-intervals), this gives
the full generic threshold.
