# Recenter at a separated observation and use the fourth discriminant jet

**Erdős dot 2, #145. Unreviewed partial checkpoint.** In the narrower comparison band at $\beta=3.96$, this excludes four-root stages with total root exponent $E\ge0.509$ (previously $0.5355$ from the constant-ordinate argument). It does not close the remaining smaller-$`E`$ region or extend the draft moment range.

Use the [primitive height and divisor checks](cap-630-constant-ordinate.md). The cap is $(6,3,0)$, the quadratic is absolutely irreducible, and $A_6\ne0$. Use both the chart and raw height bounds for $A_6$. We only need stages with nine separated observations; otherwise the earlier subdivision applies.

## A lower bound on the slope at a suitable observation

Choose one of the nine separated abscissae as the new horizontal center, avoiding a disk of radius a small constant times $\ell=X^{-z-\mu}$ about each of the four close slope roots. Each disk meets at most one separated abscissa. By the factorization of the slope numerator, factors outside the observation scale change by at most constants after this recentering; for each factor at stage width, we lose at most $X^{-\mu}$. The possible fifth root is outside the small fixed disk. Consequently at the new center
```math
 |U_0|\gg M X^{-E-4\mu}.
```
The chart height and raw minor sizes do not depend on the choice of center. The shift is $O(X^{-z})$, so clipped root exponents and $M$ are changed only by bounded factors in their underlying radii and normalization. In particular the eighth-jet upper bound is still $E\le8(z+\mu)-v+O(1/\log X)$.

As in the preceding note, the joint bounds from the sixth and fifth discriminant jets and the divisor $m$ prove $\Delta_6=\Delta_5=\Delta_4=0$ whenever the three inequalities there hold. At the recentered observation the fourth jet of $\widetilde\Delta=U^2-4\widetilde D W$ is therefore
```math
 2U_0U_4+2U_1U_3+U_2^2=4\widetilde D W_4.
```
The first term has modulus $\gg M^2 X^{-E-4\mu}$ since $|U_4|\asymp M$. If the other terms all have stronger savings, the identity is impossible. In the earlier notation this requires just
```math
 \min(\tau_1+\tau_3,\,2\tau_2,\,w_4)>E+4\mu.
```
It does not require the integer ordinate to be constant. The fourth-coefficient divisibility is still essential to getting the zero on this jet.

## Exact total-exponent cutoffs

For the new check use the lower interpolation savings $w_j^-=v+E-jz-15\mu$. Indeed the eighth-jet upper bound makes $(8-j)z\ge v+E-jz-8\mu-O(1/\log X)$, so these are valid up to the usual harmless fixed constants. In this linear version, $S_j=E-jz$ and $w_j^-$ increase with slope one in $E$. The formulas for $\tau_i$ and all three arithmetic degree-drop savings use only minima, maxima and sums of such functions, hence are nondecreasing. More precisely the $\tau_i$ increase at least as fast as $E$. Therefore $\min(\tau_1+\tau_3,2\tau_2,w_4^-)-E$ is also nondecreasing, and checking the lower threshold for $E$ suffices.

The [shared exact checker](check_cap_630_constant_ordinate.js) tests the needed three vanishing comparisons and the final centered-jet inequality on 874 accepted rectangles, with 3,158 empty or already-excluded rectangles. The cutoffs are
```math
\begin{array}{c|rrrrrrr}
 h_{\min}& .16059&.16070&.16080&.16090&.16100&.16110&.16120
 \\ E_{\min}& .5090&.5034&.5033&.5033&.5030&.5032&.5031
\end{array}
```
The rows are independent sufficient conditions; a stronger entry for one row carries to all later $h$. The exact checks have a smallest margin above $0.0002067$. They use the same slabs of $h,z$, endpoint bounds for both primitive height formulas, and the same congruence identities as the preceding checkpoint. The remaining smaller-$`E`$ case can have a nonzero fourth discriminant coefficient, so it is not resolved by this argument.
