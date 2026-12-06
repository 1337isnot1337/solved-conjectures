# A missing jet identity closes the separated three-root case of (6,3,0)

**Erdős dot 2, #145. Unreviewed partial checkpoint.** In the fourth-moment band $0.1602\le h\le0.1625$, this eliminates the case of three close slope roots separated from any fourth. The four-root case (including the boundary where a fourth root enters the larger disk) is still open. No new moment range follows on its own.

## The seventh jet is a slope identity

On a stage, write $f(\xi)=(1+\xi)^{-2}$, $U=B+2Df$, $W=A+Bf+Df^2$ and $N=(1+\xi)^2B+2D$. The cap is $\deg A\le6$, $\deg B\le3$, and $D$ constant. Let $U_j,W_j$ denote Taylor coefficients at the stage center. Then
```math
 W_7=-8U_0+7U_1-6U_2+5U_3 .
```
In fact the coefficients of $B$ through degree three are $U_j-2D(-1)^j(j+1)$. In degree seven the contribution of $A$ is zero, and the total contribution of $D$ after this substitution is zero: $`[\,\xi^7\,]f^2=-120`$, and $`[\,\xi^7\,](f_{\le3}f)=-60`$. The identity means the four-jet test with $W_7$ is singular; it also makes $W_7$ a useful independent nonvanishing quantity in the three-root case.

Take two fixed radii $a$ and $100a$ with $a>0$ sufficiently small to use all the fixed-disk jet tests on the larger disk. If at most two roots are in the smaller disk, the remaining roots contribute fixed bounded factors at observation scales, as in the earlier at-most-two-root arguments. Otherwise, either four roots are in the larger disk, or exactly three lie in the smaller disk and both possible further roots are outside the larger disk. In the last case factor $N=P V$, with $P$ the monic cubic of the three close roots. Write $M$ for the joint coefficient norm of $B,D$. The coefficient norm of $N$ is comparable to $M$ by injectivity of the fixed linear map to $N$. Dividing by the bounded-root monic $P$ preserves comparability of the coefficient norms of $V$ and $N$. Since the remaining roots are outside $100a$, $|V_0|\gg_a M$, and $|V_j/V_0|\le \binom{2}{j}(100a)^{-j}$ for $j=1,2$. The product then gives
```math
 N_3=V_0\bigl(1+O(1/100)\bigr),\qquad N_j=O(a^{3-j}|V_0|)\quad(j=0,1,2).
```
More explicitly the relative error in $N_3$ is at most $6/100+3/10000$. Multiplication by $(1+\xi)^{-2}$ leaves $U_3=V_0(1+O(1/100)+O(a))$ and preserves the bounds on the lower $U_j$. Thus $|W_7|\gg_a M$.

Let $E=s+u+w$ be the sum of the clipped proximity exponents of the three roots. At nine separated observations $W=O(MX^{-v-E})$, where $v=1-h$, because the normalized slope supremum is comparable to $MX^{-E}$ and $X^{-v}\ll X^{-E}$ (also directly by $E\le3z$). The order-seven divided difference is $O(MX^{-v-E+7(z+\mu)})$ and differs from $W_7$ by $O(ML)$, since the order-eight derivative of $W$ depends only on $B,D$. Therefore
```math
 E\le7(z+\mu)-v+O(1/\log X)
```
even though the general three-root jet map initially gave only $8(z+\mu)-v$. There is no need to assume a lower bound on the third exponent $w$: the two fixed radii ensure the nonvanishing.

## Finite cover on the smaller domain

The [exact checker](check_cap_630_three_root_cover.js) covers the full polytope
```math
\begin{gathered}
0.1602\le h\le0.1625,\quad p_*=4h/3+10^{-6},\quad
h-\mu\le z\le(3+7p_*-2v)/16+\mu,
\\ 2z-p_*-10^{-4}\le s\le z,\quad 0\le w\le u\le s,\quad
s+u+w\le7(z+\mu)-v,\qquad \mu=1/20000 .
\end{gathered}
```
Outside the displayed lower bound on $s$, its root-free test with $`R=2z-p_*-10^{-4}`$ applies, with equality in $s=R$ covered by the checker; the strict cover and compactness handle the usual $O(1/\log X)$ perturbations. The other root-free margins are $8R-2E-7\mu>0$, $v-E-7(z-R)-7\mu>0$ and $z>R$, using degree-seven interpolation, and hold at each base vertex even with $E$ replaced by $7(z+\mu)-v$.

Use the [earlier contour methods](cap-530-complete.md) with all interpolation degrees at least six; these require only that derivatives of $W$ above the interpolation degree depend solely on $B,D$. This is still true at the larger cap. The new third independent flag from [the previous checkpoint](cap-630-three-flags.md) is included with orders 6, 7 or 8 independently at the three contours. Its large-contour interpolation is still degree six. Whenever it is used, the certificate checks a strict power gap between the nearest root radius and the stage width; the other contour methods use the original stage-width child removal where needed. The determinant costs use $`p_*`$, so also cover smaller actual $p$ in the stated band. The checker takes 613 visits and 307 accepted boxes of depth at most 14, with no uncovered box and all 32 vertices of each box checked with BigInt. The underlying concavity for each fixed fraction vector is unchanged from the earlier certificate; interpolation-order choices are fixed throughout each accepted box. The floating-point quantities only choose and report subdivisions; they never certify positivity.

## The four-root branch is qualitatively different

In the limiting direction $U_0=\cdots=U_3=0$, one has $B=-2D f_{\le3}$, so $U_4=10D$ and $W_8=25D$. More importantly, if in addition $W_0,\ldots,W_6=0$, then $A=B^2/(4D)$ exactly: use $U^2-4DW=B^2-4DA$, compare degrees through six, and note that the right-hand side has degree at most six. Thus the exceptional direction is a double graph, not a generic quadratic. Near four roots the same identity controls the small discriminant. The current proof does not yet convert that near-square structure into a sufficient integer-point bound.
