# Four-dipole positivity from three-terminal tests

Partial result for [Erdős #103](https://www.erdosproblems.com/103), tracked in [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Proposition.** Every nonnegative equilibrium whose positive cable graph is a matching of four planar diameters has positive semidefinite signed stress. No concurrence, equal midpoint, or conductance symmetry is assumed.

## Reduction to a two-dimensional signed form

Label the eight cable terminals $`a_0,a_1,a_2,a_3,b_0,b_1,b_2,b_3`$ in cyclic order, where $`a_i b_i`$ is a cable. This is possible because the pairs cross pairwise. In the connected positive unit graph let $`S`$ be the positive definite $`4`$-by-$`4`$ response on the four terminal differences, defined by minimizing conductance energy with those differences prescribed. As in the [three-dipole proof](three-dipole-positivity.md), the two coordinate difference lists are annihilated by $`S-\mathop{\mathrm{diag}}\mu`$, where $`\mu_i>0`$ are the cable multipliers. Put $`W=(\mathop{\mathrm{diag}}\mu)^{-1/2} S(\mathop{\mathrm{diag}}\mu)^{-1/2}`$. Thus $`W-I`$ kills a two-dimensional space whose rows, in the coordinate difference representation, have all their ordered two-row determinants positive (the directed diameter chords cross in cyclic orientation).

Take a matrix $`G`$ with orthonormal columns spanning the orthogonal complement of this space, and write $`g_i`$ for its rows. Then $`W=I+G K G^{\mathsf T}`$ with $`K`$ symmetric $`2`$-by-$`2`$. By the complementary-minor identity, with a choice of orientation the sign-adjusted rows $`h_i=(-1)^i g_i`$ have $`\det(h_i,h_j)>0`$ for $`i<j`$. Their lifts are ordered in an open half-turn; a cyclic change of the starting group uses $`h_4=-h_0`$ and its continuation. This last sign rule accounts for reversing the orientation of any diameter that wraps past the starting index.

For every triple of groups $`T`$, let $`V_T`$ be the Schur complement of $`W`$ after eliminating the fourth index. This is the positively rescaled dipole response of the same disk network on just the chosen three pairs (leave the fourth difference free rather than shorting it). Hence for $`T=\{i<j<k\}`$ the [planar three-dipole sign test](three-dipole-positivity.md#a-sign-obstruction-for-any-disk-network) forbids two strictly positive entries among
```math
              (V_T)_{ij},\quad (V_T)_{jk},\quad -(V_T)_{ik}.        \tag{1}
```
It suffices to show $`K\succeq0`$ from these tests.

## Indefinite $`K`$ is impossible

For the deleted index $`\ell`$, the off-diagonal entries of $`V_T`$ are given by $`g_i^{\mathsf T}K_\ell g_j`$, with
```math
 K_\ell=K-\frac{K g_\ell g_\ell^{\mathsf T}K}{1+g_\ell^{\mathsf T}K g_\ell}.
```
The denominator is positive by positive definiteness of $`W`$. If $`K`$ is indefinite, express its form on the lifted $`h_i`$ as $`p_i p_j-q_i q_j`$ in a real nonsingular coordinate change. By the two-dimensional adjugate identity the signs on $`h_i,h_j`$ after elimination are the signs of
```math
 p_i p_j-q_i q_j
             -\det((p_\ell,q_\ell),(p_i,q_i))\,
              \det((p_\ell,q_\ell),(p_j,q_j)).                \tag{2}
```
The determinant term has a minus sign because the form has signature $`(1,-1)`$. Choose the coordinate orientation so the lifted projective order is increasing.

If no $`p_i`$ is zero, shift the cyclic start so $`p_i>0`$ for all four and $`t_i=q_i/p_i`$ strictly increase. Dividing (2) by $`p_i p_j`$ gives $`1-t_i t_j-p_\ell^2(t_i-t_\ell)(t_j-t_\ell)`$. On the consecutive triples $`0,1,2`$ (delete 3) and $`1,2,3`$ (delete 0), each negative sign gives one strictly positive entry of (1), by the alternation in $`h_i=(-1)^i g_i`$. If $`t_0t_2\ge1`$, the first triple has at least two strictly negative entries: $`02`$ and either $`01`$ (two negative ratios) or $`12`$ (two positive ratios). The exterior-index correction is strictly negative on both. Thus $`t_0t_2<1`$, and the second triple similarly gives $`t_1t_3<1`$. Delete index 1. In the remaining triple $`0,2,3`$, positive signs on both lifted pairs $`02,03`$ give two positive entries in (1). The correction in (2) is now strictly positive for both. Since $`t_0t_2<1`$, avoidance requires $`t_0t_3>1`$. If these two ratios are positive this contradicts $`t_1t_3<1`$; if they are negative it contradicts $`t_0t_2<1`$.

If some $`p_i=0`$, there is only one; take it at index 0 with $`q_0<0`$ and $`p_1,p_2,p_3>0`$. On deleting 3 the normalized signs on the lifted pairs $`01,02`$ are those of $`t_j-p_3^2(t_3-t_j)`$ for $`j=1,2`$. If $`t_2\le0`$ both signs are strictly negative, contradicting (1). Therefore $`t_2>0`$. Delete index 1 instead. The lifted signs on $`02,03`$ are both positive: the original terms $`-q_0 q_j`$ are positive for $`j=2,3`$, and the correction in (2) is positive because index 1 is internal to both ordered pairs. This again violates (1). So $`K`$ cannot be indefinite.

## A nonzero negative semidefinite $`K`$ is also impossible

Suppose $`K\preceq0`$ with at least one negative eigenvalue. Then $`W^{-1}=I+G H G^{\mathsf T}`$ with $`H\succeq0`$, nonzero, using orthonormality of $`G`$. Use transformed vectors $`u_i=H^{1/2}h_i`$. Since $`V_T=((W^{-1})_{T,T})^{-1}`$, the rank-two Woodbury identity shows that, for two consecutive labels in a consecutive triple $`T`$, the off-diagonal sign of $`V_T`$ is that of
```math
 u_i^{\mathsf T}\left(I+\sum_{s\in T}u_su_s^{\mathsf T}\right)^{-1}u_j.
```
Here the alternating signs turn the minus in Woodbury into a plus on consecutive labels. Multiplying by the positive determinant, the sign is that of $`u_i\cdot u_j+\det(u_k,u_i)\det(u_k,u_j)`$, where $`k`$ is the third label; the other terms of the two-dimensional adjugate vanish. If $`H`$ has rank two, the four lifted rays still run through a half-turn in cyclic order. At least three of the four neighboring angular gaps are acute, since the positive gaps sum to $`\pi`$. Choose two consecutive acute gaps, giving a consecutive triple after a cyclic shift. Each of its two consecutive pairs has positive dot product, and its third ray is outside the ordered pair's interval so the determinant product is positive as well. This violates (1). In rank one, choose a consecutive triple whose three transformed factors are all nonzero with the same sign (take the cut at the factor's zero if there is one at a row, otherwise at the projective cut of the linear factor). There is at most one zero row because any two original Gale rows are independent. The same two pair signs are positive, now with zero determinant terms. This is again impossible.

These cases prove $`W-I\succeq0`$. For arbitrary site data the signed energy is the nonnegative excess over its minimizing extension at fixed differences, plus the resulting nonnegative form on the differences. This proves the proposition.

This result gives second-order feasibility for optimizers whose whole stationary cable family is a matching of at most four edges, by the earlier mixed Farkas step and the lower-cardinality cases. It does not classify the null supports or lift the resulting accelerations for the four-edge case. Sign checks on triple Schur complements do not yet give a proof when the Gale space has dimension at least three.
