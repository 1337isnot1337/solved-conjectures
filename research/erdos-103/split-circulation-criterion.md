# A winding-one circulation criterion for matching stresses

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This gives an analytic PSD criterion for arbitrary numbers of matching cables, directions and multipliers, subject to a restriction on the induced circulation. In particular it works when the circular resistance splits have terminal intervals of length at most two.

## From split weights to a directed circulation

Use the [circular split expansion](circular-split-dipole-positivity.md) of the inverse response $`R=S^{-1}`$. Write $`M=\mathop{\mathrm{diag}}(\mu_i)`$ for the positive cable multipliers, $`D`$ for rows $`d_i=(\cos\theta_i,\sin\theta_i)`$ in increasing angular order, and $`\theta_m=\theta_0+\pi`$. The matrix $`Q=M-MRM`$ kills the two columns of $`D`$ by equilibrium, and is congruent to $`I-M^{1/2}R M^{1/2}`$. By radial replacement as in the [near-regular note](robust-five-split-positivity.md), $`Q`$ is the sum of the corrected split matrices.

Extend labels by $`\theta_{i+m}=\theta_i+\pi`$ and extend a real scalar test vector by $`v_{i+m}=-v_i`$. In an interval of $`k`$ consecutive terminals, $`k\le m`$, expand its corrected quadratic form into unordered pairs of distinct positions in the interval. Each contributes
```math
 \beta_{ij}\big(\cos(\delta_{ij})(v_i^2+v_j^2)-2v_i v_j\big),
 \qquad \delta_{ij}=\theta_j-\theta_i\in(0,\pi),\qquad
 \beta_{ij}=w_I\mu_{i\bmod m}\mu_{j\bmod m}\ge0,
```
choosing the lifts $`i<j<i+m`$ from that interval. The singleton terms cancel. For intervals wrapping past the end, this lifted formula includes the correct signs on the cross term because position and test data both change sign across a half-turn. Shifting both lifts by $`m`$ leaves the value unchanged.

Aggregate equal arcs $`i\bmod m\longrightarrow j\bmod m`$ of the forward half-turn circle, adding their $`\beta_{ij}`$. Opposite arcs are kept distinct. The tangential component of equilibrium is conservation of the nonnegative flux $`F_{ij}=\beta_{ij}\sin\delta_{ij}`$ at every vertex: each pair sends this amount at its earlier lifted site and receives it at its later site, since the sine changes sign between those two tangential terms. Thus
```math
 v^{\mathsf T}Qv
   =\sum_{ij}F_{ij}
       \left(\cot(\delta_{ij})(v_i^2+v_j^2)
                         -2\,\csc(\delta_{ij})v_i v_j\right).
```

## Winding one implies PSD

Suppose the flux can be expressed as a nonnegative sum of directed cycles each winding exactly once around the half-turn circle. On any one such cycle, follow lifted indices from its first site $`i`$ to $`i+m`$. Interpolate the prescribed values continuously on successive angular gaps by the unique solution $`f''+f=0`$ with the given endpoint values. It exists since each gap has length in $`(0,\pi)`$. At the end the value is the negative of the start, so extend $`f`$ to a $`2\pi`$-periodic function by antiperiodicity. Integration by parts on each interpolated segment gives
```math
 \int_{\theta_i}^{\theta_i+\pi}(f'^2-f^2)\,d\theta
   =\sum_{\text{cycle}}\left(\cot(\delta)(v_i^2+v_j^2)
                                  -2\csc(\delta)v_i v_j\right).
```
The integral is nonnegative by the periodic mean-zero Wirtinger inequality (antiperiodicity gives zero mean and the full-circle integral is twice this one). Equality requires a single first harmonic, $`f(\theta)=a\cos\theta+b\sin\theta`$. Thus every cycle in the proposed decomposition contributes a PSD form, and so does $`Q`$. This tests the original stress by congruence and inversion and does not assume rotational symmetry.

In particular, if every split is represented by a terminal interval of length at most two, the only nontrivial arcs connect consecutive labels forward, including the sign-flipped wrap. Conservation gives a common flux on these arcs. Either this flux is zero, in which case $`Q=0`$, or the only cycle goes once around and contains every label. In the latter case the equality statement yields exactly the two coordinate modes. The winding-one proof does not automatically apply to general split expansions: a directed circle circulation may contain cycles with winding greater than one, for which the interpolation interval is longer and the same Wirtinger bound is not available.

## Projective invariance of the balance test

A separate simplification applies also with long intervals. For each label set $`p_i=\mu_i d_i`$, with the same signed circular indexing. For a given matrix $`R`$ from the split cone, the generalized tangential balance equations say $`\sum_j R_{ij}p_j=c_i p_i`$ for real scalars $`c_i`$. When this holds the radial-corrected matrix in these weighted coordinates is $`\mathop{\mathrm{diag}}(c_i)-R`$; it is congruent to $`Q`$ at equilibrium. Applying the same invertible planar linear map to every $`p_i`$ preserves both the allowable balance weights and the scalars $`c_i`$, because the balance equations are vector identities. Orientation-preserving maps preserve the signed cyclic order. In particular the [regular five-dipole cone test](regular-five-split-positivity.md), which checked all tangentially balanced weights rather than only weights giving radial coefficient one, proves the same positivity and kernel dichotomy throughout the projective orbit of those five equal-length ordered vectors, and in a neighborhood of that orbit. This permits large changes in angles and multiplier ratios provided the weighted direction vectors undergo (or are near) a common linear deformation.
