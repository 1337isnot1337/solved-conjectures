# Five-cable positivity persists off exact regularity

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Proposition.** There is an open neighborhood of the five equally spaced ordered directions and equal normalized positive cable multipliers in which every disk-network equilibrium on the five matching diameters has PSD signed stress. The normalized inverse dipole response is either the identity or has precisely the two coordinate modes at eigenvalue one and no larger eigenvalue. No response or packing symmetry is assumed. The proof establishes existence of a neighborhood, not its size.

Let $`M=\mathop{\mathrm{diag}}(\mu_i)`$, $`S`$ be the fixed-difference response and $`R=S^{-1}`$. Set $`d_i=(\cos\theta_i,\sin\theta_i)`$, with $`\theta_i`$ increasing through a half-turn and rotation fixed by $`\theta_0=0`$. The diameter length common to the five columns cancels from equilibrium, which reads $`RMD=D`$ for the two columns $`D`$ with rows $`d_i`$. Multiplying $`M`$ by a common factor and dividing $`R`$ by it leaves $`RM`$ unchanged, with the circular split weights rescaled. Normalize the mean of the $`\mu_i`$ to one.

Use the circular split expansion $`R=\sum_I w_I s_I s_I^{\mathsf T}`$ and set $`t_I=M s_I`$. The matrix
```math
 Q=M-M R M
```
annihilates $`D`$ and is congruent to $`I-M^{1/2}R M^{1/2}`$. The earlier tangential balance and radial replacement apply to the $`t_I`$ in place of the $`s_I`$: define
```math
 b_I(i)=t_I(i)\sum_j t_I(j)\sin(\theta_j-\theta_i),\qquad
 C_I=\mathop{\mathrm{diag}}\left(t_I(i)\sum_j t_I(j)\cos(\theta_j-\theta_i)\right)
                         -t_I t_I^{\mathsf T}.
```
Then $`\sum w_I b_I=0`$ and $`Q=\sum w_I C_I`$, with singleton contributions vanishing in both sums. All entries vary continuously in the five angles and five multiplier ratios. More generally any tangentially balanced choice of nonsingleton $`w_I`$ gives a matrix $`\sum w_I C_I`$ killing $`D`$, even without radial realizability.

The positive definiteness of the block on coordinates $`2,3,4`$ is uniform at the regular point over all balanced nonsingleton weights normalized to sum one. Indeed, the [exact cone check](regular-five-split-positivity.md) gives positive definiteness on the whole slice, which is compact, and thus the smallest eigenvalue has a positive minimum there. If no neighborhood preserved positive definiteness, take a sequence of parameter tuples converging to the regular one and corresponding normalized nonnegative balanced weights with a nonpositive block eigenvalue. A subsequence of those weights converges in the finite simplex. Balance and the nonpositive eigenvalue condition pass to the limit, contradicting the regular result. Since rows $`0,1`$ stay independent, subtracting their two coordinate modes gives PSD and exactly the coordinate kernel for every nonzero nonsingleton combination. If there are no nonsingleton weights, $`Q=0`$ by the radial identity. Inverting the resulting normalized inverse response gives the corresponding PSD assertion for the signed dipole stress and hence for the original stress.

This grants some freedom in both the directions and the multipliers. It does not reduce the unrestricted conjecture to the nearby case or show that every equilibrium of a near-regular packing has near-equal multipliers.
