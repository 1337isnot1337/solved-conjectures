# Simultaneous estimates in one round

This proves the concentration assertion used in [Section 5 of the proof](PROOF.md). Fix the current state and the fractional matchings before the round. The only random variables are the independent proposals, one per remaining row. All references to groups, forbidden labels and neighborhoods here use the notation of that proof.

## 1. Bounded differences

For a statistic $Z$, let $c_z$ be an upper bound for its change when just the proposal of row $z$ is changed. We bound the Euclidean norm of this vector. Different sources of change can be estimated separately and the resulting norms added by the triangle inequality. For example, to compare two sums of products of indicators and weights, first change the indicators with the weights fixed, then change the weights with the indicators fixed. The bounds below are uniform over the other factors in these comparisons.

There are two basic observations.

- Changing the proposal at $z$ can change acceptance only at $z$, its at most $d$ neighbors, and at most two other rows. For a collision at the old or new label to change another row's acceptance, that row must be the unique other proposer there. Thus $O(d)$ row or label removal indicators change, counting also a change of label at $z$. The updated weights of at most $d$ rows change, since only neighbors of $z$ are affected.
- In any single updated row at most $4qB$ entries can change. The survival factors and cutoffs used to compute the possible nonzero values are fixed before the proposals. An entry can change only if a forbidden pair involves the old or the new proposed label. The same support bound holds for changes to the potentials. The magnitudes of weights and potentials are at most $K$.

For $J'_{Ai}$ use the auxiliary sum $J^0_{Ai}$ which keeps a summed neighbor $y$ only if $y$ made **no proposal**. It still requires that the row $x$ and the label $j$ were not removed, with the same updated weights. We have $J^0_{Ai}\le J'_{Ai}$ pointwise. For each statistic other than $k'_x$, with this replacement, we show that the norm is $O(d^{-0.45})$. Constants and all claims here are for sufficiently large $d$.

**Group counts, column potentials and column products.** For $s'_A,f'_{iA},c'_i,C'_{ik}$, only $O(Bd)$ coordinates can matter. Indeed, to determine acceptance of rows in $A$ one uses the group and the neighbors of those rows. The same coordinates determine the weights there. Each change costs at most $O(dK^2/(qB))$ after normalization, using the first observation. Thus the norm is at most

```math
O\left(\sqrt{Bd}\frac{dK^2}{qB}\right).
```

The same bound applies to changes of just the label removal indicators in a fixed group in any sum where the coefficient per label is at most $O(K^2/(qB))$. This statement concerns only the removal indicators. The coefficients themselves may depend on the proposals and are handled separately.

**Row potentials and the edge statistic.** For $r'_x$ the label removal term is covered above. For $D'_{xy}$ fix either of the two label sets. Each label there has at most $2qB$ forbidden partners in the opposite set, so its coefficient is at most $2K^2/B$. Apply the same bound twice. Changes to the weights in these statistics have only $2d$ possible coordinates, and affect at most $4qB$ entries per updated row. For the edge statistic, each affected entry is paired with at most $2qB$ entries on the opposite side before division by $qB^2$. For the potential we divide by at least $B$. In either case the additional norm is at most

```math
O(\sqrt d\, qK^2).
```

**The auxiliary statistic $J^0_{Ai}$.** First deal with changes of the removal indicators of the summed labels $j$. For each fixed oriented edge $xy$ with $x\in X_A$, these have the form of a single group sum with coefficients at most $K^2/(qB)$, multiplied by $1/(dB)$. There are at most $2Bd$ such edges. Adding their norms costs at most twice the single-group bound, irrespective of any overlap of the sets of proposals on which they depend.

For changes to the weights and the two row indicators, only $O(Bd^2)$ coordinates matter. The indicator at $x$ needs the proposals in $A$ and at its neighbors. The indicator at $y$ needs just the proposal of $y$ itself. Updating the weights uses proposals at neighbors of $x$ and of $y$. This is why we made the auxiliary replacement. Changing one coordinate affects $O(d)$ queried rows in these factors and weights. Each such row is incident to at most $d$ summands indexed by an oriented edge. Each such summand after summing $j$ is at most $2qB K^2$ before division by $dq B^2$. This gives an additional norm at most

```math
O\left(\sqrt{Bd^2}\frac{dK^2}{B}\right).
```

All the displayed bounds are $O(d^{-0.45})$ by the chosen powers of $d$. McDiarmid's bounded differences inequality now bounds the probability of deviation from the mean by more than $\nu=d^{-0.27}$ by $2\exp(-\Omega(d^{0.36}))$ for each statistic so treated.

## 2. Proposals and rejections around one row

For a fixed row $x$, write $U=N_R(x)$. With failure probability at most $\exp(-\Omega(d^{0.3}))$, the following two facts hold.

1. The number of proposals in $U$ is at least $\theta|U|-d\nu$.
2. There are at most $4d^{0.79}$ rejected proposals in $U$.

The first follows from Hoeffding's inequality for at most $d$ independent indicators. To prove the second, first count proposals involved in a collision. The vertices of $U$ lie in distinct groups, hence collision events for these rows depend on disjoint sets of proposals. Each has probability at most $\theta^2$. By the Chernoff bound the count exceeds $d^{0.79}$ with probability $\exp(-\Omega(d^{0.79}))$, since $d\theta^2=d^{0.75}$.

For the other type of rejection, first expose all proposals outside $U$. As $H$ is triangle-free, all neighbors of every $y\in U$ are outside $U$. The number of incidences from $U$ to rows that have proposed is at most $2\theta d^2$ except with probability $\exp(-\Omega(\theta d))$. Indeed, the count divided by $d$ is a sum of independent proposal indicators with coefficients in $[0,1]$ and expectation at most $\theta d$. Apply the exponential moment bound for a sum of independent variables in $[0,1]$.

Conditional on any such good exposure, the events that $y\in U$ proposes a label conflicting with an exposed neighbor are independent across $y$. Each exposed incidence contributes at most $\theta L/d$ to the conditional probability by the bound for $a_{yi}$ in Section 3 of the proof, with the roles reversed. Their total conditional expectation is at most $2\theta^2 d L=2d^{0.77}$. Another Chernoff bound gives the second fact by a union bound with the collision estimate.

The first two facts imply $k'_x\le(1-\theta)k_x+\nu+4d^{-0.21}$, as required. They also allow us to put back the rejected $y$ in the auxiliary statistic. For each $x\in X_A$, at most $4d^{0.79}$ terms indexed by its neighbors have to be restored. Each contributes at most $2qB K^2$ before normalization. Thus, if the estimates hold at all relevant rows,

```math
0\le J'_{Ai}-J^0_{Ai}
\le\frac{2B\cdot 4d^{0.79}\cdot 2qB K^2}{dq B^2}
=16d^{-0.21}K^2=o(\eta).
```

The upper bound $J'_{Ai}\le\mathbb E J'_{Ai}+\nu+o(\eta)$ follows from concentration of $J^0_{Ai}$ and the pointwise comparison. This avoids a bounded differences estimate involving every possible collision partner of every neighbor of $A$.

## 3. Simultaneous choice

Root each requirement at the group of its fixed row, label or edge endpoint, choosing $A$ for the group statistics. This includes the two neighborhood requirements in Section 2 above for each remaining row. The input proposals for any requirement are confined to groups within distance at most three of its root in the auxiliary graph. This holds even for label removals, since testing if a label was used needs proposals in its own group and groups adjacent to it. The number of requirements at a group is bounded by a fixed polynomial in $d$, since the group size is at most $2B$ and the auxiliary degree is at most $2Bd$.

Combine all failures with one root into a single bad event. A dependency graph joins roots at distance at most six, of degree at most a polynomial in $d$. The individual probabilities are bounded by a polynomial times $\exp(-\Omega(d^{0.3}))$. The symmetric Lovász local lemma gives a choice with no failures. This argument is conditional on any fixed admissible state at the start of one round. It requires no independence between successive rounds.
