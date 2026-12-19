# Cuts at two displacements of the same profile

Samar's binding 500-cell certificate for Erdős #36 uses 17,905 weighted inequalities in nine families. A single balanced vector of cell spins can make **every one** of their slacks zero at any prescribed displacement. In contrast, 29 selected row/displacement pairs cannot all have zero slack on one profile at two displacements half a grid unit apart. Their weighted contribution, averaged over displacement, exceeds $`1/(8\cdot10^{13})`$ in the convention of the signed inequality for $`4\Phi`$. The contribution is small. The distinction gives a way to enforce that different displacements come from the same measurable function. The [unrestricted lower bound](offset-moment.md) already follows from the variance argument on its own. This additional result has an exact case check and awaits independent mathematical review. [Samar's pinned certificate and verifier](https://github.com/jsamar/erdos-min-overlap-record/tree/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint)

## One displacement

Use the cut cells, their lengths $`c_i`$ and their spin integrals $`Z_i`$ from the moment proof, with $`n=500`$. The two endpoint lengths are $`1-u,u`$. At a fixed $`u`$ set both endpoint spins per unit length to $`-1`$. In the 499 interior cells, start at minus and alternate sign on runs of lengths

```text
65 18 8 11 20 20 14 17 7 8 7 22 5 64 8 19 8 15 8 15 17 20 16 21 66
```

The interiors sum to $`1`$, so the full spin has zero integral for every choice of the cut. The profile in this construction is chosen at the prescribed cut. It need not attain a small overlap.

For an odd signed group of $`k`$ unit-bounded variables $`v_i`$ (signs absorbed into the variables), its slack has the form

```math
P(v)=\frac{k-1}{2}+\sum_{i\lt j} v_i v_j .
```

This is affine separately in each variable. On signs $`\sigma_i=\pm1`$ it equals $`((\sum_i\sigma_i)^2-1)/2`$. Thus it vanishes exactly when the signed sum is $`\pm1`$ and otherwise is at least four. When a group has a wrapped variable $`Z_0\pm Z_n`$, select the first endpoint spin with probability $`1-u`$ or the signed last endpoint spin with probability $`u`$. Multilinearity gives the same slack by averaging over the choices. For a boundary product row the slack is $`c_i c_j+sZ_iZ_j`$ with $`s=\pm1`$. A displacement-dependent boundary row is the product of two signed nonnegative factors of the form $`c_i+sZ_i`$. Direct evaluation verifies zero for all nine families on the listed vector. The authoritative polynomial signs and multipliers are in the [upstream matrix verifier](https://github.com/jsamar/erdos-min-overlap-record/blob/82613bdc4a0e85db099864fa772aac2811fbbe6d/c1b_lower_v4_joint/verify_lower_pure_h_v3.py).

## Two displacements

Fix $`0\lt u\lt1/2`$ and compare the coarse grids at $`u`$ and $`u+1/2`$. Their common refinement cuts the board at $`k/2-u`$. Fine bins with indices $`0,\ldots,2n`$ have lengths $`1/2-u,1/2,\ldots,1/2,u`$. At phase $`h=0,1`$, coarse bin $`i`$ consists of the fine bins with indices $`2i-h`$ and $`2i+1-h`$ that lie on the board. The same fine-bin normalized spins generate both coarse vectors.

For each phase, the variables in any one signed group have disjoint sets of fine bins, including when one variable joins the endpoint pieces. The same disjointness holds for the two variables of each selected boundary row. Consequently the sum of the selected weighted slacks is affine separately in **each fine spin**, even though the expressions from different phases use overlapping sets. Its minimum on the box is attained at signs. Ignoring balance in this lower estimate allows the conclusion to apply to every measurable spin profile.

Take any assignment of signs to the fine bins. In a signed group, choose one fine spin from each coarse variable independently, with probabilities proportional to the constituent lengths and with the prescribed endpoint sign in the wrapped variable. To make the slack zero, every such selection must have signed sum $`\pm1`$. For $`k=2r+1`$, this requires each subset of $`r+2`$ variables to avoid both a wholly positive and a wholly negative selection. For a boundary row, each child pair must have sign product $`-s`$. Each forbidden monochromatic selection gives a Boolean clause on the fine spins.

The [checker](check_paired_offsets.py) reads the source rows at the stated indices, checks their weights and constructs these clauses. Each phase separately admits an assignment. Together the 29 row/displacement pairs give 762 distinct clauses on 73 fine bins. Exhaustive branching and propagation of forced literals returns infeasibility in 11 search nodes. A clause with a single literal forces its sign. Opposite forced signs, or an empty clause, close a branch. The two branches on a free sign exhaust its possibilities. Thus for every fine sign assignment some selected row at one of the two phases has a positive contribution.

For a uniform lower estimate put $`t=\min(u,1/2-u)`$. A violated clause from a group involves three or four child choices, since all selected groups have size three or five. At most one is from a wrapped variable with a child length as small as $`t`$. Each other choice has weight $`1/2`$. The probability of the forbidden selection is at least $`t/8`$, including when all its children are interior. It gives slack at least four, so the expected slack is at least $`t/2\ge2t^2`$. A forbidden boundary pair gives at least twice the product of its two child lengths, also at least $`2t^2`$. All other slacks are nonnegative. Each of the 29 weights exceeds $`6/10^{13}`$. The two-phase sum is therefore at least $`2t^2`$ times the minimum selected weight for every fine sign assignment and hence throughout the box.

Let $`J(v)`$ be the sum of all the weighted cut slacks at displacement $`v`$. Integrating $`J(u)+J(u+1/2)`$ over the first half-period counts the full period once. No row is counted twice at the same displacement, and

```math
\int_0^{1/2}2\min(u,1/2-u)^2\,du=\frac1{48}.
```

This proves the claimed integral bound. In the source matrix proof the multiplier times each cut polynomial is subtracted from the matrix and its constant cost is subtracted from the scalar lower bound. Retaining the combined slack has the positive sign on the lower-bound side. The earlier variance improvement and the two-displacement contribution use distinct terms.

## Replay and status

Run the following against the same original JSON used in the [moment proof](offset-moment.md). The source digest and the 29 phase/row indices are fixed in the checker. It uses only the Python standard library. A Boolean solver was used to find the rows and the single-cut assignment. The replay checks both without that solver.

```bash
python3 -I -O -B check_paired_offsets.py /path/to/c1b_lower_v4_joint/cert_global_pure_h_v4.json
```

Sonny and Samar supplied the random-offset inequalities, the odd-group polynomials and the original weights. The new claim concerns their joint tightness across displacements on a single profile. It supplies a finite test for a positive recovery without rerunning the semidefinite optimization. The bound on the true constant and its separate independent-review status are recorded on the [campaign landing page](README.md).
