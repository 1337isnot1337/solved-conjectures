# Projection envelopes for separated cells

Partial work on [Erdős–Davies #657](https://www.erdosproblems.com/657), tracked in [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This is a planar constraint on the [shared-palette coarse graph](coarse-structure-shared-palettes.md). It is not a resolution of the conjecture.

## A translation envelope forced by a linear cross palette

Let $`A_i,B_i`$ be disjoint sets of $`m_i\to\infty`$ points each, with all distances distinct within each cross row and column. Their centroids are at separation $`L_i`$. Let $`h_i>0`$ bound both diameters, with $`h_i/L_i\to0`$. Along the direction from the centroid of $`A_i`$ to the centroid of $`B_i`$, take centered longitudinal coordinates $`x_p,y_q`$ in units of $`h_i`$. Thus the coordinates lie in $`[-1,1]`$. Pass to a subsequence on which the empirical laws converge to $`\alpha,\beta`$, and on which the compact sets of all observed coordinates converge in Hausdorff distance to $`X,Y`$, respectively. Rare pins can belong to $`X,Y`$ even if they carry zero empirical mass.

If the number of exact cross distances is at most $`Cm_i`$, then there is a finite positive measure $`\nu`$ of mass at most $`C`$ on the normalized squared-distance axis such that
```math
 \nu\ge (\tau_{-x})_*\beta \quad (x\in X),\qquad
 \nu\ge (\tau_y)_*\check\alpha \quad (y\in Y).
```
Here $`\tau_v(z)=z+v`$ and $`\check\alpha`$ is the reflected law of $`-x`$. In particular:

1. **An atom on one side forces finite support even among all pins on the other side.** If $`\beta`$ has an atom of mass $`b>0`$, then $`|X|\le C/b`$. In particular, an atom on one side and infinitely many limiting projected pin locations on the other are incompatible with a linear cross palette.
2. **Positive Lebesgue measure of the pin set forces an absolutely continuous law on the other side.** If $`X`$ has positive Lebesgue measure, $`\beta`$ is absolutely continuous. In particular, if either empirical projection law has a nonzero absolutely continuous component, then **both** empirical laws are entirely absolutely continuous.
3. Independently of singularity, any concentration $`b`$ of $`\beta`$ in an interval $`I`$ forces $`C\ge kb`$ if $`X`$ contains $`k`$ points mutually more than $`|I|`$ apart. The analogous finite bound, before passing to limits, allows an additional $`O(h_i/L_i)`$ buffer in the spacing.

**Proof of the envelope.** For $`p,q`$ in the two cells, write $`u,v`$ for the displacements from their own centroids and $`e`$ for the unit vector joining the centers. Normalize positive squared cross labels by subtracting $`L_i^2`$ and dividing by $`2L_ih_i`$. Then
```math
 z_{pq}
 =y_q-x_p+\frac{|u-v|^2}{2L_ih_i},\qquad
 \left|\frac{|u-v|^2}{2L_ih_i}\right|\le 2h_i/L_i .
```
Put mass $`1/m_i`$ at every distinct normalized label. These measures have bounded mass and fixed compact support for all large $`i`$; pass to a weak limit $`\nu`$. For every pin, its exact distance row or column is distinct, so the full normalized palette measure dominates that pin's empirical measure. Given any $`x\in X`$, take a pin sequence with $`x_p\to x`$. Its normalized row converges weakly to $`(\tau_{-x})_*\beta`$ by the uniform error above. Integrating any continuous nonnegative test function proves domination in the limit. Columns are identical with the stated reflection. This works for every $`x`$ with the same $`\nu`$; the palette subsequence does not depend on $`x`$.

For claim 1, an atom at $`y_0`$ requires mass at least $`b`$ at each distinct point $`y_0-x`$. For claim 3, the translated intervals $`I-x`$ are disjoint, and each has mass at least $`b`$ under $`\nu`$. Finitely, take an interval containing at least $`bm_i`$ target projections and pins whose $`x_p`$ are separated by more than its width plus twice the uniform error bound. Each chosen pin contributes at least $`bm_i`$ different labels in disjoint intervals, proving $`k b m_i`$ directly.

For claim 2, let $`\sigma`$ be the singular part of $`\beta`$, supported on a Borel null set $`N`$. For almost every $`w\in\mathbb R`$, $`\sigma(N+w)=0`$ by Fubini, since for each fixed point $`z`$ the set of $`w`$ such that $`z\in N+w`$ has Lebesgue measure zero. If $`X`$ has positive measure, choose any finite number $`k`$ of distinct $`x_j\in X`$ whose pairwise signed differences all avoid the exceptional null set (at each choice remove a finite union of null translates). Then the translates $`(\tau_{-x_j})_*\sigma`$ are mutually singular. On each translated null support remove the other translated supports; this retains that measure's full mass on pairwise disjoint sets. Since $`\nu`$ dominates each of these measures, $`C\ge k\sigma(\mathbb R)`$. Arbitrary $`k`$ makes $`\sigma=0`$. If $`\alpha`$ has any absolutely continuous component, $`X`$ has positive measure, so $`\beta`$ is entirely absolutely continuous. Then $`Y`$ has positive measure and the column version gives the assertion for $`\alpha`$.

## Partial palettes and the crowded-cell application

There is a direct version for the heavy incidences from the previous checkpoint. Assume only $`\alpha`$ atomless (no full bound on cross distances) and choose any list of $`O(m_i)`$ exact distance labels. Let $`B_i'`$ consist of any targets whose $`y_q`$ lie in an interval of width $`w_i=o(1)`$, possibly moving. Then the chosen labels occur on only $`o(m_i^2)`$ cross edges from $`A_i`$ to $`B_i'`$.

Indeed, at a specified exact normalized label $`z`$, all participating source $`x_p`$ lie in a translated interval of length at most $`w_i+4h_i/L_i=o(1)`$. An atomless weak limit on a compact interval implies that the supremum count of source points in any such interval is $`o(m_i)`$: otherwise its center converges along a subsequence and the limit law has an atom there. Each source participates at most once at that exact distance. The bound is uniform over labels and windows, so summing over $`O(m_i)`$ labels proves the claim. In particular, one entire projected cell collapsing to a point cannot form a rich coarse edge with a projected atomless cell when the offset's palette has $`O(m_i)`$ labels. The same applies if all but $`o(m_i)`$ of that cell lie in a fixed number of narrowing projection intervals.

This uses only the first-order Euclidean formula and exact distinctness at pins, not full saturation or a bound on the distances internal to either cell. Both normalized projection laws may be atomic, or both might be diffuse; the lemma does not exclude those situations. Nor does it force the required projection mismatch for any shift in a general occupied-cell block. The [near-saturated block analysis](near-saturated-cross-blocks.md) controls missing-palette moments at a different, finer scale: when the first-order projections collapse on both sides, the new envelope can be trivial. The prior-art check included [Pach–de Zeeuw](https://arxiv.org/abs/1308.0177) and [Sheffer–Zahl–de Zeeuw](https://arxiv.org/abs/1308.5620); their exact curve-containment hypotheses are not used here.

A finite integer-arithmetic check generated 1,000 separated-rectangle inventories. In the 766 with distinct cross distances in each row, the disjoint projection bands forced all 72 entries to be distinct, as predicted. This checks the finite band separation, not the weak-limit arguments.
