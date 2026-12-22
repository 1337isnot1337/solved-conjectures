# Malen's five-colour sphere question

[Written proof](proof.md) · [Lean proof](../../lean/Conjectures/SphereFiveMain.lean) · [Sources and author audit](audit.md) · [Exact checks](verify.py) · [Issue 1744](https://github.com/1337isnot1337/solved-conjectures/issues/1744)

**Answer.** Yes. For some $`\epsilon>0`$ the measurable chromatic number for unit chord length is exactly five on every two-sphere of radius

```math
 1/\sqrt3-\epsilon\lt r\le1/\sqrt3.
```

In particular $`r=1/\sqrt3`$ answers [Greg Malen's question in Section 5](https://arxiv.org/pdf/1412.2091v1#page=8). At this radius the upper bound of five is due to Straus, as recorded by [Simmons](https://doi.org/10.1017/S1446788700019315). The lower bound allows an uncovered null set and holds for every $`r\ge1/\sqrt3`$ except $`1/\sqrt2`$. It leaves the ordinary chromatic number at $`1/\sqrt3`$ open.

**Idea.** At the example radius, neighbours of a point form a circle on which opposite points are a unit apart. If a positive-length family of these circles used two fixed colours, the splitting of a tangency between nearby circles would force a division into monochromatic semicircles. Two typical circles of the same orientation then disagree about the colour of their second intersection. This restricts how many colour classes can have positive area near a point. A cover of the sphere of multiplicity at most two would force the identity map to factor up to homotopy through a graph.

## Verification

Lean proves the full theorem in [this module](../../lean/Conjectures/SphereFiveMain.lean).

- `measChromatic_eq_five` states that the measurable chromatic number is five for every $`r`$ in an interval $`(1/\sqrt3-\epsilon,1/\sqrt3]`$. Colour classes are measurable for completed surface area.
- `four_leave_area` covers every $`r\ge1/\sqrt3`$ except $`1/\sqrt2`$. Four measurable sets with no two points a unit apart leave a set of positive area uncovered.
- `five_suffice` gives a Borel colouring with five colours at every radius up to $`1/\sqrt3`$.

The formal proof follows the [written one](proof.md) with these changes.

- A nonzero quaternion $`g`$ stands for the point $`gi\bar g/|g|^2`$ of the unit sphere. Lebesgue measure on the quaternions replaces surface measure and the rotation group, and [null sets are transferred](../../lean/Conjectures/SphereFiveHopf.lean) at the end.
- [Lifts of circle-valued maps](../../lean/Conjectures/SphereFiveTopology.lean) on the three-sphere replace the map through a graph in Section 5.
- For radii below $`1/\sqrt3`$, a [bound on averages over two steps](../../lean/Conjectures/SphereFiveCompact.lean) and [weak limits](../../lean/Conjectures/SphereFiveInterval.lean) replace the compact operators in Section 6. Lean proves that the uncovered area is positive at each of these radii. The uniform lower bound stated at the end of Section 6 is not formalized.

The written proof has author review, with no independent mathematical review or external refereeing. The [finite checks](verify.py) cover selected exact geometric identities.
