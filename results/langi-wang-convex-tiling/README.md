# Lángi–Wang’s disk-average question for convex tilings

**Lean status:** partial. The lower mean number of geometric sides is at most six and the upper mean can be infinite. The additional junction-counting and isoperimetric assertions remain outside these proofs. [Proofs and attribution](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/mission-statements-20261226.md#rank-141).

Count the sides of every tile lying wholly inside a disk, and take their mean. Suppose that every tile contains a disk of some fixed positive radius and that the ratio of circumradius to inradius has a common upper bound. As the observation disk grows, **the lower limit of the mean is at most six, while the upper limit can be infinite**. Both conclusions hold for geometric sides and for edges split at genuine junctions. This answers all parts of Lángi and Wang’s published Question 5.1. [Original question](https://doi.org/10.1093/imrn/rnaf372) · [Proof](PROOF.md)

The two limits can differ because a disk can just enclose a few tiles with many sides while excluding a whole ring of adjacent tiles. The proof constructs such disks at arbitrarily large scales. In every tiling satisfying the assumptions, the radii where the mean exceeds six by a prescribed positive amount have logarithmic density zero. [Density theorem](LOG-DENSITY.md)

A consequence for Euclidean convex tilings with tile diameters bounded below is that the least possible supremum of perimeter squared divided by area is $`8\sqrt{3}`$. The regular hexagonal tiling attains it. Without convexity the hexagonal tiling is not optimal: John Seamons, Zenodo, created 10 October 2026, [doi:10.5281/zenodo.23288280](https://doi.org/10.5281/zenodo.23288280), answered the general form of the Steinhaus problem negatively. [Convex minimax proof](PROOF.md#convex-minimax-isoperimetric-corollary)

Cinna Davis wrote the proof. The project independently reviewed the mathematics using Codex. The result has a written proof and no external referee report. Run `python3 check_sectors.py` from this directory to reproduce the finite coordinate check of the construction. [Review](REVIEW.md) · [Literature and attribution](LITERATURE.md) · [Checker](check_sectors.py) · [Issue #361](https://github.com/1337isnot1337/solved-conjectures/issues/361)

## External Lean proof of a mission statement

[An admissible tiling with arbitrarily large circular side averages](../../integrations/prove2me/missions/langi-wang-convex-tiling/unbounded-upper-mean.lean) · [Lean proof](../../integrations/mission-proofs/unbounded_upper_mean.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## External Lean proof of the mission goal

[Lower average at most six and infinitely many low-sided polygons](../../integrations/prove2me/missions/langi-wang-convex-tiling/goal.lean) · [Lean proof](../../integrations/mission-proofs/lower_mean.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the lower limit for geometric sides. Lángi and Wang count edges split at junctions, which can be more, so the statement is weaker than their question. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).

## Prove2Me submissions

- [Lower average at most six and infinitely many low-sided polygons](../../integrations/prove2me/missions/langi-wang-convex-tiling/goal.lean) · [@vincentmele](https://prove2.me/submissions/91e3ff0a-c00d-40aa-a783-1a3234042ec0) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/langi-wang-convex-tiling.lean)

  For compact convex plane tilings with inradii bounded below by a positive constant and bounded circumradius-to-inradius ratio, every tile has finitely many extreme points, infinitely many have at most six, and the mean geometric side count over tiles wholly inside centered disks has lower limit at most six. Jaaaayden used Claude Opus 5.6 in an automated harness to formalize the geometric-side bound from Cinna Davis’s proof. @vincentmele ported it by renaming the final theorem. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/444220c5cb046163abfc14c0af471a73c600c1fa/integrations/mission-proofs/lower_mean.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
