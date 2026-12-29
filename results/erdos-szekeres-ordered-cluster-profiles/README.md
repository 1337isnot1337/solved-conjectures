# Erdős–Szekeres convex polygon conjecture: ordered clusters

**Status:** Partial result on an open problem.

**Lean status:** partial. [`ErdosSzekeresClusterProfiles.lean`](../../lean/Conjectures/ErdosSzekeresClusterProfiles.lean) proves the exact gluing formulas for caps, cups and convex position with only the standard axioms. The threshold corollary takes the Baek–Balko bound as an explicit hypothesis. The later notes are not formalized. See the [formalization scope](FORMALIZATION.md). The original proofs have author checks. The two additions below have an [internal mathematical review](SLOPE-AUDIT.md). No external refereeing or priority claim.

Exact cap, cup, and convex-position profiles transfer through ordered clusters with uniform mixed orientations. Compatible convex quotients with locally decomposable profiles satisfy the sharp conjectured threshold. The unrestricted conjecture remains open.

**Unrestricted problem.** [Tomás Correia, Theorem 1](https://zenodo.org/records/25154297/files/erdos-szekeres-fourth-root.pdf#page=2) gives the general upper bound $`2^{n+O(n^{1/4})}`$. [Palomar](https://delphi.science/r/palomar/PALOMAR-2026-12-15-000033) reports a Lean check. [Yifan Hu, Guokuan Shao and Guozhen Shen, 22 December](https://arxiv.org/pdf/2612.37321v1#page=1) improve the unrestricted upper bound to $`2^{n+O(\log n)}`$, within a polynomial factor of the conjecture. The exact threshold here uses compatibility of the ordered clusters.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/394)

[Recursive sharp joint profile](RECURSIVE-SHARP-JOINT-PROFILE.md). Compatible convex substitutions preserve the full joint cap–cup–polygon bound, so the sharp threshold holds under iteration.

[Quota bounds and equality](QUOTA-RIGIDITY.md). Sharp size and maximizing block profiles under lower quotas on outward chains.

## Further results

[Arbitrary slopes](ARBITRARY-SLOPES.md). Suppose the representatives are
in convex position and the blocks satisfy the local cap–cup–polygon
bound. For all sufficiently large $s$, if no $s+1$ points are in convex
position then the whole set has at most $2^{s-1}$ points. Local lines
may cut through the representative polygon. The argument supplies no
explicit cutoff and makes no claim about the joint profile of the output.

[Weighted obstructions](WEIGHTED-OBSTRUCTIONS.md). For every fixed
$s\ge3$, a failure of the conjecture at polygon size $s+1$ would
give a weighted obstruction with the smallest possible number of
ordinary points. Every subset of its ordinary points obeys the joint
profile bound. Half-plane inequalities and a restriction on homogeneous
clusters also apply, without assuming convex representatives.

The [audit](SLOPE-AUDIT.md) describes the correction to the circular
count and the [finite checks](check_slopes.py). These results leave the
unrestricted polygon conjecture open.
