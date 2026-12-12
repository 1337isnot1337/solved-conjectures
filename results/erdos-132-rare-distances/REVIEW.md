# Proof audit and finite checks

This is a written partial theorem from Cinna Davis's project, developed by Codex. [Research proof e6833c8](https://github.com/1337isnot1337/solved-conjectures/blob/e6833c8d434c09a35d23844776762182cf468f28/research/erdos-132/rate.md) and [issue 1407](https://github.com/1337isnot1337/solved-conjectures/issues/1407) record the development. The [source note](rate-sources.md) explains the dependence on Mehta and earlier work. This is a self-review. There has been no independent review, external refereeing or Lean verification of the new power bound.

The [additional criteria](middle-distances.md) have a [separate audit](middle-audit.md). Their research commits are [2c385b9](https://github.com/1337isnot1337/solved-conjectures/commit/2c385b9d6ae0179c7bb53c5bd1d9cbe8f2502a09) and [bc9bd7a](https://github.com/1337isnot1337/solved-conjectures/commit/bc9bd7ad09f5c4899b5838f27ced1443371f0401). They use a direct geometric argument independent of the asymptotic proof.

## Points checked in the proof

* The argument assumes few rare distances only in a proof by cases. The bound on the total number of lengths comes from counting **unordered** pairs. It allows up to $`K`$ rare lengths in addition to the rich ones.
* In the circle argument the cosines can be affinely identical only for equal unordered radius pairs. The last extra family of distances uses a pin from a different positive radius. The overlap error has exponent $`2/3+4/16=11/12`$, below $`15/16`$.
* The isometry count uses direct maps. Recording the sign of the determinant in the type distinguishes mirror images. The possible center of a rotation is omitted when taking many distinct images of one point.
* A triple in Section 3 consists of sites of the original configuration. Only the auxiliary count of halfspace cuts uses a perturbation. For five contacts on a line the additional pin need only see three of them, because those three determine the separations of the original pins up to finitely many choices.
* Each conflict in Section 4 uses a contact selected from a 2-core, but adjacency to a competing center is tested in the full graph of the top $`J`$ distances. The original graph is kept intact when discarding incidences. In Section 5 this ensures that the other neighbor at the same radius is still available.
* For a remaining pair in Section 6 just one member has to fail (9). Its equal-radius partner then obeys the same upper bound on radial displacement. The shortest contact is still available in (5) if its pair has been discarded.
* The exponent comparison with the least slack is $`24\cdot672=16128\lt16384`$. Thus the exceptional-edge estimate is $`o(n)`$. The last step needs $`J(K+1)^4\ll J^3`$, which follows under $`K\le\sqrt J`$.

## What the executable checks

Run `python3 -I -O -B results/erdos-132-rare-distances/verify.py` from the repository root. Only the standard library is needed.

The [checker](verify.py) tests the recovery calculations of Section 3. For all 230 five-point subsets of a four-by-three grid with no three collinear, it forms the observed data with three fixed noncollinear pins, checks the singular quadratic corresponding to their actual Gram matrix, finds the kernel direction by maximal minors and verifies that the cubic has nonzero leading coefficient. It also recovers all three squared separations in 3,150 configurations of collinear contacts and two pins with distinct projections, by rational divided differences.

These are finite arithmetic tests. The universal incidence, separation and growth estimates use the [written argument](rate.md).
