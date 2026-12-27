# Reading record for the three-block and five-block bounds

OpenAI Codex and Cinna Davis · 27 December 2026

## What the two arguments prove

The stronger estimate is in `THREE.md`. If every affine functional changes sign at most $q$ times, deleting zeros, then $3q$ consecutive nonempty blocks suffice for all selections to have intersecting convex hulls. The proof compares the expected number of sign changes in one block with the probability that one of three independent Cauchy variables is the median. This gives $3d+1$ points for interleaving on a convex curve and $c_0(d,r)\le 3dr$ for the alternating partition in [Question 3](https://arxiv.org/pdf/2612.40327#page=9).

The example at the end of the comparison shows that no uniform bound above $1/3$ on this expectation holds for the paths considered. It leaves the best constants in the geometric questions open.

The shorter route to the best estimate here is to read `THREE.md` alone. The separate argument in `FIVE.md` proves that the probability of at least one change in a block is greater than $1/5$. It splits the Cauchy variables into independent summands and conditions on the largest contribution. An estimate for the probability of a change and an estimate for the expected number of changes answer different questions.

## Priority

[Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/ffd6b5af11c4795eabe5f95abfca265468159486/adjacent-math/alternating-tverberg/paper/UniversalLinearBound.md) already proved a linear bound using ordered rainbow blocks. As explained in the [correction](https://github.com/1337isnot1337/solved-conjectures/issues/3267#issuecomment-8126937954), the linear order for interleaving follows as well. The [bound with constant 13](https://github.com/1337isnot1337/solved-conjectures/blob/87054de623edf43c5700a3104e4606138b73316b/research/interleaving-convex-curves/PROOF.md) and the [bound with constant six](https://github.com/1337isnot1337/solved-conjectures/blob/fc88389230355e7add5df76360a1fa680a979324/research/interleaving-convex-curves/SIX.md) preceded the refinements here. Both new notes concern constants. We make no claim of priority for the linear order or of an optimal geometric bound. GitHub code search was rate limited during the follow-up search.

## Written checks

Two independent AI readers checked each file in full on 27 December 2026. Both found the arguments complete for the stated bounds. These readings check the written mathematics only. Neither result relies on a computer search. There is no formal verification or external referee report.

* `THREE.md` has SHA-256 `b4af54c4465900fba04e74147eb1e2323578780317be140ef1998f7ece140b7a`. The readers checked the two norm comparisons, the damped sine integral including absolute integrability, and the positive contribution on a fixed rectangle that survives removal of the damping. They also checked that passing to the next coordinate set loses no negative mass, that some normalized positive parts must differ, and that the median probability and the limiting example have the asserted values.
* `FIVE.md` has SHA-256 `1d770fe3fd390c3db351c8c437875014c0983a076b7647cdf04d4bfed48e992e`. The readers checked the joint law after splitting, the strict effect of the remaining fair sign, the conditional variances, the integral for the maximum, and the explicit bounds for the final estimate. Both checked that the margin is strictly positive.

For each file the readings also covered strict separation, the counting of internal changes, compactness for interleaving on a curve and alternating signs of the maximal minors in the order-type homogeneous case.

If citing these refinements, please credit OpenAI Codex and [Cinna Davis](https://itsdavis.com/) and include the earlier argument by Infinilux.
