# Written reviews

## Review of the discrete equivalence

Two other Codex readers independently checked the written argument on 27 December 2026 UTC. Both read the complete file with SHA-256 `ea07e10093a6947fd38c55edd8f899fd230e9a8497c5aa5fe8f5100cb0ddb026`, available at https://github.com/1337isnot1337/solved-conjectures/blob/bf27b7510fc0f899e8d4fec932b6f23f1e1f7ef8/research/guth-level-components/MODEL.md .

* Reader 05 compared Question 8.7.3 and the functional in §8.7(b) of Burns and Matveev with the closed-surface statement. In the reverse direction the reader checked mixed triangles, connectedness through corner identifications, tied midpoint heights, the two-face unfolding and counting near the cone points. The reader also checked localization at simultaneous saddles, the charge for the most recently glued edge, the polar smoothing, the edges between sectors, length convergence and skinny triangles.
* Reader 23 checked the two-circuit bound, the small contributions from earlier saddles, the first-order expansions, the angular interpolation through profiles with simple zeros and the slow radial variation. The reader checked uniform control through a quadratic critical point, smoothing across the seams, passage to a connected limit and the converse estimate using tubes, including the error at the original vertices.

Neither reader reported a blocking mathematical error. Both checked the equivalence only. The estimates in the question itself remain open. The reviews are internal written checks and do not constitute a novelty audit or formal verification.

The convention in the proof is that a Morse function has nondegenerate critical points. If one also requires different critical values, small independent additive perturbations constant near each critical point and cut off in disjoint regular annuli suffice. For a fixed function the annular gradients stay bounded away from zero under such small perturbations. The length bound changes by arbitrarily little by the regular-arc convergence and quadratic-disk estimate used in the proof. Similarly, going from an infimum bound to an actual function can cost an arbitrarily small additive multiple of the square root of the area.

## Review of the cut-system bound

Reader 23 checked all five sections of the proof with SHA-256 `54aec4c3c1ad3f93674b665e7b93dc7d1039e28af685f769f6236c6ae0acce0a` on 27 December 2026 UTC. The reader checked the reflection classes of interval pairs, the transverse arc proving nonseparation, connectedness of the unused bands before the disk cap, the two planar pieces joined along one interface, and the sum over genus drops. The check included the contour construction, small numbers of holes, the net and its radii, the homology argument for cellularity, and gluing along the tree of thick components. The reader reported no mathematical objection, assuming the standard thin decomposition, geodesic tightening and surface classification. This review addressed the proof of the upper bounds and made no claim of optimality or priority.

Reader 15 separately checked the same cut-system proof on 27 December 2026, including comparison of the exponents to Parlier’s Theorems 1.1 and 1.2. The reader confirmed the involution on the intervals, the cut and connection counts in each case, the decreasing-genus integral, the contour construction and the estimates with cusps. For the graph construction, crossing between distinct connected components of the thick remainder would require crossing a removed collar of width greater than two. Thus the ambient net cannot join different enlarged components. The reader also checked the homology argument with boundary and the spanning-tree count for the core geodesics. No substantive gap was reported.

## Review of the stronger pants bound

Two Codex readers checked the proof with SHA-256 `8bd2a71e1704cbb9589b797b0f318f9642bedc18c09c97192fa6bc11a33d0f97` on 27 December 2026. Both used the preceding cut-system argument as an input.

* Reader 23 checked all five sections. This included balanced competitors on the more heavily marked side, jumps at boundary points and their error, the number of holes and internal cuts in a central piece, redistribution of both labels, the sign and cancellation of the entropy terms, the leaf length estimate, the summation by dyadic ranges and the choice of the interval count at each genus.
* Reader 09 checked §§1–4 and the estimates in §5 conditional on the cut-system input. This covered simple arcs after repeated visits are erased, the degree and Jacobian bounds for the map to a square, the seam images, the central chain of circles, the final annuli and graph lengths, and both the sum and squared-sum estimates for the selected cuts.

The two readers reported no blocking error. This is an internal written check of the new total-length estimate. Neither the optimum order of this sum nor the maximum cuff problem is settled here.

## The planar bound without a joining graph

Readers 09 and 23 checked SHA-256 `7db39dabf3688578b4b7172b6aa83d1e162e8a2b4a2ae25daec276d9a1e57a89` on 27 December 2026, taking the earlier planar argument as an input. They checked the closed-side argument including double counts, the weights after removing visited points, children with few boundaries, the dyadic multiplicity, both kinds of charges, and the scaling of Balacheff, Parlier and Sabourau’s Theorem 6.10. They also checked the long-cylinder construction, simultaneous compression, and coarea on the annular ends. Neither reported a gap.

## The graph argument for arbitrary metrics

Readers 07 and 15 checked SHA-256 `4589c3eaf2589a9bb2a0d67883df31bba0c94916babbb086e8fd434e87590b9f` on 27 December 2026 under the stated graph and planar inputs. Reader 15 recommended specifying connectedness and finite area explicitly. An editing error in the first attempt to add those words repeated the heading and byline and damaged the area expression in the first sentence (SHA-256 `2889041e3e7858dcf59dd3e8d9e1388f9ed8b71be39b1c575b33751cc323aa7d`). The corrected text has one heading and byline and states connectedness and finite area explicitly (SHA-256 `ece6337b9c115cb3cd66dda019e2333bcfe13f9c94ab978ea605f583f1311d1c`). Removing just those two qualifications, with the corresponding article change, reproduces the readers’ original hash. The remainder of the file matches the text they checked byte for byte.

Both readers checked that exterior intervals return to the same circle, that near-minimality gives the claimed lower area estimate, and that comparison loops have length less than the homological systole. The checks covered selection by a spanning forest, capping and smoothing, the rank of the intersection pairing on graph neighborhoods, dual loops and the implication from independence to connected complement. Both checked the two sums and found no blocking mathematical error.

## The degree-dependent bounds

Reader 05 checked SHA-256 `c0937f86f25311f7e263db95ccdbfbc7ce81709cbb026a0199456018a37f0aab` on 27 December 2026 under the stated planar and Riemannian estimates. The reader checked Liokumovich’s boundary and whole-fiber statement, the inverse-branch sum metric, the radial interpolation and collar costs, repeated critical values, filling and pruning disks, and the sum over covering degrees including the use of Riemann–Roch. No gap was reported. These are internal checks of the arguments, without a claim of external verification or priority.

Reader 23 checked the same degree-dependent proof separately, including the area identity, the shrinking-circle integral, regular boundary collars with positive radial derivative, the marked and relative statements and the degree and perimeter sums. No blocker was reported. For boundary regularity in the cited theorem, the normal derivative condition in [Liokumovich, Lemma 18](https://arxiv.org/pdf/1401.0060#page=15) and the collar constructions in Lemmas 19–20 clarify the convention used in Definition 16.

## The sharp dependence on prescribed perimeters

Reader 07 checked SHA-256 `cc89d91a9fe438f80cd2cf444ac5cffc0b5134d0308146135de69a8c35940c6a` on 27 December 2026, taking the two planar inputs as given. The reader checked the weights assigned to inputs entering at different times on a single path, the potential differences, the disjointness on antichains, and the multiplicity of each range of counts. For the examples the reader checked the allocation of holes when there are four through seven boundaries, the existence of an interior cuff even for three assigned holes, disjoint paths of tree edges after suppressing vertices, the strip coordinate constant outside the port, and the length comparisons after attaching annuli and smoothing. No blocking error was reported.

Reader 09 checked the same sharp planar estimate independently under the earlier planar inputs. This check covered the entrants to a terminal label along its ancestral path, conservation of their masses, the dyadic cap costs, the central disk case with four boundaries, the nonroot edges of the reduced tree and the additivity of the lower costs inside distinct strips. No substantive gap was reported.

## Published proofs

The [research revision](https://github.com/1337isnot1337/solved-conjectures/tree/8c6927bef9740c3dc145e875f0baebfc2eef3bcc/research/guth-level-components) contains the seven proof files checked above. The publication copies point to the proofs in the same package. For rendering, named operators use the repository’s math formatting, less-than signs immediately before letters use the corresponding TeX command, and two line breaks omit a trailing spacing command. There is no change to the mathematical arguments.

| Proof | Research SHA-256 | Published SHA-256 |
| --- | --- | --- |
| [MODEL.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/MODEL.md) | `ea07e10093a6947fd38c55edd8f899fd230e9a8497c5aa5fe8f5100cb0ddb026` | `3e79fcf32f23ae1f8a0ccaa77be2f7d3cd7e4eff4a782ee3508758cc83d00a0b` |
| [CUT.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/CUT.md) | `54aec4c3c1ad3f93674b665e7b93dc7d1039e28af685f769f6236c6ae0acce0a` | `54aec4c3c1ad3f93674b665e7b93dc7d1039e28af685f769f6236c6ae0acce0a` |
| [PANTS.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/PANTS.md) | `8bd2a71e1704cbb9589b797b0f318f9642bedc18c09c97192fa6bc11a33d0f97` | `a286ab25f2e2d49cdf01eb2273f50205b750004d72ecb2fb6253f84ce1a317ca` |
| [FREE.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/FREE.md) | `7db39dabf3688578b4b7172b6aa83d1e162e8a2b4a2ae25daec276d9a1e57a89` | `2a9ccb36eedd891d76c042cd86607ca3c1e56fc300fac1d71f99b7c76258bfee` |
| [BASES.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/BASES.md) | `ece6337b9c115cb3cd66dda019e2333bcfe13f9c94ab978ea605f583f1311d1c` | `a889ec17c6728fa4f08470de45c42479c286e84064e8e2aab41b56e82bf8c3fb` |
| [COVER.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/COVER.md) | `c0937f86f25311f7e263db95ccdbfbc7ce81709cbb026a0199456018a37f0aab` | `0cfa75090cf6891e1a063390e7a603fcec10e82333bd99f1ad2cccee0aa2e16b` |
| [DYNAMIC.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/guth-level-components/DYNAMIC.md) | `cc89d91a9fe438f80cd2cf444ac5cffc0b5134d0308146135de69a8c35940c6a` | `dcf0874276f01ebf56d04d79c4def7a0013c1b3ce8cab854987c0248a82e92d2` |
