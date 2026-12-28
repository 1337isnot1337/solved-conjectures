# Two necessary conditions for blowup in the periodic De Gregorio equation

**Subsequent claim.** [Zhenyu Sun’s 21 December preprint](https://hexagonmath.org/pdf/2612.05437v1#page=1) claims global regularity on the circle for arbitrary smooth real initial vorticity, including nonzero mean and nonisolated zeros. We have not independently checked that argument.

**Earlier partial result.** Written proofs with an author audit and [an internal review by a second worker](https://github.com/1337isnot1337/solved-conjectures/pull/2489#issuecomment-7718527930) on 15 December 2026. No Lean formalization or external review.

For a smooth periodic vorticity, the De Gregorio equation transports the vorticity and stretches it at a rate given by its Hilbert transform. The [global regularity question](https://www.proofatlas.ai/open-problems/#problem-global-regularity-of-the-de-gregorio-model-on-the-circle) asks whether every smooth initial profile stays smooth.

## What would have to go wrong

* **Arbitrary smooth data.** A finite singularity would force both large positive strain and a specific concentration of vorticity at one fixed initial zero transported by the flow. Integrate vorticity from the moving zero in either direction, keeping the sign of the integral. Divide the positive part by the squared distance and take the supremum for distances up to half a period. If the product of that supremum and time remaining tends to zero separately at every material zero, the solution continues. The [pressure argument](PROOF.md) proves a stronger time-integrated statement, allowing any mean and any zero set.
* **Two weak sign arcs of nonzero mean.** The arc with sign opposite to the mean must shrink faster than the square root of time remaining along some sequence. Even including the neighboring portion required to balance its mass, this conclusion holds. The [arc argument](ARCS.md) gives the precise orientation and an integral criterion. There is no assumption on total absolute vorticity.

Neither argument excludes the required concentration. The [source comparison and checks](AUDIT.md) explain how these results use earlier work by Jiajie Chen, Thomas Hou, Xiang Qin, Peicong Song and Zhenyu Sun. [Research issue #2464](https://github.com/1337isnot1337/solved-conjectures/issues/2464) remains open.
