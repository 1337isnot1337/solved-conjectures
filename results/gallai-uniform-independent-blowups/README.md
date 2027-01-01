# Gallai’s path decomposition conjecture: uniform independent blow-ups

**Status:** Partial result on an open problem.

**Lean status:** partial. [Lean checks path lifting and the cycle lower bound](FORMALIZATION.md) for every positive fibre size. It proves the exact cycle count for even cycle length or odd fibre size. No independent review or priority claim.

Simple path partitions lift under uniform independent blow-ups. A blown-up cycle has exact path number one more than the fiber size, giving Gallai’s bound on sufficiently large uniform blow-ups of arbitrary connected odd-order templates. The unrestricted conjecture remains open.

**General bounds for [Erdős #583](https://www.erdosproblems.com/583).** [Gaurang Kumar, 9 December](https://zenodo.org/records/25021266) claims $`p(G)\le(2/3-\varepsilon)n`$ for all sufficiently large connected simple graphs. The [main theorem](https://github.com/hapybeing/gallai-unconditional-sub-two-thirds/blob/df30d87d902cc60bc86583b585e4d8691959e44c/gallai_sub_two_thirds.tex) gives a small explicit positive $`\varepsilon`$. This estimate is still above the Gallai target of $`\lceil n/2\rceil`$ for large $`n`$. It gives no prescribed lift or endpoint assignment. We have not independently checked that proof.

[Proof and audit](PROOF.md) · [Endpoint absorption](ENDPOINT-ABSORPTION.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/1131)
