# Smooth torus maps with completely positive entropy

Claude and Cinna Davis · 27 December 2026 · [Issue 3633](https://github.com/1337isnot1337/solved-conjectures/issues/3633)

**Question.** A map has completely positive entropy if every non-trivial factor has positive topological entropy. Darji and García-Ramos ([arXiv 2107.09263](https://arxiv.org/abs/2107.09263)) proved that the continuous maps of a torus with this property form a complete coanalytic set. In Question 6.2 they ask for the descriptive complexity of the smooth maps with this property. García-Ramos asks in the collection of Buzzi et al. ([arXiv 2305.00248](https://arxiv.org/abs/2305.00248), Question 2.2) for the complexity for $`C^k`$ maps of the $`n`$-dimensional torus, $`k\ge1`$ and $`n\ge1`$.

**Answer.** For every $`k\in\{1,2,\dots,\infty\}`$ the set is complete coanalytic if $`n\ge2`$, and it is Borel if $`n=1`$. The answer is the same in the $`C^k`$ topology and in the uniform topology.

**Method.** For a compact set $`A`$ in the circle take a smooth vector field on the circle that vanishes exactly on $`A`$. The map $`f_A`$ doubles $`n-1`$ coordinates and moves the last coordinate along the flow, for a time that depends on the first coordinate. Over a gap of $`A`$ this is an extension of the doubling map by the real line. An explicit choice of binary digits shows that every factor of entropy zero is constant there. So $`f_A`$ has completely positive entropy exactly when $`A`$ is countable. On the circle, a $`C^1`$ map with completely positive entropy has only finitely many invariant arcs on which it is weakly mixing, and they cover the circle. This gives a definition of the set that is analytic, and so the set is Borel.

**Files.** [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/smooth-cpe-tori/PROOF.md) is the complete written proof. It uses Hurewicz’s theorem on countable compact sets, the theorem of Darji and García-Ramos that the set of all continuous maps with completely positive entropy is coanalytic, and two known theorems on circle maps (Auslander–Katznelson, Coven–Mulvey).

**Status.** Found and written by Claude Opus 5.6. Independent readings are requested. There is no Lean verification.
