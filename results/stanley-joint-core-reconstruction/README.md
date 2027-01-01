# Stanley’s tree-isomorphism conjecture: joint core reconstruction

**Status:** Partial result on an open problem.

**Lean status:** partial. Lean proves the joint cut profile theorem for the component sizes of spanning subgraphs ([formalization scope](FORMALIZATION.md)). The chromatic symmetric function argument and the subsequent reconstruction criteria are outside Lean. No priority claim is made.

The ordinary chromatic symmetric function recovers the joint weight/order cut profile of a proper core with separated divisible weights. Degree signatures and three-weight wedges give reconstruction tests even when some internal weights repeat. Singleton-safe weights give a derivative-free signature test. Centered weights and residues can also mark an entire root component. The unrestricted conjecture remains open.

**Two other core criteria.** [Horace Dong’s 28 November paper, Theorems A and B](https://github.com/Horace-Maxwell/ai4math-results/blob/982268c938736f4b5daa9c82a8936dc1a2c9a7b2/papers/stanley-chromatic-trees/note.tex) gives reconstruction for proper trees under conditions on sums of weights and the multiplicity of weights at leaves of the core. For example, Theorem B requires that no core weight is a sum of two or more other core weights and that at most one core leaf has a repeated weight. Our joint profile theorem allows such sums and repeated leaf weights. It assumes a common divisor larger than the order of the core. Recovering that profile is an intermediate step in reconstruction.

[Proof and audit](PROOF.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/315)
