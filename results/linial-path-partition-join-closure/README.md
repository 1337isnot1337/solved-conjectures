# Linial’s path-partition conjecture: joins and substitutions

**Outside results.** [Lei, Shi and Yang](https://arxiv.org/abs/2612.28170) report both Linial inequalities for all digraphs. The results here concern joins and exact transfer through restricted quotients. Berge’s assertion for a **specified** optimal partition is a different question.

**Status:** Earlier partial result.

**Lean status:** none for our join and substitution arguments. We checked them in writing and make no priority claim.

**External formalizations.** The [Graph-Theory-LLM-Proofs argument](https://github.com/graph-theory-AI/Graph-Theory-LLM-Proofs/blob/346c3b2a7166fac13e12bda4bea4f7588f4ec9f7/attacks_landmark/linial_berge_path_partition_duality/output.md#L28) gives a numerical inequality. A path partition exists whose $k$-norm is at most the size of a union of $k$ disjoint stable sets. The [Rocq ledger for 8 December](https://github.com/graph-theory-AI/graph-conjectures-rocq/blob/439d58b07a6171ca78d214f677323be84cc06aa0/progress/conjecture-proofs.md#L21) and [mlelarge’s Lean proof](https://github.com/mlelarge/linial-berge-lean/blob/8ac1f5dfd538f95d3d21225ae4dc197a442183ae/Solution.lean#L14-L25) both address this statement. The latter project [credits the models that generated and formalized the argument](https://github.com/mlelarge/linial-berge-lean/blob/8ac1f5dfd538f95d3d21225ae4dc197a442183ae/README.md#L35).

[Keven Crick’s 18 December release](https://doi.org/10.5281/zenodo.25390952) follows Lei, Shi and Yang. It includes the [primal inequality](https://github.com/Keven-Crick/linial-digraph-conjectures-lean4/blob/15ed0cb6b9a73d883d0ff8ca5fb1ee5ae6072910/LinialDigraph/Solution.lean#L47-L49) and its [dual for colourings](https://github.com/Keven-Crick/linial-digraph-conjectures-lean4/blob/15ed0cb6b9a73d883d0ff8ca5fb1ee5ae6072910/LinialDigraph/Solution.lean#L18-L20). We compared statements without rebuilding the external projects.

The weak Linial inequality is preserved by complete bidirected joins from the larger side. It holds for directed cographs and for substitution into acyclic or semicomplete quotients when each module satisfies the inequality and has a concave packing profile.

[Join proof](PROOF.md) · [Exact packing profiles](PACKING-PROFILES.md) · [Module replacement](MODULE-REPLACEMENT.md) · [Semicomplete quotients](SEMICOMPLETE-QUOTIENTS.md) · [Profile gap](PROFILE-GAP.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/2344)
