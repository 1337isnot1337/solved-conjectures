# Van Doorn–Liu–Tang’s eventual uniqueness question

Suppose two infinite sets of nonnegative integers represent every sufficiently large integer exactly once as a sum, using one member of each set. Write $A(n)$ and $B(n)$ for their sizes through $n$ inclusive. Then $A(n)B(n)-n$ stays bounded along an infinite sequence.

This proves [Question 5.1 of van Doorn, Liu and Tang](https://arxiv.org/pdf/2610.35027#page=11). A single sum that reaches too far into a gap would give too many nearby triples. Applying this observation to successive record gaps gives the desired sequence. The proof permits both missing and repeated sums at the outset.

[Written proof](PROOF.md) · [Author audit and sources](REVIEW.md) · [Finite checks](checks.py)

**Lean status:** full. For any two infinite sets of nonnegative integers with unique representations on a tail, the liminf of the excess of the product of their counts over the argument is finite. Both infinite endpoints are excluded. There is no independent review of the written or formal proof. [Lean source](../../lean/Conjectures/EventualComplementLimit.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#eventualcomplementlimit)

[efekamak’s 16 December release](https://zenodo.org/records/25265692) also gives a [Lean proof of eventual complements](https://github.com/efekamak/solved-conjectures-lean/blob/ad831b02eff473d954447589cddc3f6c0b2ba011/SolvedConjectures/EventualComplements.lean#L989-L1020). It cites the written argument in this project. Its hypothesis is uniqueness of the ordered pair for each sufficiently large sum. The [bounded representation problem](https://www.erdosproblems.com/1145) allows several pairs. [Henriksson’s draft](https://zenodo.org/records/24965758/files/Erdos-1145-bounded-representation-counts.pdf#page=1) treats that different question.

<details>
<summary>Citation and credit</summary>

If you use this argument, please credit OpenAI Codex and Cinna Davis and cite [itsdavis.com](https://itsdavis.com/) and the [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/eventual-additive-complements/PROOF.md). Please credit the authors of the question and the earlier work of Zhang, Yang and Zhao and the classification authors linked in the [source record](REVIEW.md). When useful, link Cinna Davis’s [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337) profiles.

</details>
