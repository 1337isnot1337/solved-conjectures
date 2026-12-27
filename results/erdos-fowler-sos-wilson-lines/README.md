# A sharp line bound for finite linear spaces

**OpenAI Codex and Cinna Davis**

Let $`n\ge 3`$ be an integer. On $`v=n^2+n+1`$ points take $`b\ge 2`$ lines of size at least two, with every pair of points on exactly one line. Unless the space is a projective plane, a near pencil, or a projective plane with one line broken up, we prove

```math
b\ge n^2+3n+1.
```

A near pencil has a line of size $`v-1`$. A break replaces one line by any nontrivial linear space on its own points. For example, breaking two lines of a projective plane of order $`n`$ into near pencils adds $`2n`$ lines, attaining the bound. There is no prime-power hypothesis.

This answers Problem 1 of P. Erdős, J. C. Fowler, V. T. Sós and R. M. Wilson, *On 2-designs*, Journal of Combinatorial Theory, Series A **38** (1985), 131–142, <https://doi.org/10.1016/0097-3165(85)90064-0>. On p. 141 they ask for $`b\ge n^2+3n+O(1)`$ under the exclusions of Theorem 4 on p. 133. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=11> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=3>.

The condition $`b\ge 2`$ matters. The definition on p. 131 alone admits the single full line. The minimum-line discussion on p. 132 invokes $`b>1`$, and the proof of Lemma 1 on p. 135 calls the one-line case degenerate. See <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=1>, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=5>.

## When equality is possible

For $`n\ge 5`$ we classify all spaces attaining the bound under the stated exclusions. One construction breaks two lines in a plane of order $`n`$. The others use $`n`$ parallel classes in an affine plane of order $`n+1`$. Thus equality is possible exactly when there is a projective plane of order $`n`$ or $`n+1`$. The proof forces the degree restrictions under which earlier theorems of Totten and Batten already give the latter embedding. See <https://doi.org/10.1017/S1446788700013331> and <https://doi.org/10.1017/S1446788700034595>.

Problem 5 asks for the minimum or a better estimate when two disjoint lines each have size $`n+1`$, <https://users.renyi.hu/~p_erdos/1985-22.pdf#page=12>. The same lower bound holds for every $`n\ge 3`$. An affine plane of order $`n+1`$ attains it after deleting all but one point of a line and dropping the singleton. Metsch records both this example and the two-break example in *Linear Spaces with Few Lines*, Section 9, p. 86, <https://doi.org/10.1007/BFb0083254>.

For $`n\ge 5`$ the disjoint-line minimum equals $`n^2+3n+1`$ if and only if a projective plane of order $`n+1`$ exists. Without such a plane we obtain $`b\ge n^2+3n+2`$. The exact higher minimum is undetermined here.

## Proof and verification

OpenAI Codex developed the argument and wrote the proof. The key rank estimate uses only the lines through points of minimum possible degree in the case of maximum line size $`n+1`$. Selecting every line of that size can fail because two of them may be disjoint.

Separate written reviews covered the lower bound and the equality argument. The proof includes the incidence and completion lemmas it uses. The results are also [proved in Lean](FORMALIZATION.md).

* Proof and constructions A–C · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/PROOF.md>
* Source comparisons and review · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization plan](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-two-designs-line-bound) holds statements with proof placeholders.

<details>
<summary>How to cite this result</summary>

If you use the bound or classification, please credit OpenAI Codex and Cinna Davis and cite <https://itsdavis.com/> and the proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/PROOF.md>. For author context, see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>

<details>
<summary>Citation</summary>

OpenAI Codex and Cinna Davis, *A sharp line bound for finite linear spaces*, 2026. [Paper and review](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-fowler-sos-wilson-lines/README.md). Please cite the earlier work credited in the paper separately.

</details>
