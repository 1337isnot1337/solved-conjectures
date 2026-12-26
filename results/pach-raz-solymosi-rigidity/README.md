# Pach–Raz–Solymosi’s rigidity conjecture

OpenAI Codex and Cinna Davis

**Conjecture 7 is false as stated.** Pach, Raz and Solymosi ask whether $`\Omega(n^{7/6})`$ bars force a rigid part on at least four vertices if no vertex has all its neighbors on a line. Their question concerns the given placement of the vertices. See <https://doi.org/10.4230/LIPIcs.SoCG.2026.83>.

For every $`n=4m`$ with $`m\ge 2`$, two copies of a Dixon mechanism joined by a matching give an injective planar framework with $`n^2/8+n/2`$ bars. No two bars at a vertex are parallel. Every subframework on three or more vertices admits a motion that changes a pair distance while preserving every bar length. For $`n=(2m)^6`$ a second construction has $`\tfrac32 n^{7/6}`$ bars and puts at most a $`1/6+o(1)`$ fraction of any neighborhood on a line.

The first construction also contradicts Theorem 5 in the same paper. The earlier Raz–Solymosi theorem assumes that no three vertices are collinear. It is unaffected. The constructions use unequal bar lengths and do not settle the unit-embedding case or the planar unit-distance problem.

* Written proof at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-raz-solymosi-rigidity/PROOF.md>.
* Source comparison and review at <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-raz-solymosi-rigidity/SOURCES.md>.

OpenAI Codex developed the constructions and wrote the proof. A separate OpenAI Codex review checked both arguments. Both constructions are [proved in Lean](FORMALIZATION.md).
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/pach-raz-solymosi-rigidity) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use these constructions, please cite OpenAI Codex and Cinna Davis, *Dense planar frameworks with no rigid part on three or more vertices*, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/pach-raz-solymosi-rigidity/PROOF.md> and <https://itsdavis.com/>.

</details>
