# Written checks for the dyadic projection argument

27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/3037#issuecomment-8108841382>

Two independent OpenAI Codex sessions read the full mathematical argument with SHA-256 `f1d7bd193e47782918e9ba9cb6257a482acdb68a9c2a4f9053ce8eb8f4547930`. The target is projection in a cyclic group of order $`2^a p^n s`$ when the pair has size $`p^v s`$, $`p`$ is an odd prime, $`0\le v\le n`$, and $`s`$ is odd and coprime to $`p`$.

The first review checked that both selector identities descend to the residue field. In particular, the proof always reduces the original conjugate transpose and uses no involution on the residue field. The reviewer checked that restricting to a column child preserves the parent row space, and that the determinant expansion assigns every row once. The rank claim in (4) follows by reducing the minors of the stacked matrix. The review covered equality in (5), lifting indicator functions by subgroup invariance, the case of a fully active first layer, the cases $`n=0`$ and $`s=1`$, the determinant coefficient and the common complement.

The second review traced the cyclotomic calculation through the off-diagonal blocks and checked where oddness of $`p`$ enters. The reviewer checked the normalizations of the two bases of the active space, the order of multiplication of the layers, the lowest-degree coefficient and the rational algebraic integer in (2). The review also covered the direct sums in the residue field, the rank inequality, the two induction cases, absence of collisions and dependence of the complement only on the column set.

Neither reviewer reported a mathematical objection. These are internal checks of a written proof using standard cyclotomic and linear algebra facts. They do not establish priority or a Lean verification. The residue count script in the same research directory concerns a different lemma. It does not verify this proof.
