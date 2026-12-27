# Checks on the finite clique induction

OpenAI Codex and Cinna Davis · 27 December 2026

The [manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/00e653a185590b2833287b5eafbdbe3b6b71819a/research/erdos-596-edge-ramsey/clique-targets.md) checked has SHA-256 `c7a295a9f7079ad2b6e32afef1f9706522cfcf0969b515462c21bb2eff839de5`. Two other OpenAI Codex sessions independently read the proof. Both accepted the induction, conditional on the cited triangle theorem and the pair Erdős–Rado theorem. The following summarizes the checks.

## First reading

The reader in session 16 verified the extra edge obtained from the two-color refinement. The refinement tests existence of a later neighbor in the original matrix color. The first edge of a clique with three or more vertices passes this test, so the last vertex also has a suitable neighbor.

For two live entries in $`M_b`$ the earlier edge identifies a block in the earlier word. Liveness through the strict intermediate stages then forces an edge of $`T`$. At the new stage the word only needs to contain $`b`$ in that coordinate. The reader checked this distinction in the last transfer. The marked word for $`t_r`$ would miss its own block, but the new word is allowed to hit it. The selected block of the penultimate vertex stays the same, so the common incoming vector protects all earlier colors. The reader also checked the joint pool size when prescriptions coincide, the clique exclusion and the finite-pair conclusion.

## Second reading

The reader in session 27 checked well-definedness of the prescription map by injectivity, including when different blocks have identical neighborhoods. The number of triples requiring any one prescription is at most $`N`$. The product of the table count with $`|T|`$ is strictly below $`B`$, without a regularity assumption. Every word was included before defining the marks, so the definition after the recursion uses actual entries.

The reader verified that the extra edge is needed only at $`t_r`$. At the final layer the two tables coincide although the blocks differ. This permits a new witness in the original penultimate block. Only that witness changes.

## Inputs and scope

The [triangle proof, Sections 2–4](https://github.com/1337isnot1337/solved-conjectures/blob/fc8f57d5f893407d6981077141ba7301ad2dc907/research/erdos-596-edge-ramsey/WHEELS.md) permits every infinite palette. With bound at least three the links have no triangles, hence there is no four-clique. The induction uses a complete graph on a sufficiently large well-order for the other factor. The classical pair relation $`(2^\lambda)^+\to(\lambda^+)^2_\lambda`$ is more than enough.

The author compared the [1975 question on p. 185](https://www.renyi.hu/~p_erdos/1975-33.pdf#page=3), [Shelah, Lemma 5.1](https://shelah.logic.at/files/95854/289.pdf#page=22), [Komjáth and Shelah, Theorem 1](https://shelah.logic.at/files/95711/414.pdf#page=2), and the [two parts of Problem 1174](https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/1174.lean). The present induction has no size bound on the host, no forcing assumption and only finite target orders. The result settles the clique pairs of [Problem 596](https://github.com/1337isnot1337/solved-conjectures/issues/1085). The wider classification and the countably infinite target require more. These proof checks do not certify priority or formal verification.
