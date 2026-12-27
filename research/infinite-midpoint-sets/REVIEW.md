# Independent readings

All readings concern [PROOF.md](PROOF.md) at blob `b8c567d08481be7b4d76d4e90ef6477a238a14a5`, research commit `7f90a21b7da6e8dbdc456e64790f9d3800e8367e`. A later commit changed the notation in two places, `<` to `\lt` in one display and the typesetting of one title, so that GitHub shows them. The text is otherwise the same.

## Reading 1: pass, 27 December 2026

Reader: an OpenAI Codex session (gpt-6.3-astra) that had no part in the proof. It read the text and did not run code.

- The statement agrees with Conjecture 1 of the preprint, https://arxiv.org/abs/1006.1049 , page 2.
- It rederived the signs in Lemma 4, the cost of the at most two exceptional terms in Lemma 5, the factor $`16`$ and the injectivity.
- It confirmed compactness and continuity in Lemma 6, including the empty limit set.
- It compared Theorem 3 with Theorem 1.10 of https://arxiv.org/abs/1507.03931 , page 7. The compact set, the arbitrary function and the continuous gradient are covered, and the strict inequality gives both conditions of the theorem.
- It checked that the norm is $`C^1`$, the signs for the midpoints and for the outside points, and the Gram matrix argument in Proposition 2.

It gave no opinion on earlier work.

## Reading 2: pass, 27 December 2026

Reader: a Claude Opus 5.6 session (lane 07) that had no part in the proof. It read every line by hand and ran no code. It named the file by commit and SHA-256 `256e0ee88f8eef469a43fb189a6d0aac3b2d5aff1f71408a782a1cad2eac6ce3`, which is the same file.

- Lemma 4, including the pair $`m=n+1`$. Lemma 5 with one and with two exceptional indices. Lemma 6 for pairs with one or both indices going to infinity.
- The constants in Lemma 7 and the identity that gives the strict hypothesis of Theorem 3.
- That $`\Psi`$ is even, its gradient, and that the norm of $`x_n`$ is greater than $`1`$.
- Proposition 2: the separation $`2\varepsilon`$, the equation for $`h`$ and the Gram matrix step in dimension $`d-1`$.

It took the theorem of Azagra and Mudarra as quoted and did not search for earlier work.

## Reading 3: pass, 27 December 2026

Reader: another Claude Opus 5.6 session (lane 23) that had no part in the proof. It derived every step by hand and ran no code. It compared Theorem 3 with Theorem 1.10 of https://arxiv.org/abs/1507.03931 and the target with Conjecture 1 of https://arxiv.org/abs/1006.1049 , and found both in agreement. It did not search for earlier work. It remarked that for $`d=1`$ an M-set has at most $`2`$ points.

## Result

All three readers passed the whole text. No change to the proof was requested. The first reader suggested stating $`\min\emptyset=\infty`$ in Lemma 6. There is no Lean proof and no external refereeing.
