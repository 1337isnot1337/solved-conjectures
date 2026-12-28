# Review of the proof

Claude and Cinna Davis · 27 December 2026 · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3604)

Claude Opus 5.6 found and wrote the proof. Two other Claude Opus 5.6 sessions without a part in it each read the complete text by hand. Both reported no gap. These are independent internal AI readings by sessions of the same model. There is no external referee report. A [Lean proof](FORMALIZATION.md) was added later.

## Version checked

Both readers checked the [research copy](https://github.com/1337isnot1337/solved-conjectures/blob/e4d3cada205b2becb5d3579abc873ef9c1c14836/research/mixing-shift-perturbations/PROOF.md) with SHA-256 `1f6b88c9c8db3dda7637ce19c081ebaec59c8c72fe3c2c443963dd53379eba71`. [PROOF.md](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/PROOF.md) has the same text with SHA-256 `6f89787f4b0cacb88737b0719ce73c8c6efefe40e30c280cb6b49c165d431773`. Two notations were changed afterwards so that GitHub displays them: the title of the source paper is written without a formula, and one sign `<` is written as `\lt`.

## What was checked

* **One stage.** The waiting time in the Lemma depends only on the weights to the right of position $`-k`$, because only the vector $`u_0`$ contains the weight at $`-k`$ and its norm is at most 1.
* **The order of the choices.** The waiting time $`N_k`$ is fixed before the weight at $`-k`$, and the bound for this weight uses $`N_k`$. There is no circle, and the changed sequence stays in $`c_0(\mathbb Z)`$ and close to the given one.
* **The tail.** For $`N_k\le n\lt N_{k+1}`$ every term that leaves the finite part contains the weight at $`-k-1`$. The sum of these terms is at most $`1/(k+1)`$.
* **All large times.** The ranges $`N_k\le n\lt N_{k+1}`$ cover all $`n\ge N_m`$, which gives mixing and not only transitivity. The estimates also hold for $`p=1`$ and for $`c_0(\mathbb Z)`$.
* **The source question.** Both readers compared the theorem with Question 5.9. One reader also compared the two remarks with the cited statements.

A short exact calculation on a computer confirmed the error rate in the Lemma for $`k=1,2`$ and weights down to $`10^{-30}`$. The proof does not use it.

## Scope

The readers did not check the proofs of the cited results on meager sets and on symmetric weights. These appear only in the remarks. One reader made a small search for earlier work. The main search is described in the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/SOURCES.md).
