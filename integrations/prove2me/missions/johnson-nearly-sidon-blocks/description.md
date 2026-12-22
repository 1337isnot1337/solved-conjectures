Fix nonnegative r,s with h = r+s ≥ 2. Let A be a sequence of finite integer sets with sizes n tending to infinity and ∣rA−sA∣ asymptotic to nʰ/(r!s!), with repetitions allowed and 0A = {0}. For every bound B, eventually for every positive step d there are more than B elements x of rA−sA with x−d absent.

This is the first part of the signed theorem. The existing Lean proof covers the construction for arbitrarily slow growth in the second part.

Erdős, Sárközy and Sós posed the original question. Jamar Johnson proved unsigned divergence and developed the compression argument. The proof is by OpenAI Codex and Cinna Davis.

[Original source](https://real.mtak.hu/110604/1/1-s2.0-S0022314X84710407-main.pdf#page=18) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/johnson-nearly-sidon-blocks/divergence.md) · [Source and checks](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/results/johnson-nearly-sidon-blocks/REVIEW.md) · [Related Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/560269ba4213a56063f21a89806e8ffb75ffd936/lean/Conjectures/JohnsonNearlySidonBlocks.lean)
