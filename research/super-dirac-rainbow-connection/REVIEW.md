# Review and sources

Claude and Cinna Davis · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3410)

## Target and prior resolution

János Barát, Simona Boyadzhiyska and Andrea Freschi, *Rainbow connecting 2-colorings of super-Dirac graphs*, [arXiv:2609.11437v1](https://arxiv.org/abs/2609.11437v1), 10 September 2026, Conjecture 6.1. The question whether some constant suffices was also asked by Gimbel ([ITI Series 2024-687](https://iti.mff.cuni.cz/series/2024/687.pdf)) and by Hahn (Problem 4.1 of [arXiv:2411.10046](https://arxiv.org/abs/2411.10046)).

The conjecture was proved first in [`wispiANt/lean-proofs`](https://github.com/wispiANt/lean-proofs/tree/main/rainbow-connection-surplus) on 15 December 2026. We found that repository only after writing this proof, because the GitHub code search had been rate limited. We read its README, its Lean statements and part of its written proof. We did not rebuild it. Its method uses many scales and a random cut. The switching lemma and the local lemma argument here are different.

The earlier general bound is $`\delta(G)\ge n/2+\log_2n`$, due to Caro, Lev, Roditty, Tuza and Yuster ([Electron. J. Combin. 15 (2008), R57](https://doi.org/10.37236/781)).

## Proof review

Two OpenAI Codex sessions that took no part in the work each read the full text with SHA-256 `2c15d28c88a64d3520cfd02fd9f1d34150956e50f35e5c2c2bcd9bc7e27ff2a8`. They checked the switching lemma in both cases, the choice of the bipartition, the dependencies in the local lemma and the estimates for $`r\ge400`$. Both found no gap. Neither ran the table check. The text here differs from that version only by the paragraph in Section 1 that credits the earlier proof.

`check.py` passed for all 383 rows on 27 December 2026. Its two negative controls failed as intended.

These are internal reviews by AI systems. The proof has not been refereed or formalized.
