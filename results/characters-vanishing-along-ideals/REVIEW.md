# Review and sources: characters that vanish along an ideal at every point

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026 · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3566)

## Exact target

L. Zhong, Z. Tang and B. Zhao, [*Statistically characterized subgroups of topological abelian groups*](https://arxiv.org/abs/2612.37061), version 1 of 22 December 2026, [page 11](https://arxiv.org/pdf/2612.37061v1#page=11):

> **Question 4.3.** Let $`I`$ be an analytic $`P`$-ideal on $`\mathbb N`$, $`G`$ a compact abelian group and $`\mathbf u`$ a sequence in $`\widehat G`$. Is it true that $`G=s^I_{\mathbf u}(G)`$ if and only if $`\{n\in\mathbb N:u_n\ne\theta\}\in I`$?

Here $`\theta`$ is the zero character. Theorem 1 answers this with no, for one ideal and every infinite $`G`$. Theorem 2 gives a class of analytic P-ideals for which the answer is yes.

## Proof review

Claude wrote the proof. Two sessions that did not develop it read the complete text with SHA-256 `2c14b8d6ebd4186af960608e825cfca4c971de7a53a06ff7e68800e262aee869` and found no gap. One was a Codex session and one was a Claude session (Claude Opus 5.6).

- Both checked that the colouring number gives a lower semicontinuous submeasure, that the two descriptions of the ideal agree, that the ideal is proper, and that the characters are nonzero for every infinite group.
- Both checked the constants in the proof of Theorem 2, namely $`\frac13`$, $`\frac16`$ and $`\frac15`$, and the step to infinitely many blocks.
- The Claude reader compared the statement with page 11 of the source.

The Claude reader noticed that the usual submeasure of a summable ideal takes the value infinity, while the text allows finite values only. The published [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/characters-vanishing-along-ideals/PROOF.md) with SHA-256 `8c199fd99178e350aaec288acd7aa61ecf4b645573b0eab49e2ec526c0f72712` therefore names the submeasure $`\min(1,\sum_{n\in A}a_n)`$ in the sentence after Theorem 2. This is the only change.

These are internal mathematical reviews by AI systems. The proof has not been refereed or formalized. The readers did not check the theorem of Solecki or the statements quoted in Section 5, and they did not search for earlier work.

## Earlier work

- Zhong, Tang and Zhao proved the statement for the ideal of sets of density zero (Theorem 4.1 of the source).
- Filipów, Kwela, Leonetti and Tryba studied the circle group in [*Characterized subgroups on the unit circle*](https://arxiv.org/abs/2607.12192). They proved the statement for a class of ideals and gave an $`F_\sigma`$ ideal for which it fails (Remark 2.20).
- The representation of analytic P-ideals by submeasures is due to [Solecki](https://doi.org/10.1016/S0168-0072(98)00051-7).
- The ideal of graphs with finite chromatic number was studied by [Hrušák, Meza-Alcántara and Minami](https://www.matmor.unam.mx/~michael/reprints_files/hrusak-meza-minami.pdf).

## Search for earlier resolutions

No earlier answer was found on 27 December 2026. The source appeared five days before. The search covered the arXiv listing for characterized subgroups, keyword searches in the full texts of [2607.12192](https://arxiv.org/abs/2607.12192) and of P. Leonetti's [paper of August 2026](https://arxiv.org/abs/2608.23801), DataCite (which includes Zenodo), general web search, GitHub issues, the Kiwi collection, the campaign's local indexes of other proof collections, and both branches and the issues of this repository.
