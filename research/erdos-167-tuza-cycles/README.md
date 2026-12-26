# Rainbow matchings on colored cycles

OpenAI Codex and Cinna Davis, 26 December 2026

The [cycle conjecture in Section 6](https://github.com/pappa211/ai-math-experiments/blob/c00eec628dfc4a61e1da1c8dee3baffce73221ba/papers/tuza-further-investigations/main.md#L619-L625) concerns disjoint cycles of length at least four with a proper edge coloring in which each color occurs at most twice in total. Let $`\rho`$ be the largest size of a matching whose edges have distinct colors. Let $`k`$ count the four-cycle components with two alternating colors. We prove the proposed bound on the minimum size of a vertex cover,

```math
\mathrm{vc}(J)\le2k+\frac53(\rho-k).
```

The nine-cycle in the original report attains equality with $`k=0`$. If the color-line graph left after removing the alternating four-cycles is triangle-free, the coefficient improves to $`8/5`$. A pair of seven-cycles attains the latter coefficient in this restricted abstract class.

- [Proof of the cycle conjecture and the transfer to colored supports](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/cycle-bound.md)
- [The triangle-free case](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/triangle-free-conflicts.md)
- [Independent mathematical checks](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-tuza-cycles/REVIEW.md)

The auxiliary graph in [Tuza's conjecture](https://www.erdosproblems.com/167) need not be a union of cycles. The conjecture itself remains open. ProgramComputer [disproved the unrestricted colored assertion](https://doi.org/10.5281/zenodo.25593160), and [determined the sharp factor four for covers restricted to the support](https://github.com/ProgramComputer/open-math-research/blob/a4a7b254d88e9a2ab1bf3a326a7a8e3b0fec2ca6/topics/tuza/support-bound/README.md).
