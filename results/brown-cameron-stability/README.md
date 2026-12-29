# Brown–Cameron’s independence-root sector and stability problems

**Contribution and proof:** [@adamben04](https://github.com/adamben04), 26 November 2026. **Verification:** written proof with exact computational cross-checks; no independent human review.

**Lean status:** full. [`BrownCameronStability.lean`](../../lean/Conjectures/BrownCameronStability.lean) proves both limsup lower bounds for each fixed edge probability $`0\lt p\lt1`$ using only the standard axioms. See the [formalization scope](FORMALIZATION.md).

For every fixed edge probability $`0\lt p<1`$, let $`G\sim G(n,p)`$ and let $`I_G(z)=\sum_j i_j(G)z^j`$ count independent sets by size. Then

```math
\limsup_{n\to\infty}\mathop{\mathrm{Pr}}\big(I_G\text{ has a zero with positive real part}\big)\ge 1-e^{-(1-p)^2}.
```

This answers **Problem 2**, “Are almost all graphs stable?”, of Brown and Cameron’s *On the Stability of Independence Polynomials*, Electronic J. Combin. 25(1) (2018), P1.46 ([DOI 10.37236/7280](https://doi.org/10.37236/7280), [arXiv:1802.02478](https://arxiv.org/abs/1802.02478)), in the negative for every fixed density in the question. At $p=1/2$ it also disproves their **Conjecture 3.2** in the separate preprint [*On the Unimodality of Independence Polynomials of Very Well-Covered Graphs*, arXiv:1709.08236v1](https://arxiv.org/abs/1709.08236v1): for almost every graph, all roots lie within the sector of half-angle $`\pi/3`$ about the negative real axis. The limsup probability of failing even the conjecture’s log-concavity consequence is at least $`1-e^{-(1-p)}`$.

Choose graph orders where the expected number of independent $k$-sets is a small positive constant. With probability bounded away from zero at least one exists. Larger sets disappear with high probability, and the counts in the three preceding sizes concentrate. The top four coefficients then violate a necessary inequality for polynomials whose roots lie in the closed left half-plane. At $p=1/2$ the lower bounds are about 22.1% for a right-half-plane zero and 39.3% for failure of log-concavity. These are **subsequential** bounds; the proof does not give a limit or show typical failure of unimodality.

**Unimodality and log-concavity.** The second bound here gives a limit superior of at least $`1-e^{-(1-p)}`$ for the probability of failing log-concavity. [Zixuan He, Sections 1.2 and 1.3](https://worldresearchstate.com/research/papers/WRS-P012004/v/1/paper.pdf#page=2) reports that the probability of log-concavity does not converge. It tends to $`e^{-\lambda}`$ along a sequence he constructs where the expected number of independent $`k`$-sets tends to $`\lambda\in(0,1-p)`$, and to one on a different subsequence. Unimodality holds with probability tending to one. These are results about the coefficients. The stability question concerns the real parts of the zeros.

| File | Contents |
| --- | --- |
| [Proof](PROOF.md) | Deterministic root obstruction, overlap estimates, and the probability bounds; includes the labelled and unlabelled conventions. |
| [Review](REVIEW.md) | Separate mathematical review, author checks, and exact replay output. |
| [Source and priority audit](AUDIT.md) | Primary statements, nearby results, and bounded literature and repository searches. |
| [Python verifier](verify.py) · [Optional Z3 verifier](verify_z3.py) | Exact finite counting and separate symbolic identities. Neither script is needed for the asymptotic proof. |

From the repository root, run the standard-library check used in CI:

```sh
python3 results/brown-cameron-stability/verify.py
```

For an optional local Z3 check of the four algebraic claims, run:

```sh
python3 -m pip install z3-solver==4.16.0.0
python3 results/brown-cameron-stability/verify_z3.py
```

The [maintainer’s mathematical review and exact replay](https://github.com/1337isnot1337/solved-conjectures/pull/838#pullrequestreview-6077450143) is recorded on the original submission. If you use this proof, please credit [@adamben04](https://github.com/adamben04) and cite [the project](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/brown-cameron-stability/PROOF.md).

## Prove2Me submissions

- [Quantitative limsup bounds at every fixed edge density](../../integrations/prove2me/missions/brown-cameron-random-independence/goal.lean) · [Lean port](../../integrations/mission-proofs/live/brown-cameron-random-independence.lean) · [@vincentmele](https://prove2.me/submissions/b52aaf24-f6b6-4a16-877e-19995529a341) · 2026-12-21. Adam Benazouz (@adamben04) contributed the mathematical disproof. Claude Opus 5.5 is credited on the original Lean formalization, integrated by Cinna Davis. @vincentmele ported it and added W3Bridge for the edge-set probability model. [Source](https://github.com/1337isnot1337/solved-conjectures/commit/f448c34ace61037ce6058dbc516a2b83088a2f15)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
