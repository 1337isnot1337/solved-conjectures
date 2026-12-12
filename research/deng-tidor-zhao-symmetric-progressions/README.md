# Ruzsa’s question on progressions in uniform sets

**Update, 12 December 2026.** The [coloring and density proofs](coloring/) now give every fixed power, resolve the symmetric coloring conjectures and disprove Green’s proposed lower bound. The precise growth rate in Erdős 160 remains open. The original fixed-power argument below supplies ingredients for the extension.

**Earlier partial result.** For every sufficiently small fixed density $`\alpha`$, there are Fourier-uniform subsets of cyclic groups with four-term progression density $`O(\alpha^6)`$. For any fixed even length $`k\ge4`$, one sequence of $`U^{k-2}`$-uniform sets attains $`O_{\mathcal A}(\alpha^{2k-2})`$ simultaneously for any prescribed finite family $`\mathcal A`$ of $k$-point integer patterns. The constants can be large and depend on the family.

This gives the exponent-five case, with coefficient one, of [Ruzsa’s original question](https://ecroot.math.gatech.edu/E2S-01-11.pdf). The fixed-power estimate alone leaves the every-exponent, symmetric coloring and order-of-growth questions undecided.

The [proof](proof.md) chooses the height of a thin interval using a field norm. The linear relation on vertical coordinates of a progression then forces the step of its horizontal digit vectors to vanish. This replaces a general encoding of colors by a test tailored to the progression equation.

- [Four-term construction with smaller constants](four-term.md)
- [Sources, comparison and verification](review.md)
- [Exact finite checks](verify.py)
- [Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1360)

**Lean status:** none. Written proof with finite cross-checks. No independent mathematical review. Run `python3 verify.py` in this directory with Python 3.12 or later.

The argument was developed by OpenAI Codex in Cinna Davis’s research project. It uses the torus model of Mingyang Deng, Jonathan Tidor and Yufei Zhao and builds on the norm construction of Ruizhe Shi and Yiqi Dong. If you use this result, please credit the authors of the ingredients and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof](proof.md).
