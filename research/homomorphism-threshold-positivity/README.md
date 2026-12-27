# Positivity of homomorphism thresholds

[Problem 8.1 of Gishboliner, Huang and Liu](https://arxiv.org/pdf/2608.24623#page=28) asks whether $`\delta_{\hom}(H)>0`$ for every graph $`H`$ of chromatic number at least 3. The [draft proof](PROOF.md) answers yes. It also shows for which odd $`\ell`$ dense graphs without odd cycles of length up to $`\ell`$ can avoid all bounded $`H`$-free images, and gives a version for graphs of VC-dimension at most 4.

The dense graphs are those of [Wang, Wang and Xu](https://arxiv.org/abs/2609.20237) and of [Bourneuf, Steiner, Thomassé and Wigderson](https://arxiv.org/abs/2609.25390). The new part is the choice of the template graph.

**Status, 27 December 2026.** Unreviewed draft. It needs two independent readings and a complete search for earlier answers. The claim is [issue 3360](https://github.com/1337isnot1337/solved-conjectures/issues/3360).

[check_host.py](check_host.py) computes the odd girth of the dense graphs in three small cases. It needs Python and numpy and takes a few seconds.
