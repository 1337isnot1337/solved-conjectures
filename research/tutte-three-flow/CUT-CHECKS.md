# Checks on four-edge cuts, wheels and induced cubic six-vertex graphs

These are research steps toward <https://github.com/1337isnot1337/solved-conjectures/issues/375>. The conjecture remains open. The proofs are written arguments. The finite checks below are supplementary, with no formal verification.

## Written readings on 27 December 2026

Independent Codex sessions checked the following arguments. The readings cover the mathematical text, not the code or priority. No gap was reported.

| Proof and scope | SHA-256 read | Readers |
| --- | --- | ---: |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/HALVES.md> — degree reduction, doubling a shore, contraction preserving the obstruction, and sizes and structure of the four-edge cuts | `43f3b596827914f92f9a2869ddf7e5b701ed49b5835ea4fb52a074436d73c11d` | 2 |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/RIM.md> — singleton terminals, three separating cuts and lifting | `969a71b60300bec2bcc80e925378a2f70a939ddbf68163bf527441f9722c100e` | 1 |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CUBIC-SIX.md> — triangle and matrix demands, small cuts, distinguished vertices, pairing links and augmented bipartite graph | `2ca22c7dacda75384ee9ba6de94bdd366f6ce0634c0cf57bba688cc3dba3e116` | 2 |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/FIFTEEN.md> — partition excess, exceptional part, possible merger and path lengths | `1e5c315855f2624fcac2a494108ca18e8ce1b2cbc95a8e8d12e36587e7bc30e1` | 1 |

After the readings of the four-edge cut proof, a sentence was added explaining how to discard and restore a loop created by splitting. The hypotheses differ between the results. The four-edge cut and neighborhood restrictions apply to the original minimum counterexample. The saturated-cut bound of fifteen requires additional hypotheses on a minimum counterexample among all 5-edge-connected graphs.

## Exact finite checks

Run <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_six.py> with Python 3.10 or later and assertions enabled. The program starts with the zero vector and adds both signs of each edge successively, keeping the set of all distinct divergences modulo three. The run on 27 December gave the following counts.

* The triangular prism realizes 224 of the 243 zero-sum vectors. The complete bipartite graph with parts of size three realizes 229. Both include all 162 vectors with nonzero sum in the specified class of three vertices.
* In the bipartite case all nine vectors arising from the paired links with two distinguished vertices are realized. The augmented complete bipartite graph with parts of sizes three and five realizes all 2,187 zero-sum vectors.
* Wheels with rim length three through ten realize all allowed vectors, omitting precisely the zero vector in the odd cases.
* The program also enumerates the multigraphs of occupied cells in the 5-edge-connected wheel proof at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/WHEELS.md>. With four even cells, at most one odd cell at a fixed representative label, the indicated degree bounds and total crossing cost at most nine, 24 multigraphs meet the preliminary restrictions. Each has a coordinate cut of size at least four.

## Source limits

The standard reductions and equivalences are background. See <https://arxiv.org/abs/1503.03572> and Kochol at <https://www.sciencedirect.com/science/article/pii/S0095895601920544>. The four-edge argument builds on the single-type descent already in this research record. The odd-wheel lifting step is due to Li, Luo and Wang, <https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf#page=4>. The 27 December search for related statements included critical graphs, smallest counterexamples, reductions using small cuts, wheels, prisms and complete bipartite subgraphs, and recent work on forbidden cut sizes such as <https://arxiv.org/abs/2609.08377>. This bounded search did not establish priority for any of the exact restrictions.
