An orientation chooses one direction per undirected edge. A dicoloring has no monochromatic directed cycle. The graph parameter is the least number of colors sufficient for every orientation. A graph is vertex-critical at k when its value is k and deleting any one vertex lowers it. The deletion set D(e,k) records the possible numbers of edges removed at once from any such e-edge simple graph while keeping value k in a spanning subgraph.

Let L be log base two of k. For some absolute c > 0 and all sufficiently large k, every r in D(e,k) satisfies e−r ≥ (k−1)√(2e) + c k²L for every e. For every ε > 0, all sufficiently large k and every e ≥ (2+ε) k²L², D(e,k) has a greatest r with e−r ≤ (2k−3)√(2(k−1)e/(k−2)) + (2+ε) k²L².

This strengthens the retained-edge estimate uniformly as the parameter grows. The upper bound includes existence at every integer edge count above the threshold. The exact unrestricted leading coefficient is unknown.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

Paul Erdős, Problems and results in number theory and graph theory (1980), printed pp. 17–19, <https://users.renyi.hu/~p_erdos/1980-30.pdf#page=17>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-vertex-critical-orientations/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/2d17442e3bd42893fde806fd280092110500e595/research/erdos-vertex-critical-orientations/PATHS.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/2d17442e3bd42893fde806fd280092110500e595/research/erdos-vertex-critical-orientations/ESTIMATES-REVIEW.md>
