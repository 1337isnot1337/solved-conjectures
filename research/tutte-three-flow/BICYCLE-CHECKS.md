# A bisection requiring more than one sign exchange

This example accompanies the two written arguments at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SIGN-SWAPS.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/BICYCLES.md>. The conjecture is tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/375>.

## The example

The first 15 vertices of a graph on $0,\ldots,29$ induce the two cycles $0,1,2,3,4,0$ and $0,5,6,7,8,0$ and the path $0,9,10,11,12,13,14$. The rest induce the path from $15$ to $25$ in numerical order, with a triangle on $15,26,27$ and another on $25,28,29$.

Join $1,2,3,4$ to $16,18,21,23$ by all edges except the pairs in corresponding positions. Do the same with $5,6,7,8$ and $17,19,22,24$. The final crossing neighborhoods are listed below.

| Vertex | Neighbors across the original bisection |
| --- | --- |
| 9 | 15, 26, 20 |
| 10 | 25, 27, 20 |
| 11 | 26, 27, 28 |
| 12 | 15, 25, 29 |
| 13 | 27, 28, 29 |
| 14 | 26, 28, 29, 20 |

The graph is simple, 5-regular and 5-edge-connected. Neither the original bisection nor any of its 225 single exchanges admits the orientation with indegree one on the first side and four on the second. But exchanging vertices $1$ through $8$ with $16$ through $24$ except $20$ works. The new first side has tree components of orders four, four and seven. The second has two triangles plus trees of orders one, four and four. This illustrates the last step of the bicycle proof.

The program <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_bicycles.py> checks the graph, calculates the minimum edge-cut from zero to each other vertex by unit-capacity flow, and tries all single exchanges by matching edges into prescribed indegree slots. Run it with Python 3.10 or later, with assertions enabled. No third-party packages are needed.

## Scope and review

OpenAI Codex derived the arguments and wrote the example and checks. A second Codex session independently read the complete bicycle argument on 27 December 2026 UTC at SHA-256 `630ec23e2910d9ca75dad677253008555c9972fa2ed2ffc076f650cfc90d3b3d`. It found no gap in the paths, the three groups, the residue counts, the final repartition or the matching of the resulting tree components. Another Codex session checked the sign exchange proof at SHA-256 `273a4b2999ccd0b3dc8f8cd5298c9d22909f6069f3f68d37714467ea1fb11a46`, including the exceptional degrees, cut formulas, single-path reversal and extremal argument. Subsequent clarifications in that note address the treatment of parallel edges in a contraction and the domain of the minimization. These readings covered written mathematics only, excluding the new example, programs and prior work.

For the earlier pseudoforest bisection and matching approach see <https://hexagonmath.org/pdf/2612.06561v1>. The source audit at <https://github.com/1337isnot1337/solved-conjectures/issues/375#issuecomment-8107768559> and additional searches for connected and bicyclic bisections and sign exchanges did not find a general proof. No priority or formal certification is claimed. The construction above shows why the second, larger exchange is useful. It does not establish the existence of the required bisection in every graph under consideration.
