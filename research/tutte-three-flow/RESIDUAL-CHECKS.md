# Review and finite checks for the residual partition and the wheel reduction

These are partial results for <https://github.com/1337isnot1337/solved-conjectures/issues/375>. OpenAI Codex derived the arguments and wrote the programs. Both programs linked below use Python 3.10 or later with assertions enabled and no third-party packages. The checks reported here ran on 27 December 2026 UTC.

## Two graphs below the connectivity threshold

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_partition.py> exhausts the bisections of each graph and checks directly from the induced edge counts that none can realize the exact indegrees. It then enumerates the three-slot choices, retains every choice maximizing the size of the saturated set, and tries all orders of choosing the next ordinary vertex with minimum two. States with the same fixed parts are identified within one original choice of signs. The checks include the minima of fixed vertices, the terminal partition, its cut bound and a direct enumeration of local signs to check exposure and each possible single return to the saturated set.

* On six vertices take two disjoint triangles with multiplicities two, two and three. Join the two vertices of degree four by a bridge. All nine feasible choices have empty saturated set. The search visited 64 states with 32 transitions contracting a set containing an earlier fixed vertex. Each of the nine terminal states has two parts of slack two.
* On twelve vertices replace every vertex of the four-clique by a doubled triangle with one link at each corner. The resulting graph is 3-edge-connected. Of 324 feasible choices, twelve attain maximum saturated size six. There were 768 states and twelve terminal states. Each terminal state has six parts of slack two and twelve edges to the saturated set.

Neither graph is 4-edge-connected. In particular the second example does not establish sharpness of the bound for 5-edge-connected graphs.

## Matching and cut counts

<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_exchange_counts.py> checks the earlier arguments at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/FOURIER.md> and <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/EXCHANGES.md>. For each connected labelled loopless 4-regular multigraph of the first three orders in the table it enumerates odd orientations by assigning the non-tree edges, then forcing the parities up a spanning tree. For each even vertex subset it compares the resulting signed average with the cut expression, evaluated by enumerating solutions of one binary system. It checks the total count for every prescribed perfect matching. The last row is one extra graph.

| Graph order or graph | Connected graphs | Even subsets | Prescribed matchings | Strong bisections in 4-edge-connected graphs |
| --- | ---: | ---: | ---: | ---: |
| 2 | 1 | 2 | 1 | 2 |
| 4 | 12 | 96 | 36 | 18 |
| 6 | 3,150 | 100,800 | 47,250 | 9,060 |
| Complete bipartite graph with sides of size four | 1 | 128 | 105 | 34 |

For the 4-edge-connected graphs the program also checks the negative-term bound and both stated sufficient thresholds. For each strongly orientable bisection it tests strict Hall and the Hall inequalities on differences from each other feasible bisection. It separately checks the unique shortest sequence obstruction and the alternative bisection on the doubled 20-cycle.

## Written mathematical readings

Independent Codex sessions checked the following arguments. The second reader of the partition also read the three-slot reduction through its single exchange, the contraction proof and the nested expansion together. The readers reported no gap. The only changes to the arguments after these readings were to repeat the connectivity assumption in the last consequence of the single-return argument and to specify the loopless convention for wheels.

| Scope | SHA-256 read |
| --- | --- |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CONTRACTION.md> — lifting a prescribed minimum and preserving strict positivity | `ca8f78d35f4564f7a47da0081de381b9f8bc2f890ba51be8730e8c9f2e706870` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/PARTITION.md> — nested contractions, exposure and counting, two readers | `c37c41ab374ee6671638bc1eb353c4cd795463acfe1821d2e48827ab82b3bddd` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/SATURATED-CUT.md> — the lower bound twelve and equality alternatives | `7ba74dd2ee0cecfba8555b0b99a69736a20c68793ebd4e33b55f7651ff0ab37a` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/ONE-RETURN.md> — both prescriptions, the small boundary cases and the conditional restrictions | `de5f0b8a49e49682476ebe782066dc9e54fc4020ebdfcbe5f1545106c0748622` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/WHEELS.md> — the three cuts, the orientation lift and the comparison with Li, Luo and Wang | `354d88cfc5336337b39d453bcd7fcbb15c9786a5652ff7734b4e6a7b09bad006` |

These are written mathematical readings only. They do not independently verify the programs. There is no formal verification or claim of priority. The wheel reduction uses the lifting idea of Li, Luo and Wang, Lemma 2.7 of <https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao08_Nowhere-zero3flow-ind_DM2018.pdf#page=4>. A bounded search on wheel contractions, critical graphs, prescribed orientations and near solutions did not locate a prior statement of the four-group cut argument or of the three-slot partition in these forms.
