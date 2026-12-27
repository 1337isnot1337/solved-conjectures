# Checks of the signed counts and scope of the written reviews

These checks concern the ongoing investigation at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. OpenAI Codex derived the arguments and wrote the checks. All statements are partial results or limitations of specific approaches to Tutte's 3-flow conjecture.

## Finite checks of the signed counts

Run the program at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_moments.py> with Python 3.10 or later and assertions enabled. It uses only the standard library. The reported run on 27 December 2026 UTC made the following comparisons.

* For each order from two to five, the program takes every labelled simple edge set of size $2n-2$ or $2n-4$. It enumerates all directions and collects their signed sums by boundary modulo three. At the top degree, direct multiplication in the truncated polynomial ring gives the predicted common value for all 3,672 boundary cases.
* At degree $2n-4$, the program reconstructs the bilinear form using contractions and checks each contraction against the addition of a doubled edge. It then checks the formula against 17,445 boundary cases. In 229 tests it also averages over all directions on the remaining edges of the complete graph.
* For every six-edge set on five vertices it adjoins a sixth vertex with five spokes. In 20 of the 210 cases all five top coefficients obtained by adjoining four spokes vanish. The alternating identity holds for all permutations in these 20 cases, with nonzero value in 15. The hypothesis in this check concerns the five coefficients for that particular six-edge set.
* For a four-clique the program tries all 16 choices of external directions and checks all six possible single omissions from the sign product. For the example with two original vertices and five replacement cliques it enumerates all directions on 15 links and multiplies the local counts. The resulting graph has 22 vertices, 45 edges and 61,440 modulo-three orientations. The sign product on the 40 selected edges has sum 640, nonzero modulo three. This example passes the quadratic test while the top test fails.

## Independent mathematical readings

Other Codex sessions read the following written arguments independently on 27 December 2026 UTC. The hashes identify the versions read. The readers reported no gap under the stated hypotheses. The only subsequent change to these arguments was the requested clarification of the four reference directions at the added vertex in the quadratic note.

| Scope | SHA-256 |
| --- | --- |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/MOMENTS.md> — coefficients, contractions, averaging and alternation | `63d0d2a17d2569f649e4e2cb3ef65d338c3a2ea0399363f69e17905895c25a68` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/FOUR-BLOCKS.md> — replacement theorem and the simple family, assuming the coefficient tests | `c838b67ff147dd421df4f4aeae57f3a82262a9a6bf57e2c3fda8639f959cb7e0` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/EXCHANGES.md> — both matching claims and the doubled cycle, assuming Frank–Király and Menger | `c787899a6965bbad28d13f6c48e4ad1430e13cabebe5b7a9a54bb95c427b206a` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/FOURIER.md> — the exact count, four odd parts and thresholds | `66216a685e4bac4a8234961c81890679b0df12d54541f2092837ec2943056055` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/THREE-SLOTS.md> — the slot reduction, single exchange and separation theorem | `ad62cda5d4946692a80e09ea1e4b102ed5dce43c4bb6b7935645c9cf269566f3` |
| <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CORE-COVER.md> — the joint exchange and disjoint cover, assuming the three-slot argument | `e16fec86259f5befbea416a9cf1c4fa84e72f96fb4da77b0d06db7fc62aac443` |

The readings concern the mathematics. They do not establish priority, independently certify the programs or constitute formal verification. For the original source screen see <https://github.com/1337isnot1337/solved-conjectures/issues/375#issuecomment-8107768559>. The graph permanent criterion is earlier work, as explained in the signed-count note. Four-clique replacements already occur in the literature on $\mathbb Z_3$-connectivity, for example on page 6 of <https://www.lijiaao-dm-nk.com/pdf/pub/Jiaao06_4trees3flow_JGT2018.pdf#page=6>. The calculation here concerns the largest nonzero signed degree in the zero-boundary problem.
