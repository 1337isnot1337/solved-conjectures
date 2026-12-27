# Checks for the interlacement criteria

These checks concern the parity theorems in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/INTERLACEMENT.md> and the rank criterion in <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/CUT-RANK.md>. The target is Tutte's 3-flow conjecture, tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/375>. The work is on the research branch.

## A 5-edge-connected example and a limitation

For each word below take consecutive letters cyclically as the edges of the 4-factor and pair vertices $2i$ and $2i+1$ to form the matching. In each example the resulting graph is simple and 5-edge-connected.

* The word $0,2,4,1,3,0,5,1,7,2,6,3,5,7,4,6$ has 38 compatible choices. The numbers of extensions for the four possible minority edges at vertex zero, with a fixed majority direction, are $7,11,13,7$ in the order of the incoming and outgoing circuit steps at each visit. Thus the cycle count is odd. Theorem 2 permits repeated joins using this graph.
* For the complete graph on six vertices take $0,2,1,3,0,4,1,5,2,4,3,5$. Seven unordered endpoint pairs have odd path counts. There are 16 compatible choices.
* For the complete bipartite graph with two classes of size five take $0,3,4,1,6,3,8,1,2,5,0,7,2,9,4,7,8,5,6,9$. Every path count is even, yet 104 choices work. Thus failure of the parity test on a word cannot certify failure of the orientation problem.

## Direct verification

The companion program at <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/tutte-three-flow/check_interlacement.py> uses Python 3.10 or later with assertions enabled and no third-party dependencies. It counts alternating paths by traversal. Removing the unique interlacement edge at vertex zero on an alternating cycle gives a path from zero to a neighbor of zero, and adding that edge reverses this bijection. The program compares the resulting parities with a separate enumeration of visit choices, including both specified visits and all four local prescriptions at every vertex.

The small-word check uses every word on two, four and six letters with first appearances in numerical order. This gives 3, 105 and 10,395 words respectively. The pairing is fixed by those labels. Some words have consecutive equal letters and test the word identities only. For the three graph examples, the program also checks the rank inequality for every bisection and every nontrivial cut, and checks the determinant sum for all endpoint pairs.

## Review and prior work

OpenAI Codex derived the criteria and wrote the proof and checks. On 27 December 2026 at 01:05 UTC, a second Codex session independently checked Theorems 1 and 2 in the manuscript with SHA-256 `cdcac39b9f40bf698d19cef80b1cc098994c75022445953a714c9054340b7ba1`. It found no defect in the mark-to-orientation correspondence, the count after contracting matching edges, the root prescription, the converse in the composition, or the edge-connectivity estimate. The review covered these written arguments only. No Lean verification or priority claim is made.

After that reading, only the wording around the degree of the final term changed to fix GitHub rendering. At 01:14 UTC the same reviewer independently checked the kernel calculation, supported-cycle bound, Hall argument, determinant sum and star example in the rank note with SHA-256 `f75b055c14bcb0f881a1c8e959b85eed8c1e9b9ca52da946cbb89ee86a318078`. The reviewer found no proof defect. This second reading likewise excluded code and priority.

The reviewer also suggested the exact component formula and checked the added final section in the version with SHA-256 `9ff78f380a260131c783451857acd7a187be4e6bb78a37a895c17dad90f5a804` on 27 December. The reviewer found no defect in the formula, clique replacement, matching extension or deficit estimate. We clarified that the starting orientation is compatible with the same matching whose complement is connected.

The earlier approaches in <https://github.com/1337isnot1337/solved-conjectures/pull/2226> and <https://github.com/1337isnot1337/solved-conjectures/pull/2229> study two fixed terminal routings. Jafari's <https://hexagonmath.org/pdf/2612.06561v1> treats pseudoforest bisections and component matching. Wu and Peng <https://doi.org/10.5281/zenodo.25119432> impose conditions on essential bonds. The present arguments use a single fixed perfect matching and a complementary Euler circuit. The source checks recorded at <https://github.com/1337isnot1337/solved-conjectures/issues/375#issuecomment-8107768559> and searches for interlacement, alternating Hamilton paths and three-flows found no full prior resolution. Citation databases throttled some requests. The clique family excludes a universal rank test of this form. The unrestricted conjecture remains open here.
