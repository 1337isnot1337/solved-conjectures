After deleting h vertices from a graph on n vertices, a split of size s consists of two parts of sizes s and n−h−s with no edges between them. A size from 0 through n−h is missing if no such choice is possible. A gap of positive width w starting at a consists of w consecutive missing sizes beginning at a. N(h,w) is the least order of a tree having such a gap.

There is an absolute C≥0 such that for h,w≥1 and B=2h+w, N(h,w) exists and (B−C)3^h≤N(h,w)≤(B−1/2)3^h−1/2. Also N(0,w)=w+1 for w≥1. In any tree with gaps of width w at a and b, n/3^h≥B+min(|a−b|,B/3)−C. For each integer r≥0 and 0<ε<4·3^r, for all sufficiently large h and 0≤u≤(4·3^r−ε)h, take the cap ⌊(2·3^r h+u)3^h⌋. Every forest of order from h to the cap has at most C′ h^r(1+u) missing sizes. If r≥1 or u≥4 some tree in that range has at least c h^r(1+u) missing sizes. Both positive constants and the threshold may depend on r and ε.

The formal goal covers the uniform bounds and the counting theorem. The separate written proof gives the exact inverse constant and classifies equality for large parameters. The original question asks for the answer at each order.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős, R. J. Faudree, C. C. Rousseau and R. H. Schelp, Problem 2, p. 325, <https://users.renyi.hu/~p_erdos/1988-03.pdf#page=7>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-faudree-rousseau-schelp-tree-splits/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/b14a164b5284f7e2293e9921b16238e7f95f4e57/research/erdos-faudree-rousseau-schelp-tree-splits/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/b14a164b5284f7e2293e9921b16238e7f95f4e57/research/erdos-faudree-rousseau-schelp-tree-splits/REVIEW.md>

Missing-size counts, <https://github.com/1337isnot1337/solved-conjectures/blob/b14a164b5284f7e2293e9921b16238e7f95f4e57/research/erdos-faudree-rousseau-schelp-tree-splits/SPECTRUM.md>

Exact inverse theorem, <https://github.com/1337isnot1337/solved-conjectures/blob/b14a164b5284f7e2293e9921b16238e7f95f4e57/research/erdos-faudree-rousseau-schelp-tree-splits/EXACT.md>.
