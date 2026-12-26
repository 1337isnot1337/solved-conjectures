All graphs are finite, simple and undirected, with all n vertices counted, including isolated ones. Girth at least six allows forests. A forbidden subgraph is nonempty, differs from the whole graph and has at least three neighbors at each vertex within the subgraph. The induced condition forbids these only on a proper vertex subset. The literal condition also forbids spanning ones obtained by deleting edges. Neither condition imposes a minimum degree on the host. The Heawood graph has independent parts of seven points and seven lines. Point i lies on line j when i − j is 0, 1 or 3 modulo seven.

For every integer n ≥ 10, graphs of girth at least six satisfying the literal condition have at most 2n − 7 edges. A graph has girth at least six, satisfies the literal condition and has 2n − 7 edges if and only if it is isomorphic to the Heawood graph. For every n ≥ 15 there is an admissible graph with 2n − 8 edges.

This is the alternative reading of the original question. The written proof gives the sharp maximum at every order from 10 onward. The Lean statement includes the lower construction from order 15 onward.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős, R. Faudree, A. Gyárfás and R. H. Schelp, Cycles in graphs without proper subgraphs of minimum degree 3, Ars Combinatoria 25B (1988), p. 199, <https://users.renyi.hu/~p_erdos/1988-06.pdf#page=5>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-girth-six/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/e70420af041dca208b001b0a60f1c6cf6231ee58/research/erdos-girth-six/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/e70420af041dca208b001b0a60f1c6cf6231ee58/research/erdos-girth-six/REVIEW.md>
