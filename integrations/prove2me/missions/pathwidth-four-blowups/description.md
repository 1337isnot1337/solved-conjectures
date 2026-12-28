Grouping vertices into parts trades local complexity for a simpler graph of connections between parts. The question for proper minor-closed classes asks whether one can achieve square-root part sizes while using a graph of pathwidth at most four to arrange the parts.

## Formalization target

For each fixed positive r there is C > 0 such that every n-vertex graph excluding the complete graph of order r as a minor is a subgraph of a blowup of a graph of pathwidth at most four in which each vertex is replaced by a clique of size at most C√n.

The excluded clique formulation covers every proper minor-closed class, since the complete graph on the vertices of any excluded graph contains that graph. The constant may depend on the excluded order. Extra edges in the host are allowed. A path decomposition is a nonempty finite sequence of bags that covers every vertex and edge. The indices carrying a vertex form an interval. A bound k on pathwidth permits bags of at most k + 1 vertices.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by Claude and Cinna Davis.

## Selected references

[Original source](https://arxiv.org/pdf/2212.08739#page=15) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/pathwidth-four-blowups/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/pathwidth-four-blowups/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/pathwidth-four-blowups/REVIEW.md)
