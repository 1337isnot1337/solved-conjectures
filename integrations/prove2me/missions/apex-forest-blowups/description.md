Grouping vertices into parts trades local complexity for a simpler graph of connections between parts. The question for proper minor-closed classes asks whether one can achieve square-root part sizes while using an apex-forest to arrange the parts.

## Formalization target

For each fixed positive r there is C > 0 such that every n-vertex graph excluding the complete graph of order r as a minor is a subgraph of a blowup of an apex-forest in which each vertex is replaced by a clique of size at most C√n.

The excluded clique formulation covers every proper minor-closed class, since the complete graph on the vertices of any excluded graph contains that graph. The constant may depend on the excluded order. Extra edges in the host are allowed. Deleting some vertex of an apex-forest leaves an acyclic graph.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by Claude and Cinna Davis.

## Selected references

[Original source](https://arxiv.org/pdf/2212.08739#page=14) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/apex-forest-blowups/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/apex-forest-blowups/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/apex-forest-blowups/REVIEW.md)
