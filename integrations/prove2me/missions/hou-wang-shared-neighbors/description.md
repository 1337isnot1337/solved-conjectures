In a tree expansion each edge gets r−2 new vertices of its own. The competition between two constructions depends on the number of forbidden pairs on a small center set. When the pair counts tie, intersections of size three decide the answer.

## Formalization target

Fix r ≥ 4 and a bipartition of a tree whose smaller side A has odd minimum degree k ≥ 3. Suppose two degree-k vertices of A share a neighbor. Let b+2 be the minimum degree of such a neighbor, q = |A|−1 and c = binom(q,2)−⌊q(b−1)/2⌋ for b ≥ 1. For all sufficiently large orders the maximum r-uniform families avoiding the expansion are exactly Family 2 if b ≥ 1 and c < (k−1)/2, and exactly Family 1 otherwise.

The goal classifies the maximizing families, so counting any one of them gives the extremal number. A tree edge is indexed by its two endpoints in increasing order. Separate injections supply original vertices and private edge vertices, with disjoint images. The core of Family 1 is a modified complete bipartite graph. The core of Family 2 consists of two cliques. Every permitted center graph J is included.

## Scope and credit

The repository provides a written proof. This Mission asks for a Lean proof of the stated claim.

The written result is by OpenAI Codex and Cinna Davis.

## Selected references

[Original source](https://arxiv.org/pdf/2610.15447v1#page=26) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/hou-wang-shared-neighbors/README.md) · [Proof 1](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/hou-wang-shared-neighbors/PROOF.md) · [Proof 2](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/hou-wang-shared-neighbors/PAIRS.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/hou-wang-shared-neighbors/AUDIT.md) · [Core construction](https://arxiv.org/pdf/2610.15447v1#page=3) · [Earlier bound](https://arxiv.org/pdf/2610.15447v1#page=6)
