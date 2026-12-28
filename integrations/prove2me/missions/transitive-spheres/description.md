For a vertex of an oriented graph, count the vertices at distances exactly one and two along outgoing arcs. Vertex transitivity forces a strong structure when the second count never exceeds the first.

## Formalization target

A finite relation is an orientation transitive on vertices with second out-sphere no larger than the first at every vertex if and only if it is built by iterated lexicographic products from edgeless graphs, powers of directed cycles and vertex-transitive regular tournaments, up to isomorphism.

The cycle factors take steps 1 through k on a cycle of length strictly greater than 2k. The second sphere excludes both the starting vertex and all direct successors. The goal uses the weak inequality in the original question. The repository proof derives equality for the classified family. The unrestricted directed girth conjecture remains open.

## Scope and credit

The linked Lean development already proves the stated result. The task here is to recover it in Prove2Me’s pinned environment.

OpenAI Codex wrote the proof for Cinna Davis. Farzan Ahmed Hossain contributed the Lean formalization with Claude Sonnet 5.6.

## Selected references

[Original source](https://arxiv.org/pdf/2603.29626v1#page=22) · [Published result](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/transitive-spheres/README.md) · [Proof](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/transitive-spheres/PROOF.md) · [Source and scope](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/transitive-spheres/REVIEW.md) · [Repository Lean](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/lean/Conjectures/TransitiveSpheres.lean) · [Formalization notes](https://github.com/1337isnot1337/solved-conjectures/blob/f51a6f97710bf1bf11f33e3e73e798e889a05e74/results/transitive-spheres/FORMALIZATION.md) · [Hamidoune](https://arxiv.org/pdf/0902.1680#page=7)
