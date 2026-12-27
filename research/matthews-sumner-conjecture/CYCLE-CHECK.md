# Finite checks for the vertex-avoidance reduction

This is computational evidence for
[issue 502](https://github.com/1337isnot1337/solved-conjectures/issues/502).
None of the arguments in the
[written reduction](https://github.com/1337isnot1337/solved-conjectures/blob/246e97038ce8b9c02fae4c4963de9432aee99883/research/matthews-sumner-conjecture/ROOTED.md)
uses these checks.

The two tests start from short-form graph6 records for connected simple
cubic graphs. In the first, every vertex must have a dominating cycle
omitting it. In the second, each matching of size three must lie on a
dominating cycle. The witness can be different for each request.
A cycle dominates if its vertices meet every edge.

## Method

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/matthews-sumner-conjecture/marked.cpp)
chooses a spanning tree, then forms the fundamental cycle of each
non-tree edge. These cycles form a basis over the two-element field.
Indeed each contains its own non-tree edge only among such edges, and
cancelling all the non-tree edges of an even subgraph leaves an even
subgraph of a tree, which must be empty. The checker traverses the
nonzero combinations in Gray-code order.

Each even subgraph is a disjoint union of cycles and isolated vertices.
At a vertex of degree three the first two incidence bits determine the
third by parity. Thus the union of the two corresponding vertex masks
is the support. The checker discards a support with adjacent vertices
outside it. It then follows one circuit and rejects the subgraph if any
support vertices remain.

In `roots` mode, intersect the supports of the accepted cycles. It
suffices to test a support when it would shrink the intersection.
The search stops as soon as this intersection is empty. In `triples`
mode, for every independent pair of edges store the union of the edge
sets of all accepted cycles containing the pair. Test each third edge
disjoint from the pair for membership in that union. This is an
existence test for one cycle containing all three edges.

## Inputs and scope

The inputs came from Gunnar Brinkmann's
[Minibaum](https://caagt.ugent.be/minibaum/) using the
[generator source](https://caagt.ugent.be/minibaum/minibaum5.c) with
SHA-256 `6f501b1cf2a286a559d3cf022c5e5788b5f5eadcd5a0d69984ae268081447f84`.
The local build used GNU C11 at optimization level 3, with an aborting
wrapper for the unused system call. The argument sequences after the
executable were `N 5 s g Z5` for roots and `N 4 s g Z4` for triples,
where `N` is the order. These request graph6 output at that order with
the indicated minimum girth and cyclic edge connectivity. Feed the
output to the checker compiled as C++20, with the corresponding mode
as its sole argument.

The checker verifies the graph6 format for the stated orders, degree
three and connectivity. It relies on the generator for girth, cyclic
connectivity, completeness and isomorphism rejection. Counts are for
the files produced in this run. An independent depth-first search for
simple cycles agreed on the root inputs through order 20. For controls,
the complete graph on four vertices permits every vertex to be omitted
and the complete bipartite graph with parts of size three permits none.

## Results

For each of the following orders all vertex requests succeeded.

| Order | Graphs |
| ---: | ---: |
| 10 | 1 |
| 12 | 2 |
| 14 | 9 |
| 16 | 47 |
| 18 | 440 |
| 20 | 5,588 |
| 22 | 88,074 |

In total 94,161 graphs gave 2,058,220 vertex requests.

Every matching in the second test also had a witness.

| Order | Graphs | Matchings of size three |
| ---: | ---: | ---: |
| 10 | 5 | 725 |
| 12 | 18 | 6,048 |
| 14 | 84 | 54,096 |
| 16 | 607 | 665,272 |
| 18 | 6,100 | 10,485,900 |
| 20 | 78,824 | 200,212,960 |

The graph counts in this second table agree with
[OEIS A175847](https://oeis.org/A175847). This comparison alone does
not certify completeness. The experiments leave the general statements
open.
