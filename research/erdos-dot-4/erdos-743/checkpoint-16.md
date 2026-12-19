# Checkpoint 16: degree balancing plus every vertex cut does not suffice

Preliminary research on Erdős #743. Obstruction to a proposed refinement
of Fishburn's degree balancing theorem, not a counterexample to #743.

Fishburn's theorem permits assigning tree degrees (padding with zeros)
so all host column sums are n-1. It does not give adjacency compatibility.
See Fishburn, *Balanced integer arrays: a matrix packing theorem*,
JCTA 34 (1983), 98–101, DOI 10.1016/0097-3165(83)90045-6, and the
statement in [Böttcher–Hladký–Piguet–Taraz, §1](https://arxiv.org/pdf/1404.0697#page=2).
It is natural to retain these degree slots and add exact per-cut bounds
and pairwise realizability.

Fix a labeled degree profile D and shape for each row. For a subset X
of host edges define l_i(X) and u_i(X) as the minimum and maximum
numbers of X-edges over all realizations of row i with that shape and
profile. Any full packing must satisfy sum l_i(X) <= |X| <= sum u_i(X).
One may test these inequalities for all vertex cuts, and in addition
require that any pair of rows has disjoint realizations.

## Order six witness

Use vertices 0,...,5 and the following rows from largest to smallest:

    shape                              labeled degree vector
    double star, centers of degrees 4,2  (1,1,1,1,2,4)
    5-vertex path                        (0,1,2,2,2,1)
    4-vertex path                        (2,1,1,2,0,0)
    3-vertex path                        (1,2,0,0,1,0)
    single edge                          (1,0,1,0,0,0)

Every column sums to five. There are 4,6,2,1,1 realizations respectively
and the receipt lists them all. The 3-vertex path uses 01 and 14; the
single edge is 02. The 4-vertex path must attach a leaf at vertex 0:
its only choices are edges {01,03,23} and {02,03,13}. Either overlaps
with one of the two smaller rows. Yet each pair can avoid overlap
when considered on its own, and for every nontrivial cut the sum of
independent row minima and maxima brackets its host size. Both claims
are checked by directly enumerating ten row pairs and 31 cuts, purely
on the listed realizations. The non-cut edge set {01,02} gives the
strict lower-bound contradiction 3>2.

The example lifts to every n>=6 by successively adding a largest
spanning star, with its center new and fixed in the extra degree row.
Every higher row can be independently realized as its prescribed
star, and all such stars are mutually disjoint and disjoint from old
realizations. For any new host cut each star contributes its fixed
share, leaving precisely the base cut. The old two-edge obstruction
is unchanged. Thus full column balance, pairwise realizability and
all vertex cuts together are not sufficient at any of these orders.

## Exact screen and next question

The companion code enumerates every labeled tree of each order on
a subset of the host and indexes it by unrooted shape and labeled
degree vector. It recursively enumerates balanced profiles, with
lexicographic column symmetry breaking. Through n=6 it tests integral
packing and the independent row inequalities. At n=6, 2761
nonrealizable profiles up to relabeling were found, 258 of which
pass all graph cuts; 174 of those also pass pairwise tests. All such
nonrealizable profiles through n=6 are detected by some host-edge
subset bound. This is finite evidence, not a sufficient-condition
theorem. The conjecture still allows choosing a different profile.

A stronger relaxation is fractional packing: take a convex
combination of realizations for each row so total edge marginal is
one everywhere. Separating hyperplanes say the corresponding row
bounds must hold for every real edge weight function, not just
indicator functions. The interesting next question is which
structure in a jointly chosen degree profile could force integral
rounding or support shape-preserving correction.

## Prior-art audit continuation

Cairn Commons exact tracker https://cairn-commons.com/problems/erdos-743
shows the full statement with zero claims. Public dataset search
of graph-theory-AI/graph-conjectures data/problems.json,
graph-theory-AI/Graph-Theory-LLM-Proofs catalog/problems.json,
10m-u/open-problems-catalog data/problems.json and the
suvrit/count-ex-machina README found no exact-title, author pair,
problem number, or two leading arXiv-ID matches. This does not cover
all paths or commits in those repositories.
