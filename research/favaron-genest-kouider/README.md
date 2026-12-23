# Replacing a vertex by a clique in a regular path decomposition

[Issue #886](https://github.com/1337isnot1337/solved-conjectures/issues/886) concerns [Favaron, Genest and Kouider, §6, Conjecture 1](https://doi.org/10.1002/jgt.20413). They ask for an edge partition into simple paths of $d$ edges in every simple odd $d$-regular graph with a perfect matching. The closure rule below requires an input partition. The existence question remains open.

**Vertex expansion.** Let $d=2m+1$ be prime. Given such a path partition of a finite simple $d$-regular graph, replace any vertex $v$ by a fresh clique of order $d$. Attach each of the original incident edges to a different clique vertex in any prescribed order. The expanded graph has a $d$-edge path partition. The operation can be iterated and preserves the existence of a perfect matching.

This gives a reduction for a minimum-order counterexample in prime degree. It cannot contain a clique of order $d$ with distinct exterior neighbours and a perfect matching using just one edge from the clique to its exterior. Indeed, contracting the clique and discarding its internal edges gives a smaller simple $d$-regular graph. The exterior matching edges and the one retained boundary edge give a perfect matching. A partition of that smaller graph would expand back.

## Proof

Counting edges gives half as many paths as vertices. Each vertex is an endpoint an odd number of times since each internal visit accounts for two incidences. The endpoint counts sum to the number of vertices, so every vertex occurs once as an endpoint and $m$ times internally.

Keep the path ending at $v$ with its last edge reattached. Each internal visit splits a different path into two fragments. Orient both toward the clique, counting the incident edge in each fragment. Write their lengths as $t_i$ and $d-t_i$ with $1\le t_i\le m$, for $1\le i\le m$.

Work with residues modulo $d$. For each $i$ from 1 to $m$, the step $i$ gives a Hamilton cycle by primality. These cycles partition the clique edges by unsigned difference. Apply the prime seating theorem of Preissmann and Mischler, in the form of [Kohen and Sadofschi, §3](https://arxiv.org/pdf/1006.2571#page=2), to the $m$ nonzero differences $i t_i$. This gives disjoint ordered pairs of residues with

```math
b_i-a_i=i t_i\pmod d.
```

Translate to leave residue zero unused. Label the attachment of the endpoint path zero. For pair $i$ label the longer fragment's attachment $a_i$ and the shorter one's $b_i$. All $d$ attachments are distinct, so this simply labels the given clique.

Extend the longer fragment from $a_i$ to $b_i$ in step $i$, using $t_i$ edges. Extend the shorter from $b_i$ to $a_i$ along the remaining $d-t_i$ edges. Each old fragment meets the clique only at its attachment. Each extension is therefore simple, and the two fragments produce two separate paths of length $d$. The arcs partition the clique edges. All old edges, including reattached ones, occur exactly once.

The expanded graph is again simple and $d$-regular. If a perfect matching was given, retain its matched edge at $v$ with its new attachment, keep all other matching edges and match the other $d-1$ clique vertices internally.

## A degree-five example

The [earlier edge splice](https://github.com/1337isnot1337/solved-conjectures/issues/886#issuecomment-7977486712) attaches a dense piece by two edges. This rule redistributes all incident edges. For instance, start with the complete bipartite graph with parts $A,B$ of size five, indexed modulo five. Translate all subscripts of the path

```math
A_0,B_0,A_{-1},B_1,A_{-2},B_2
```

by the same residue. Its five successive differences (always the $B$ index minus the $A$ index) are 0 through 4, so the five translates partition the edges. Expanding $A_0$ gives a 14-vertex graph decomposing into seven paths.

Every perfect matching uses exactly one clique boundary edge because the four remaining vertices of $A$ use four vertices of $B$. Write $ab,cd$ for the matched clique edges and $e$ for the fifth clique vertex. The triangle $abe$ and square $abce$ share $ab$ and the square has exactly one matching edge. Also the four vertices $a,b,c,d$ contain a diamond subgraph through $ab$ by omitting $cd$. Thus neither the [triangle–square condition](https://github.com/aadrianvv/solved-conjectures/blob/e273a13686582651524a9e19ad5a0ecebce8cd8e/research/2026-11-25-target-shortlist/04d-regular-path-matching-relative-theorem.md) nor the [matching-edge diamond condition](https://github.com/aadrianvv/solved-conjectures/blob/e273a13686582651524a9e19ad5a0ecebce8cd8e/research/2026-11-25-target-shortlist/04g-regular-path-p5-and-m-diamond.md) from the issue applies.

A bounded search for regular path decompositions, odd-degree vertex expansions and clique replacements found no matching transfer in the issue, the two repository branches or the literature checked. This comparison does not establish priority.

## Checks and formal scope

Run `python3 research/favaron-genest-kouider/check_clique.py` with Python 3.10 or later. The [checker](check_clique.py) searches for residue pairs for every multiset of shorter lengths at primes 3, 5, 7, 11, 13 and 17. It verified all 7,037 local patterns, including simplicity and exact edge coverage. It also constructs the 14-vertex example, checks its partition and checks the obstructions for all 360 perfect matchings.

[PrimeExpansion.lean](PrimeExpansion.lean) proves the endpoint count from the incidence and total-count identities in every odd degree. At degree five, `expansion` takes the split representation above with arbitrary outside vertices, untouched paths and any bijection from the five labels to the physical ports. It constructs a partition into simple paths with six vertices, proving exact multiset equality for unordered edges. All four ordered length patterns are checked by kernel reduction. Extracting the split from an input graph, the general prime construction using the seating theorem, and the matching and contraction arguments are written proofs.

To check the standalone module, run the following from the repository root with the pinned Lean and Mathlib dependencies available in `lean/`. Use a fresh directory for the compiled file.

```sh
cd lean
work=$(mktemp -d)
cp ../research/favaron-genest-kouider/PrimeExpansion.lean "$work/"
lake env bash -ec 'cd "$1"; export LEAN_PATH="$PWD:$LEAN_PATH"; lean -j2 -DwarningAsError=true -o PrimeExpansion.olean PrimeExpansion.lean; leanchecker -v PrimeExpansion' _ "$work"
```

The local check used Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`. The module passed with warnings treated as errors and kernel replay succeeded. The printed dependencies contain only standard axioms (`propext`, `Classical.choice` and `Quot.sound`). Independent mathematical review is pending.
