# Exact response-frontier decomposition for ordinary-card reconstruction

1 January 2027, 20:21 UTC cycle. Research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). **An exact bounded-frontier algorithm for spectral candidate borders and a sufficient ordinary-deck reconstruction certificate.** This strengthens the direct [square matching](ORDINARY-CARD-SQUARE-MATCHING.md) and [linear spectral assignment](ORDINARY-CARD-LINEAR-SPECTRAL-ASSIGNMENT.md) reductions by enforcing simultaneous local response choices rather than only their means. Neither general spectral uniqueness nor the general conjecture is proved. No independent review, Lean verification or priority claim.

## 1. An exact finite-domain problem, with no separate scalar Schur constraint

Choose an actual ordinary card C=G−v, in arbitrary coordinates, with adjacency M of order m=n−1. Use p=det(zI−A), q=det(zI−M), q_i=det(zI−M_{−i}), and the remaining full deletion-polynomial inventory after removing one occurrence of q. Merge identical polynomial types into labels a with counts c_a. Optionally enrich the type with the full open-walk response r_a (or paired complement polynomial); the earlier linear-assignment note already derives these paired data using actual deck occurrences.

For each possible type a at row i, the preceding square and degree tests give a fixed polynomial s_i(a) with positive leading coefficient or zero, a proper function f_i(a)=s_i(a)/q, and a binary bit b_i(a)=[z^−1]f_i(a). Exclude types failing any necessary exact test. Distinct polynomial types at the same row cannot give the same f, since
```text
p_a q − q_i p = s_i(a)^2.
```
For paired full open/closed types the same injectivity holds because f also determines r_a=y_i+r_v f, where y=(zI−M)^−1 1 and r_v is the known removed vertex's full open response. All domains are determined before choosing assignments; actual graph gives a feasible type choice. All identical occurrences are merged only after recording their multiplicities.

A candidate assignment a(i) must satisfy

* for each row i, the single polynomial equality
```text
z s_i(a(i)) − Σ_{j∼_C i} s_j(a(j)) = q b_i(a(i));   (L_i)
```
* for each type a, exactly c_a rows choose a.

**Exactness theorem.** In the basic, unpruned polynomial-only domains, these conditions characterize the binary borders with the prescribed full characteristic polynomial p and prescribed polynomial deletion inventory, up to the selected card alignment. With the paired open/closed domains of the earlier note they characterize borders with the paired inventory too. Optional necessary pruning preserves all ordinary-deck mates; the converse is restricted to spectral completions passing that pruning.

Necessity is the bordered inverse identity in the square-matching note. For sufficiency let f_i=f_i(a(i)), b_i=b_i(a(i)). All local equalities give (zI−M)f=b and hence f=R_C b. The binary condition is already built into the domains. The scalar Schur complement consistency is **automatic** from the type counts. Indeed q'=Σ_i q_i and Σ_a c_a p_a=p'−q, by determinant differentiation. The squared-response formula then gives
```text
Σ_i f_i² = [q(p'−q)−p q']/q² = (p/q)'−1.
```
On the other hand Σ_i f_i²=bᵀR_C²b=−(bᵀR_C b)'. Consequently the derivative of bᵀR_C b−(z−p/q) is zero in Q(z). Both terms are proper at infinity: q and p are monic of degrees m and m+1, with zero trace coefficients, so z−p/q=O(1/z). Hence their difference is zero. Schur now proves that the actual new adjacency has determinant p. The diagonal cofactor identities recover its deletion polynomials p_{a(i)}, and deleting the new vertex gives q.

For the optional paired data, require the candidate identity r_a=y_i+r_v f_i. Summing with exact multiplicities gives the same sum Σ_i f_i as for the actual unknown border, since r_v is nonzero (leading Laurent coefficient 1). The new root's open response (q/p)(1+Σ_i f_i) therefore equals r_v, and the new survivors' responses equal r_{a(i)} by block inversion. If using paired complement deletion polynomials instead, the relation follows from the rank-one determinant lemma and deletion identity: the full total response S=1ᵀR_A1 is the sum of all recovered row responses, and the new card obtained by deleting i has total response S−r_i²/(p_a/p). Its determinant p_a and that total response determine its complement polynomial by the determinant lemma at the shifted negative argument. Thus the paired complement inventory from actual ordinary cards also agrees. One can instead impose the complement local equations directly if desired.

Distinct feasible type assignments yield distinct binary borders: for fixed b, f=R_C b is unique, and each row's allowed type is determined by f. This is not a claim about permutations of identical occurrences. Nor does spectral feasibility imply equality of ordinary graph decks. It is a safe necessary candidate space for ordinary reconstruction.

## 2. Local recurrence interaction graph after forced rows

Delete every singleton-domain row from the variable set U, substituting its fixed s and b in all equations and decrementing the type counts. Domain reductions may be repeated without losing an actual ordinary-deck mate, e.g. remove a type whose residual count is zero. For each L_i let S_i be the set of *remaining* variables in that equation (subset of {i}∪N_C(i)). A row already fixed can still impose an equation on its neighbors; keep it. Empty scopes are checked outright. Form the undirected constraint graph K on U by making each S_i a clique. This graph may have small width even when the original card is dense: only unresolved response choices matter.

Let a tree decomposition of K be given, of width t. Every S_i lies in some bag, by the Helly property of subtrees of a tree (for each variable the bags containing it are a connected subtree, and those subtrees intersect pairwise for a clique). Assign each recurrence equality to exactly one such bag. Use a rooted nice decomposition with empty root/leaf bags; usual single-variable introduce/forget and two-child join nodes suffice, with recurrence checks at assigned bags.

For each type a define its support U_a={i∈U : a is allowed at i}. At a node x with bag B_x let I_x be the variables occurring anywhere below or at x, minus the current bag. The type is *live across the frontier* if U_a intersects both I_x and U\I_x. Let λ be the maximum number of such types at any node. Values at current bag vertices are fixed by a bag assignment but are not yet included in I_x. This live-type definition deliberately includes the bag in the uncounted side. It does not require each support to be a clique, and a type may appear at arbitrarily many rows.

**Frontier theorem.** Given this decomposition and domains of size at most d≤m, the exact number of feasible spectral borders, and whether each bit value is realizable at each row, are computable in
```text
poly(n, input bit size, decomposition size) · d^(O(t+1)) · (m+1)^(O(λ))
```
time. In particular this is polynomial for fixed t, λ, and a polynomial-size supplied decomposition. This is an XP bound in the width parameters, not a claimed FPT bound in t+λ alone. The result does not assume a bounded degree for C, and no graph-isomorphism oracle is needed for spectral feasibility.

**Proof.** At x, a state is a choice of domain element on each current bag row, together with, for every live type a, the exact number of its occurrences assigned inside I_x. Store the number of assignments to all interior variables consistent with that state, bag equalities already checked, and the full residual count of any type whose support is contained in I_x. A type with no support in I_x contributes zero and needs no counter; an empty support is checked against its required residual count at initialization. A type with support wholly in I_x has already been checked and needs no continuing counter.

At introduce, a new bag variable has not previously been processed in this subtree (running intersection). The interior stays fixed and the live set is unchanged. Extend the bag assignment and check the equations assigned to the new bag. At forget, the forgotten row enters I_x, and its type contributes one. For every type whose support ceases to cross the frontier, compare the completed count to its prescribed c_a before discarding the counter. If a type newly becomes live, its earlier count was zero unless its support already lay entirely inside, in which case it cannot become live on growing I_x. Carry live counts and reject overflows. At join, both children have the same bag, their interiors are disjoint (otherwise running intersection would force the shared variable into the bag), and the parent interior is the disjoint union. Combine compatible bag assignments, add live counts from both children, and multiply their assignment counts. A type fully internal to one child has no support elsewhere and was already verified, so no duplicate counting; any newly finalized type spanning both children was live in at least one child and its complete count is available for the test. For all other types, missing counters contribute zero unless already finalized as just described. Check each local equality once at its assigned bag. This invariant follows by induction, since all constraints are bag-local except inventory counts, whose contributions add exactly on these disjoint interiors. At the empty root, every variable is counted and all type requirements are checked; the stored result is precisely the number of feasible assignments.

There are at most d^(t+1) bag assignments and (m+1)^λ counter vectors. Join can consider pairs of counter vectors at the same bag assignment. A polynomial equality L_i is evaluated by integer coefficient addition (or exact rational arithmetic if the paired domain is produced that way); it does not require a continuous optimization oracle. The count has at most O(m log d) bits. This proves the bound, including arithmetic. To test a particular binary value at a row, restrict its domain to that bit and rerun, maintaining the original decomposition and support frontier bound (shrinking supports cannot create a new live type). Repeating for 2m values gives all bit supports. If each is a singleton, the ordinary deck is reconstructed. More generally if the exact candidate list has only one orbit under Aut(C), it reconstructs; testing isomorphism or orbit membership is separate from the stated counting algorithm. ∎

## 3. Complementary short branching certificate by response zero forcing

A different bound can be much smaller than the frontier bound. Start with forced full responses, and choose an additional seed set Z of card vertices. For each seed assignment, the following rule propagates *full rational functions*: if a known vertex i has exactly one neighbor j whose response remains unknown, then
```text
f_j=z f_i−b_i−Σ_{k∼i, k≠j} f_k,
```
where b_i is the leading Laurent coefficient of f_i. Check the resulting response against j's allowed domain (it determines the type uniquely). Repeat. If the seed set, together with forced rows, is a zero forcing set for C, every choice determines at most one full candidate. Hence at most Π_{i∈Z}|D_i| spectral borders, before any further global constraints, and one can obtain the exact list by testing equations and multiplicities. Classical observability gives the analogous bound for any set whose walk rows recover all unresolved coordinates, even when no graph-theoretic zero forcing sequence exists. The nonlinear exact membership tests and type counts may reject branches. Neither requires the original graph to have simple spectrum.

An additional safe propagation rule allows several unknown neighbors j at once: for a known center their responses must have a prescribed sum. If the finite sumset of their domains has a **unique tuple** representing that sum, all are forced. A sufficient linear condition for uniqueness is that the spaces spanned by pairwise differences within each of the respective domains form a direct sum. In two representations their differences sum to zero, hence every difference vanishes. This condition is checked on rational functions by common-denominator coefficient vectors; no scalar evaluation or numerical approximation is used. More general exact sumset checks may also force a unique tuple even without this direct-sum hypothesis. This is list-aware propagation, not a claim that every graph is zero-forceable from a small spectral seed.

## 4. Exact illustration: independent square swaps versus coupled responses

For illustration only, use an eight-vertex path C with local row order 1,…,8, and add root 0 adjacent to rows 1,3,5,7. The input p and q in ascending coefficients are:
```text
p=[0,3,0,-24,0,30,0,-11,0,1]
q=[1,0,-10,0,15,0,-7,0,1]
p_a:
[0,0,-8,0,18,0,-9,0,1]
[1,0,-9,0,17,0,-9,0,1]
[0,0,-8,0,15,0,-8,0,1]
[0,0,-6,0,18,0,-9,0,1]
[0,0,-5,0,15,0,-8,0,1]
[1,0,-11,0,18,0,-9,0,1]
[0,0,-3,0,12,0,-8,0,1]
[0,0,-12,0,22,0,-10,0,1]
q_i:
[0,-4,0,10,0,-6,0,1]
[0,-1,0,6,0,-5,0,1]
[0,-3,0,7,0,-5,0,1]
[0,-2,0,7,0,-5,0,1]
[0,-2,0,7,0,-5,0,1]
[0,-3,0,7,0,-5,0,1]
[0,-1,0,6,0,-5,0,1]
[0,-4,0,10,0,-6,0,1]
```
Exact square testing by the Faddeev–LeVerrier and coefficient recursion of the preceding note gives domains
```text
1: {1,8}
2: {2,7}
3: {3,6}
4: {4,5}
5: {4,5}
6: {3,6}
7: {2,7}
8: {1,8}
```
All eight types are distinct. There are 16 occurrence-perfect matchings: each reflected pair may swap independently. Testing every individual polynomial L_i and the count constraint leaves precisely the two borders
```text
[1,0,1,0,1,0,1,0]
[0,1,0,1,0,1,0,1]
```
which are related by path reflection. This was also an exact instance of the single-seed bound: endpoint row 1 has only two candidate responses, and the path zero forcing sequence runs from 1 to 8. Integer polynomials, all 64 square tests and all 16 recurrence checks were evaluated directly. The example only demonstrates the general algebraic candidate reduction, not a newly resolved apex-path class. Graphs having a forest card are already in known nearly-acyclic reconstruction results, so do not claim the class or pursue it as a new named conjecture.

## 5. Prior scope and audit

The earlier ordinary-card linear spectral-assignment theorem already gives exactness at binary projections (including scalar Schur consistency via a variance identity). The derivative proof above is a compact equivalent for integral type choices. The new step is the local recurrence decomposition on unresolved card rows with live type counts, plus exact finite response-seed branching; the CSP dynamic-programming and zero forcing machinery are standard, not claimed as inventions.

Primary references: Godsil–McKay and Hagos/Tutte for deck-visible response and characteristic data as credited in preceding notes; [Godsil, Controlling Graphs (2009)](https://www.math.uwaterloo.ca/~cgodsil/pdfs/control.pdf) on walk observability; [Monshizadeh–Zhang–Camlibel, arXiv:1403.4868](https://arxiv.org/abs/1403.4868), zero forcing and controllability; [Freuder, Complexity of K-Tree Structured Constraint Satisfaction Problems (AAAI 1990)](https://www.aiinternational.org/Library/AAAI/1990/aaai90-001.php), classical bounded-width CSP; [Bulatov–Marx, The complexity of global cardinality constraints](https://arxiv.org/abs/1010.0201), for the distinct global cardinality problem; [Samer–Szeider, JCSS 2010](https://doi.org/10.1016/j.jcss.2009.04.003), the parameterized constraint-width setting. The live frontier parameter above is an explicitly stated sufficient bound, not a general tractability result for arbitrary global cardinality constraints.

Close graph-specific prior work [Lv–Wang–Wang–Zhang, The spectral reconstruction problem revisited, LAA DOI 10.1016/j.laa.2025.09.020](https://doi.org/10.1016/j.laa.2025.09.020), publisher's Theorems 1–3 and surrounding scope directly read: Tutte proves spectral reconstructibility for irreducible full characteristic polynomial (so the irreducible case of the previous degree-factor observation is not novel), the paper treats two-factor families and hyper-cospectral mates, and spectra plus deleted spectra are insufficient in general. Sciriha–Borg LAA2024 one-labelled-card spectral results remain close prior work with restricted full text. Bounded primary search did not establish priority for the particular response frontier criterion. The general ordinary reconstruction problem remains open in [FormalConjectures](https://google-deepmind.github.io/formal-conjectures/src/FormalConjectures/Wikipedia/ReconstructionConjecture/); Rutz aiXiv:2612.12018 is distinct walk sequences, not general.

Audit: fixed-row equations are not discarded; multiplicities are tested at the moment their entire support lies inside the processed interior, with bag variables excluded until forgotten; joins add disjoint interiors; repeated identical polynomials are merged into types, so exact candidate counts do not count spurious occurrence permutations. All actual ordinary-deck mates obey these equations, but every surviving spectral candidate still needs ordinary-deck isomorphism checks unless uniqueness up to Aut(C) is certified. No unconditional bound on frontier width or seed size, and no unrestricted resolution. This remains research-only under the owner review policy.
