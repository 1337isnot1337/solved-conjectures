# Weighted closure with protected traversals

**Scope.** An exact-visit transfer for port-restricted substitution over a finite skeleton. It does not resolve Chvátal’s toughness conjecture. Written same-author check only, no independent review or priority claim.

Let J be a finite simple graph on at least two vertices, with positive integer visit demands r(v) and R their sum. Let F be a required multiset of traversals of edges in J. A supported closed walk must visit each label exactly r(v) times and traverse each edge e at least its required multiplicity f(e). Set
```text
d_r(v) = sum of r(w) over neighbors w of v.
```
For a nonedge xy, let b_F(x,y) count the marked occurrences of F whose edge has at least one orientation z→w with z a neighbor of y and w a neighbor of x (count each occurrence only once, even if both orientations qualify). Then adding xy preserves existence of the required closed walk whenever
```text
d_r(x)+d_r(y) ≥ R+b_F(x,y).
```
This is a local protected-traversal version of the weighted [Bondy–Chvátal closure](https://doi.org/10.1016/0012-365X(76)90078-9). For uniform visit demand one and no marks it is the classical operation. The unprotected weighted version also follows by taking independent clone fibres; the purpose of this statement is the explicit local charge for protected occurrences, not a claim that unprotected weighted closure is new.

## Removing artificial traversals

Assume an exact walk exists after adding xy and mark the required number of occurrences on each actual edge. If the walk traverses xy, delete one traversal and read the remaining walk from x to y. Its R vertex positions still have multiplicities r. Among its R−1 transitions z→w, exactly d_r(x) have w adjacent to x in J and exactly d_r(y) have z adjacent to y in J: the omitted initial x or final y respectively is not its own neighbor. Thus at least 1+b_F(x,y) transitions meet both conditions. At most b_F(x,y) among them are marked. No artificial traversal xy in either direction can meet both, since neither x nor y is an actual neighbor of x. Take an unmarked qualifying transition. Traverse the prefix from x to z, take the edge zy, reverse the suffix from y to w, and close with wx. All vertex multiplicities are unchanged, every marked occurrence is preserved, and the count of artificial xy traversals drops by exactly one. Iteration removes them all. The converse is immediate.

The operation can be applied successively, reevaluating the weighted neighborhoods in the current graph. Undo it in reverse to produce a walk in the original graph. Protected incident traversals at x or y do not raise b_F(x,y) for missing xy; protections elsewhere are charged only if their endpoints align with those two neighborhoods. This is more selective than charging the entire required multiset. In a separator application an occurrence can mark a fixed reserved linkage if its edge is otherwise a permitted skeleton transition. The rule gives **lower**, not upper, multiplicities. It cannot by itself enforce that a purely virtual edge with no ordinary transition is used only at its marked occurrences. Compare the Hamilton-cycle [matching-preserving stitching argument](SEPARATOR-ATTACHMENTS.md), where a marked edge cannot recur.

## Complete closure has an exact residual test

If the weighted protected closure reaches a complete graph, let b(v)=2r(v)−d_F(v) be the degrees remaining after F and let B be their sum. Here degree counts every required occurrence. The answer on the complete closure, hence on the original graph, is affirmative exactly when:
- all b(v) are nonnegative and 2 max b(v)≤B;
- either F already has connected support on all vertices, or each connected component C of F (including isolated vertices) has sum of b(v) over C positive.

Necessity follows from residual degrees without loops and the need for any proper required component to acquire an incident crossing edge. For sufficiency, B is even. A loopless multiset realizing b exists on the complete graph: repeatedly connect distinct vertices with the two largest remaining positive demands. The max-at-most-half condition persists after subtracting one from each. Indeed no third demand could equal B/2 when B>0, so no unchosen demand can violate the new bound (B−2)/2. If F is connected, the residual multiset completes the walk. Otherwise each component of the current F-plus-residual support contains an original F component and hence a residual edge; no current even connected component has a bridge. Remove one residual edge from each of any two distinct support components and reconnect the four ends crosswise. This keeps all required occurrences, restores every residual degree and joins the components. Repeat to obtain connected even support. An Euler traversal is the required exact walk. This is a statement about edge multiplicity and support, not about simple spanning cycles unless all visits equal one.

**Example of the local charge.** In a complete four-label graph minus xy, use common visit multiplicity k at x,y,a,b, and mark k occurrences each of xa and yb. For xy the weighted sum equals R=4k exactly, but its local charge is zero (all marks have endpoints at x or y). The rule therefore applies where a global charge of 2k would not. The complete-closure residual test confirms that the marked visits are realizable.

For the [port-restricted substitution criterion](PROOF.md), choose actual available terminal cover counts r(v). The exact criterion after an admissible protected closure to a clique checks whether those counts can be routed while reserving the specified skeleton traversals. It does not show every tough skeleton has such a closure or that local spectra contain usable counts. Especially, it supplies no universal toughness threshold.

**Attribution and checking.** Credits Bondy–Chvátal's classical closure and the repository's matching-preserving separator stitching; the two-neighborhood charge and exact complete residual test are the explicit specialization here. Searches for weighted independent-fibre closure and exact k-walks found adjacent classical derivations, not evidence of priority for this formulation. The argument is integral and does not use fractional Hamiltonicity. A bounded direct replay compares the two rules with exact closed-word enumeration including repeated mandatory edges.
