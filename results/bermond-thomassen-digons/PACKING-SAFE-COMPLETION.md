# Packing-safe completion: sharp missing-degree complexity

**Status:** completed scoped algorithm and obstruction for a sufficient Bermond–Thomassen certificate. The general conjecture remains open. Direct written self-audit only, with no independent review, formalization, or priority claim.

A **packing-safe completion** adds one arc per missing pair, leaves every original arc in place, and creates no directed triangle unless its three vertices contain an original digon. Such a triangle can be replaced by the digon inside its vertex set. Thus this completion preserves the full maximum disjoint directed-cycle count, also on every induced vertex set: in a semicomplete graph every cycle contains, on its vertex set, either a digon or a triangle; all finished digons were original, and all finished triangles can be kept or shrunk. At minimum out-degree $`2k-1`$, this yields $`k`$ cycles by the [tournament theorem](https://doi.org/10.1002/jgt.21740) and successive digon deletion. It is weaker than requiring all original triangle sets to be unchanged.

**Theorem.** If the missing-pair graph is triangle-free, deciding and constructing a packing-safe completion reduces to 2-SAT in $`O(n^3)`$ time. Moreover, when there is no forcing conflict, a transitive orientation of the remaining missing-pair graph is always a packing-safe finish; for bipartite missing-pair graphs this makes the forcing phase complete. But forcing alone is not complete on triangle-free missing-pair graphs: there is a 14-vertex instance with no forced arc and no packing-safe completion. Its missing pairs form two chordless seven-cycles joined by an edge.

### Constraints and forcing

Consider triples with no original digon. For each cyclic direction on the triple that agrees with its fixed one-way arcs and that uses at least one missing pair, disallow that conjunction of missing-pair orientations. Every Boolean variable chooses the direction of one missing pair. A triple with no missing pair is already decided and adds no condition. A triple with an original digon can be ignored because any triangle there can be shrunk to it. In a triangle-free graph of missing pairs every clause has one or two literals. Thus the formula is a 2-CNF; it is equivalent in both directions to the completion condition. One can create its clauses by scanning all unordered vertex triples, and test with the standard [Aspvall–Plass–Tarjan 2-SAT algorithm](https://doi.org/10.1016/0020-0190(79)90002-4).

The units are precisely the rules that take a directed two-path using two single-direction arcs with nonadjacent endpoints and force its forward chord. On a conflict-free run, every forced arc lies in any packing-safe completion, and a stop state has no such two-path with missing endpoints. At that state suppose the remaining missing graph has a transitive orientation, meaning that every directed two-path of newly oriented edges has its forward edge in the same newly oriented graph. Fill all remaining holes that way. A new triangle on vertices not containing an original digon cannot use exactly one of these edges, by the stop property, and cannot use two or three, by transitivity of the new orientation. Triangles introduced by the forcing steps were already safe (opposing asymmetric two-paths would have caused a conflict). Hence the fill works. Any bipartite graph has a transitive orientation from one side to the other, and remains bipartite on deleting filled edges. Recognition of arbitrary comparability graphs and finding a transitive orientation are classical; see [McConnell–Spinrad](https://doi.org/10.1016/S0012-365X(98)00319-7).

### A terminal 2-SAT obstruction

Use two distinguished vertices $`u,v`$. The only asymmetric arcs are the following four length-four directed paths with mutually disjoint interiors:
```math
v=a_0\to a_1\to a_2\to a_3\to a_4=u,\qquad
v=b_0\to b_1\to b_2\to b_3\to b_4=u,
```
```math
u=c_0\to c_1\to c_2\to c_3\to c_4=v,\qquad
u=d_0\to d_1\to d_2\to d_3\to d_4=v.
```
The missing-pair graph consists of the bridge $`uv`$ and the two cycles on vertex lists
```math
(v,a_3,b_1,a_2,b_2,a_1,b_3),\qquad (u,c_3,d_1,c_2,d_2,c_1,d_3).
```
Every unlisted pair is a digon. No missing pair is joined by an asymmetric two-path. For pairs involving $`u`$ or $`v`$, the listed missing interior endpoints are at distance three along their respective paths, and $`u,v`$ are at distance four. For the missing pairs between two interiors of parallel $`v`$-to-$`u`$ paths, any asymmetric two-path switching paths must use a common endpoint as its middle. At $`v`$ all these path arcs leave the endpoint; at $`u`$ all enter it. Neither permits such a switch between the interiors of these two parallel paths. The same applies to the $`u`$-to-$`v`$ paths. A two-path that instead uses an internal vertex is entirely along one of the four paths, so cannot join those different interiors. Hence no unit is available.

Write $`(x,y)`$ for the literal orienting a missing pair as $`x\to y`$. For missing pairs of the form $`xy,zy`$ and fixed asymmetric $`z\to x`$, $`(x,y)`$ implies $`(z,y)`$, since $`y\to z`$ would close a forbidden triangle. Likewise for missing $`xy,xw`$ and asymmetric $`y\to w`$, $`(x,y)`$ implies $`(x,w)`$. All three pairs in each use are non-digons. These rules give the chain
```math
(u,v)\Rightarrow(a_3,v)\Rightarrow(a_3,b_1)
\Rightarrow(a_2,b_1)\Rightarrow(a_2,b_2)\Rightarrow(a_1,b_2)
\Rightarrow(a_1,b_3)\Rightarrow(v,b_3)\Rightarrow(v,u).
```
Exchanging $`u,v`$ and replacing $`a,b`$ by $`c,d`$ gives the reverse chain. The two directions of $`uv`$ therefore imply their negations, so the instance is impossible. The all-triples 2-SAT test catches this before any arc is added. No claim is made that 14 is minimum.

### Scope and audit

This extends the original triangle-preserving detector in a different direction: triangles containing original digons are permitted, but one no longer gets the unrestricted exact conservative forcing theorem. It also differs from deleting to a tournament, which is not an arc completion. A targeted literature check found general [orientation-completion frameworks](https://doi.org/10.1002/jgt.22157) and [tournament triangle-count optimization](https://hexagonmath.org/2612.00357v2), not this same digon-tolerant criterion and obstruction. Those problems and techniques should not be counted as new. Priority for the scoped result remains uncertain.

A supplementary check enumerated all $`2^{15}=32{,}768`$ orientations of the explicit missing pairs, verified all 16 implications, and found no packing-safe completion. The written two-chain proof is the general verification of the example. The case when three missing pairs can occur on one triple adds ternary clauses; the degree boundary below separates the polynomial and hard classes.

### Sharp maximum missing degree: two versus three

**Theorem.** Packing-safe completion is polynomial when the missing-pair graph has maximum degree at most two, and NP-complete at maximum missing degree three. The hard inputs can have strictly more than half the vertices as mutual neighbors of every vertex, be strongly connected, and already pack $`k=\lfloor n/3\rfloor`$ digons at the minimum out-degree threshold $`2k-1`$.

For the positive side, every triangle in a degree-two missing graph is an isolated component of that graph. The three variables on this triangle cannot occur in a two-variable clause: such a clause would use a second missing edge adjacent to the first, and these only exist in the same all-missing triangle. Its variables only meet unary clauses or this one three-vertex constraint. Test its eight possible orientations against the unary and ternary constraints. Remove these independent components from the formula and solve the remaining 2-CNF.

For hardness, take 3-SAT (the classical [Schaefer](https://doi.org/10.1145/800133.804350) formulation supplies this source problem). The directed-edge construction below is different from hardness of deleting digons to leave a tournament. All undeclared pairs will be digons, meaning both directions are present and their triples may be ignored. A declaration of a one-way arc forbids its reverse from being present; a declared missing pair initially has neither direction.

**Wire.** The two terminal pairs $`\{a,b\}`$ and $`\{c,d\}`$ are missing and disjoint. Add two private vertices $`p,q`$. Declare $`pb,pq,cq`$ missing, and $`p\to a,c\to p,b\to q,q\to d`$ as one-way arcs. The four local constraints on triples without digons are the successive implications
```math
(a,b)\Rightarrow(p,b)\Rightarrow(p,q)\Rightarrow(c,q)\Rightarrow(c,d).
```
For example, $`p\to a`$, $`a\to b`$ and $`b\to p`$ would be a forbidden triangle. The other three follow by the same implication rule stated above. Conversely any values of the two endpoint literals satisfying the first-implies-last condition extend to internal values: choose the value of the first literal at every internal position. A wire does not need to imply its endpoint literals' converse.

**Clause and copies.** Use a disjoint all-missing triple for each clause, with its three literal bits read along a reference cyclic orientation. Its safe orientations require the three bits not all zero and not all one. Give each literal occurrence a private representative pair, disjoint from all clause vertices and other representatives. For each variable synchronize its representative bits with a directed cycle of the implication wires (use no cycle for a single representative). For each occurrence, insert one wire whose source is the corresponding clause bit and whose target is its representative bit or its negation according to the original sign. The implication is from the clause choice toward the literal, not the reverse.

If the original formula is satisfied, set the representatives consistently and set exactly one true literal's clause bit to one in each clause. That clause has both bit values and its occurrence implications hold. The wires extend independently. Conversely every safe completion synchronizes the representatives and has at least one bit one per clause, so the associated chosen literal must be true. This recovers a satisfying assignment. Given orientations, the safety conditions have a polynomial direct verifier, proving membership in NP.

**Isolation of the gadgets.** Among triples on original gadget vertices, the only triples without a digon are the clause triples; outside their own triangle or representative edge, pairs of original vertices are digons. Private vertices from different wires meet by a digon. In one wire, the non-digon neighbors of $`p`$ are $`a,b,c,q`$; the ones of $`q`$ are $`b,c,d,p`$. An inspection of these lists gives exactly the triples $`\{a,b,p\},\{b,p,q\},\{c,p,q\},\{c,d,q\}`$ without a digon involving a private vertex. This argument uses that the two terminal pairs are in different original gadgets, as in both types of wiring. All other triples have a digon, so no spurious clause occurs. Every relevant wire triple has two missing pairs; every clause triple has three; consequently no forcing unit is available at the start.

**Degree and density.** Each wire charges one additional missing edge to the second endpoint $`b`$ of its source, and one to the first endpoint $`c`$ of its target. Every clause vertex is the second endpoint of exactly one cyclic bit, so has two original missing edges and one additional edge. Each representative endpoint starts with one missing edge and is charged at most once by synchronization (one incoming and one outgoing wire per representative), and at most once by its occurrence wire. Private vertices have missing degree two. The missing degree is therefore at most three and equals three on any nonempty clause instance. A vertex is incident to at most three one-way pairs: at most two clause wires per clause vertex, at most three wires per representative, at most two fixed arcs at any private vertex. Thus the mutual degree is at least $`n-7`$ at every vertex. Add universal bidirected vertices if needed to reach $`n\ge24`$; they introduce no new constraints. The mutual degree is then strictly greater than $`n/2`$, so any two vertices have a common mutual neighbor and the digraph is strongly connected. Also $`n-7\ge 2\lfloor n/3\rfloor-1`$. Repeatedly remove an arbitrary digon: before selecting the $`k`$-th one, at least $`n-2(k-1)\ge n/3+2>7`$ vertices remain, so some mutual edge remains since every vertex had at most six non-mutual neighbors. These instances already contain $`k`$ disjoint cycles independently of the completion question.

The four wire triples and all clause triples were separately compared with full triple scan and SAT solving on 129 finite formulas (including an unsatisfiable instance), totaling 18,038 triples without a digon. This supplementary check does not replace the construction or proof. No prior identical missing-degree classification was verified.

Research provenance: [exact research receipt](https://github.com/1337isnot1337/solved-conjectures/blob/a7f142085cdafe33b896a01f0a5ce22f1798943e/research/bermond-thomassen-packing-safe-completion.md), blob `b96781006ff638cfffae1d8a88dde604bedf9691`.
