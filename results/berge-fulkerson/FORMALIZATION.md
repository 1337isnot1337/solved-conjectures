# Lean formalization of the switch-forest criterion

The module [`BergeFulkersonForest`](../../lean/Conjectures/BergeFulkersonForest.lean) formalizes the forest criterion of [the proof](PROOF.md). Its main theorem is `BergeFulkersonForest.berge_fulkerson_of_switch_forest`. It uses only `propext`, `Classical.choice` and `Quot.sound`: no `sorry` and no custom axioms. It is the repository's own argument, proved in Lean rather than assumed.

## Statement

Let $G$ be a finite loopless cubic multigraph. Suppose four pairwise edge-disjoint perfect matchings of the doubled graph are given, together with a family of alternating switches. Assume the switches pairwise share no residual copy and no coloured copy. If their incidence graph with the residual cycles is a forest, and each of its connected components contains an even number of odd residual cycles, then $G$ has a Berge–Fulkerson cover.

**Lean excerpt**

```lean
theorem berge_fulkerson_of_switch_forest {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V)
    (hloopless : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (P : Fin 4 → Finset (E × Fin 2))
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    {ι : Type*} (sw : ι → Switch ends P)
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic)
    (hparity : ∀ K : (incidenceGraph ends P sw).ConnectedComponent,
      Even (Nat.card {c : ResCycle ends P // Odd (cycleLength ends P c) ∧
        (incidenceGraph ends P sw).connectedComponentMk (Sum.inl c) = K})) :
    HasBergeFulkersonCover ends
```

## What the definitions model

- **Graph.** The graph is a finite edge type `E` with an endpoint map `ends : E → Sym2 V` and no loops, so parallel edges are allowed. It is cubic when each vertex lies on exactly three edges. `berge_fulkerson_of_switch_forest_simpleGraph` specializes the theorem to a Mathlib `SimpleGraph` with `G.degree v = 3`, taking `E = G.edgeSet`.
- **Doubled graph.** The doubled graph has edge type `E × Fin 2`. The copies $(e,0)$ and $(e,1)$ have the endpoints of $e$ and remain distinguishable.
- **Perfect matchings and covers.** `IsPerfectMatching` requires every vertex to lie on exactly one edge of the set. `HasBergeFulkersonCover` asks for six perfect matchings of $G$, indexed by `Fin 6` so that repetition is allowed, with every edge in exactly two of them.
- **Residue and cycles.** The residue $R$ consists of the copies in none of the four matchings. `ResCycle` is the type of residual cycles: the quotient of the vertices by connectivity through residual copies, so each residual cycle is a connected component of the 2-factor $R$. `cycleLength` is its number of vertices, which equals its number of edges.
- **Switches.** A `Switch` has a colour $i$, a length $k \ge 2$, residual copies $r_j$ joining $a_j$ and $b_j$, and copies $p_j$ in the matching of colour $i$ joining $b_j$ to $a_{j+1}$, with indices taken cyclically by `finRotate`. The vertices $a_j$ lie in pairwise distinct residual cycles. `Switch.circuit_simple` proves that the $2k$ vertices are then pairwise distinct, so the circuit is simple, as the source requires.
- **Incidence graph.** `incidenceGraph` is the bipartite Mathlib `SimpleGraph` on residual cycles and switches. A cycle is adjacent to a switch when the switch uses that cycle. The theorem requires the Mathlib conditions `IsAcyclic` and `ConnectedComponent`.

## Proof structure in Lean

The Lean proof follows PROOF.md. It handles cycles through connectivity and parity (handshake) arguments; it never enumerates the vertices of a cycle.

1. `newP_pm`: after any set of switches, each of the four colour classes is still a perfect matching. This covers switches of equal or different colour that share vertices. `deg_newH`: the residue remains a 2-factor.
2. `conn_of_link`, by induction over the set of performed switches. Vertices of original cycles that the performed switches link in the incidence graph are connected in the current residue. The forest hypothesis (`eq_of_link_of_forest`, through Mathlib's bridge characterization of acyclicity) shows that a new switch meets distinct current components. In a 2-regular multigraph, deleting one edge leaves its endpoints connected (`conn_erase_of_deg_two`). `conn_imp_link` proves the converse inclusion. Hence the final residual components are exactly the unions of the original cycles of each incidence component.
3. `even_components`: every final residual component therefore has even size by `hparity`. `exists_half_of_deg_two` splits a 2-regular multigraph with even components into two perfect matchings. Its proof flips colours along a walk between two defective vertices of a component.
4. `bergeFulkerson_of_six` projects the six perfect matchings of the doubled graph to a Berge–Fulkerson cover of $G$. PROOF.md states that the two notions are equivalent; Lean proves only this direction (six matchings of the doubled graph give a cover), which is the one the main theorem needs. The converse is not formalized.

## Not formalized

The following are not formalized:

- the rectangle-case remarks and the minimum-cost $T$-join certificate;
- the parity system for repairing switch colours;
- the worked two-triangle example;
- the converse direction of the equivalence in PROOF.md (a Berge–Fulkerson cover gives six edge-disjoint perfect matchings of the doubled graph);
- the companion notes [port matching](PORT-MATCHING.md), [pentad defects](PENTAD-DEFECTS.md), [symplectic flow](SYMPLECTIC-FLOW.md), [prescribed-cycle completion](CYCLE-COMPLETION.md), [universal boundary](UNIVERSAL-BOUNDARY.md) and [optional multiway switch optimization on a forest](SWITCH-FOREST-OPTIMIZATION.md);
- the NP-completeness of extending two prescribed matchings ([PRESCRIBED-PAIR.md](PRESCRIBED-PAIR.md)), including the fixed-parameter girth and replacement construction reviewed in [PRESCRIBED-PAIR-AUDIT.md](PRESCRIBED-PAIR-AUDIT.md).

The unrestricted Berge–Fulkerson conjecture is not claimed. The theorem assumes that the starting matchings and suitable switches exist.

## Checks performed

- `lake build Conjectures.BergeFulkersonForest` and `lake env lean -DwarningAsError=true Conjectures/BergeFulkersonForest.lean`, under the pinned toolchain Lean 4.35.0 and Mathlib, both succeed.
- A scratch file importing the module ran `#print axioms` on `berge_fulkerson_of_switch_forest`, `berge_fulkerson_of_switch_forest_simpleGraph` and `Switch.circuit_simple`; each depends only on `propext`, `Classical.choice` and `Quot.sound`.
- The module is imported by `lean/Conjectures.lean`, and the three theorems are in the axiom audit of `scripts/verify_lean.sh`.
