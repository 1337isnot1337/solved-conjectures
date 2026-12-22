# Sonntag–Teichert conjecture

Every tournament's hypergraph of inclusion-minimal dominating sets has at most one nontrivial connected component. The proof also classifies the disconnected cases for oriented graphs with missing arcs. After deleting isolated vertices of the hypergraph, the only possibilities are two disjoint stars.

- [Proof](PROOF.md)
- [Literature check](NOVELTY.md)
- [Reproducible checks](verify.py)
- [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/70)

**Lean status:** The [Lean proof](../../lean/Conjectures/SonntagTeichert.lean) establishes the tournament theorem in the equivalent no-separation formulation. The forward two-star classification for oriented graphs with missing arcs and a converse realization with arbitrary additional isolated vertices are also checked. The standalone strict source check, all-owned axiom audit and stock-kernel replay passed; the combined repository gate is pending.

## Prove2Me submissions

- [Connectivity of the non-isolated part](../../integrations/prove2me/missions/sonntag-teichert/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_f6/hex_52/Sol_Prove2MeTournamentDominationConnectivity_incident_vertices_connected.lean) · [@ichxorya](https://prove2.me/submissions/e39036fc-48db-4d95-9c3d-659957758ca4) · 2026-12-16

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
