# Scope, review and replay of the two-permutation strip theorem

## Exact scope

These are written structural partials for [Erdős problem 64](https://www.erdosproblems.com/64), not a proof for minimum degree three generally. Arbitrary varying seams are permitted, but every layer has the same width, every layer has its identity matching, and each seam contains two vertexwise distinct perfect matchings oriented from left to next right. Extra edges in the ambient graph cannot destroy a witness. Nothing here advances the existing Lean status of the abelian voltage-cover theorem.

## Author audit, 13 December 2026

- The label change uses the same bijection on both colors of a layer, so it changes neither physical identity edges nor the distinction between the seam matchings.
- When the slide-reversal schedule uses a path of one edge, there are no precedence constraints; longer paths have only adjacent-edge constraints and cannot contain a precedence cycle. The hole/source rule is independent of token labels. The proof only needs unordered pairs.
- If a window's union is disconnected, the smaller orbit restriction keeps **every** required edge, and has enough seams for induction even when all middle blocks originally had different permutations. If all windows are connected, absence of growth in one whole block implies absence of growth at each seam of the block. This is why closure under different permutations can be combined even when each appears only once in that block.
- Each fork's two arms add one edge apiece; no common fork vertex is counted as part of a thread. The two threads each use one seam edge and one identity edge per advance. In the repeated case this gives length 4n+4; with h total seams it gives 4h. Choosing a power-of-two seam count guarantees a power of two in the physical graph, rather than just a multiple of four.
- The result makes no assumption about counterexample minimality. Concluding that arbitrary minimum-degree-three graphs have such strips would require a new and currently missing argument.

## Prior work, checks and limitations

[Proof and source comparison](TWO-PERMUTATION-STRIP-CYCLES.md) gives the original problem, the related partial-case literature and the token-digraph attribution. This is a bounded prior-art search, not a priority claim; there was no independent mathematical review or Lean formalization. The proofs do not depend on the finite replay.

Run `python3 results/erdos-gyarfas-abelian-covers/verify_repeated_strip_cycles.py` with assertions enabled. For fixed permutations the checker finds paths using direct two-label reachability and evaluates every reported physical edge. For varying permutations it exercises square, recursive orbit restriction, and global saturation branches, then audits the returned vertices and edge incidences after changing back to arbitrary actual seam permutations. Publication checks and final status are tracked in [issue #296](https://github.com/1337isnot1337/solved-conjectures/issues/296).
