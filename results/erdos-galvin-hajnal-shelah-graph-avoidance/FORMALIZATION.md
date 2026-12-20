# Lean formalization of the club decomposition

The Lean module `EGHShelahGraphAvoidance` proves the ZFC theorem of [the written proof](PROOF.md), §1–§2. A Shelah-free $`\aleph_1`$-chromatic graph on $`\omega_1`$ exists if and only if an uncountably chromatic graph of Hajnal–Máté type on $`\omega_1`$ exists. The proof is complete and has no hypotheses. The axiom audit lists only `propext`, `Classical.choice` and `Quot.sound`.

**Status: partial Lean verification.** The answer to Problem 4, that the statement is independent of ZFC, is not fully formalized. Only the ZFC reduction is kernel-checked. The two set-theoretic inputs listed under [Not formalized](#not-formalized) appear only as explicit hypotheses.

[Lean source](../../lean/Conjectures/EGHShelahGraphAvoidance.lean)

## Main statement

**Lean excerpt**

```lean
theorem exists_shelahFree_aleph1Chromatic_iff :
    (∃ G : SimpleGraph Omega1, ShelahFree G ∧ IsAleph1Chromatic G) ↔
      ∃ H : SimpleGraph Omega1, IsHajnalMateType H ∧ ¬ CountablyColorable H
```

## What the definitions model

- `Omega1` is `(Cardinal.aleph 1).ord.ToType`, the canonical well-order of type $`\omega_1`$. Graphs are Mathlib `SimpleGraph`s.
- `IsShelahGraph H` is Definition 6.4 of Erdős–Galvin–Hajnal for a graph `H` on any type `W`. It requires $`|W|=\aleph_1`$ and a countable set `X` such that every vertex outside `X` has infinitely many neighbours in `X`.
- `ShelahFree G` says that no Shelah graph is a subgraph of `G`, not necessarily induced. Formally, there is no Mathlib `SimpleGraph.Copy` (injective homomorphism) from a Shelah graph into `G`.
- `IsHajnalMateType G` says that for every vertex $`\xi`$ the set of lower neighbours is finite, or is the range of a strictly increasing sequence indexed by $`\mathbb N`$ that is cofinal below $`\xi`$.
- `CountablyColorable G` is `Nonempty (G.Coloring ℕ)`. `IsAleph1Chromatic G` says that `G` has a proper colouring with some colour type of cardinality $`\aleph_1`$ and none with a colour type of cardinality at most $`\aleph_0`$. The lemma `isAleph1Chromatic_iff` shows that, for graphs on `Omega1`, this is equivalent to `¬ CountablyColorable G`.

## Formalized steps

- `shelahFree_iff` is §1 of the written proof. `G` is Shelah-free if and only if, for every countable `X`, the set `badSet G X` is countable. This set consists of the vertices outside `X` with infinitely many neighbours in `X`. `shelahFree_iff_initialSegments` reduces this to the initial segments `Set.Iio α`.
- `isHajnalMateType_iff_finiteBelow` is the equivalence stated in §1. The finite-or-cofinal definition holds if and only if each vertex has only finitely many lower neighbours below every earlier vertex. In the converse direction the increasing sequence is built explicitly.
- `shelahFree_of_isHajnalMateType` is the converse step of §2: every graph of Hajnal–Máté type is Shelah-free.
- `countablyColorable_of_shelahFree` is the club decomposition of §2. If every graph of Hajnal–Máté type on $`\omega_1`$ is countably colourable, then so is every Shelah-free graph on $`\omega_1`$. The proof contains the following steps.
  - `gam` is a strictly increasing closure sequence $`\gamma`$, defined by well-founded recursion. $`\gamma_\xi`$ lies strictly above all earlier closed segments $`[0,\gamma_\zeta]`$ and above the countably many exceptional vertices for their union.
  - `idx v` is the least $`\xi`$ with $`v<\gamma_\xi`$. It is the interval index, and each fibre is countable (`idx_fiber_countable`).
  - `finite_nbrs_below` is the closure property: if $`\eta`$ is less than the index of $`v`$, then $`v`$ has only finitely many neighbours of index below $`\eta`$.
  - `exists_code` assigns slot numbers injectively on each interval. `slotGraph` is the transported slot graph, and `slotGraph_finiteBelow` shows that it is of Hajnal–Máté type.
  - `countablyColorable_of_slots` combines the slot colourings. Each vertex receives the pair made of its slot number and its colour in that slot, coded by `Nat.pair`.

The formal proof does not use a continuous enumeration of a club. It replaces the club with a strictly increasing closure sequence, which need not be continuous, and uses the interval index defined above. This gives the property that the written argument actually uses: each slot vertex has only finitely many neighbours among slot vertices of index below any strictly earlier index, at successor indices too. The written proof achieves the same with the club intervals $`[\gamma_\xi,\gamma_{\xi+1})`$.

## Not formalized

The answer to Problem 4 also uses two set-theoretic inputs, neither of which is formalized:

- the $`V=L`$ example of Erdős–Galvin–Hajnal Theorem 6.6;
- the consistency of SAD, together with Theorem 2.1 of Avraham–Devlin–Shelah (1978).

Metamathematical independence is outside the scope of this module. Two corollaries take the combinatorial conclusion of each input as an explicit hypothesis:

- `no_shelahFree_aleph1Chromatic_of_hajnalMate_colorable` assumes that every graph of Hajnal–Máté type on `Omega1` is countably colourable, which is the conclusion under SAD. It concludes that no Shelah-free $`\aleph_1`$-chromatic graph exists.
- `shelahFree_aleph1Chromatic_of_hajnalMate` assumes an uncountably chromatic graph of Hajnal–Máté type, such as the $`V=L`$ ladder graph. It shows that this graph is Shelah-free and $`\aleph_1`$-chromatic.

## Checks

`lake build Conjectures.EGHShelahGraphAvoidance` succeeds under the pinned toolchain (Lean 4.35.0, Mathlib v4.35.0), as does `lake env lean -DwarningAsError=true`. The module imports only narrow Mathlib files. The axiom audit of the main theorem is

```text
'EGHShelahGraphAvoidance.exists_shelahFree_aleph1Chromatic_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```
