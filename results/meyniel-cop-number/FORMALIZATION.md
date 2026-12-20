# Lean formalization of guarded two-turn staging

The target is the theorem stated under "Integral and fractional bounds" in the [guarded staging proof](PROOF.md). It is a partial result toward Meyniel's conjecture and does not resolve it. The module `MeynielGuardedTerritory` proves both the integral and the fractional bound, together with the one-stage corollary, without `sorry` or custom axioms. The kernel reports only `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/MeynielGuardedTerritory.lean)

## The game

`MeynielGuardedTerritory.CopsWin G R n c r` models the visible alternating game on a simple graph `G` (`SimpleGraph V`). The cops are indexed by a type and stand at `c`, the robber stands at $`r`$, and the cops move next. The predicate holds when the cops can force capture within $`n`$ cop turns. On each cop turn every cop stays or moves to a neighbour. Capture means that a cop stands on the robber's vertex after a cop turn. Otherwise the robber sees the new positions and stays or moves to a neighbour. The robber is confined to the territory $`R`$: his legal moves are the moves that stay in $`R`$. This abstracts the source's assumption that guards catch the robber on the next cop turn if he leaves $`R`$. Within the two-turn horizon this restriction is equivalent to the source's rule: a robber who leaves $`R`$ on his first move would be caught by a guard on the second cop turn, and his second move comes after the game has ended. The guards are not modelled as cops, and the module does not construct them. Consequently the theorems say nothing about whether suitable guards exist, how many cops the guards themselves need, or the setup and travel phase in which the cops reach their initial positions (the source's phrase "once their initial positions are reached"). They assert only that suitable initial positions exist. A robber who steps onto a cop is counted as caught on the following cop turn, so the predicate is at least as demanding as the usual rule. The theorems are stated as `∃ c : Fin K → V, ∀ r ∈ R, CopsWin G R 2 c r`. In words, $`K`$ cops have initial positions such that, wherever the robber starts in $`R`$, they capture him within two cop turns. As a sanity check, `not_copsWin_no_cops` shows that a team with no cops never wins.

## Main theorems

**Lean excerpt**

```lean
theorem capture_two_turns [Fintype V] [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    [Fintype ι] (Rs : ι → Finset V) (z : ι → V)
    (hz : ∀ i, ∀ x ∈ Rs i, G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, Nat.sqrt (2 * (Rs i).card)) → V,
      ∀ r ∈ Finset.univ.biUnion Rs, CopsWin G (Finset.univ.biUnion Rs) 2 c r
```

This is the integral bound. If every vertex of the part $`R_i`$ is within distance two of the stage $`z_i`$, then a team of

```math
\sum_i \left\lfloor \sqrt{2|R_i|} \right\rfloor
```

cops captures within two cop turns in $`R=\bigcup_i R_i`$. Here `Nat.sqrt` is the floor square root. The proof does not need the parts to be disjoint. `capture_two_turns_of_partition` restates the result with $`R`$ given explicitly as a pairwise disjoint union, as in the source.

`capture_two_turns_radius_two`: if one vertex $`z`$ is within distance two of every vertex, then $`\lfloor\sqrt{2\lvert V(G)\rvert}\rfloor`$ cops capture within two cop turns on the whole graph.

**Lean excerpt**

```lean
theorem capture_two_turns_fractional [Fintype V] (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, ⌈Real.sqrt (2 * ∑ x ∈ R, ω i x)⌉₊) → V, ∀ r ∈ R, CopsWin G R 2 c r
```

This is the fractional bound. The weights are nonnegative, sum to one at each territory vertex and are supported on stages within distance two. With $`M_i=\sum_{x\in R}\omega_i(x)`$, a team of $`\sum_i\lceil\sqrt{2M_i}\rceil`$ cops suffices.

## Proof structure

The proof follows the written static greedy argument.

- `greedy_int` and `greedy_frac` carry out the deletion step. While some closed neighbourhood restricted to the residual set $`U`$ is too heavy for some stage, a static cop is placed at its centre and the neighbourhood is deleted. The arithmetic lemmas `sqrt_drop` and `ceil_sqrt_drop` show that the potential $`\sum_i k_i`$ drops by at least one at each step, so the static and mobile cops together stay within the bound.
- `hall_slots` applies Mathlib's Hall theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`). It assigns the robber's possible next positions in $`U`$ injectively to mobile slots: $`k_i`$ slots at stage $`z_i`$, each slot reaching its target in two steps. This is the integral max-flow step. The integral bound uses the same route.
- `endgame` implements the two-turn response. A static cop next to the robber captures at once. Otherwise each mobile cop takes the first step towards its assigned target. On the second turn, either a static cop captures or the assigned cop does.
- `exists_fin_team` turns the team $`S\sqcup\Sigma_i\,\mathrm{Fin}(k_i)`$ into `Fin K` cops. Any surplus cops stay put.

## Scope

The module covers the two-turn integral and fractional bounds and the radius-two corollary. It does not formalize the longer-horizon extension in PROOF.md, which uses cheaply dominated residual balls, or the mobile-formation, shadow-guard, residual-component, stage-mass-density and sharp-obstruction files. From the "Integral and fractional bounds" statement itself it does not formalize the side bound $`\sqrt{2m\lvert R\rvert}+m`$, the claims about stage vertices on either side of a guarded boundary, or the claim about relocating to one of several mutually exclusive territories. As explained above, guard existence, the guards' own cop count and the setup phase are outside the model. It also does not formalize the usual cop number or Meyniel's conjecture itself. The written result has had only a direct self-audit; the formalization checks its main two-turn theorem.
