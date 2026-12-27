import GPPivotSplitDefs

/-! # Separation by a selected prefix of pivots

If the selected edges follow the pivot order and are transitive, an edge
between two remaining selected vertices forces agreement on every pivot
processed so far. The conclusion concerns only the underlying graph, so it
can be used after changing the orientation.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {N T J B S : Finset V} {p L k r : V → ℕ}
  {e : V} {m t : ℕ}

/-- The selected parts of distinct cells have no edge between them. -/
theorem PivotOrder.separate (h : PivotOrder U N p L k)
    (sym : ∀ a b, U a b ↔ U b a) (o : Orients U D) (tr : TransitiveOn D T)
    (early : ∀ x ∈ T, ∀ y ∈ T, k x < k y → U x y → D x y)
    (sel : ∀ z, Past N p m z → z ∈ T) {x y : V} (hx : x ∈ T) (hy : y ∈ T)
    (nx : ¬ Past N p m x) (ny : ¬ Past N p m y) (xy : U x y) :
    Agree U N p m x y := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    intro u hu
    have ut := sel u hu
    have old {a} (ha : Past N p (p u) a) : Past N p m a :=
      ⟨ha.1, lt_trans ha.2 hu.2⟩
    have prev (a) (ha : Past N p (p u) a) := sel a (old ha)
    have inheritEdge (a b : V) (ha : a ∈ T) (hb : b ∈ T)
        (na : ¬ Past N p m a) (nb : ¬ Past N p m b) (ab : U a b) (ua : U u a) : U u b := by
      by_contra miss
      have an : ¬ Past N p (p u) a := fun f => na (old f)
      have bn : ¬ Past N p (p u) b := fun f => nb (old f)
      have un : ¬ Past N p (p u) u := fun f => lt_irrefl _ f.2
      have une : u ≠ a := fun eq => na (eq ▸ hu)
      have unm : u ≠ b := fun eq => nb (eq ▸ hu)
      -- The edges ua and ab put all three vertices in the same earlier cell.
      have cell := ih (p u) hu.2 prev ut ha un an ua
      have pair := ih (p u) hu.2 prev ha hb an bn ab
      by_cases seen : Seen U N p (p u) u
      · have au := h.back u hu.1 a an une cell seen
        have ba := h.pos u hu.1 a b an bn une unm pair (cell.seen.mp seen) ua miss
        have bu := tr b hb a ha u ut (early b hb a ha ba ((sym a b).mp ab))
          (early a ha u ut au ((sym u a).mp ua))
        exact miss ((sym b u).mp ((o b u).1 bu))
      · have first := h.front u hu.1 a an une cell seen
        have next := h.neg u hu.1 a b an bn une unm pair (mt cell.seen.mpr seen) ua miss
        exact miss ((o u b).1 (tr u ut a ha b hb (early u ut a ha first ua)
          (early a ha b hb next ab)))
    exact ⟨inheritEdge x y hx hy nx ny xy, inheritEdge y x hy hx ny nx ((sym x y).mp xy)⟩

variable [Fintype V] [DecidableEq V]

theorem Chosen.separate (pick : Chosen U t J B e r k D S) (ctx : Exterior U t J B)
    (h : PivotOrder U N p L k) (sel : ∀ z, Past N p m z → z ∈ S ∩ J)
    {x y : V} (hx : x ∈ S ∩ J) (hy : y ∈ S ∩ J) (nx : ¬ Past N p m x)
    (ny : ¬ Past N p m y) (xy : U x y) : Agree U N p m x y := by
  have tr := general_transitive pick.o pick.gen
  exact h.separate ctx.sym pick.o
    (fun a ha b hb c hc => tr a (inter_subset_left ha) b (inter_subset_left hb)
      c (inter_subset_left hc))
    (fun a ha => pick.early a (inter_subset_right ha)) sel hx hy nx ny xy

/-- Every shorter prefix also gives separation on its larger remaining set. -/
theorem Chosen.split (pick : Chosen U t J B e r k D S) (ctx : Exterior U t J B)
    (h : PivotOrder U N p L k) (sel : ∀ z, Past N p m z → z ∈ S ∩ J) :
    ∀ j ≤ m, ∀ x ∈ remaining N p j (S ∩ J), ∀ y ∈ remaining N p j (S ∩ J),
      U x y → Agree U N p j x y := by
  intro j le x hx y hy xy
  obtain ⟨xt, nx⟩ := mem_remaining.mp hx
  obtain ⟨yt, ny⟩ := mem_remaining.mp hy
  exact pick.separate ctx h (fun z hz => sel z ⟨hz.1, lt_of_lt_of_le hz.2 le⟩) xt yt nx ny xy

end GPInterval.Rank.Pair.Top
