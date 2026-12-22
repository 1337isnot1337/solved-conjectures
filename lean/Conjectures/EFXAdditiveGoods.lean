import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Finset.Max
import Mathlib.Order.Monotone.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

/-!
# Pareto-preserving EFX completion for additive goods on a line

Formalization of `results/efx-additive-goods/` (README, ORDER.md, LAYERS.md).

Main results:

* `exists_weaklyImproving_efx_missing_obstructed` — strong form of the README theorem:
  every partial EFX allocation on the line is weakly improved to a partial EFX allocation
  in which every unallocated good is obstructed by subsets of two fixed bundles.
* `exists_complete_efx_weaklyImproving_of_no_obstruction` — the README theorem.
* `lowerBoundary_exists_complete_efx_weaklyImproving`,
  `twoRays_exists_complete_efx_weaklyImproving` — the two README corollaries.
* `order_exists_complete_efx_weaklyImproving`,
  `order_exists_complete_efx_weaklyImproving_of_least` — ORDER.md.
* `layer_exists_complete_efx_weaklyImproving`, `layers_exists_complete_efx_of_base`,
  `layers_exists_complete_efx`, `threeTypes_dominant_exists_complete_efx` — LAYERS.md.

Valuation rows are given in the normalized line form `v i = μ i • ((1 - t i) a + t i b)`
with `μ i ≥ 0` (zero rows allowed) and `t i ∈ [0, 1]`; the theorems hold for every such
representation. The proof is the repository's argument (path shifts, source shortcut,
extreme exchange), proved here; no external result is assumed.
-/

namespace EFXAdditiveGoods

open Finset

set_option linter.unusedSectionVars false

variable {A G : Type*} [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G]

/-- Additive value of the bundle `S` for agent `i`. -/
def val (v : A → G → ℝ) (i : A) (S : Finset G) : ℝ := ∑ x ∈ S, v i x

/-- A (partial) allocation: pairwise disjoint bundles; goods may be unused. -/
def IsPartialAllocation (X : A → Finset G) : Prop :=
  ∀ i j, i ≠ j → Disjoint (X i) (X j)

/-- Every good is allocated. -/
def IsComplete (X : A → Finset G) : Prop := ∀ g : G, ∃ i, g ∈ X i

/-- EFX, testing every good `h` of the observed bundle (also goods worth zero). -/
def IsEFX (v : A → G → ℝ) (X : A → Finset G) : Prop :=
  ∀ i j, ∀ h ∈ X j, val v i (X j \ {h}) ≤ val v i (X i)

/-- `Y` weakly improves every agent's utility relative to `X`. -/
def WeaklyImproves (v : A → G → ℝ) (X Y : A → Finset G) : Prop :=
  ∀ i, val v i (X i) ≤ val v i (Y i)

/-- The valuation `v_τ = (1-τ) a + τ b` of a bundle. -/
def lineVal (a b : G → ℝ) (τ : ℝ) (S : Finset G) : ℝ :=
  ∑ x ∈ S, ((1 - τ) * a x + τ * b x)

/-- The pair `(D, F)` obstructs the good `g` (README, "The result"). -/
def Obstructs (a b : G → ℝ) (g : G) (D F : Finset G) : Prop :=
  g ∉ D ∧ g ∉ F ∧ Disjoint D F ∧ D.Nonempty ∧ F.Nonempty ∧
    ∃ p q : ℝ, p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
      StrictAnti (fun τ => lineVal a b τ D - ((1 - τ) * a g + τ * b g)) ∧
      StrictMono (fun τ => lineVal a b τ F - ((1 - τ) * a g + τ * b g)) ∧
      lineVal a b p D - ((1 - p) * a g + p * b g) = 0 ∧
      lineVal a b q F - ((1 - q) * a g + q * b g) = 0 ∧
      p < q

/-! ## Elementary facts -/

lemma lineVal_eq (a b : G → ℝ) (τ : ℝ) (S : Finset G) :
    lineVal a b τ S = (∑ x ∈ S, a x) + τ * ((∑ x ∈ S, b x) - ∑ x ∈ S, a x) := by
  unfold lineVal
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

lemma lineVal_reflect (a b : G → ℝ) (τ : ℝ) (S : Finset G) :
    lineVal b a (1 - τ) S = lineVal a b τ S := by
  unfold lineVal
  refine Finset.sum_congr rfl (fun x _ => by ring)

/-- Affine interpolation, strict at the right endpoint. -/
lemma aff_strict_right {α δ t1 τ t2 : ℝ} (h1 : t1 < τ) (h2 : τ ≤ t2)
    (hw : 0 ≤ α + t1 * δ) (hs : 0 < α + t2 * δ) : 0 < α + τ * δ := by
  rcases lt_trichotomy δ 0 with hd | hd | hd
  · nlinarith
  · subst hd; simpa using hs
  · nlinarith

/-- Affine interpolation, strict at the left endpoint. -/
lemma aff_strict_left {α δ t1 τ t2 : ℝ} (h1 : t1 ≤ τ) (h2 : τ < t2)
    (hs : 0 < α + t1 * δ) (hw : 0 ≤ α + t2 * δ) : 0 < α + τ * δ := by
  rcases lt_trichotomy δ 0 with hd | hd | hd
  · nlinarith
  · subst hd; simpa using hs
  · nlinarith

/-- Affine interpolation, weak. -/
lemma aff_weak {α δ t1 τ t2 : ℝ} (h1 : t1 ≤ τ) (h2 : τ ≤ t2)
    (h1' : 0 ≤ α + t1 * δ) (h2' : 0 ≤ α + t2 * δ) : 0 ≤ α + τ * δ := by
  rcases le_total δ 0 with hd | hd
  · nlinarith
  · nlinarith

lemma root_dec {α δ t1 t2 : ℝ} (h12 : t1 < t2) (h1 : 0 ≤ α + t1 * δ)
    (h2 : α + t2 * δ < 0) :
    StrictAnti (fun τ => α + τ * δ) ∧ ∃ p, t1 ≤ p ∧ p < t2 ∧ α + p * δ = 0 := by
  have hd : δ < 0 := by nlinarith
  refine ⟨fun x y hxy => by simp only; nlinarith, -α / δ, ?_, ?_, ?_⟩
  · rw [le_div_iff_of_neg hd]; linarith
  · rw [div_lt_iff_of_neg hd]; linarith
  · rw [div_mul_cancel₀ _ hd.ne]; ring

lemma root_inc {α δ t1 t2 : ℝ} (h12 : t1 < t2) (h1 : α + t1 * δ < 0)
    (h2 : 0 ≤ α + t2 * δ) :
    StrictMono (fun τ => α + τ * δ) ∧ ∃ q, t1 < q ∧ q ≤ t2 ∧ α + q * δ = 0 := by
  have hd : 0 < δ := by nlinarith
  refine ⟨fun x y hxy => by simp only; nlinarith, -α / δ, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]; linarith
  · rw [div_le_iff₀ hd]; linarith
  · rw [div_mul_cancel₀ _ hd.ne']; ring

lemma val_mono {v : A → G → ℝ} (hv : ∀ i x, 0 ≤ v i x) (i : A) {S T : Finset G}
    (h : S ⊆ T) : val v i S ≤ val v i T :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun x _ _ => hv i x)

lemma val_nonneg {v : A → G → ℝ} (hv : ∀ i x, 0 ≤ v i x) (i : A) (S : Finset G) :
    0 ≤ val v i S :=
  Finset.sum_nonneg (fun x _ => hv i x)

lemma val_union {v : A → G → ℝ} (i : A) {S T : Finset G} (h : Disjoint S T) :
    val v i (S ∪ T) = val v i S + val v i T :=
  Finset.sum_union h


/-- Safety of a bundle relative to `Y`: every one-good deletion is worth at most
each agent's utility in `Y`. -/
def Safe (v : A → G → ℝ) (Y : A → Finset G) (W : Finset G) : Prop :=
  ∀ k, ∀ h ∈ W, val v k (W.erase h) ≤ val v k (Y k)

/-- Maximality of `Y` among partial EFX allocations weakly improving it and keeping all
goods of `H` allocated: first total utility, then the number of allocated goods. -/
def MaxProp (v : A → G → ℝ) (H : Finset G) (Y : A → Finset G) : Prop :=
  ∀ Y' : A → Finset G, IsPartialAllocation Y' → IsEFX v Y' → H ⊆ univ.biUnion Y' →
    WeaklyImproves v Y Y' →
    (∑ i, val v i (Y' i)) ≤ (∑ i, val v i (Y i)) ∧
    ((∑ i, val v i (Y' i)) = (∑ i, val v i (Y i)) →
      (univ.biUnion Y').card ≤ (univ.biUnion Y).card)

/-- Abstract data of a chosen maximal partial EFX allocation, with agents placed on
a line by a key `t` and an interpolation property of comparisons among *active*
agents.  Instances: the rank-two line (`act i := 0 < μ i`) and the ordered setting
of `ORDER.md` (`act i := True`). -/
structure OCtx (A G : Type*) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] where
  t : A → ℝ
  v : A → G → ℝ
  act : A → Prop
  hvn : ∀ i x, 0 ≤ v i x
  act_of_lt : ∀ i (S T : Finset G), val v i S < val v i T → act i
  interpR : ∀ (P Q : Finset G) (i j k : A), act i → act j → act k → t i < t j → t j ≤ t k →
    val v i Q ≤ val v i P → val v k Q < val v k P → val v j Q < val v j P
  interpL : ∀ (P Q : Finset G) (i j k : A), act i → act j → act k → t i ≤ t j → t j < t k →
    val v i Q < val v i P → val v k Q ≤ val v k P → val v j Q < val v j P
  interpW : ∀ (P Q : Finset G) (i j k : A), act i → act j → act k → t i ≤ t j → t j ≤ t k →
    val v i Q ≤ val v i P → val v k Q ≤ val v k P → val v j Q ≤ val v j P
  same : ∀ (P Q : Finset G) (i j : A), act i → act j → t i = t j →
    val v i Q < val v i P → val v j Q < val v j P
  Y : A → Finset G
  hY : IsPartialAllocation Y
  hE : IsEFX v Y
  H : Finset G
  hHY : H ⊆ univ.biUnion Y
  hHdom : ∀ i, ∀ h ∈ H, ∀ x, x ∉ H → v i x ≤ v i h
  hMax : MaxProp v H Y

namespace OCtx

variable (C : OCtx A G)

/-- The reflected data (key `-t`); valuations and allocation unchanged. -/
def refl : OCtx A G where
  t := fun i => - C.t i
  v := C.v
  act := C.act
  hvn := C.hvn
  act_of_lt := C.act_of_lt
  interpR := fun P Q i j k hi hj hk h1 h2 hw hs =>
    C.interpL P Q k j i hk hj hi (by linarith) (by linarith) hs hw
  interpL := fun P Q i j k hi hj hk h1 h2 hs hw =>
    C.interpR P Q k j i hk hj hi (by linarith) (by linarith) hw hs
  interpW := fun P Q i j k hi hj hk h1 h2 hs hw =>
    C.interpW P Q k j i hk hj hi (by linarith) (by linarith) hw hs
  same := fun P Q i j hi hj h hs => C.same P Q i j hi hj (by linarith) hs
  Y := C.Y
  hY := C.hY
  hE := C.hE
  H := C.H
  hHY := C.hHY
  hHdom := C.hHdom
  hMax := C.hMax

/-- Utility. -/
abbrev U (i : A) : ℝ := val C.v i (C.Y i)

lemma safe_old (j : A) : Safe C.v C.Y (C.Y j) := by
  intro k h hh
  have := C.hE k j h hh
  rwa [Finset.sdiff_singleton_eq_erase] at this


/-- Core improvement contradiction. -/
lemma improve_false (Y' : A → Finset G) (hY' : IsPartialAllocation Y')
    (hH' : C.H ⊆ univ.biUnion Y')
    (hS : ∀ k, Safe C.v C.Y (Y' k)) (hW : WeaklyImproves C.v C.Y Y')
    (hstrict : (∃ k, C.U k < val C.v k (Y' k)) ∨
      (univ.biUnion C.Y).card < (univ.biUnion Y').card) : False := by
  have hE' : IsEFX C.v Y' := by
    intro i j h hh
    rw [Finset.sdiff_singleton_eq_erase]
    exact (hS j i h hh).trans (hW i)
  obtain ⟨h1, h2⟩ := C.hMax Y' hY' hE' hH' hW
  have hle : (∑ i, val C.v i (C.Y i)) ≤ ∑ i, val C.v i (Y' i) :=
    Finset.sum_le_sum (fun i _ => hW i)
  rcases hstrict with ⟨k, hk⟩ | hc
  · have : (∑ i, val C.v i (C.Y i)) < ∑ i, val C.v i (Y' i) :=
      Finset.sum_lt_sum (fun i _ => hW i) ⟨k, Finset.mem_univ _, hk⟩
    linarith
  · have := h2 (le_antisymm h1 hle)
    omega

/-- A good not in any bundle. -/
def Free (x : G) : Prop := ∀ k, x ∉ C.Y k

/-- Simultaneous path shifts (and cycle rotations). -/
lemma pathsystem_false (P T St : Finset A) (nxt : A → A) (W : A → Finset G)
    (hTP : T ⊆ P) (hSt : St ⊆ P) (hP : P.Nonempty)
    (hnxt : ∀ w ∈ P, w ∉ T → nxt w ∈ P ∧ nxt w ∉ St ∧ C.U w < val C.v w (C.Y (nxt w)))
    (hinj : ∀ w ∈ P, ∀ w' ∈ P, w ∉ T → w' ∉ T → nxt w = nxt w' → w = w')
    (hW : ∀ w ∈ T, C.U w < val C.v w (W w) ∧ Safe C.v C.Y (W w) ∧
      ∀ x ∈ W w, (∃ s ∈ St, x ∈ C.Y s) ∨ C.Free x)
    (hWd : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → Disjoint (W w) (W w'))
    (hcov : ∀ k ∈ P, ∀ x ∈ C.Y k, x ∈ C.H →
      (∃ w ∈ P, w ∉ T ∧ nxt w = k) ∨ ∃ w ∈ T, x ∈ W w) : False := by
  classical
  let Y' : A → Finset G := fun k =>
    if k ∈ T then W k else if k ∈ P then C.Y (nxt k) else C.Y k
  -- membership characterization
  have key : ∀ k k' x, x ∈ Y' k → x ∈ Y' k' → k = k' := by
    intro k k' x hk hk'
    by_contra hne
    simp only [Y'] at hk hk'
    -- owner of a good in an old bundle is unique
    have uniq : ∀ i j, x ∈ C.Y i → x ∈ C.Y j → i = j := by
      intro i j hi hj
      by_contra hij
      exact Finset.disjoint_left.mp (C.hY i j hij) hi hj
    by_cases h1 : k ∈ T <;> by_cases h1' : k' ∈ T <;> simp only [h1, h1', ite_true, ite_false] at hk hk'
    · exact Finset.disjoint_left.mp (hWd k h1 k' h1' hne) hk hk'
    · by_cases h2' : k' ∈ P <;> simp only [h2', ite_true, ite_false] at hk'
      · obtain ⟨_, hn2, _⟩ := hnxt k' h2' h1'
        rcases (hW k h1).2.2 x hk with ⟨s, hs, hxs⟩ | hfree
        · exact hn2 (uniq _ _ hk' hxs ▸ hs)
        · exact hfree _ hk'
      · rcases (hW k h1).2.2 x hk with ⟨s, hs, hxs⟩ | hfree
        · exact h2' (uniq _ _ hk' hxs ▸ hSt hs)
        · exact hfree _ hk'
    · by_cases h2 : k ∈ P <;> simp only [h2, ite_true, ite_false] at hk
      · obtain ⟨_, hn2, _⟩ := hnxt k h2 h1
        rcases (hW k' h1').2.2 x hk' with ⟨s, hs, hxs⟩ | hfree
        · exact hn2 (uniq _ _ hk hxs ▸ hs)
        · exact hfree _ hk
      · rcases (hW k' h1').2.2 x hk' with ⟨s, hs, hxs⟩ | hfree
        · exact h2 (uniq _ _ hk hxs ▸ hSt hs)
        · exact hfree _ hk
    · by_cases h2 : k ∈ P <;> by_cases h2' : k' ∈ P <;>
        simp only [h2, h2', ite_true, ite_false] at hk hk'
      · exact hne (hinj k h2 k' h2' h1 h1' (uniq _ _ hk hk'))
      · exact h2' (uniq _ _ hk hk' ▸ (hnxt k h2 h1).1)
      · have := uniq _ _ hk hk'
        have h3 := (hnxt k' h2' h1').1
        rw [← this] at h3
        exact h2 h3
      · exact hne (uniq _ _ hk hk')
  refine C.improve_false Y' ?_ ?_ ?_ ?_ ?_
  · intro k k' hne
    exact Finset.disjoint_left.mpr (fun x hk hk' => hne (key k k' x hk hk'))
  · intro x hx
    have := C.hHY hx
    rw [Finset.mem_biUnion] at this ⊢
    obtain ⟨k, _, hxk⟩ := this
    by_cases hkP : k ∈ P
    · rcases hcov k hkP x hxk hx with ⟨w, hwP, hwT, hwk⟩ | ⟨w, hwT, hxw⟩
      · refine ⟨w, Finset.mem_univ _, ?_⟩
        simp only [Y', hwT, hwP, ite_true, ite_false, hwk]
        exact hxk
      · refine ⟨w, Finset.mem_univ _, ?_⟩
        simp only [Y', hwT, ite_true]
        exact hxw
    · refine ⟨k, Finset.mem_univ _, ?_⟩
      have hkT : k ∉ T := fun h => hkP (hTP h)
      simp only [Y', hkT, hkP, ite_false]
      exact hxk
  · intro k
    simp only [Y']
    split_ifs with h1 h2
    · exact (hW k h1).2.1
    · exact C.safe_old _
    · exact C.safe_old _
  · intro k
    simp only [Y']
    split_ifs with h1 h2
    · exact (hW k h1).1.le
    · exact (hnxt k h2 h1).2.2.le
    · exact le_rfl
  · left
    obtain ⟨w, hw⟩ := hP
    refine ⟨w, ?_⟩
    simp only [Y']
    split_ifs with h1
    · exact (hW w h1).1
    · exact (hnxt w hw h1).2.2


/-- Adding a free good to a bundle whose enlargement is safe contradicts maximality. -/
lemma addGood_false {g : G} (hg : C.Free g) (s : A) (hsafe : Safe C.v C.Y (insert g (C.Y s))) :
    False := by
  classical
  let Y' : A → Finset G := Function.update C.Y s (insert g (C.Y s))
  have hsub : ∀ k, C.Y k ⊆ Y' k := by
    intro k
    by_cases hk : k = s
    · subst hk; simp [Y', Finset.subset_insert]
    · simp [Y', hk]
  refine C.improve_false Y' ?_ ?_ ?_ ?_ ?_
  · intro k k' hne
    by_cases hk : k = s
    · subst hk
      have hk' : k' ≠ k := fun h => hne h.symm
      simp only [Y', Function.update_self, Function.update_of_ne hk']
      rw [Finset.disjoint_insert_left]
      exact ⟨hg k', C.hY _ _ hne⟩
    · by_cases hk' : k' = s
      · subst hk'
        simp only [Y', Function.update_self, Function.update_of_ne hk]
        rw [Finset.disjoint_insert_right]
        exact ⟨hg k, C.hY _ _ hne⟩
      · simp only [Y', Function.update_of_ne hk, Function.update_of_ne hk']
        exact C.hY _ _ hne
  · intro x hx
    have := C.hHY hx
    rw [Finset.mem_biUnion] at this ⊢
    obtain ⟨k, hk, hxk⟩ := this
    exact ⟨k, hk, hsub k hxk⟩
  · intro k
    by_cases hk : k = s
    · subst hk; simpa [Y'] using hsafe
    · simp only [Y', Function.update_of_ne hk]; exact C.safe_old _
  · intro k
    exact val_mono C.hvn k (hsub k)
  · right
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨g, ?_, ?_⟩
      · rw [Finset.mem_biUnion]; exact ⟨s, Finset.mem_univ _, by simp [Y']⟩
      · rw [Finset.mem_biUnion]; rintro ⟨k, _, hk⟩; exact hg k hk
    · intro x hx
      rw [Finset.mem_biUnion] at hx ⊢
      obtain ⟨k, hk, hxk⟩ := hx
      exact ⟨k, hk, hsub k hxk⟩

/-- Some agent strictly prefers the bundle. -/
def Env (W : Finset G) : Prop := ∃ k, C.U k < val C.v k W

/-- An envied set has an envied safe subset (inclusion-minimal envied set). -/
lemma exists_minEnv {B : Finset G} (hB : C.Env B) :
    ∃ Z ⊆ B, C.Env Z ∧ Safe C.v C.Y Z := by
  classical
  have hne : (B.powerset.filter (fun Z => C.Env Z)).Nonempty :=
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset_self B, hB⟩⟩
  obtain ⟨Z, hZ, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hZ
  refine ⟨Z, hZ.1, hZ.2, ?_⟩
  intro k h hh
  by_contra hlt
  rw [not_le] at hlt
  have := hmin (Z.erase h) (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hZ.1), ⟨k, hlt⟩⟩)
  have := Finset.card_erase_lt_of_mem hh
  omega

/-- No cycle of envy (rotation argument). -/
lemma no_cycle (S : Finset A) (hS : S.Nonempty) (pred : A → A)
    (h : ∀ u ∈ S, pred u ∈ S ∧ C.U (pred u) < val C.v (pred u) (C.Y u)) : False := by
  classical
  have hit : ∀ n, ∀ u ∈ S, pred^[n] u ∈ S := by
    intro n
    induction n with
    | zero => intro u hu; simpa using hu
    | succ n ih =>
      intro u hu
      rw [Function.iterate_succ_apply']
      exact (h _ (ih u hu)).1
  obtain ⟨x0, hx0⟩ := hS
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => pred^[n] x0)
  -- a periodic point
  have hper : ∃ y ∈ S, ∃ m, 0 < m ∧ pred^[m] y = y := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · refine ⟨pred^[i] x0, hit i x0 hx0, j - i, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq.symm
    · refine ⟨pred^[j] x0, hit j x0 hx0, i - j, by omega, ?_⟩
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hlt.le]
      exact heq
  let Cy : Finset A := S.filter (fun u => ∃ m, 0 < m ∧ pred^[m] u = u)
  have hpre : ∀ u ∈ Cy, ∃ u' ∈ Cy, pred u' = u := by
    intro u hu
    rw [Finset.mem_filter] at hu
    obtain ⟨huS, m, hm, hmu⟩ := hu
    refine ⟨pred^[m - 1] u, Finset.mem_filter.mpr ⟨hit _ u huS, m, hm, ?_⟩, ?_⟩
    · rw [← Function.iterate_add_apply, Nat.add_comm, Function.iterate_add_apply, hmu]
    · rw [← Function.iterate_succ_apply' pred (m - 1) u, Nat.succ_eq_add_one,
        Nat.sub_add_cancel hm]
      exact hmu
  choose! nxt hnxtC hnxtp using hpre
  obtain ⟨y, hyS, hy⟩ := hper
  have hinjC : Set.InjOn nxt Cy := by
    intro w hw w' hw' he
    rw [← hnxtp w hw, ← hnxtp w' hw', he]
  have himg : Cy.image nxt = Cy := by
    apply Finset.eq_of_subset_of_card_le
    · intro z hz
      rw [Finset.mem_image] at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact hnxtC w hw
    · rw [Finset.card_image_of_injOn hinjC]
  refine C.pathsystem_false Cy ∅ ∅ nxt (fun _ => ∅) (Finset.empty_subset _)
    (Finset.empty_subset _) ⟨y, Finset.mem_filter.mpr ⟨hyS, hy⟩⟩ ?_ ?_ (by simp) (by simp) ?_
  · intro w hw _
    refine ⟨hnxtC w hw, by simp, ?_⟩
    have h1 := (h (nxt w) (Finset.mem_filter.mp (hnxtC w hw)).1).2
    rwa [hnxtp w hw] at h1
  · intro w hw w' hw' _ _ he
    exact hinjC hw hw' he
  · intro k hk _ _ _
    left
    have : k ∈ Cy.image nxt := by rw [himg]; exact hk
    rw [Finset.mem_image] at this
    obtain ⟨w, hw, hwk⟩ := this
    exact ⟨w, hw, by simp, hwk⟩


/-! ### Sources and the source shortcut -/

/-- A source: an active agent whose bundle nobody strictly prefers. -/
def IsSource (s : A) : Prop := C.act s ∧ ∀ k, val C.v k (C.Y s) ≤ C.U k

/-- Leftmost source. -/
def IsLeftmost (L : A) : Prop := C.IsSource L ∧ ∀ s, C.IsSource s → C.t L ≤ C.t s

lemma shortcut {L : A} (hL : C.IsLeftmost L) {u : A} (hu : C.act u ∧ C.t u < C.t L) :
    ∃ w, C.U w < val C.v w (C.Y u) ∧ (w = L ∨ (C.act w ∧ C.t w < C.t L)) := by
  have hns : ¬ C.IsSource u := fun hs => by linarith [hL.2 u hs, hu.2]
  have : ∃ k, C.U k < val C.v k (C.Y u) := by
    by_contra hcon
    push Not at hcon
    exact hns ⟨hu.1, hcon⟩
  obtain ⟨k, hk⟩ := this
  have hkp := C.act_of_lt _ _ _ hk
  by_cases hkt : C.t k < C.t L
  · exact ⟨k, hk, Or.inr ⟨hkp, hkt⟩⟩
  · refine ⟨L, ?_, Or.inl rfl⟩
    push Not at hkt
    exact C.interpR (C.Y u) (C.Y L) u L k hu.1 hL.1.1 hkp hu.2 hkt (hL.1.2 u)
      ((hL.1.2 k).trans_lt hk)

/-- A path from the leftmost source `L` to `c0`, through agents strictly left of `L`. -/
def LeftPathData (L c0 : A) (P : Finset A) (nxt : A → A) : Prop :=
  L ∈ P ∧ c0 ∈ P ∧ (∀ w ∈ P, w = L ∨ C.t w < C.t L) ∧
    (∀ w ∈ P, w ≠ c0 → nxt w ∈ P ∧ nxt w ≠ L ∧ C.U w < val C.v w (C.Y (nxt w))) ∧
    (∀ w ∈ P, ∀ w' ∈ P, w ≠ c0 → w' ≠ c0 → nxt w = nxt w' → w = w') ∧
    (∀ w ∈ P, w ≠ L → ∃ u ∈ P, u ≠ c0 ∧ nxt u = w)

lemma leftPath {L : A} (hL : C.IsLeftmost L) {c0 : A}
    (hc0 : c0 = L ∨ (C.act c0 ∧ C.t c0 < C.t L)) :
    ∃ P nxt, C.LeftPathData L c0 P nxt := by
  classical
  rcases hc0 with rfl | hc0
  · refine ⟨{c0}, id, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · intro w hw hne; simp at hw; exact absurd hw hne
    · intro w hw _ _ hne; simp at hw; exact absurd hw hne
    · intro w hw hne; simp at hw; exact absurd hw hne
  have hsc := fun u (hu : C.act u ∧ C.t u < C.t L) => C.shortcut hL hu
  choose! pr hpr using hsc
  let seq : ℕ → A := fun n => pr^[n] c0
  have hseq : ∀ n, seq (n + 1) = pr (seq n) := fun n => Function.iterate_succ_apply' pr n c0
  have hseq0 : seq 0 = c0 := rfl
  have hits : ∃ n, seq n = L := by
    by_contra hnot
    push Not at hnot
    have hreg : ∀ n, C.act (seq n) ∧ C.t (seq n) < C.t L := by
      intro n
      induction n with
      | zero => exact hc0
      | succ n ih =>
        rw [hseq]
        rcases (hpr _ ih).2 with h | h
        · exact absurd (by rw [hseq]; exact h) (hnot (n + 1))
        · exact h
    refine C.no_cycle (univ.filter (fun u => ∃ n, seq n = u)) ⟨c0, by simp; exact ⟨0, rfl⟩⟩ pr ?_
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    obtain ⟨n, rfl⟩ := hu
    refine ⟨by simp; exact ⟨n + 1, hseq n⟩, (hpr _ (hreg n)).1⟩
  let k := Nat.find hits
  have hk : seq k = L := Nat.find_spec hits
  have hmin : ∀ n < k, seq n ≠ L := fun n hn => Nat.find_min hits hn
  have hreg : ∀ n < k, C.act (seq n) ∧ C.t (seq n) < C.t L := by
    intro n
    induction n with
    | zero => intro _; exact hc0
    | succ n ih =>
      intro hn
      rw [hseq]
      rcases (hpr _ (ih (by omega))).2 with h | h
      · exact absurd (by rw [hseq]; exact h) (hmin (n + 1) hn)
      · exact h
  let P : Finset A := (range (k + 1)).image seq
  have memP : ∀ w, w ∈ P ↔ ∃ n ≤ k, seq n = w := by
    intro w; simp only [P, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨n, hn, h⟩; exact ⟨n, by omega, h⟩
    · rintro ⟨n, hn, h⟩; exact ⟨n, by omega, h⟩
  let idx : A → ℕ := fun w => if h : ∃ n, seq n = w then Nat.find h else 0
  have hidx : ∀ w ∈ P, seq (idx w) = w ∧ idx w ≤ k := by
    intro w hw
    obtain ⟨n, hn, hnw⟩ := (memP w).mp hw
    have h : ∃ n, seq n = w := ⟨n, hnw⟩
    simp only [idx, h, dite_true]
    exact ⟨Nat.find_spec h, (Nat.find_min' h hnw).trans hn⟩
  let nxt : A → A := fun w => seq (idx w - 1)
  have hpn : ∀ w ∈ P, w ≠ c0 → idx w - 1 < k ∧ pr (nxt w) = w := by
    intro w hw hne
    obtain ⟨h1, h2⟩ := hidx w hw
    have h0 : idx w ≠ 0 := fun h => hne (by rw [← h1, h]; rfl)
    refine ⟨by omega, ?_⟩
    simp only [nxt]
    rw [← hseq, Nat.sub_add_cancel (Nat.pos_of_ne_zero h0)]
    exact h1
  have hshift : ∀ r j, seq (r + j) = pr^[r] (seq j) := fun r j =>
    Function.iterate_add_apply pr r j c0
  have hidx_eq : ∀ m ≤ k, idx (seq m) = m := by
    intro m hm
    have h : ∃ n, seq n = seq m := ⟨m, rfl⟩
    simp only [idx, h, dite_true]
    have hle : Nat.find h ≤ m := Nat.find_min' h rfl
    by_contra hne
    have hlt : Nat.find h < m := lt_of_le_of_ne hle hne
    have hi : seq (Nat.find h) = seq m := Nat.find_spec h
    have : seq ((k - m) + Nat.find h) = L := by
      rw [hshift, hi, ← hshift, Nat.sub_add_cancel hm]; exact hk
    exact hmin _ (by omega) this
  refine ⟨P, nxt, (memP L).mpr ⟨k, le_rfl, hk⟩, (memP c0).mpr ⟨0, Nat.zero_le _, rfl⟩, ?_, ?_, ?_,
    ?_⟩
  · intro w hw
    obtain ⟨n, hn, rfl⟩ := (memP w).mp hw
    rcases hn.lt_or_eq with hn | hn
    · exact Or.inr (hreg n hn).2
    · left; rw [hn]; exact hk
  · intro w hw hne
    obtain ⟨hlt, hpw⟩ := hpn w hw hne
    refine ⟨(memP _).mpr ⟨idx w - 1, hlt.le, rfl⟩, hmin _ hlt, ?_⟩
    have := (hpr _ (hreg _ hlt)).1
    rwa [show pr (seq (idx w - 1)) = w from hpw] at this
  · intro w hw w' hw' hne hne' he
    rw [← (hpn w hw hne).2, ← (hpn w' hw' hne').2, he]
  · intro w hw hne
    obtain ⟨n, hn, rfl⟩ := (memP w).mp hw
    have hnk : n < k := lt_of_le_of_ne hn (fun h => hne (by rw [h]; exact hk))
    refine ⟨seq (n + 1), (memP _).mpr ⟨n + 1, hnk, rfl⟩, fun h => ?_, ?_⟩
    · have h1 := hidx_eq (n + 1) hnk
      rw [h, show c0 = seq 0 from rfl, hidx_eq 0 (Nat.zero_le _)] at h1
      omega
    · simp only [nxt]
      rw [hidx_eq (n + 1) hnk]
      rfl


/-- A path shift ending in a safe set drawn from `Y L` and free goods. -/
lemma path_false {L c0 : A} {P : Finset A} {nxt : A → A} (hD : C.LeftPathData L c0 P nxt)
    (W : Finset G) (hc : C.U c0 < val C.v c0 W) (hS : Safe C.v C.Y W)
    (hsub : ∀ x ∈ W, x ∈ C.Y L ∨ C.Free x) (hHL : ∀ x ∈ C.Y L, x ∈ C.H → x ∈ W) :
    False := by
  obtain ⟨hL, hc0, _, hnxt, hinj, hsurj⟩ := hD
  refine C.pathsystem_false P {c0} {L} nxt (fun _ => W) (by simpa using hc0) (by simpa using hL)
    ⟨c0, hc0⟩ ?_ ?_ ?_ ?_ ?_
  · intro w hw hT
    simp only [Finset.mem_singleton] at hT ⊢
    exact hnxt w hw hT
  · intro w hw w' hw' h1 h2 he
    simp only [Finset.mem_singleton] at h1 h2
    exact hinj w hw w' hw' h1 h2 he
  · intro w hw
    simp only [Finset.mem_singleton] at hw
    subst hw
    refine ⟨hc, hS, fun x hx => ?_⟩
    rcases hsub x hx with h | h
    · exact Or.inl ⟨L, by simp, h⟩
    · exact Or.inr h
  · intro w hw w' hw' hne
    simp only [Finset.mem_singleton] at hw hw'
    exact absurd (hw.trans hw'.symm) hne
  · intro k hk x hx hxH
    by_cases hkL : k = L
    · right; subst hkL; exact ⟨c0, by simp, hHL x hx hxH⟩
    · left
      obtain ⟨u, hu, huc, hnu⟩ := hsurj k hk hkL
      exact ⟨u, hu, by simpa using huc, hnu⟩

/-- A set worth less than a free good to some agent contains no good of `H`. -/
lemma disjH {g : G} (hg : C.Free g) {c : A} {D : Finset G}
    (h : val C.v c D < val C.v c {g}) : ∀ x ∈ D, x ∉ C.H := by
  intro x hx hxH
  have hgH : g ∉ C.H := fun h' => by
    have := C.hHY h'
    rw [Finset.mem_biUnion] at this
    obtain ⟨k, _, hk⟩ := this
    exact hg k hk
  have h1 : C.v c x ≤ val C.v c D := Finset.single_le_sum (fun z _ => C.hvn c z) hx
  have h2 := C.hHdom c x hxH g hgH
  have h3 : val C.v c {g} = C.v c g := Finset.sum_singleton _ _
  linarith

/-- The minimal envied subset of `X_s ∪ {g}` for a source `s` (README, Proof). -/
lemma zdata {g : G} (hg : C.Free g) {s : A} (hs : C.IsSource s) :
    ∃ K : Finset G, K ⊆ C.Y s ∧ g ∉ K ∧ (C.Y s \ K).Nonempty ∧
      Safe C.v C.Y (insert g K) ∧ C.Env (insert g K) ∧
      val C.v s {g} ≤ val C.v s (C.Y s \ K) := by
  classical
  have hgs : g ∉ C.Y s := hg s
  have hEB : C.Env (insert g (C.Y s)) := by
    by_contra hcon
    refine C.addGood_false hg s (fun k h hh => ?_)
    have : ¬ C.U k < val C.v k (insert g (C.Y s)) := fun h' => hcon ⟨k, h'⟩
    exact (val_mono C.hvn k (Finset.erase_subset _ _)).trans (not_lt.mp this)
  obtain ⟨Z, hZB, hZE, hZS⟩ := C.exists_minEnv hEB
  have hgZ : g ∈ Z := by
    by_contra hgZ
    have hZs : Z ⊆ C.Y s := by
      intro x hx
      have := hZB hx
      rw [Finset.mem_insert] at this
      rcases this with rfl | h
      · exact absurd hx hgZ
      · exact h
    obtain ⟨k, hk⟩ := hZE
    have := (val_mono C.hvn k hZs).trans (hs.2 k)
    linarith
  refine ⟨Z.erase g, ?_, Finset.notMem_erase _ _, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [Finset.mem_erase] at hx
    have := hZB hx.2
    rw [Finset.mem_insert] at this
    rcases this with h | h
    · exact absurd h hx.1
    · exact h
  · rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    rw [Finset.sdiff_eq_empty_iff_subset] at hemp
    have hZeq : Z = insert g (C.Y s) := by
      apply Finset.Subset.antisymm hZB
      intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hgZ
      · exact Finset.mem_of_mem_erase (hemp hx)
    exact C.addGood_false hg s (hZeq ▸ hZS)
  · rwa [Finset.insert_erase hgZ]
  · rwa [Finset.insert_erase hgZ]
  · -- `s` does not champion `Z` (length-zero path)
    by_contra hcon
    rw [not_le] at hcon
    have hK : Z.erase g ⊆ C.Y s := by
      intro x hx
      rw [Finset.mem_erase] at hx
      have := hZB hx.2
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact absurd h hx.1
      · exact h
    have hchamp : C.U s < val C.v s Z := by
      have e1 : val C.v s Z = val C.v s (Z.erase g) + val C.v s {g} := by
        unfold val; rw [Finset.sum_singleton, add_comm, Finset.add_sum_erase _ _ hgZ]
      have e2 : C.U s = val C.v s (Z.erase g) + val C.v s (C.Y s \ Z.erase g) := by
        unfold U val; rw [add_comm, Finset.sum_sdiff hK]
      linarith
    refine C.path_false (L := s) (c0 := s) (P := {s}) (nxt := id) ?_ Z hchamp hZS ?_ ?_
    · refine ⟨by simp, by simp, by simp, ?_, ?_, ?_⟩
      · intro w hw hne; simp at hw; exact absurd hw hne
      · intro w hw _ _ hne; simp at hw; exact absurd hw hne
      · intro w hw hne; simp at hw; exact absurd hw hne
    · intro x hx
      have := hZB hx
      rw [Finset.mem_insert] at this
      rcases this with rfl | h
      · exact Or.inr hg
      · exact Or.inl h
    · intro x hx hxH
      by_contra hxZ
      have hxD : x ∈ C.Y s \ Z.erase g := Finset.mem_sdiff.mpr
        ⟨hx, fun h => hxZ (Finset.mem_of_mem_erase h)⟩
      exact C.disjH hg hcon x hxD hxH

/-- Champion inequality: a champion of `K ∪ {g}` values the discard below `g`. -/
lemma champ_ineq {g : G} {s : A} (hs : C.IsSource s) {K : Finset G} (hK : K ⊆ C.Y s)
    (hgK : g ∉ K) {c : A} (hc : C.U c < val C.v c (insert g K)) :
    val C.v c (C.Y s \ K) < val C.v c {g} := by
  have e1 : val C.v c (insert g K) = val C.v c {g} + val C.v c K := by
    unfold val; rw [Finset.sum_insert hgK, Finset.sum_singleton]
  have e2 : val C.v c (C.Y s) = val C.v c (C.Y s \ K) + val C.v c K := by
    unfold val; rw [Finset.sum_sdiff hK]
  have := hs.2 c
  linarith

lemma val_insert {g : G} {K : Finset G} (hgK : g ∉ K) (i : A) :
    val C.v i (insert g K) = val C.v i K + val C.v i {g} := by
  unfold val; rw [Finset.sum_insert hgK, Finset.sum_singleton, add_comm]

/-- Every champion of `Z_L` lies strictly right of a leftmost source `L`. -/
lemma champ_right {g : G} (hg : C.Free g) {L : A} (hL : C.IsLeftmost L) {K : Finset G}
    (hK : K ⊆ C.Y L) (hgK : g ∉ K) (hS : Safe C.v C.Y (insert g K))
    (hLg : val C.v L {g} ≤ val C.v L (C.Y L \ K)) {c : A}
    (hc : C.U c < val C.v c (insert g K)) : C.t L < C.t c := by
  have hcp := C.act_of_lt _ _ _ hc
  rcases lt_trichotomy (C.t c) (C.t L) with h | h | h
  · exfalso
    obtain ⟨P, nxt, hD⟩ := C.leftPath hL (Or.inr ⟨hcp, h⟩)
    refine C.path_false hD _ hc hS (fun x hx => ?_) (fun x hx hxH => ?_)
    · rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact Or.inr hg
      · exact Or.inl (hK hx)
    · by_contra hxZ
      have hxD : x ∈ C.Y L \ K := Finset.mem_sdiff.mpr
        ⟨hx, fun h => hxZ (Finset.mem_insert_of_mem h)⟩
      exact C.disjH hg (C.champ_ineq hL.1 hK hgK hc) x hxD hxH
  · exfalso
    have h1 := C.same {g} (C.Y L \ K) c L hcp hL.1.1 h (C.champ_ineq hL.1 hK hgK hc)
    linarith
  · exact h


/-- One of the two outer paths of the final exchange (README, "Why the roots must be
strictly separated"). -/
lemma step5 {L x y : A} (hL : C.IsLeftmost L) {KL DL KR : Finset G}
    (hYL : C.Y L = KL ∪ DL) (hKD : Disjoint KL DL) (hKRDL : Disjoint KR DL)
    (hx : C.act x) (hy : C.act y) (hyx : C.t y < C.t x)
    (hyenv : C.U y < val C.v y (KR ∪ DL))
    (hHx : val C.v x KR < val C.v x KL) (hHy : val C.v y KL < val C.v y KR) :
    ∃ E ⊆ KR ∪ DL, Safe C.v C.Y E ∧
      ∃ cL P nxt, C.U cL < val C.v cL E ∧ C.LeftPathData L cL P nxt := by
  obtain ⟨E, hEsub, hEenv, hES⟩ := C.exists_minEnv ⟨y, hyenv⟩
  refine ⟨E, hEsub, hES, ?_⟩
  have hpool : ∀ i, val C.v i E ≤ val C.v i KR + val C.v i DL := fun i =>
    (val_mono C.hvn i hEsub).trans_eq (val_union i hKRDL)
  have hYLv : ∀ i, val C.v i (C.Y L) = val C.v i KL + val C.v i DL := fun i => by
    rw [hYL]; exact val_union i hKD
  by_cases hLc : C.U L < val C.v L E
  · obtain ⟨P, nxt, hD⟩ := C.leftPath hL (Or.inl rfl)
    exact ⟨L, P, nxt, hLc, hD⟩
  obtain ⟨c, hc⟩ := hEenv
  have hcp := C.act_of_lt _ _ _ hc
  have hct : C.t c < C.t L := by
    by_contra hct
    rw [not_lt] at hct
    have hsrc : val C.v c (C.Y L) < val C.v c E := (hL.1.2 c).trans_lt hc
    rcases lt_or_ge (C.t c) (C.t x) with hcx | hcx
    · -- between `L` and `x`
      have hxE : val C.v x E ≤ val C.v x (C.Y L) := by
        have := hpool x; rw [hYLv]; linarith
      have := C.interpW (C.Y L) E L c x hL.1.1 hcp hx hct hcx.le (not_lt.mp hLc) hxE
      linarith
    · -- at or right of `x`
      have hHc : val C.v c KR < val C.v c KL := by
        by_contra hcon
        rw [not_lt] at hcon
        rcases hcx.lt_or_eq with hcx' | hcx'
        · have := C.interpL KR KL y x c hy hx hcp hyx.le hcx' hHy hcon
          linarith
        · have h1 := C.same KL KR x c hx hcp hcx' hHx
          linarith
      have := hpool c; rw [hYLv] at hsrc; linarith
  obtain ⟨P, nxt, hD⟩ := C.leftPath hL (Or.inr ⟨hcp, hct⟩)
  exact ⟨c, P, nxt, hc, hD⟩

/-- Common setup at the two extreme sources (README, Proof). -/
lemma setup {L R : A} (hL : C.IsLeftmost L) (hR : C.refl.IsLeftmost R) {g : G}
    (hg : C.Free g) :
    ∃ KL KR : Finset G, ∃ x y : A,
      KL ⊆ C.Y L ∧ g ∉ KL ∧ (C.Y L \ KL).Nonempty ∧ Safe C.v C.Y (insert g KL) ∧
      val C.v L {g} ≤ val C.v L (C.Y L \ KL) ∧
      KR ⊆ C.Y R ∧ g ∉ KR ∧ (C.Y R \ KR).Nonempty ∧ Safe C.v C.Y (insert g KR) ∧
      val C.v R {g} ≤ val C.v R (C.Y R \ KR) ∧
      C.U x < val C.v x (insert g KL) ∧ C.U y < val C.v y (insert g KR) ∧
      C.act x ∧ C.act y ∧ C.t L < C.t x ∧ C.t y < C.t R ∧ C.t L < C.t R := by
  obtain ⟨KL, hKL, hgKL, hDLne, hSL, hEL, hLg⟩ := C.zdata hg hL.1
  obtain ⟨KR, hKR, hgKR, hDRne, hSR, hER, hRg⟩ := C.zdata hg hR.1
  obtain ⟨x, hx⟩ := hEL
  obtain ⟨y, hy⟩ := hER
  have hLx : C.t L < C.t x := C.champ_right hg hL hKL hgKL hSL hLg hx
  have hyR : C.t y < C.t R := by
    have := C.refl.champ_right hg hR hKR hgKR hSR hRg hy
    simp only [refl] at this; linarith
  have hLR : C.t L < C.t R := by
    by_contra hcon
    rw [not_lt] at hcon
    have hL' : C.refl.IsLeftmost L := ⟨hL.1, fun s hs => by
      have := hR.2 s hs
      have := hL.2 R hR.1
      simp only [refl] at *; linarith⟩
    have := C.refl.champ_right hg hL' hKL hgKL hSL hLg hx
    simp only [refl] at this; linarith
  exact ⟨KL, KR, x, y, hKL, hgKL, hDLne, hSL, hLg, hKR, hgKR, hDRne, hSR, hRg, hx, hy,
    C.act_of_lt _ _ _ hx, C.act_of_lt _ _ _ hy, hLx, hyR, hLR⟩

/-- The two-path exchange (README, "Why the roots must be strictly separated";
Wu–Peng Lemma 7). -/
lemma exchange_false (hH0 : C.H = ∅) {L R : A} (hL : C.IsLeftmost L)
    (hR : C.refl.IsLeftmost R) (hLR : C.t L < C.t R) {KL KR : Finset G} (hKL : KL ⊆ C.Y L) (hKR : KR ⊆ C.Y R)
    {x y : A} (hxp : C.act x) (hyp : C.act y) (hyx : C.t y < C.t x)
    (hHx : val C.v x KR < val C.v x KL) (hHy : val C.v y KL < val C.v y KR)
    (hyenv : C.U y < val C.v y (KR ∪ (C.Y L \ KL)))
    (hxenv : C.U x < val C.v x (KL ∪ (C.Y R \ KR))) : False := by
  classical
  set DL := C.Y L \ KL with hDL
  set DR := C.Y R \ KR with hDR
  have hLneR : L ≠ R := fun h => by rw [h] at hLR; exact lt_irrefl _ hLR
  have hYLR := C.hY L R hLneR
  have hDLsub : DL ⊆ C.Y L := Finset.sdiff_subset
  have hDRsub : DR ⊆ C.Y R := Finset.sdiff_subset
  have hKRDL : Disjoint KR DL := Finset.disjoint_of_subset_left hKR
    (Finset.disjoint_of_subset_right hDLsub hYLR.symm)
  have hKLDR : Disjoint KL DR := Finset.disjoint_of_subset_left hKL
    (Finset.disjoint_of_subset_right hDRsub hYLR)
  have hYL : C.Y L = KL ∪ DL := (Finset.union_sdiff_of_subset hKL).symm
  have hYR : C.Y R = KR ∪ DR := (Finset.union_sdiff_of_subset hKR).symm
  have hKDL : Disjoint KL DL := Finset.disjoint_sdiff
  have hKDR : Disjoint KR DR := Finset.disjoint_sdiff
  obtain ⟨EL, hELsub, hELS, cL, PL, nxtL, hcL, hDL'⟩ :=
    C.step5 hL hYL hKDL hKRDL hxp hyp hyx hyenv hHx hHy
  obtain ⟨ER, hERsub, hERS, cR, PR, nxtR, hcR, hDR'⟩ :=
    C.refl.step5 (x := y) (y := x) hR hYR hKDR hKLDR hyp hxp
      (by simp only [refl]; linarith) hxenv hHy hHx
  obtain ⟨hLPL, hcLPL, hPLt, hnxtL, hinjL, -⟩ := hDL'
  obtain ⟨hRPR, hcRPR, hPRt, hnxtR, hinjR, -⟩ := hDR'
  simp only [refl] at hPRt hnxtR hinjR hcR hERS
  have hPLle : ∀ w ∈ PL, C.t w ≤ C.t L := fun w hw => by
    rcases hPLt w hw with rfl | h
    · exact le_rfl
    · exact h.le
  have hPRge : ∀ w ∈ PR, C.t R ≤ C.t w := fun w hw => by
    rcases hPRt w hw with rfl | h
    · exact le_rfl
    · linarith
  have hsep : ∀ w ∈ PL, w ∉ PR := fun w h1 h2 => by
    linarith [hPLle w h1, hPRge w h2]
  have hcLR : cL ≠ cR := fun h => hsep cL hcLPL (h ▸ hcRPR)
  let nxt : A → A := fun w => if w ∈ PL then nxtL w else nxtR w
  let W : A → Finset G := fun w => if w = cL then EL else ER
  refine C.pathsystem_false (PL ∪ PR) {cL, cR} {L, R} nxt W ?_ ?_ ⟨L, by simp [hLPL]⟩
    ?_ ?_ ?_ ?_ (fun k _ x _ hxH => by rw [hH0] at hxH; simp at hxH)
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_union_left _ hcLPL
    · exact Finset.mem_union_right _ hcRPR
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_union_left _ hLPL
    · exact Finset.mem_union_right _ hRPR
  · intro w hw hT
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, nxt]
    by_cases hwL : w ∈ PL
    · simp only [hwL, ite_true]
      obtain ⟨h1, h2, h3⟩ := hnxtL w hwL hT.1
      exact ⟨Finset.mem_union_left _ h1, ⟨h2, fun h => hsep _ h1 (h ▸ hRPR)⟩, h3⟩
    · simp only [hwL, ite_false]
      have hwR : w ∈ PR := by
        rcases Finset.mem_union.mp hw with h | h
        · exact absurd h hwL
        · exact h
      obtain ⟨h1, h2, h3⟩ := hnxtR w hwR hT.2
      exact ⟨Finset.mem_union_right _ h1, ⟨fun h => hsep _ (h ▸ hLPL) h1, h2⟩, h3⟩
  · intro w hw w' hw' hT hT' he
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hT hT'
    simp only [nxt] at he
    have mem : ∀ u ∈ PL ∪ PR, u ∉ PL → u ∈ PR := fun u hu hn => by
      rcases Finset.mem_union.mp hu with h | h
      · exact absurd h hn
      · exact h
    by_cases hwL : w ∈ PL <;> by_cases hwL' : w' ∈ PL <;>
      simp only [hwL, hwL', ite_true, ite_false] at he
    · exact hinjL w hwL w' hwL' hT.1 hT'.1 he
    · have h1 := (hnxtL w hwL hT.1).1
      have h2 := (hnxtR w' (mem w' hw' hwL') hT'.2).1
      rw [he] at h1; exact absurd h2 (hsep _ h1)
    · have h1 := (hnxtR w (mem w hw hwL) hT.2).1
      have h2 := (hnxtL w' hwL' hT'.1).1
      rw [he] at h1; exact absurd h1 (hsep _ h2)
    · exact hinjR w (mem w hw hwL) w' (mem w' hw' hwL') hT.2 hT'.2 he
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp only [W, ↓reduceIte]
      refine ⟨hcL, hELS, fun z hz => Or.inl ?_⟩
      rcases Finset.mem_union.mp (hELsub hz) with h | h
      · exact ⟨R, by simp, hKR h⟩
      · exact ⟨L, by simp, hDLsub h⟩
    · simp only [W, Ne.symm hcLR, ↓reduceIte]
      refine ⟨hcR, hERS, fun z hz => Or.inl ?_⟩
      rcases Finset.mem_union.mp (hERsub hz) with h | h
      · exact ⟨L, by simp, hKL h⟩
      · exact ⟨R, by simp, hDRsub h⟩
  · intro w hw w' hw' hne
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw hw'
    have hdis : Disjoint EL ER := by
      refine Finset.disjoint_of_subset_left hELsub (Finset.disjoint_of_subset_right hERsub ?_)
      rw [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_union_right]
      refine ⟨⟨Finset.disjoint_of_subset_left hKR
        (Finset.disjoint_of_subset_right hKL hYLR.symm), hKDR⟩,
        ⟨hKDL.symm, Finset.disjoint_of_subset_left hDLsub
          (Finset.disjoint_of_subset_right hDRsub hYLR)⟩⟩
    rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
    · exact absurd rfl hne
    · simp only [W, Ne.symm hcLR, ↓reduceIte]; exact hdis
    · simp only [W, Ne.symm hcLR, ↓reduceIte]; exact hdis.symm
    · exact absurd rfl hne

lemma exists_source (h : ∃ i, C.act i) : ∃ s, C.IsSource s := by
  classical
  by_contra hcon
  push Not at hcon
  have hpred : ∀ u, C.act u → ∃ k, C.U k < val C.v k (C.Y u) := by
    intro u hu
    by_contra h'
    push Not at h'
    exact hcon u ⟨hu, h'⟩
  choose! pred hpred using hpred
  obtain ⟨i, hi⟩ := h
  refine C.no_cycle (univ.filter (fun u => C.act u)) ⟨i, by simpa using hi⟩ pred ?_
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
  exact ⟨C.act_of_lt _ _ _ (hpred u hu), hpred u hu⟩

lemma exists_act_of_free {g : G} (hg : C.Free g) [Nonempty A] : ∃ i, C.act i := by
  by_contra hcon
  push Not at hcon
  refine C.addGood_false hg (Classical.arbitrary A) (fun k h _ => ?_)
  by_contra hlt
  rw [not_le] at hlt
  exact hcon k (C.act_of_lt _ _ _ hlt)

/-- Extreme sources exist as soon as some good is free. -/
lemma exists_extremes [Nonempty A] {g : G} (hg : C.Free g) :
    ∃ L R : A, C.IsLeftmost L ∧ C.refl.IsLeftmost R := by
  classical
  obtain ⟨s0, hs0⟩ := C.exists_source (C.exists_act_of_free hg)
  have hne : (univ.filter (fun s => C.IsSource s)).Nonempty := ⟨s0, by simpa using hs0⟩
  obtain ⟨L, hL, hLmin⟩ := Finset.exists_min_image _ C.t hne
  obtain ⟨R, hR, hRmax⟩ := Finset.exists_max_image _ C.t hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL hR hLmin hRmax
  refine ⟨L, R, ⟨hL, hLmin⟩, ⟨hR, fun s hs => ?_⟩⟩
  have := hRmax s hs
  simp only [refl]; linarith

end OCtx

/-! ## The rank-two line -/

/-- Line data: rows `v i = μ i • ((1 - t i) a + t i b)` with `μ i ≥ 0`, `t i ∈ [0,1]`. -/
structure LineData (A G : Type*) [Fintype A] [DecidableEq A] [Fintype G] [DecidableEq G] where
  a : G → ℝ
  b : G → ℝ
  μ : A → ℝ
  t : A → ℝ
  v : A → G → ℝ
  ha : ∀ x, 0 ≤ a x
  hb : ∀ x, 0 ≤ b x
  hμ : ∀ i, 0 ≤ μ i
  ht0 : ∀ i, 0 ≤ t i
  ht1 : ∀ i, t i ≤ 1
  hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x)

namespace LineData

variable (C : LineData A G)

lemma hvn (i : A) (x : G) : 0 ≤ C.v i x := by
  rw [C.hv]
  have := C.ht0 i; have := C.ht1 i; have := C.ha x; have := C.hb x; have := C.hμ i
  exact mul_nonneg (C.hμ i) (by nlinarith)

lemma val_eq (i : A) (S : Finset G) : val C.v i S = C.μ i * lineVal C.a C.b (C.t i) S := by
  unfold val lineVal
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun x _ => C.hv i x)

/-- Envy implies a positive scaling. -/
lemma pos_of_lt {i : A} {S T : Finset G} (h : val C.v i S < val C.v i T) : 0 < C.μ i := by
  rcases (C.hμ i).lt_or_eq with h' | h'
  · exact h'
  · rw [C.val_eq, C.val_eq, ← h'] at h; simp at h

/-! ### Comparisons along the line -/

/-- Difference of line values of two bundles. -/
def aff (P Q : Finset G) (τ : ℝ) : ℝ := lineVal C.a C.b τ P - lineVal C.a C.b τ Q

lemma aff_eq (P Q : Finset G) (τ : ℝ) :
    C.aff P Q τ = ((∑ x ∈ P, C.a x) - ∑ x ∈ Q, C.a x) +
      τ * (((∑ x ∈ P, C.b x) - ∑ x ∈ P, C.a x) - ((∑ x ∈ Q, C.b x) - ∑ x ∈ Q, C.a x)) := by
  unfold aff; rw [lineVal_eq, lineVal_eq]; ring

lemma val_sub (i : A) (P Q : Finset G) :
    val C.v i P - val C.v i Q = C.μ i * C.aff P Q (C.t i) := by
  rw [C.val_eq, C.val_eq]; unfold aff; ring

lemma lt_iff {i : A} (hi : 0 < C.μ i) (P Q : Finset G) :
    val C.v i Q < val C.v i P ↔ 0 < C.aff P Q (C.t i) := by
  rw [← sub_pos, C.val_sub]
  exact ⟨fun h => pos_of_mul_pos_right h hi.le, fun h => mul_pos hi h⟩

lemma le_iff {i : A} (hi : 0 < C.μ i) (P Q : Finset G) :
    val C.v i Q ≤ val C.v i P ↔ 0 ≤ C.aff P Q (C.t i) := by
  rw [← sub_nonneg, C.val_sub]
  exact ⟨fun h => nonneg_of_mul_nonneg_right h hi, fun h => mul_nonneg hi.le h⟩

lemma interpR (P Q : Finset G) {i j k : A} (hi : 0 < C.μ i) (hj : 0 < C.μ j) (hk : 0 < C.μ k)
    (h1 : C.t i < C.t j) (h2 : C.t j ≤ C.t k)
    (hw : val C.v i Q ≤ val C.v i P) (hs : val C.v k Q < val C.v k P) :
    val C.v j Q < val C.v j P := by
  rw [C.le_iff hi, C.aff_eq] at hw
  rw [C.lt_iff hk, C.aff_eq] at hs
  rw [C.lt_iff hj, C.aff_eq]
  exact aff_strict_right h1 h2 hw hs

lemma interpL (P Q : Finset G) {i j k : A} (hi : 0 < C.μ i) (hj : 0 < C.μ j) (hk : 0 < C.μ k)
    (h1 : C.t i ≤ C.t j) (h2 : C.t j < C.t k)
    (hs : val C.v i Q < val C.v i P) (hw : val C.v k Q ≤ val C.v k P) :
    val C.v j Q < val C.v j P := by
  rw [C.lt_iff hi, C.aff_eq] at hs
  rw [C.le_iff hk, C.aff_eq] at hw
  rw [C.lt_iff hj, C.aff_eq]
  exact aff_strict_left h1 h2 hs hw

lemma interpW (P Q : Finset G) {i j k : A} (hi : 0 < C.μ i) (hj : 0 < C.μ j) (hk : 0 < C.μ k)
    (h1 : C.t i ≤ C.t j) (h2 : C.t j ≤ C.t k)
    (hs : val C.v i Q ≤ val C.v i P) (hw : val C.v k Q ≤ val C.v k P) :
    val C.v j Q ≤ val C.v j P := by
  rw [C.le_iff hi, C.aff_eq] at hs
  rw [C.le_iff hk, C.aff_eq] at hw
  rw [C.le_iff hj, C.aff_eq]
  exact aff_weak h1 h2 hs hw

lemma aff_swap (P Q : Finset G) (τ : ℝ) : C.aff Q P τ = - C.aff P Q τ := by
  unfold aff; ring

lemma obs_eq (D : Finset G) (g : G) (τ : ℝ) :
    lineVal C.a C.b τ D - ((1 - τ) * C.a g + τ * C.b g) = C.aff D {g} τ := by
  unfold aff lineVal; rw [Finset.sum_singleton]

lemma same (P Q : Finset G) {i j : A} (hi : 0 < C.μ i) (hj : 0 < C.μ j)
    (h : C.t i = C.t j) (hs : val C.v i Q < val C.v i P) : val C.v j Q < val C.v j P := by
  rw [C.lt_iff hi, h] at hs
  exact (C.lt_iff hj P Q).mpr hs

/-- The abstract context attached to a maximal allocation on the line. -/
def toO (Y : A → Finset G) (hY : IsPartialAllocation Y) (hE : IsEFX C.v Y)
    (H : Finset G) (hHY : H ⊆ univ.biUnion Y)
    (hHdom : ∀ i, ∀ h ∈ H, ∀ x, x ∉ H → C.v i x ≤ C.v i h)
    (hMax : MaxProp C.v H Y) : OCtx A G where
  t := C.t
  v := C.v
  act := fun i => 0 < C.μ i
  hvn := C.hvn
  act_of_lt := fun _ _ _ h => C.pos_of_lt h
  interpR := fun P Q _ _ _ hi hj hk h1 h2 hw hs => C.interpR P Q hi hj hk h1 h2 hw hs
  interpL := fun P Q _ _ _ hi hj hk h1 h2 hs hw => C.interpL P Q hi hj hk h1 h2 hs hw
  interpW := fun P Q _ _ _ hi hj hk h1 h2 hs hw => C.interpW P Q hi hj hk h1 h2 hs hw
  same := fun P Q _ _ hi hj h hs => C.same P Q hi hj h hs
  Y := Y
  hY := hY
  hE := hE
  H := H
  hHY := hHY
  hHdom := hHdom
  hMax := hMax

/-- The context with `H = ∅` (no goods required to stay allocated). -/
abbrev toO0 (Y : A → Finset G) (hY : IsPartialAllocation Y) (hE : IsEFX C.v Y)
    (hMax : MaxProp C.v ∅ Y) : OCtx A G :=
  C.toO Y hY hE ∅ (Finset.empty_subset _) (fun _ _ h => absurd h (Finset.notMem_empty _)) hMax

/-- The main step on the line: with extreme sources `L` and `R`, every free good is
obstructed by a part of `X_L` and a part of `X_R`. -/
lemma obstructed (Y : A → Finset G) (hY : IsPartialAllocation Y) (hE : IsEFX C.v Y)
    (hMax : MaxProp C.v ∅ Y) {L R : A} (hL : (C.toO0 Y hY hE hMax).IsLeftmost L)
    (hR : (C.toO0 Y hY hE hMax).refl.IsLeftmost R) {g : G}
    (hg : (C.toO0 Y hY hE hMax).Free g) :
    ∃ D ⊆ Y L, ∃ F ⊆ Y R, Obstructs C.a C.b g D F := by
  classical
  set O := C.toO0 Y hY hE hMax with hO
  obtain ⟨KL, KR, x, y, hKL, hgKL, hDLne, hSL, hLg, hKR, hgKR, hDRne, hSR, hRg, hx, hy,
    hxp, hyp, hLx, hyR, hLR⟩ := O.setup hL hR hg
  change KL ⊆ Y L at hKL
  change KR ⊆ Y R at hKR
  change (Y L \ KL).Nonempty at hDLne
  change (Y R \ KR).Nonempty at hDRne
  change val C.v L {g} ≤ val C.v L (Y L \ KL) at hLg
  change val C.v R {g} ≤ val C.v R (Y R \ KR) at hRg
  change 0 < C.μ x at hxp
  change 0 < C.μ y at hyp
  change C.t L < C.t x at hLx
  change C.t y < C.t R at hyR
  change C.t L < C.t R at hLR
  change val C.v x (Y x) < val C.v x (insert g KL) at hx
  change val C.v y (Y y) < val C.v y (insert g KR) at hy
  set DL := Y L \ KL with hDL
  set DR := Y R \ KR with hDR
  have hLneR : L ≠ R := fun h => by rw [h] at hLR; exact lt_irrefl _ hLR
  have hYLR := hY L R hLneR
  -- the two crossing functions
  have hf1L := (C.le_iff hL.1.1 DL {g}).mp hLg
  have hf1x := (C.lt_iff hxp {g} DL).mp (O.champ_ineq hL.1 hKL hgKL hx)
  rw [C.aff_swap] at hf1x
  have hf2R := (C.le_iff hR.1.1 DR {g}).mp hRg
  have hf2y := (C.lt_iff hyp {g} DR).mp (O.champ_ineq hR.1 hKR hgKR hy)
  rw [C.aff_swap] at hf2y
  rw [C.aff_eq] at hf1L hf1x hf2R hf2y
  obtain ⟨hmono1, p, hp1, hp2, hp0⟩ := root_dec hLx hf1L (by linarith)
  obtain ⟨hmono2, q, hq1, hq2, hq0⟩ := root_inc hyR (by linarith) hf2R
  have hfun1 : (fun τ => lineVal C.a C.b τ DL - ((1 - τ) * C.a g + τ * C.b g)) =
      fun τ => C.aff DL {g} τ := funext fun τ => C.obs_eq DL g τ
  have hfun2 : (fun τ => lineVal C.a C.b τ DR - ((1 - τ) * C.a g + τ * C.b g)) =
      fun τ => C.aff DR {g} τ := funext fun τ => C.obs_eq DR g τ
  have hfun1' : (fun τ => C.aff DL {g} τ) = _ := funext fun τ => C.aff_eq DL {g} τ
  have hfun2' : (fun τ => C.aff DR {g} τ) = _ := funext fun τ => C.aff_eq DR {g} τ
  have hpq : p < q := by
    by_contra hpq
    rw [not_lt] at hpq
    -- signs of the crossing functions at the two champions
    have h1y : 0 < C.aff DL {g} (C.t y) := by
      rw [C.aff_eq]; have := hmono1 (show C.t y < p by linarith); simp only at this; linarith
    have h2x : 0 < C.aff DR {g} (C.t x) := by
      rw [C.aff_eq]; have := hmono2 (show q < C.t x by linarith); simp only at this; linarith
    have hyDL := (C.lt_iff hyp DL {g}).mpr h1y
    have hxDR := (C.lt_iff hxp DR {g}).mpr h2x
    have hxZR : val C.v x (insert g KR) ≤ val C.v x (Y x) := by
      by_contra hcon
      rw [not_le] at hcon
      have : val C.v x DR < val C.v x {g} := O.champ_ineq hR.1 hKR hgKR hcon
      linarith
    have hyZL : val C.v y (insert g KL) ≤ val C.v y (Y y) := by
      by_contra hcon
      rw [not_le] at hcon
      have : val C.v y DL < val C.v y {g} := O.champ_ineq hL.1 hKL hgKL hcon
      linarith
    have e1 : ∀ i, val C.v i (insert g KR) = val C.v i KR + val C.v i {g} := O.val_insert hgKR
    have e2 : ∀ i, val C.v i (insert g KL) = val C.v i KL + val C.v i {g} := O.val_insert hgKL
    rw [e1] at hxZR hy
    rw [e2] at hyZL hx
    have hHx : val C.v x KR < val C.v x KL := by linarith
    have hHy : val C.v y KL < val C.v y KR := by linarith
    have hyx : C.t y < C.t x := by linarith
    have hKRDL : Disjoint KR DL := Finset.disjoint_of_subset_left hKR
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hYLR.symm)
    have hKLDR : Disjoint KL DR := Finset.disjoint_of_subset_left hKL
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hYLR)
    have hyenv : val C.v y (Y y) < val C.v y (KR ∪ DL) := by rw [val_union y hKRDL]; linarith
    have hxenv : val C.v x (Y x) < val C.v x (KL ∪ DR) := by rw [val_union x hKLDR]; linarith
    exact O.exchange_false rfl hL hR hLR hKL hKR hxp hyp hyx hHx hHy hyenv hxenv
  refine ⟨DL, Finset.sdiff_subset, DR, Finset.sdiff_subset, ?_, ?_, ?_, hDLne, hDRne,
    p, q, ⟨by linarith [C.ht0 L], by linarith [C.ht1 x]⟩,
    ⟨by linarith [C.ht0 y], by linarith [C.ht1 R]⟩, ?_, ?_, ?_, ?_, hpq⟩
  · exact fun h => hg L (Finset.sdiff_subset h)
  · exact fun h => hg R (Finset.sdiff_subset h)
  · exact Finset.disjoint_of_subset_left Finset.sdiff_subset
      (Finset.disjoint_of_subset_right Finset.sdiff_subset hYLR)
  · rw [hfun1, hfun1']; exact hmono1
  · rw [hfun2, hfun2']; exact hmono2
  · rw [C.obs_eq, C.aff_eq]; exact hp0
  · rw [C.obs_eq, C.aff_eq]; exact hq0



/-- Strong form for a maximal allocation on the line. -/
lemma maximal_obstructed [Nonempty A] (Y : A → Finset G) (hY : IsPartialAllocation Y)
    (hE : IsEFX C.v Y) (hMax : MaxProp C.v ∅ Y) :
    ∃ L R : A, ∀ g, (∀ i, g ∉ Y i) → ∃ D ⊆ Y L, ∃ F ⊆ Y R, Obstructs C.a C.b g D F := by
  classical
  by_cases hfree : ∃ g, ∀ i, g ∉ Y i
  · obtain ⟨g, hg⟩ := hfree
    obtain ⟨L, R, hL, hR⟩ := (C.toO0 Y hY hE hMax).exists_extremes (g := g) hg
    exact ⟨L, R, fun g' hg' => C.obstructed Y hY hE hMax hL hR hg'⟩
  · push Not at hfree
    refine ⟨Classical.arbitrary A, Classical.arbitrary A, fun g hg => ?_⟩
    obtain ⟨k, hk⟩ := hfree g
    exact (hg k hk).elim

end LineData

/-- Choice of a maximal improvement: maximize total utility, then the number of
allocated goods. -/
lemma exists_maximal (v : A → G → ℝ) (H : Finset G) (X : A → Finset G)
    (hX : IsPartialAllocation X) (hXE : IsEFX v X) (hXH : H ⊆ univ.biUnion X) :
    ∃ Y, IsPartialAllocation Y ∧ IsEFX v Y ∧ WeaklyImproves v X Y ∧
      H ⊆ univ.biUnion Y ∧ MaxProp v H Y := by
  classical
  let Cand : Finset (A → Finset G) :=
    univ.filter (fun Y => IsPartialAllocation Y ∧ IsEFX v Y ∧ H ⊆ univ.biUnion Y ∧
      WeaklyImproves v X Y)
  have hX' : X ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hX, hXE, hXH, fun i => le_rfl⟩
  obtain ⟨Y1, hY1, hY1max⟩ := Finset.exists_max_image Cand (fun Y => ∑ i, val v i (Y i)) ⟨X, hX'⟩
  let Cand2 := Cand.filter (fun Y => (∑ i, val v i (Y i)) = ∑ i, val v i (Y1 i))
  have hY1' : Y1 ∈ Cand2 := Finset.mem_filter.mpr ⟨hY1, rfl⟩
  obtain ⟨Y, hY, hYmax⟩ := Finset.exists_max_image Cand2 (fun Y => (univ.biUnion Y).card)
    ⟨Y1, hY1'⟩
  have hYC := (Finset.mem_filter.mp hY).1
  have hYs := (Finset.mem_filter.mp hY).2
  simp only [Cand, Finset.mem_filter, Finset.mem_univ, true_and] at hYC
  obtain ⟨hYp, hYE, hYH, hYW⟩ := hYC
  refine ⟨Y, hYp, hYE, hYW, hYH, fun Y' hY'p hY'E hY'H hY'W => ?_⟩
  have hY'C : Y' ∈ Cand := by
    simp only [Cand, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hY'p, hY'E, hY'H, fun i => (hYW i).trans (hY'W i)⟩
  have h1 := hY1max Y' hY'C
  refine ⟨by rw [hYs]; exact h1, fun heq => hYmax Y' (Finset.mem_filter.mpr ⟨hY'C, ?_⟩)⟩
  rw [heq, hYs]

/-! ## Main theorems -/

/-- **Strong form** (README, "The result"). For arbitrary data on the line, every
partial EFX allocation can be weakly improved to a partial EFX allocation in which every
unallocated good is obstructed, with the two obstructing sets taken from the bundles of
two fixed agents `L` and `R` (the extreme sources). Rows are `v i = μ i • v_{t i}` with
`μ i ≥ 0` (zero rows allowed) and `t i ∈ [0,1]`. -/
theorem exists_weaklyImproving_efx_missing_obstructed [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsEFX v Y ∧ WeaklyImproves v X Y ∧
      ∃ L R : A, ∀ g : G, (∀ i, g ∉ Y i) →
        ∃ D ⊆ Y L, ∃ F ⊆ Y R, Obstructs a b g D F := by
  obtain ⟨Y, hYp, hYE, hYW, -, hMax⟩ := exists_maximal v ∅ X hX hXE (Finset.empty_subset _)
  let C : LineData A G :=
    { a := a, b := b, μ := μ, t := t, v := v, ha := ha, hb := hb, hμ := hμ,
      ht0 := fun i => (ht i).1, ht1 := fun i => (ht i).2, hv := hv }
  exact ⟨Y, hYp, hYE, hYW, C.maximal_obstructed Y hYp hYE hMax⟩

/-- **Main theorem** (README, "The result"). If no good has an obstruction, every partial
EFX allocation has a complete EFX allocation weakly improving every agent's utility. -/
theorem exists_complete_efx_weaklyImproving_of_no_obstruction [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (hno : ∀ (g : G) (D F : Finset G), ¬ Obstructs a b g D F)
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  obtain ⟨Y, hYp, hYE, hYW, L, R, hob⟩ :=
    exists_weaklyImproving_efx_missing_obstructed a b ha hb μ t hμ ht v hv X hX hXE
  refine ⟨Y, hYp, fun g => ?_, hYE, hYW⟩
  by_contra hg
  push Not at hg
  obtain ⟨D, _, F, _, hDF⟩ := hob g hg
  exact hno g D F hDF


/-! ## Corollaries on the line -/

/-- Opposite endpoint signs of the two crossings (README, "Two rays"). -/
def OppCross (a b : G → ℝ) (g : G) (D F : Finset G) : Prop :=
  a g ≤ (∑ x ∈ D, a x) ∧ (∑ x ∈ D, b x) < b g ∧ (∑ x ∈ F, a x) < a g ∧ b g ≤ (∑ x ∈ F, b x)

lemma Obstructs.oppCross {a b : G → ℝ} {g : G} {D F : Finset G} (h : Obstructs a b g D F) :
    OppCross a b g D F := by
  obtain ⟨_, _, _, _, _, p, q, ⟨hp0, hp1⟩, ⟨hq0, hq1⟩, h1, h2, hp, hq, hpq⟩ := h
  have e : ∀ (S : Finset G) (τ : ℝ),
      lineVal a b τ S - ((1 - τ) * a g + τ * b g) =
        ((∑ x ∈ S, a x) - a g) + τ * (((∑ x ∈ S, b x) - b g) - ((∑ x ∈ S, a x) - a g)) :=
    fun S τ => by rw [lineVal_eq]; ring
  have a1 := h1.antitone hp0
  have a2 := h1 (show p < 1 by linarith)
  have a3 := h2 (show 0 < q by linarith)
  have a4 := h2.monotone hq1
  simp only [e] at a1 a2 a3 a4 hp hq
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The half-plane condition rules out opposite crossings: if all columns `h` in `S`
satisfy `det((a g, b g), (a h, b h)) = e * c` with `c ≥ 0` for a common `e`, then no
pair of nonempty subsets of `S` has opposite crossings against `g`. -/
lemma not_oppCross_of_halfplane {a b : G → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    {g : G} {S : Finset G} (e : ℝ)
    (hS : ∀ h ∈ S, ∃ c, 0 ≤ c ∧ a g * b h - b g * a h = e * c)
    {D F : Finset G} (hD : D ⊆ S) (hF : F ⊆ S) : ¬ OppCross a b g D F := by
  classical
  rintro ⟨h1, h2, h3, h4⟩
  have hAF : 0 ≤ ∑ x ∈ F, a x := Finset.sum_nonneg (fun x _ => ha x)
  have hBD : 0 ≤ ∑ x ∈ D, b x := Finset.sum_nonneg (fun x _ => hb x)
  have hα : 0 < a g := by linarith
  have hβ : 0 < b g := by linarith
  choose! c hc0 hc using hS
  have hdet : ∀ T ⊆ S, a g * (∑ x ∈ T, b x) - b g * (∑ x ∈ T, a x) = e * ∑ x ∈ T, c x := by
    intro T hT
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun x hx => hc x (hT hx))
  have dD := hdet D hD
  have dF := hdet F hF
  have cD : 0 ≤ ∑ x ∈ D, c x := Finset.sum_nonneg (fun x hx => hc0 x (hD hx))
  have cF : 0 ≤ ∑ x ∈ F, c x := Finset.sum_nonneg (fun x hx => hc0 x (hF hx))
  have nD : a g * (∑ x ∈ D, b x) - b g * (∑ x ∈ D, a x) < 0 := by nlinarith
  have pF : 0 < a g * (∑ x ∈ F, b x) - b g * (∑ x ∈ F, a x) := by nlinarith
  have : 0 ≤ (e * ∑ x ∈ D, c x) * (e * ∑ x ∈ F, c x) := by
    have : (e * ∑ x ∈ D, c x) * (e * ∑ x ∈ F, c x) = e ^ 2 * ((∑ x ∈ D, c x) * ∑ x ∈ F, c x) := by
      ring
    rw [this]; exact mul_nonneg (sq_nonneg e) (mul_nonneg cD cF)
  rw [← dD, ← dF] at this
  nlinarith

/-- Two rays: every column `(a x, b x)`, `x ∈ S`, is zero or a positive multiple of `u`
or of `w`. Then each good of `S` satisfies the half-plane condition against `S`. -/
lemma halfplane_of_two_rays {a b : G → ℝ} (u w : ℝ × ℝ) (S : Finset G)
    (h2 : ∀ x ∈ S, (a x = 0 ∧ b x = 0) ∨ (∃ l, 0 < l ∧ a x = l * u.1 ∧ b x = l * u.2) ∨
      (∃ l, 0 < l ∧ a x = l * w.1 ∧ b x = l * w.2)) {g : G} (hg : g ∈ S) :
    ∃ e : ℝ, ∀ h ∈ S, ∃ c, 0 ≤ c ∧ a g * b h - b g * a h = e * c := by
  rcases h2 g hg with ⟨hg1, hg2⟩ | ⟨l, hl, hg1, hg2⟩ | ⟨l, hl, hg1, hg2⟩
  · exact ⟨0, fun h _ => ⟨0, le_rfl, by rw [hg1, hg2]; ring⟩⟩
  · refine ⟨l * (u.1 * w.2 - u.2 * w.1), fun h hh => ?_⟩
    rcases h2 h hh with ⟨h1, h2'⟩ | ⟨m, hm, h1, h2'⟩ | ⟨m, hm, h1, h2'⟩
    · exact ⟨0, le_rfl, by rw [h1, h2']; ring⟩
    · exact ⟨0, le_rfl, by rw [h1, h2', hg1, hg2]; ring⟩
    · exact ⟨m, hm.le, by rw [h1, h2', hg1, hg2]; ring⟩
  · refine ⟨l * (w.1 * u.2 - w.2 * u.1), fun h hh => ?_⟩
    rcases h2 h hh with ⟨h1, h2'⟩ | ⟨m, hm, h1, h2'⟩ | ⟨m, hm, h1, h2'⟩
    · exact ⟨0, le_rfl, by rw [h1, h2']; ring⟩
    · exact ⟨m, hm.le, by rw [h1, h2', hg1, hg2]; ring⟩
    · exact ⟨0, le_rfl, by rw [h1, h2', hg1, hg2]; ring⟩

/-- **Two-ray corollary** (README). If every column `(a x, b x)` of the normalized
endpoint rows is zero or a positive multiple of one of two fixed vectors, every partial
EFX allocation has a complete EFX allocation weakly improving every agent's utility. -/
theorem twoRays_exists_complete_efx_weaklyImproving [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (u w : ℝ × ℝ)
    (h2 : ∀ x : G, (a x = 0 ∧ b x = 0) ∨ (∃ l, 0 < l ∧ a x = l * u.1 ∧ b x = l * u.2) ∨
      (∃ l, 0 < l ∧ a x = l * w.1 ∧ b x = l * w.2))
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  refine exists_complete_efx_weaklyImproving_of_no_obstruction a b ha hb μ t hμ ht v hv
    (fun g D F hob => ?_) X hX hXE
  obtain ⟨e, he⟩ := halfplane_of_two_rays u w Finset.univ (fun x _ => h2 x) (Finset.mem_univ g)
  exact not_oppCross_of_halfplane ha hb e he (Finset.subset_univ D) (Finset.subset_univ F)
    hob.oppCross

/-- **Lower convex boundary corollary** (README). If every good minimizes `v_s` among
all individual goods for some parameter `s ∈ [0,1]`, every partial EFX allocation has a
complete EFX allocation weakly improving every agent's utility. -/
theorem lowerBoundary_exists_complete_efx_weaklyImproving [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (hlow : ∀ g : G, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ h : G,
      (1 - s) * a g + s * b g ≤ (1 - s) * a h + s * b h)
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  refine exists_complete_efx_weaklyImproving_of_no_obstruction a b ha hb μ t hμ ht v hv
    (fun g D F hob => ?_) X hX hXE
  obtain ⟨_, _, _, ⟨d, hd⟩, ⟨f, hf⟩, p, q, _, _, h1, h2, hp, hq, hpq⟩ := hob
  obtain ⟨s, ⟨hs0, hs1⟩, hmin⟩ := hlow g
  -- a nonempty bundle is worth at least `v_s(g)` at the minimizing parameter
  have hbig : ∀ (S : Finset G) (z : G), z ∈ S →
      (1 - s) * a g + s * b g ≤ lineVal a b s S := by
    intro S z hz
    refine (hmin z).trans (Finset.single_le_sum (f := fun x => (1 - s) * a x + s * b x)
      (fun x _ => ?_) hz)
    have := ha x; have := hb x
    nlinarith
  rcases lt_or_ge p s with hps | hps
  · have := h1 hps
    simp only at this
    linarith [hbig D d hd]
  · have := h2 (show s < q by linarith)
    simp only at this
    linarith [hbig F f hf]

/-! ## Keeping earlier goods assigned (`LAYERS.md`) -/

/-- On the line, if every good outside `H` is weakly worse than every good of `H` for
every agent and the endpoint columns `(a x, b x)` outside `H` lie on two rays, a maximal allocation keeping `H`
allocated leaves no good free. -/
lemma LineData.layer_free_false [Nonempty A] (C : LineData A G) (Y : A → Finset G)
    (hY : IsPartialAllocation Y) (hE : IsEFX C.v Y) (H : Finset G)
    (hHY : H ⊆ univ.biUnion Y) (hHdom : ∀ i, ∀ h ∈ H, ∀ x, x ∉ H → C.v i x ≤ C.v i h)
    (hMax : MaxProp C.v H Y) (u w : ℝ × ℝ)
    (h2 : ∀ x, x ∉ H → (C.a x = 0 ∧ C.b x = 0) ∨
      (∃ l, 0 < l ∧ C.a x = l * u.1 ∧ C.b x = l * u.2) ∨
      (∃ l, 0 < l ∧ C.a x = l * w.1 ∧ C.b x = l * w.2))
    (g : G) (hg : ∀ i, g ∉ Y i) : False := by
  classical
  set O := C.toO Y hY hE H hHY hHdom hMax with hO
  obtain ⟨L, R, hL, hR⟩ := O.exists_extremes (g := g) hg
  obtain ⟨KL, KR, x, y, hKL, hgKL, hDLne, hSL, hLg, hKR, hgKR, hDRne, hSR, hRg, hx, hy,
    hxp, hyp, hLx, hyR, hLR⟩ := O.setup hL hR hg
  have hchx : val C.v x (Y L \ KL) < val C.v x {g} := O.champ_ineq hL.1 hKL hgKL hx
  have hchy : val C.v y (Y R \ KR) < val C.v y {g} := O.champ_ineq hR.1 hKR hgKR hy
  have hDLH : ∀ z ∈ Y L \ KL, z ∉ H := O.disjH hg hchx
  have hDRH : ∀ z ∈ Y R \ KR, z ∉ H := O.disjH hg hchy
  have hgH : g ∉ H := fun h' => by
    have := hHY h'
    rw [Finset.mem_biUnion] at this
    obtain ⟨k, _, hk⟩ := this
    exact hg k hk
  change 0 < C.μ x at hxp
  change 0 < C.μ y at hyp
  change C.t L < C.t x at hLx
  change C.t y < C.t R at hyR
  change val C.v L {g} ≤ val C.v L (Y L \ KL) at hLg
  change val C.v R {g} ≤ val C.v R (Y R \ KR) at hRg
  have hf1L := (C.le_iff hL.1.1 _ _).mp hLg
  have hf1x := (C.lt_iff hxp _ _).mp hchx
  have hf2R := (C.le_iff hR.1.1 _ _).mp hRg
  have hf2y := (C.lt_iff hyp _ _).mp hchy
  rw [C.aff_swap] at hf1x hf2y
  rw [C.aff_eq] at hf1L hf1x hf2R hf2y
  simp only [Finset.sum_singleton] at hf1L hf1x hf2R hf2y
  have t0L := C.ht0 L; have t1x := C.ht1 x; have t0y := C.ht0 y; have t1R := C.ht1 R
  set αD := (∑ z ∈ Y L \ KL, C.a z) - C.a g
  set δD := ((∑ z ∈ Y L \ KL, C.b z) - ∑ z ∈ Y L \ KL, C.a z) - (C.b g - C.a g)
  set αF := (∑ z ∈ Y R \ KR, C.a z) - C.a g
  set δF := ((∑ z ∈ Y R \ KR, C.b z) - ∑ z ∈ Y R \ KR, C.a z) - (C.b g - C.a g)
  have hδD : δD < 0 := by nlinarith
  have hδF : 0 < δF := by nlinarith
  have hopp : OppCross C.a C.b g (Y L \ KL) (Y R \ KR) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · nlinarith
    · nlinarith
    · nlinarith
    · nlinarith
  let S : Finset G := univ.filter (fun z => z ∉ H)
  have hS : ∀ z ∈ S, (C.a z = 0 ∧ C.b z = 0) ∨
      (∃ l, 0 < l ∧ C.a z = l * u.1 ∧ C.b z = l * u.2) ∨
      (∃ l, 0 < l ∧ C.a z = l * w.1 ∧ C.b z = l * w.2) := fun z hz =>
    h2 z (Finset.mem_filter.mp hz).2
  obtain ⟨e, he⟩ := halfplane_of_two_rays u w S hS (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgH⟩)
  exact not_oppCross_of_halfplane C.ha C.hb e he
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDLH z hz⟩)
    (fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDRH z hz⟩) hopp

/-- **Keeping earlier goods assigned** (`LAYERS.md`, first theorem, on the normalized
line). Let `H` be a set of goods all allocated by a partial EFX allocation `X`. Suppose
every agent values each good of `H` at least as much as each good outside `H`, and the
columns `(a x, b x)` of the goods outside `H` are zero or positive multiples of one of two
vectors. Then there is a complete EFX allocation weakly improving every agent's utility. -/
theorem layer_exists_complete_efx_weaklyImproving [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (H : Finset G) (hdom : ∀ i, ∀ h ∈ H, ∀ x, x ∉ H → v i x ≤ v i h)
    (u w : ℝ × ℝ)
    (h2 : ∀ x, x ∉ H → (a x = 0 ∧ b x = 0) ∨ (∃ l, 0 < l ∧ a x = l * u.1 ∧ b x = l * u.2) ∨
      (∃ l, 0 < l ∧ a x = l * w.1 ∧ b x = l * w.2))
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X)
    (hXH : ∀ h ∈ H, ∃ i, h ∈ X i) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  have hXH' : H ⊆ univ.biUnion X := fun h hh => by
    obtain ⟨i, hi⟩ := hXH h hh
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hi⟩
  obtain ⟨Y, hYp, hYE, hYW, hYH, hMax⟩ := exists_maximal v H X hX hXE hXH'
  let C : LineData A G :=
    { a := a, b := b, μ := μ, t := t, v := v, ha := ha, hb := hb, hμ := hμ,
      ht0 := fun i => (ht i).1, ht1 := fun i => (ht i).2, hv := hv }
  refine ⟨Y, hYp, fun g => ?_, hYE, hYW⟩
  by_contra hg
  push Not at hg
  exact C.layer_free_false Y hYp hYE H hYH hdom hMax u w h2 g hg

/-! ### Several groups of goods (`LAYERS.md`, induction) -/

section Transport

variable (P : G → Prop) [DecidablePred P]

/-- Valuations restricted to the goods satisfying `P`. -/
def resV (v : A → G → ℝ) : A → {x // P x} → ℝ := fun i x => v i x.1

/-- Lift an allocation of the goods satisfying `P` to all goods. -/
def liftA (Y' : A → Finset {x // P x}) : A → Finset G :=
  fun i => (Y' i).map (Function.Embedding.subtype P)

lemma val_lift (v : A → G → ℝ) (i : A) (S : Finset {x // P x}) :
    val v i (S.map (Function.Embedding.subtype P)) = val (resV P v) i S := by
  unfold val resV; rw [Finset.sum_map]; rfl

lemma liftA_partial {Y' : A → Finset {x // P x}} (h : IsPartialAllocation Y') :
    IsPartialAllocation (liftA P Y') := fun i j hij => by
  unfold liftA; rw [Finset.disjoint_map]; exact h i j hij

lemma liftA_efx_iff (v : A → G → ℝ) (Y' : A → Finset {x // P x}) :
    IsEFX v (liftA P Y') ↔ IsEFX (resV P v) Y' := by
  constructor
  · intro h i j h' hh'
    have := h i j h'.1 (Finset.mem_map_of_mem _ hh')
    unfold liftA at this
    rw [show (Y' j).map (Function.Embedding.subtype P) \ {h'.1} =
        ((Y' j) \ {h'}).map (Function.Embedding.subtype P) by
      rw [Finset.map_sdiff, Finset.map_singleton]; rfl] at this
    rwa [val_lift, val_lift] at this
  · intro h i j x hx
    unfold liftA at hx ⊢
    rw [Finset.mem_map] at hx
    obtain ⟨x', hx', rfl⟩ := hx
    rw [show (Y' j).map (Function.Embedding.subtype P) \ {(Function.Embedding.subtype P) x'} =
        ((Y' j) \ {x'}).map (Function.Embedding.subtype P) by
      rw [Finset.map_sdiff, Finset.map_singleton], val_lift, val_lift]
    exact h i j x' hx'

lemma mem_liftA {Y' : A → Finset {x // P x}} {i : A} {x : G} :
    x ∈ liftA P Y' i ↔ ∃ h : P x, (⟨x, h⟩ : {x // P x}) ∈ Y' i := by
  unfold liftA
  rw [Finset.mem_map]
  constructor
  · rintro ⟨x', hx', rfl⟩; exact ⟨x'.2, hx'⟩
  · rintro ⟨h, hx⟩; exact ⟨⟨x, h⟩, hx, rfl⟩

end Transport

/-- One induction step: from an EFX allocation of exactly the goods of level `< m`,
obtain one of exactly the goods of level `≤ m`. -/
lemma layer_step [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (lev : G → ℕ) (hdom : ∀ i x y, lev x < lev y → v i y ≤ v i x) (m : ℕ) (u w : ℝ × ℝ)
    (h2 : ∀ x, lev x = m → (a x = 0 ∧ b x = 0) ∨
      (∃ l, 0 < l ∧ a x = l * u.1 ∧ b x = l * u.2) ∨
      (∃ l, 0 < l ∧ a x = l * w.1 ∧ b x = l * w.2))
    (Y : A → Finset G) (hY : IsPartialAllocation Y) (hYE : IsEFX v Y)
    (hYal : ∀ x, (∃ i, x ∈ Y i) ↔ lev x < m) :
    ∃ Z : A → Finset G, IsPartialAllocation Z ∧ IsEFX v Z ∧
      ∀ x, (∃ i, x ∈ Z i) ↔ lev x ≤ m := by
  classical
  let P : G → Prop := fun x => lev x ≤ m
  have hYP : ∀ i, ∀ x ∈ Y i, P x := fun i x hx => ((hYal x).mp ⟨i, hx⟩).le
  let X' : A → Finset {x // P x} := fun i => (Y i).subtype P
  have hlift : liftA P X' = Y := funext fun i => Finset.subtype_map_of_mem (hYP i)
  have hX' : IsPartialAllocation X' := fun i j hij => by
    have := hY i j hij
    rw [← hlift] at this
    exact (Finset.disjoint_map _).mp this
  have hX'E : IsEFX (resV P v) X' := by
    rw [← liftA_efx_iff, hlift]; exact hYE
  let H' : Finset {x // P x} := univ.filter (fun x => lev x.1 < m)
  obtain ⟨Z', hZ'p, hZ'c, hZ'E, -⟩ := layer_exists_complete_efx_weaklyImproving
    (fun x => a x.1) (fun x => b x.1) (fun x => ha x.1) (fun x => hb x.1) μ t hμ ht
    (resV P v) (fun i x => by simp only [resV]; exact hv i x.1) H'
    (fun i h hh x hx => by
      simp only [H', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hh hx
      exact hdom i h.1 x.1 (by have := x.2; simp only [P] at this; omega))
    u w
    (fun x hx => by
      simp only [H', Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hx
      exact h2 x.1 (by have := x.2; simp only [P] at this; omega))
    X' hX' hX'E
    (fun h hh => by
      simp only [H', Finset.mem_filter, Finset.mem_univ, true_and] at hh
      obtain ⟨i, hi⟩ := (hYal h.1).mpr hh
      exact ⟨i, by simp only [X', Finset.mem_subtype]; exact hi⟩)
  refine ⟨liftA P Z', liftA_partial P hZ'p, (liftA_efx_iff P v Z').mpr hZ'E, fun x => ?_⟩
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hP, _⟩ := (mem_liftA P).mp hi
    exact hP
  · intro hx
    obtain ⟨i, hi⟩ := hZ'c ⟨x, hx⟩
    exact ⟨i, (mem_liftA P).mpr ⟨hx, hi⟩⟩

/-- Induction over the levels. -/
lemma layers_upto [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (lev : G → ℕ) (hdom : ∀ i x y, lev x < lev y → v i y ≤ v i x) (u w : ℕ → ℝ × ℝ)
    (m0 : ℕ) (h2 : ∀ x, m0 ≤ lev x → (a x = 0 ∧ b x = 0) ∨
      (∃ l, 0 < l ∧ a x = l * (u (lev x)).1 ∧ b x = l * (u (lev x)).2) ∨
      (∃ l, 0 < l ∧ a x = l * (w (lev x)).1 ∧ b x = l * (w (lev x)).2))
    (h0 : ∃ X : A → Finset G, IsPartialAllocation X ∧ IsEFX v X ∧
      ∀ x, (∃ i, x ∈ X i) ↔ lev x < m0) :
    ∀ n, ∃ Z : A → Finset G, IsPartialAllocation Z ∧ IsEFX v Z ∧
      ∀ x, (∃ i, x ∈ Z i) ↔ lev x < m0 + n := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    obtain ⟨Z, hZ, hZE, hZal⟩ := ih
    obtain ⟨Z', hZ', hZ'E, hZ'al⟩ := layer_step a b ha hb μ t hμ ht v hv lev hdom (m0 + n)
      (u (m0 + n)) (w (m0 + n)) (fun x hx => by
        have := h2 x (by omega); rw [hx] at this; exact this) Z hZ hZE hZal
    exact ⟨Z', hZ', hZ'E, fun x => by rw [hZ'al]; omega⟩

/-- **Several groups** (`LAYERS.md`, induction), general form. Goods carry levels in a
common weak order of value (`lev x < lev y` implies every agent values `x` at least as
much as `y`). If the goods of level `< m0` admit an EFX allocation allocating exactly
them, and for every level `≥ m0` the endpoint columns `(a x, b x)` of that level lie on two rays (depending on
the level), then a complete EFX allocation exists. -/
theorem layers_exists_complete_efx_of_base [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (lev : G → ℕ) (hdom : ∀ i x y, lev x < lev y → v i y ≤ v i x) (u w : ℕ → ℝ × ℝ)
    (m0 : ℕ) (h2 : ∀ x, m0 ≤ lev x → (a x = 0 ∧ b x = 0) ∨
      (∃ l, 0 < l ∧ a x = l * (u (lev x)).1 ∧ b x = l * (u (lev x)).2) ∨
      (∃ l, 0 < l ∧ a x = l * (w (lev x)).1 ∧ b x = l * (w (lev x)).2))
    (h0 : ∃ X : A → Finset G, IsPartialAllocation X ∧ IsEFX v X ∧
      ∀ x, (∃ i, x ∈ X i) ↔ lev x < m0) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y := by
  obtain ⟨Z, hZ, hZE, hZal⟩ := layers_upto a b ha hb μ t hμ ht v hv lev hdom u w m0 h2 h0
    (univ.sup lev + 1)
  refine ⟨Z, hZ, fun x => (hZal x).mpr ?_, hZE⟩
  have := Finset.le_sup (f := lev) (Finset.mem_univ x)
  omega

/-- **Several groups** (`LAYERS.md`, induction): if every level's endpoint columns `(a x, b x)` lie on two rays
(depending on the level) and the levels are in a common weak order of value, a complete
EFX allocation exists. -/
theorem layers_exists_complete_efx [Nonempty A]
    (a b : G → ℝ) (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (μ t : A → ℝ) (hμ : ∀ i, 0 ≤ μ i) (ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1)
    (v : A → G → ℝ) (hv : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x))
    (lev : G → ℕ) (hdom : ∀ i x y, lev x < lev y → v i y ≤ v i x) (u w : ℕ → ℝ × ℝ)
    (h2 : ∀ x, (a x = 0 ∧ b x = 0) ∨
      (∃ l, 0 < l ∧ a x = l * (u (lev x)).1 ∧ b x = l * (u (lev x)).2) ∨
      (∃ l, 0 < l ∧ a x = l * (w (lev x)).1 ∧ b x = l * (w (lev x)).2)) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y :=
  layers_exists_complete_efx_of_base a b ha hb μ t hμ ht v hv lev hdom u w 0
    (fun x _ => h2 x)
    ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _,
      fun i j h hh => absurd hh (Finset.notMem_empty _), fun x => by simp⟩

/-! ### Three types of goods, dominant compound type (`LAYERS.md`) -/

/-- A balanced allocation of a set of goods: every good of `S` and nothing else is
allocated, and bundle sizes differ by at most one. -/
lemma exists_balanced [Nonempty A] (S : Finset G) :
    ∃ X : A → Finset G, IsPartialAllocation X ∧ (∀ x, (∃ i, x ∈ X i) ↔ x ∈ S) ∧
      ∀ i j, (X j).card ≤ (X i).card + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _, fun x => by simp,
      fun _ _ => by simp⟩
  | insert x S hxS ih =>
    obtain ⟨X, hX, hal, hbal⟩ := ih
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image univ (fun i => (X i).card) univ_nonempty
    have hxX : ∀ k, x ∉ X k := fun k hk => hxS ((hal x).mp ⟨k, hk⟩)
    refine ⟨Function.update X i0 (insert x (X i0)), ?_, ?_, ?_⟩
    · intro k k' hne
      by_cases hk : k = i0
      · subst hk
        rw [Function.update_self, Function.update_of_ne (Ne.symm hne),
          Finset.disjoint_insert_left]
        exact ⟨hxX k', hX _ _ hne⟩
      · by_cases hk' : k' = i0
        · subst hk'
          rw [Function.update_self, Function.update_of_ne hk, Finset.disjoint_insert_right]
          exact ⟨hxX k, hX _ _ hne⟩
        · rw [Function.update_of_ne hk, Function.update_of_ne hk']
          exact hX _ _ hne
    · intro z
      constructor
      · rintro ⟨k, hk⟩
        by_cases hki : k = i0
        · subst hki
          rw [Function.update_self, Finset.mem_insert] at hk
          rcases hk with rfl | hk
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem ((hal z).mp ⟨k, hk⟩)
        · rw [Function.update_of_ne hki] at hk
          exact Finset.mem_insert_of_mem ((hal z).mp ⟨k, hk⟩)
      · intro hz
        rw [Finset.mem_insert] at hz
        rcases hz with rfl | hz
        · exact ⟨i0, by rw [Function.update_self]; exact Finset.mem_insert_self _ _⟩
        · obtain ⟨k, hk⟩ := (hal z).mpr hz
          by_cases hki : k = i0
          · subst hki
            exact ⟨k, by rw [Function.update_self]; exact Finset.mem_insert_of_mem hk⟩
          · exact ⟨k, by rw [Function.update_of_ne hki]; exact hk⟩
    · intro i j
      have card_upd : ∀ k, (Function.update X i0 (insert x (X i0)) k).card =
          if k = i0 then (X i0).card + 1 else (X k).card := by
        intro k
        by_cases hk : k = i0
        · subst hk; rw [Function.update_self, Finset.card_insert_of_notMem (hxX k)]; simp
        · rw [Function.update_of_ne hk]; simp [hk]
      rw [card_upd, card_upd]
      have := hi0 i (Finset.mem_univ _)
      have := hi0 j (Finset.mem_univ _)
      have := hbal i j
      have := hbal i0 j
      have := hbal i i0
      split_ifs <;> omega

/-- The three types of goods of Davidiuk et al., Open Question 1. -/
inductive GType
  | A
  | B
  | C
  deriving DecidableEq

/-- **Three types, dominant compound type** (`LAYERS.md`, first criterion). Goods have
types `A`, `B`, `C`; agent `i` values a good of type `A` at `α i ≥ 0`, of type `B` at
`β i ≥ 0`, and of type `C` at `p α i + q β i` with `p, q > 0`. If the compound type
weakly dominates both primitive types at every agent, a complete EFX allocation
exists. -/
theorem threeTypes_dominant_exists_complete_efx [Nonempty A]
    (ty : G → GType) (α β : A → ℝ) (hα : ∀ i, 0 ≤ α i) (hβ : ∀ i, 0 ≤ β i)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (v : A → G → ℝ)
    (hv : ∀ i x, v i x = match ty x with
      | GType.A => α i
      | GType.B => β i
      | GType.C => p * α i + q * β i)
    (hdomA : ∀ i, α i ≤ p * α i + q * β i) (hdomB : ∀ i, β i ≤ p * α i + q * β i) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y := by
  classical
  -- the normalized line: `μ = α + β`, `t = β / (α + β)`
  let μ : A → ℝ := fun i => α i + β i
  let t : A → ℝ := fun i => if α i + β i = 0 then 0 else β i / (α i + β i)
  let a : G → ℝ := fun x => match ty x with
    | GType.A => 1
    | GType.B => 0
    | GType.C => p
  let b : G → ℝ := fun x => match ty x with
    | GType.A => 0
    | GType.B => 1
    | GType.C => q
  have ha : ∀ x, 0 ≤ a x := fun x => by
    simp only [a]; split <;> linarith
  have hb : ∀ x, 0 ≤ b x := fun x => by
    simp only [b]; split <;> linarith
  have ht : ∀ i, t i ∈ Set.Icc (0 : ℝ) 1 := fun i => by
    simp only [t]
    split_ifs with h
    · exact ⟨le_rfl, zero_le_one⟩
    · have hpos : 0 < α i + β i := lt_of_le_of_ne (by linarith [hα i, hβ i]) (Ne.symm h)
      exact ⟨div_nonneg (hβ i) hpos.le, (div_le_one hpos).mpr (by linarith [hα i])⟩
  have hv' : ∀ i x, v i x = μ i * ((1 - t i) * a x + t i * b x) := fun i x => by
    rw [hv]
    simp only [μ, t, a, b]
    split_ifs with h
    · have h1 : α i = 0 := by linarith [hα i, hβ i]
      have h2 : β i = 0 := by linarith [hα i, hβ i]
      rw [h1, h2]
      cases ty x <;> simp
    · have e : (1 - β i / (α i + β i)) = α i / (α i + β i) := by
        field_simp
        ring
      rw [e]
      cases ty x <;> simp only <;> field_simp <;> ring
  let lev : G → ℕ := fun x => match ty x with
    | GType.C => 0
    | _ => 1
  have hdom : ∀ i x y, lev x < lev y → v i y ≤ v i x := by
    intro i x y hxy
    simp only [lev] at hxy
    rw [hv, hv]
    cases hx : ty x <;> cases hy : ty y <;> simp only [hx, hy] at hxy ⊢ <;>
      first | omega | exact hdomA i | exact hdomB i
  obtain ⟨X, hX, hXal, hXbal⟩ := exists_balanced (A := A) (univ.filter (fun x => ty x = GType.C))
  refine layers_exists_complete_efx_of_base a b ha hb μ t (fun i => by
      simp only [μ]; linarith [hα i, hβ i]) ht v hv' lev hdom
    (fun _ => ((1 : ℝ), (0 : ℝ))) (fun _ => ((0 : ℝ), (1 : ℝ))) 1 (fun x hx => ?_)
    ⟨X, hX, ?_, fun x => ?_⟩
  · right
    simp only [lev] at hx
    cases h : ty x <;> simp only [h] at hx
    · left; exact ⟨1, one_pos, by simp [a, h], by simp [b, h]⟩
    · right; exact ⟨1, one_pos, by simp [a, h], by simp [b, h]⟩
    · omega
  · -- EFX of the balanced distribution of the compound goods
    have hC : ∀ j, ∀ z ∈ X j, ty z = GType.C := fun j z hz => by
      have := (hXal z).mp ⟨j, hz⟩
      simpa using this
    have hval : ∀ i j (S : Finset G), S ⊆ X j →
        val v i S = S.card * (p * α i + q * β i) := by
      intro i j S hS
      unfold val
      rw [Finset.sum_congr rfl (g := fun _ => p * α i + q * β i), Finset.sum_const,
        nsmul_eq_mul]
      intro z hz
      rw [hv, hC j z (hS hz)]
    intro i j h hh
    rw [hval i j _ Finset.sdiff_subset, hval i i _ (subset_refl _),
      Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hh]
    have hc : 0 ≤ p * α i + q * β i := by nlinarith [hα i, hβ i]
    have hcard := hXbal i j
    have hpos : 0 < (X j).card := Finset.card_pos.mpr ⟨h, hh⟩
    apply mul_le_mul_of_nonneg_right _ hc
    rw [Nat.cast_sub (by omega)]
    have : ((X j).card : ℝ) ≤ (X i).card + 1 := by exact_mod_cast hcard
    simp only [Nat.cast_one]
    linarith
  · rw [hXal]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lev]
    cases ty x <;> simp

/-! ## Ordered preferences (`ORDER.md`) -/

/-- The interpolation rule of `ORDER.md` for a family of additive valuations `V`
placed at keys `κ` (a linear order when `κ` is injective): for disjoint bundles `P, Q`
and members `i, j, k` with `j` strictly between `i` and `k`, if `i` and `k` weakly
prefer `P` to `Q` then so does `j`, strictly if one of `i, k` does. -/
def BundleInterp {ι : Type*} (V : ι → G → ℝ) (κ : ι → ℝ) : Prop :=
  ∀ P Q : Finset G, Disjoint P Q → ∀ i j k : ι, κ i < κ j → κ j < κ k →
    (∑ x ∈ Q, V i x) ≤ (∑ x ∈ P, V i x) → (∑ x ∈ Q, V k x) ≤ (∑ x ∈ P, V k x) →
      (∑ x ∈ Q, V j x) ≤ (∑ x ∈ P, V j x) ∧
      ((∑ x ∈ Q, V i x) < (∑ x ∈ P, V i x) ∨ (∑ x ∈ Q, V k x) < (∑ x ∈ P, V k x) →
        (∑ x ∈ Q, V j x) < (∑ x ∈ P, V j x))

lemma sum_cancel (f : G → ℝ) (P Q : Finset G) :
    (∑ x ∈ P, f x) - (∑ x ∈ Q, f x) = (∑ x ∈ P \ Q, f x) - (∑ x ∈ Q \ P, f x) := by
  have h1 := Finset.sum_inter_add_sum_sdiff P Q f
  have h2 := Finset.sum_inter_add_sum_sdiff Q P f
  rw [Finset.inter_comm] at h2
  linarith

/-- Testing disjoint bundles suffices, by cancellation. -/
lemma BundleInterp.all {ι : Type*} {V : ι → G → ℝ} {κ : ι → ℝ} (h : BundleInterp V κ)
    (P Q : Finset G) (i j k : ι) (h1 : κ i < κ j) (h2 : κ j < κ k)
    (hi : (∑ x ∈ Q, V i x) ≤ (∑ x ∈ P, V i x)) (hk : (∑ x ∈ Q, V k x) ≤ (∑ x ∈ P, V k x)) :
    (∑ x ∈ Q, V j x) ≤ (∑ x ∈ P, V j x) ∧
      ((∑ x ∈ Q, V i x) < (∑ x ∈ P, V i x) ∨ (∑ x ∈ Q, V k x) < (∑ x ∈ P, V k x) →
        (∑ x ∈ Q, V j x) < (∑ x ∈ P, V j x)) := by
  have c := fun m => sum_cancel (V m) P Q
  have hd : Disjoint (P \ Q) (Q \ P) := disjoint_sdiff_sdiff
  have hi' : (∑ x ∈ Q \ P, V i x) ≤ (∑ x ∈ P \ Q, V i x) := by linarith [c i]
  have hk' : (∑ x ∈ Q \ P, V k x) ≤ (∑ x ∈ P \ Q, V k x) := by linarith [c k]
  obtain ⟨r1, r2⟩ := h (P \ Q) (Q \ P) hd i j k h1 h2 hi' hk'
  refine ⟨by linarith [c j], fun hs => ?_⟩
  have := r2 (by rcases hs with hs | hs
                 · left; linarith [c i]
                 · right; linarith [c k])
  linarith [c j]

/-- The abstract context for an injective order key with the interpolation rule. -/
def orderCtx (v : A → G → ℝ) (hv : ∀ i x, 0 ≤ v i x) (t : A → ℝ)
    (ht : Function.Injective t) (hI : BundleInterp v t)
    (Y : A → Finset G) (hY : IsPartialAllocation Y) (hE : IsEFX v Y)
    (hMax : MaxProp v ∅ Y) : OCtx A G where
  t := t
  v := v
  act := fun _ => True
  hvn := hv
  act_of_lt := fun _ _ _ _ => trivial
  interpR := fun P Q i j k _ _ _ h1 h2 hw hs => by
    rcases h2.lt_or_eq with h2 | h2
    · exact (hI.all P Q i j k h1 h2 hw hs.le).2 (Or.inr hs)
    · rw [ht h2]; exact hs
  interpL := fun P Q i j k _ _ _ h1 h2 hs hw => by
    rcases h1.lt_or_eq with h1 | h1
    · exact (hI.all P Q i j k h1 h2 hs.le hw).2 (Or.inl hs)
    · rw [← ht h1]; exact hs
  interpW := fun P Q i j k _ _ _ h1 h2 hs hw => by
    rcases h1.lt_or_eq with h1 | h1
    · rcases h2.lt_or_eq with h2 | h2
      · exact (hI.all P Q i j k h1 h2 hs hw).1
      · rw [ht h2]; exact hw
    · rw [← ht h1]; exact hs
  same := fun P Q i j _ _ h hs => by rw [← ht h]; exact hs
  Y := Y
  hY := hY
  hE := hE
  H := ∅
  hHY := Finset.empty_subset _
  hHdom := fun _ _ h => absurd h (Finset.notMem_empty _)
  hMax := hMax

/-- The final step of `ORDER.md`: with a witness valuation `wv` ranking `g` last, inserted
at key `τ` (or coinciding with an agent of the same valuation), the free good `g`
leads to a contradiction. -/
lemma order_free_false [Nonempty A] (v : A → G → ℝ) (hv : ∀ i x, 0 ≤ v i x)
    (Y : A → Finset G) (hY : IsPartialAllocation Y) (hE : IsEFX v Y) (hMax : MaxProp v ∅ Y)
    (g : G) (hg : ∀ i, g ∉ Y i) (t : A → ℝ) (wv : G → ℝ) (τ : ℝ)
    (ht : Function.Injective t) (hwv : ∀ x, 0 ≤ wv x) (hwg : ∀ x, wv g ≤ wv x)
    (hτ : ∀ i, t i = τ → ∀ x, v i x = wv x)
    (hI : BundleInterp (fun o : Option A => o.elim wv v) (fun o => o.elim τ t)) : False := by
  classical
  have hIA : BundleInterp v t := fun P Q hd i j k h1 h2 hi hk =>
    hI P Q hd (some i) (some j) (some k) h1 h2 hi hk
  set O := orderCtx v hv t ht hIA Y hY hE hMax with hO
  obtain ⟨L, R, hL, hR⟩ := O.exists_extremes (g := g) hg
  obtain ⟨KL, KR, x, y, hKL, hgKL, hDLne, hSL, hLg, hKR, hgKR, hDRne, hSR, hRg, hx, hy,
    hxp, hyp, hLx, hyR, hLR⟩ := O.setup hL hR hg
  have hchx : val v x (Y L \ KL) < val v x {g} := O.champ_ineq hL.1 hKL hgKL hx
  have hchy : val v y (Y R \ KR) < val v y {g} := O.champ_ineq hR.1 hKR hgKR hy
  change KL ⊆ Y L at hKL
  change KR ⊆ Y R at hKR
  change (Y L \ KL).Nonempty at hDLne
  change (Y R \ KR).Nonempty at hDRne
  change val v L {g} ≤ val v L (Y L \ KL) at hLg
  change val v R {g} ≤ val v R (Y R \ KR) at hRg
  change t L < t x at hLx
  change t y < t R at hyR
  change t L < t R at hLR
  change val v x (Y x) < val v x (insert g KL) at hx
  change val v y (Y y) < val v y (insert g KR) at hy
  set DL := Y L \ KL with hDL
  set DR := Y R \ KR with hDR
  have hgDL : g ∉ DL := fun h => hg L (Finset.sdiff_subset h)
  have hgDR : g ∉ DR := fun h => hg R (Finset.sdiff_subset h)
  -- the witness weakly prefers each discard to `g`
  have hwD : ∀ D : Finset G, D.Nonempty → (∑ z ∈ ({g} : Finset G), wv z) ≤ ∑ z ∈ D, wv z := by
    intro D ⟨d, hd⟩
    rw [Finset.sum_singleton]
    exact (hwg d).trans (Finset.single_le_sum (fun z _ => hwv z) hd)
  have hwDL := hwD DL hDLne
  have hwDR := hwD DR hDRne
  have dL : Disjoint DL {g} := Finset.disjoint_singleton_right.mpr hgDL
  have dR : Disjoint DR {g} := Finset.disjoint_singleton_right.mpr hgDR
  -- `x` lies right of the witness and `y` left of it
  have hτx : τ < t x := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases hcon.lt_or_eq with hcon | hcon
    · have := (hI DL {g} dL (some L) (some x) none hLx hcon hLg hwDL).1
      exact absurd this (not_le.mpr hchx)
    · have e : ∀ S, val v x S = ∑ z ∈ S, wv z := fun S =>
        Finset.sum_congr rfl (fun z _ => hτ x hcon z)
      rw [e, e] at hchx
      linarith
  have hyτ : t y < τ := by
    by_contra hcon
    rw [not_lt] at hcon
    rcases hcon.lt_or_eq with hcon | hcon
    · have := (hI DR {g} dR none (some y) (some R) hcon hyR hwDR hRg).1
      exact absurd this (not_le.mpr hchy)
    · have e : ∀ S, val v y S = ∑ z ∈ S, wv z := fun S =>
        Finset.sum_congr rfl (fun z _ => hτ y hcon.symm z)
      rw [e, e] at hchy
      linarith
  -- `x` weakly prefers `DR` to `g`, and `y` weakly prefers `DL` to `g`
  have hxDR : val v x {g} ≤ val v x DR := by
    by_contra hcon
    rw [not_le] at hcon
    have := (hI {g} DR dR.symm (some y) none (some x) hyτ hτx hchy.le hcon.le).2 (Or.inl hchy)
    simp only [Option.elim] at this
    linarith
  have hyDL : val v y {g} ≤ val v y DL := by
    by_contra hcon
    rw [not_le] at hcon
    have := (hI {g} DL dL.symm (some y) none (some x) hyτ hτx hcon.le hchx.le).2 (Or.inl hcon)
    simp only [Option.elim] at this
    linarith
  have e1 : ∀ i, val v i (insert g KR) = val v i KR + val v i {g} := O.val_insert hgKR
  have e2 : ∀ i, val v i (insert g KL) = val v i KL + val v i {g} := O.val_insert hgKL
  have hxZR : val v x (insert g KR) ≤ val v x (Y x) := by
    by_contra hcon
    rw [not_le] at hcon
    have : val v x DR < val v x {g} := O.champ_ineq hR.1 hKR hgKR hcon
    linarith
  have hyZL : val v y (insert g KL) ≤ val v y (Y y) := by
    by_contra hcon
    rw [not_le] at hcon
    have : val v y DL < val v y {g} := O.champ_ineq hL.1 hKL hgKL hcon
    linarith
  rw [e1] at hxZR hy
  rw [e2] at hyZL hx
  have hHx : val v x KR < val v x KL := by linarith
  have hHy : val v y KL < val v y KR := by linarith
  have hLneR : L ≠ R := fun h => by rw [h] at hLR; exact lt_irrefl _ hLR
  have hYLR := hY L R hLneR
  have hKRDL : Disjoint KR DL := Finset.disjoint_of_subset_left hKR
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hYLR.symm)
  have hKLDR : Disjoint KL DR := Finset.disjoint_of_subset_left hKL
    (Finset.disjoint_of_subset_right Finset.sdiff_subset hYLR)
  have hyenv : val v y (Y y) < val v y (KR ∪ DL) := by rw [val_union y hKRDL]; linarith
  have hxenv : val v x (Y x) < val v x (KL ∪ DR) := by rw [val_union x hKLDR]; linarith
  exact O.exchange_false rfl hL hR hLR hKL hKR hxp hyp (show t y < t x by linarith) hHx hHy hyenv hxenv

/-- **Ordered-preference theorem, general form** (`ORDER.md`). Let `v` be nonnegative
additive valuations. Suppose that for each good `g` there is an injective order key `t`
on the agents (it may depend on `g`) and a nonnegative additive valuation `wv` ranking
`g` last, inserted at key `τ` (if `τ` is an agent's key, `wv` must be that agent's
valuation), such that the interpolation rule holds for the agents together with the
inserted valuation. Then every partial EFX allocation has a complete EFX allocation
weakly improving every agent's utility. -/
theorem order_exists_complete_efx_weaklyImproving [Nonempty A]
    (v : A → G → ℝ) (hv : ∀ i x, 0 ≤ v i x)
    (hw : ∀ g : G, ∃ (t : A → ℝ) (wv : G → ℝ) (τ : ℝ), Function.Injective t ∧
      (∀ x, 0 ≤ wv x) ∧ (∀ x, wv g ≤ wv x) ∧ (∀ i, t i = τ → ∀ x, v i x = wv x) ∧
      BundleInterp (fun o : Option A => o.elim wv v) (fun o => o.elim τ t))
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  obtain ⟨Y, hYp, hYE, hYW, -, hMax⟩ := exists_maximal v ∅ X hX hXE (Finset.empty_subset _)
  refine ⟨Y, hYp, fun g => ?_, hYE, hYW⟩
  by_contra hg
  push Not at hg
  obtain ⟨t, wv, τ, ht, hwv, hwg, hτ, hI⟩ := hw g
  exact order_free_false v hv Y hYp hYE hMax g hg t wv τ ht hwv hwg hτ hI

/-- **Ordered-preference theorem** (`ORDER.md`). If the interpolation rule holds for an
injective order key `t` and every good is a least-valued good of some agent, then every
partial EFX allocation has a complete EFX allocation weakly improving every agent's
utility. -/
theorem order_exists_complete_efx_weaklyImproving_of_least [Nonempty A]
    (v : A → G → ℝ) (hv : ∀ i x, 0 ≤ v i x) (t : A → ℝ) (ht : Function.Injective t)
    (hI : BundleInterp v t) (hleast : ∀ g : G, ∃ i, ∀ x, v i g ≤ v i x)
    (X : A → Finset G) (hX : IsPartialAllocation X) (hXE : IsEFX v X) :
    ∃ Y : A → Finset G, IsPartialAllocation Y ∧ IsComplete Y ∧ IsEFX v Y ∧
      WeaklyImproves v X Y := by
  refine order_exists_complete_efx_weaklyImproving v hv (fun g => ?_) X hX hXE
  obtain ⟨i0, hi0⟩ := hleast g
  refine ⟨t, v i0, t i0, ht, hv i0, hi0, fun i hi x => by rw [ht hi], ?_⟩
  let f : Option A → A := fun o => o.elim i0 id
  have hV : (fun o : Option A => o.elim (v i0) v) = fun o => v (f o) := by
    funext o; cases o <;> rfl
  have hκ : (fun o : Option A => o.elim (t i0) t) = fun o => t (f o) := by
    funext o; cases o <;> rfl
  rw [hV, hκ]
  intro P Q hd i j k h1 h2 hi hk
  exact hI P Q hd (f i) (f j) (f k) h1 h2 hi hk

end EFXAdditiveGoods

