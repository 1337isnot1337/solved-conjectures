import Mathlib
import Definitions.Def_Prove2MeLipschitzClustering
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue

/-!
# Linear Lipschitz retractions between finite subset spaces

For a real normed space `E` and `1 ≤ k < n` we construct a convex-hull-preserving retraction from
the nonempty subsets of `E` with at most `n` points onto those with at most `k` points, whose
Lipschitz constant for the Hausdorff distance is at most `2 + 32 (n - 1)`.

The single-linkage tree is processed as a fold over a sorted list of labelled edges.  The state
stores, for each label `i`, its current component `K i`, the total merge height `S i` of this
component, the representative `F i` of the component, and the average `G i`
of the representatives over the cut heights in `[s, 2s]`.  Ties are harmless because steps of equal
height commute, and coinciding points are harmless because edges of length zero change nothing
but the components.  For a fixed edge order all estimates are exact finite differences.
-/

set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

namespace KovalevLipschitzClustering

/-- Nonempty finite subsets with at most `n` points. -/
abbrev FiniteCluster (E : Type*) (n : ℕ) := {A : Finset E // A.Nonempty ∧ A.card ≤ n}

variable {ι κ E : Type*} [DecidableEq ι] [DecidableEq κ]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## The merging process -/

/-- The state of the merging process. -/
@[ext] structure State (ι E : Type*) where
  /-- the component of a label -/
  K : ι → Finset ι
  /-- the total merge height of the component -/
  S : ι → ℝ
  /-- the representative of the component -/
  F : ι → E
  /-- the averaged representative -/
  G : ι → E

/-- The fraction of the cut heights in `[s, 2s]` lying below `h`. -/
noncomputable def fade (s h : ℝ) : ℝ := if h ≤ s then 0 else if 2 * s ≤ h then 1 else h / s - 1

/-- The weight of the second branch when two branches merge at height `h`. -/
noncomputable def weight (h p q : ℝ) : ℝ := (h + q) / (2 * h + p + q)

/-- The representative after merging the components of `a` and `b` at height `h`. -/
noncomputable def mergeF (h : ℝ) (a b : ι) (Z : State ι E) : E :=
  Z.F a + weight h (Z.S a) (Z.S b) • (Z.F b - Z.F a)

/-- Process the edge `ab` of length `h`, for the cut height `s`. -/
noncomputable def step (s h : ℝ) (a b : ι) (Z : State ι E) : State ι E :=
  if b ∈ Z.K a then Z else
    { K := fun i => if i ∈ Z.K a ∪ Z.K b then Z.K a ∪ Z.K b else Z.K i
      S := fun i => if i ∈ Z.K a ∪ Z.K b then Z.S a + Z.S b + h else Z.S i
      F := fun i => if i ∈ Z.K a ∪ Z.K b then mergeF h a b Z else Z.F i
      G := fun i => if i ∈ Z.K a ∪ Z.K b then
        Z.G i + (1 - fade s h) • (mergeF h a b Z - Z.F i) else Z.G i }

lemma step_neg {s h : ℝ} {a b : ι} {Z : State ι E} (hab : b ∉ Z.K a) : step s h a b Z =
    { K := fun i => if i ∈ Z.K a ∪ Z.K b then Z.K a ∪ Z.K b else Z.K i
      S := fun i => if i ∈ Z.K a ∪ Z.K b then Z.S a + Z.S b + h else Z.S i
      F := fun i => if i ∈ Z.K a ∪ Z.K b then mergeF h a b Z else Z.F i
      G := fun i => if i ∈ Z.K a ∪ Z.K b then
        Z.G i + (1 - fade s h) • (mergeF h a b Z - Z.F i) else Z.G i } := if_neg hab

/-- All labels are separate. -/
def start (x : ι → E) : State ι E := ⟨fun i => {i}, fun _ => 0, x, x⟩

/-- Process a list of edges. -/
noncomputable def run (d : ι → ι → ℝ) (s : ℝ) (l : List (ι × ι)) (Z : State ι E) : State ι E :=
  l.foldl (fun Z e => step s (d e.1 e.2) e.1 e.2 Z) Z

@[simp] lemma run_nil (d : ι → ι → ℝ) (s : ℝ) (Z : State ι E) : run d s [] Z = Z := rfl

@[simp] lemma run_cons (d : ι → ι → ℝ) (s : ℝ) (e : ι × ι) (l : List (ι × ι)) (Z : State ι E) :
    run d s (e :: l) Z = run d s l (step s (d e.1 e.2) e.1 e.2 Z) := rfl

lemma run_append (d : ι → ι → ℝ) (s : ℝ) (l l' : List (ι × ι)) (Z : State ι E) :
    run d s (l ++ l') Z = run d s l' (run d s l Z) := by
  simp [run, List.foldl_append]

/-- The invariants of a state all of whose merges have height at most `t`. -/
structure Inv (x : ι → E) (t : ℝ) (Z : State ι E) : Prop where
  self : ∀ i, i ∈ Z.K i
  cls : ∀ i j, j ∈ Z.K i → Z.K j = Z.K i
  scls : ∀ i j, j ∈ Z.K i → Z.S j = Z.S i
  fcls : ∀ i j, j ∈ Z.K i → Z.F j = Z.F i
  nonneg : ∀ i, 0 ≤ Z.S i
  le : ∀ i, Z.S i ≤ (((Z.K i).card : ℝ) - 1) * t
  near : ∀ i j, j ∈ Z.K i → ‖Z.F i - x j‖ ≤ Z.S i

lemma weight_nonneg {h p q : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ weight h p q := by
  unfold weight; positivity

lemma weight_le_one {h p q : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) : weight h p q ≤ 1 := by
  unfold weight; exact div_le_one_of_le₀ (by linarith) (by positivity)

lemma weight_mul_le {h p q : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    weight h p q * (p + h + q) ≤ h + q := by
  unfold weight
  rcases (show 0 ≤ 2 * h + p + q by positivity).eq_or_lt with h0 | h0
  · rw [← h0]; simp; positivity
  · rw [div_mul_eq_mul_div, div_le_iff₀ h0]
    nlinarith

lemma start_inv (x : ι → E) : Inv x 0 (start x) := by
  constructor <;> simp [start]

namespace Inv

variable {x : ι → E} {t h s : ℝ} {Z : State ι E} {a b : ι}

lemma mono (H : Inv x t Z) (hth : t ≤ h) : Inv x h Z :=
  { H with
    le := fun i => (H.le i).trans (mul_le_mul_of_nonneg_left hth (by
      have : 1 ≤ (Z.K i).card := Finset.card_pos.2 ⟨i, H.self i⟩
      have : (1 : ℝ) ≤ (Z.K i).card := by exact_mod_cast this
      linarith)) }

lemma symm (H : Inv x t Z) (hab : b ∈ Z.K a) : a ∈ Z.K b := by
  rw [H.cls a b hab]; exact H.self a

lemma disj (H : Inv x t Z) (hab : b ∉ Z.K a) : Disjoint (Z.K a) (Z.K b) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  apply hab
  rw [← H.cls a i hi, H.cls b i hi']
  exact H.self b

lemma dist_le (H : Inv x t Z) (hx : ‖x a - x b‖ ≤ h) :
    ‖Z.F b - Z.F a‖ ≤ Z.S a + h + Z.S b := by
  have h1 := H.near a a (H.self a)
  have h2 := H.near b b (H.self b)
  calc ‖Z.F b - Z.F a‖ = ‖(Z.F b - x b) - (x a - x b) - (Z.F a - x a)‖ := by congr 1; abel
    _ ≤ ‖Z.F b - x b‖ + ‖x a - x b‖ + ‖Z.F a - x a‖ :=
      (norm_sub_le _ _).trans (by gcongr; exact norm_sub_le _ _)
    _ ≤ _ := by linarith

lemma merge_sub (H : Inv x t Z) (hh : 0 ≤ h) (hx : ‖x a - x b‖ ≤ h) :
    ‖mergeF h a b Z - Z.F a‖ ≤ h + Z.S b := by
  have hw := weight_nonneg hh (H.nonneg a) (H.nonneg b)
  rw [mergeF, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hw]
  exact (mul_le_mul_of_nonneg_left (H.dist_le hx) hw).trans
    (weight_mul_le hh (H.nonneg a) (H.nonneg b))

lemma zero_S (H : Inv x 0 Z) (i : ι) : Z.S i = 0 :=
  le_antisymm (by simpa using H.le i) (H.nonneg i)

lemma zero_F (H : Inv x 0 Z) {i j : ι} (hj : j ∈ Z.K i) : Z.F i = x j := by
  have h1 := H.near i j hj
  rw [H.zero_S] at h1
  exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

lemma merge_symm (H : Inv x h Z) (hh : 0 ≤ h) (hz : h = 0 → x a = x b) :
    mergeF h a b Z = mergeF h b a Z := by
  have ha := H.nonneg a
  have hb := H.nonneg b
  unfold mergeF
  rcases hh.eq_or_lt with h0 | h0
  · subst h0
    simp [H.zero_F (H.self a), H.zero_F (H.self b), hz rfl]
  · have h1 : weight h (Z.S b) (Z.S a) = 1 - weight h (Z.S a) (Z.S b) := by
      unfold weight
      rw [add_right_comm (2 * h) (Z.S b), eq_sub_iff_add_eq, ← add_div,
        div_eq_one_iff_eq (by positivity)]
      ring
    rw [h1]
    module

lemma step_symm (H : Inv x h Z) (hh : 0 ≤ h) (hz : h = 0 → x a = x b) :
    step s h a b Z = step s h b a Z := by
  by_cases hab : b ∈ Z.K a
  · simp [step, hab, H.symm hab]
  · have hba : a ∉ Z.K b := fun h => hab (H.symm h)
    simp only [step, hab, hba, ite_false, Finset.union_comm (Z.K b), H.merge_symm hh hz,
      add_comm (Z.S b)]

omit [DecidableEq ι] [NormedSpace ℝ E] in
lemma zero_of_norm_le (hx : ‖x a - x b‖ ≤ h) (h0 : h = 0) : x a = x b := by
  rw [h0] at hx
  exact sub_eq_zero.1 (norm_le_zero_iff.1 hx)

lemma step_congr (H : Inv x t Z) {a' b' : ι} (ha : a' ∈ Z.K a) (hb : b' ∈ Z.K b) :
    step s h a' b' Z = step s h a b Z := by
  have h1 : b' ∈ Z.K a ↔ b ∈ Z.K a := by
    constructor
    · intro h; rw [← H.cls a b' h, H.cls b b' hb]; exact H.self b
    · intro h; rw [← H.cls a b h]; exact hb
  simp only [step, mergeF, H.cls a a' ha, H.cls b b' hb, H.scls a a' ha, H.scls b b' hb,
    H.fcls a a' ha, H.fcls b b' hb, h1]

lemma step_inv (H : Inv x t Z) (hth : t ≤ h) (hh : 0 ≤ h) (hx : ‖x a - x b‖ ≤ h) :
    Inv x h (step s h a b Z) := by
  by_cases hab : b ∈ Z.K a
  · simpa [step, hab] using H.mono hth
  have H' := H.mono hth
  have hd := H.disj hab
  have key : ∀ i, i ∉ Z.K a ∪ Z.K b → ∀ j ∈ Z.K i, j ∉ Z.K a ∪ Z.K b := by
    intro i hi j hj hj'
    apply hi
    rw [Finset.mem_union] at hj' ⊢
    have h1 := H.symm hj
    rcases hj' with h | h
    · left; rwa [H.cls _ _ h] at h1
    · right; rwa [H.cls _ _ h] at h1
  have hsa := H.nonneg a
  have hsb := H.nonneg b
  have hm := H.merge_sub hh hx
  have hm' := H.merge_sub (a := b) (b := a) hh (by rwa [norm_sub_rev])
  rw [← H'.merge_symm hh (zero_of_norm_le hx)] at hm'
  simp only [step, hab, ite_false]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro i <;> by_cases hi : i ∈ Z.K a ∪ Z.K b <;>
    simp only [hi, ite_true, ite_false]
  · exact H.self i
  · intro j hj; simp only [hj, ite_true]
  · intro j hj; simp only [key i hi j hj, ite_false]; exact H.cls i j hj
  · intro j hj; simp only [hj, ite_true]
  · intro j hj; simp only [key i hi j hj, ite_false]; exact H.scls i j hj
  · intro j hj; simp only [hj, ite_true]
  · intro j hj; simp only [key i hi j hj, ite_false]; exact H.fcls i j hj
  · positivity
  · exact H.nonneg i
  · rw [Finset.card_union_of_disjoint hd]
    have h1 := H'.le a
    have h2 := H'.le b
    push_cast
    linarith
  · exact H'.le i
  · intro j hj
    rcases Finset.mem_union.1 hj with hj | hj
    · have h1 := H.near a j hj
      calc _ = ‖(mergeF h a b Z - Z.F a) + (Z.F a - x j)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
    · have h1 := H.near b j hj
      calc _ = ‖(mergeF h a b Z - Z.F b) + (Z.F b - x j)‖ := by congr 1; abel
        _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  · exact H.near i

lemma step_joined (H : Inv x t Z) {c e : ι} (hce : e ∈ Z.K c) :
    e ∈ (step s h a b Z).K c := by
  by_cases hab : b ∈ Z.K a
  · simpa [step, hab] using hce
  simp only [step, hab, ite_false]
  split_ifs with hc
  · rw [Finset.mem_union] at hc ⊢
    rcases hc with hc | hc
    · left; rwa [H.cls _ _ hc] at hce
    · right; rwa [H.cls _ _ hc] at hce
  · exact hce

lemma step_self_joined (H : Inv x t Z) : b ∈ (step s h a b Z).K a := by
  by_cases hab : b ∈ Z.K a
  · simp [step, hab]
  · simp [step, hab, H.self a, H.self b]

/-- Merging three components at the same height does not depend on the order. -/
lemma merge_assoc {f₁ f₂ f₃ : E} {p q r : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (h0 : h = 0 → p = 0 ∧ q = 0 ∧ r = 0 ∧ f₂ = f₁ ∧ f₃ = f₁) :
    (f₁ + weight h p q • (f₂ - f₁)) +
      weight h (p + q + h) r • (f₃ - (f₁ + weight h p q • (f₂ - f₁))) =
    (f₁ + weight h p r • (f₃ - f₁)) +
      weight h (p + r + h) q • (f₂ - (f₁ + weight h p r • (f₃ - f₁))) := by
  rcases hh.eq_or_lt with h1 | h1
  · obtain ⟨-, -, -, rfl, rfl⟩ := h0 h1.symm
    simp
  · unfold weight
    have h2 : 2 * h + p + q ≠ 0 := by positivity
    have h3 : 2 * h + p + r ≠ 0 := by positivity
    have h4 : 2 * h + (p + q + h) + r ≠ 0 := by positivity
    have h5 : 2 * h + (p + r + h) + q ≠ 0 := by positivity
    match_scalars <;> field_simp <;> ring

lemma step_comm_aux (H : Inv x h Z) (hh : 0 ≤ h) {c : ι} (hab : b ∉ Z.K a) (hac : c ∉ Z.K a)
    (hbc : c ∉ Z.K b) (hxb : h = 0 → x a = x b) (hxc : h = 0 → x a = x c) :
    step s h a c (step s h a b Z) = step s h a b (step s h a c Z) := by
  have hcb : b ∉ Z.K c := fun h => hbc (H.symm h)
  have da := H.self a
  have db := H.self b
  have dc := H.self c
  have dab := Finset.disjoint_left.1 (H.disj hab)
  have dac := Finset.disjoint_left.1 (H.disj hac)
  have dbc := Finset.disjoint_left.1 (H.disj hbc)
  have hm := merge_assoc (h := h) (f₁ := Z.F a) (f₂ := Z.F b)
    (f₃ := Z.F c) hh (H.nonneg a) (H.nonneg b) (H.nonneg c) (by
      rintro rfl
      simp [H.zero_S, H.zero_F (H.self a), H.zero_F (H.self b), H.zero_F (H.self c), hxb rfl,
        ← hxc rfl])
  rw [step_neg hab, step_neg hac, step_neg (by simp [da, hac, hbc]),
    step_neg (by simp [da, hab, hcb])]
  simp only [mergeF, Finset.mem_union, da, hab, hac, hbc, hcb, true_or, ite_true, ite_false, or_self]
  rw [hm]
  ext i
  all_goals
    by_cases i1 : i ∈ Z.K a
    · have i2 := dab i1
      have i3 := dac i1
      simp only [i1, i2, i3, Finset.mem_union, or_false, ite_true]
      try first
        | tauto
        | ring1
        | module
    · by_cases i2 : i ∈ Z.K b
      · have i3 := dbc i2
        simp only [i1, i2, i3, Finset.mem_union, or_true, or_false, ite_true, ite_false]
        try first
          | tauto
          | ring1
          | module
      · by_cases i3 : i ∈ Z.K c <;>
        simp only [i1, i2, i3, Finset.mem_union, or_true, or_false, ite_true, ite_false]
        try first
          | tauto
          | ring1
          | module

lemma step_pos {Z : State ι E} (hab : b ∈ Z.K a) : step s h a b Z = Z := if_pos hab

lemma step_comm_share (H : Inv x h Z) (hh : 0 ≤ h) {c e : ι} (hx : ‖x a - x b‖ ≤ h)
    (hx' : ‖x c - x e‖ ≤ h) (hab : b ∉ Z.K a) (hce : e ∉ Z.K c) (hc : c ∈ Z.K a) :
    step s h c e (step s h a b Z) = step s h a b (step s h c e Z) := by
  have I1 := H.step_inv (s := s) le_rfl hh hx
  rw [I1.step_congr (H.step_joined hc) (I1.self e), H.step_congr hc (H.self e)]
  rw [H.cls _ _ hc] at hce
  by_cases heb : e ∈ Z.K b
  · have hj : e ∈ (step s h a b Z).K a := by
      simp [step_neg hab, H.self a, heb]
    rw [step_pos hj, H.step_congr (H.self a) heb, step_pos H.step_self_joined]
  · refine H.step_comm_aux hh hab hce heb (zero_of_norm_le hx) ?_
    rintro rfl
    rw [← zero_of_norm_le hx' rfl, ← H.zero_F (H.self a), H.zero_F hc]

lemma step_comm_disj (H : Inv x h Z) {c e : ι} (hab : b ∉ Z.K a) (hce : e ∉ Z.K c)
    (h1 : c ∉ Z.K a) (h2 : e ∉ Z.K a) (h3 : c ∉ Z.K b) (h4 : e ∉ Z.K b) :
    step s h c e (step s h a b Z) = step s h a b (step s h c e Z) := by
  have h1' : a ∉ Z.K c := fun h => h1 (H.symm h)
  have h2' : a ∉ Z.K e := fun h => h2 (H.symm h)
  have h3' : b ∉ Z.K c := fun h => h3 (H.symm h)
  have h4' : b ∉ Z.K e := fun h => h4 (H.symm h)
  have dac := Finset.disjoint_left.1 (H.disj h1)
  have dae := Finset.disjoint_left.1 (H.disj h2)
  have dbc := Finset.disjoint_left.1 (H.disj h3)
  have dbe := Finset.disjoint_left.1 (H.disj h4)
  rw [step_neg hab, step_neg hce, step_neg (by simp [h1, h3, hce]),
    step_neg (by simp [h1', h2', hab])]
  simp only [mergeF, Finset.mem_union, h1, h2, h3, h4, h1', h2', h3', h4', or_self, ite_false]
  ext i
  all_goals
    by_cases i1 : i ∈ Z.K a ∨ i ∈ Z.K b
    · have i2 : ¬ (i ∈ Z.K c ∨ i ∈ Z.K e) := by
        rintro (h | h) <;> rcases i1 with i1 | i1
        exacts [dac i1 h, dbc i1 h, dae i1 h, dbe i1 h]
      simp only [i1, i2, ite_true, ite_false]
    · simp only [i1, ite_false]

/-- Two steps of the same height commute. -/
lemma step_comm (H : Inv x h Z) (hh : 0 ≤ h) {c e : ι} (hx : ‖x a - x b‖ ≤ h)
    (hx' : ‖x c - x e‖ ≤ h) :
    step s h c e (step s h a b Z) = step s h a b (step s h c e Z) := by
  by_cases hab : b ∈ Z.K a
  · rw [step_pos hab, step_pos (H.step_joined hab)]
  by_cases hce : e ∈ Z.K c
  · rw [step_pos hce, step_pos (H.step_joined hce)]
  have I1 := H.step_inv (s := s) le_rfl hh hx
  have I2 := H.step_inv (s := s) le_rfl hh hx'
  have hba : a ∉ Z.K b := fun h => hab (H.symm h)
  have hec : c ∉ Z.K e := fun h => hce (H.symm h)
  have hxs : ‖x b - x a‖ ≤ h := by rwa [norm_sub_rev]
  have hxs' : ‖x e - x c‖ ≤ h := by rwa [norm_sub_rev]
  have z := zero_of_norm_le hx
  have z' := zero_of_norm_le hx'
  by_cases h1 : c ∈ Z.K a
  · exact H.step_comm_share hh hx hx' hab hce h1
  by_cases h2 : e ∈ Z.K a
  · rw [I1.step_symm hh z', H.step_symm (a := c) hh z']
    exact H.step_comm_share hh hx hxs' hab hec h2
  by_cases h3 : c ∈ Z.K b
  · rw [I2.step_symm hh z, H.step_symm (a := a) hh z]
    exact H.step_comm_share hh hxs hx' hba hce h3
  by_cases h4 : e ∈ Z.K b
  · rw [I2.step_symm hh z, I1.step_symm hh z', H.step_symm (a := a) hh z,
      H.step_symm (a := c) hh z']
    exact H.step_comm_share hh hxs hxs' hba hec h4
  exact H.step_comm_disj hab hce h1 h2 h3 h4

end Inv

/-! ## Independence of the order of ties -/

section Order

variable {d : ι → ι → ℝ} {x : ι → E} {s t : ℝ}

/-- The edge list is ordered by length. -/
def Ordered (d : ι → ι → ℝ) (l : List (ι × ι)) : Prop :=
  l.Pairwise fun e f => d e.1 e.2 ≤ d f.1 f.2

lemma run_of_joined (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (e : ι × ι) (l : List (ι × ι)) :
    ∀ (t : ℝ) (Z : State ι E), Inv x t Z → Ordered d l → (∀ f ∈ l, t ≤ d f.1 f.2) →
      e.2 ∈ Z.K e.1 → run d s l Z = run d s (l.filter (· ≠ e)) Z := by
  induction l with
  | nil => intros; rfl
  | cons f l ih =>
    intro t Z H hl ht he
    have hl' := List.pairwise_cons.1 hl
    by_cases hf : f = e
    · subst hf
      rw [run_cons, Inv.step_pos he, List.filter_cons_of_neg (by simp)]
      exact ih t Z H hl'.2 (fun g hg => ht g (List.mem_cons_of_mem _ hg)) he
    · rw [List.filter_cons_of_pos (by simpa using hf), run_cons, run_cons]
      exact ih _ _ (H.step_inv (ht f List.mem_cons_self) ((norm_nonneg _).trans (hxd _ _))
        (hxd _ _)) hl'.2 hl'.1 (H.step_joined he)

lemma run_move (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (e : ι × ι) (u v : List (ι × ι)) :
    ∀ (Z : State ι E), Inv x (d e.1 e.2) Z → (∀ f ∈ u, d f.1 f.2 = d e.1 e.2) →
      run d s (u ++ e :: v) Z = run d s (u ++ v) (step s (d e.1 e.2) e.1 e.2 Z) := by
  induction u with
  | nil => intros; rfl
  | cons f u ih =>
    intro Z H hu
    have hf := hu f List.mem_cons_self
    have h0 := (norm_nonneg _).trans (hxd e.1 e.2)
    have hf' : ‖x f.1 - x f.2‖ ≤ d e.1 e.2 := hf ▸ hxd f.1 f.2
    rw [List.cons_append, List.cons_append, run_cons, run_cons, hf,
      ih _ (H.step_inv le_rfl h0 hf') (fun g hg => hu g (List.mem_cons_of_mem _ hg)),
      H.step_comm h0 hf' (hxd _ _)]

/-- The outcome only depends on the set of edges. -/
lemma run_eq_run (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (N : ℕ) :
    ∀ (l l' : List (ι × ι)) (t : ℝ) (Z : State ι E), l.length ≤ N → Inv x t Z → Ordered d l →
      Ordered d l' → (∀ f, f ∈ l ↔ f ∈ l') → (∀ f ∈ l, t ≤ d f.1 f.2) →
      run d s l Z = run d s l' Z := by
  induction N with
  | zero =>
    intro l l' t Z hN H hl hl' hll ht
    have h1 : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst h1
    have h2 : l' = [] := List.eq_nil_iff_forall_not_mem.2 fun f hf => by simpa using (hll f).2 hf
    rw [h2]
  | succ N ih =>
    intro l l' t Z hN H hl hl' hll ht
    cases l with
    | nil =>
      have h2 : l' = [] :=
        List.eq_nil_iff_forall_not_mem.2 fun f hf => by simpa using (hll f).2 hf
      rw [h2]
    | cons e l =>
      have hl1 := List.pairwise_cons.1 hl
      have hmin : ∀ f ∈ l', d e.1 e.2 ≤ d f.1 f.2 := by
        intro f hf
        rcases List.mem_cons.1 ((hll f).2 hf) with rfl | h
        · exact le_rfl
        · exact hl1.1 f h
      obtain ⟨u, v, rfl⟩ := List.append_of_mem ((hll e).1 List.mem_cons_self)
      have hl2 := List.pairwise_append.1 hl'
      have h0 := (norm_nonneg _).trans (hxd e.1 e.2)
      have hte := ht e List.mem_cons_self
      have huv : Ordered d (u ++ v) := hl'.sublist ((List.sublist_cons_self e v).append_left u)
      have I := H.step_inv (s := s) hte h0 (hxd e.1 e.2)
      have hj : e.2 ∈ (step s (d e.1 e.2) e.1 e.2 Z).K e.1 := H.step_self_joined
      rw [run_cons, run_move hxd e u v Z (H.mono hte) (fun f hf => le_antisymm
        (hl2.2.2 f hf e List.mem_cons_self) (hmin f (by simp [hf]))),
        run_of_joined hxd e l _ _ I hl1.2 hl1.1 hj,
        run_of_joined hxd e (u ++ v) _ _ I huv
          (fun f hf => hmin f (by simp only [List.mem_append, List.mem_cons] at hf ⊢; tauto)) hj]
      refine ih _ _ _ _ ?_ I (hl1.2.sublist List.filter_sublist)
        (huv.sublist List.filter_sublist) ?_ ?_
      · exact (List.length_filter_le _ _).trans (by simpa using hN)
      · intro f
        have := hll f
        simp only [List.mem_filter, List.mem_append, List.mem_cons] at this ⊢
        by_cases hf : f = e
        · simp [hf]
        · simp only [hf, false_or] at this
          simp [hf, this]
      · intro f hf
        exact hl1.1 f (List.mem_filter.1 hf).1

/-- Same as `run_eq_run`, from the discrete state. -/
lemma run_start_eq (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) {l l' : List (ι × ι)} (hl : Ordered d l)
    (hl' : Ordered d l') (hll : ∀ f, f ∈ l ↔ f ∈ l') :
    run d s l (start x) = run d s l' (start x) :=
  run_eq_run hxd l.length l l' 0 _ le_rfl (start_inv x) hl hl' hll
    fun f _ => (norm_nonneg _).trans (hxd f.1 f.2)

end Order

/-! ## Coinciding points -/

section Pullback

variable {d : ι → ι → ℝ} {d' : κ → κ → ℝ} {x : ι → E} {s : ℝ}

/-- `Z` is the pullback of `Z'` under `π`. -/
structure Pull (π : ι → κ) (Z : State ι E) (Z' : State κ E) : Prop where
  K : ∀ i j, j ∈ Z.K i ↔ π j ∈ Z'.K (π i)
  S : ∀ i, Z.S i = Z'.S (π i)
  F : ∀ i, Z.F i = Z'.F (π i)
  G : ∀ i, Z.G i = Z'.G (π i)

lemma Pull.step {π : ι → κ} {Z : State ι E} {Z' : State κ E} (P : Pull π Z Z') (h : ℝ) (a b : ι) :
    Pull π (step s h a b Z) (step s h (π a) (π b) Z') := by
  by_cases hab : b ∈ Z.K a
  · rwa [Inv.step_pos hab, Inv.step_pos ((P.K _ _).1 hab)]
  have hab' : π b ∉ Z'.K (π a) := fun h => hab ((P.K _ _).2 h)
  have hm : mergeF h a b Z = mergeF h (π a) (π b) Z' := by simp only [mergeF, P.S, P.F]
  have hu : ∀ i, i ∈ Z.K a ∪ Z.K b ↔ π i ∈ Z'.K (π a) ∪ Z'.K (π b) := by
    intro i; simp only [Finset.mem_union, P.K]
  rw [step_neg hab, step_neg hab']
  constructor <;> intro i <;> by_cases hi : i ∈ Z.K a ∪ Z.K b <;>
    have hi' := hi <;> rw [hu] at hi' <;> simp only [hi, hi', ite_true, ite_false]
  · exact hu
  · exact P.K i
  · simp only [P.S]
  · exact P.S i
  · exact hm
  · exact P.F i
  · rw [P.G, P.F, hm]
  · exact P.G i

lemma Pull.run {π : ι → κ} (hd : ∀ i j, d i j = d' (π i) (π j)) (l : List (ι × ι)) :
    ∀ {Z : State ι E} {Z' : State κ E}, Pull π Z Z' →
      Pull π (run d s l Z) (run d' s (l.map fun e => (π e.1, π e.2)) Z') := by
  induction l with
  | nil => intro Z Z' P; exact P
  | cons e l ih =>
    intro Z Z' P
    rw [List.map_cons, run_cons, run_cons, ← hd]
    exact ih (P.step _ _ _)

lemma run_zero (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (l : List (ι × ι)) :
    ∀ (Z : State ι E), Inv x 0 Z → (∀ i, Z.G i = x i) → (∀ e ∈ l, d e.1 e.2 = 0) →
      Inv x 0 (run d s l Z) ∧ (∀ i, (run d s l Z).G i = x i) ∧
      (∀ i j, j ∈ Z.K i → j ∈ (run d s l Z).K i) ∧ ∀ e ∈ l, e.2 ∈ (run d s l Z).K e.1 := by
  induction l with
  | nil => intro Z H hG _; exact ⟨H, hG, fun _ _ h => h, by simp⟩
  | cons e l ih =>
    intro Z H hG hl
    have he := hl e List.mem_cons_self
    have hx := hxd e.1 e.2
    rw [he] at hx
    have I := H.step_inv (s := s) le_rfl le_rfl hx
    have hG' : ∀ i, (step s 0 e.1 e.2 Z).G i = x i := by
      intro i
      by_cases hab : e.2 ∈ Z.K e.1
      · rw [Inv.step_pos hab, hG]
      · have h1 := I.zero_F (I.self i)
        rw [step_neg hab] at h1 ⊢
        by_cases hi : i ∈ Z.K e.1 ∪ Z.K e.2
        · simp only [hi, ite_true] at h1 ⊢
          rw [h1, H.zero_F (H.self i), hG, sub_self, smul_zero, add_zero]
        · simp only [hi, ite_false, hG]
    obtain ⟨h1, h2, h3, h4⟩ := ih _ I hG' (fun f hf => hl f (List.mem_cons_of_mem _ hf))
    rw [run_cons, he]
    refine ⟨h1, h2, fun i j hj => h3 i j (H.step_joined hj), ?_⟩
    intro f hf
    rcases List.mem_cons.1 hf with rfl | hf
    · exact h3 _ _ H.step_self_joined
    · exact h4 f hf

/-- Labels which are at distance zero can be identified. -/
lemma run_pull {π : ι → κ} {y : κ → E} (hπ : Function.Surjective π) (hy : Function.Injective y)
    (hd : ∀ i j, d i j = ‖y (π i) - y (π j)‖) {l : List (ι × ι)} {l' : List (κ × κ)}
    (hl : Ordered d l) (hc : ∀ e, e ∈ l) (hl' : Ordered (fun i j => ‖y i - y j‖) l')
    (hc' : ∀ e, e ∈ l') (i : ι) :
    (run d s l (start (y ∘ π))).G i =
      (run (fun i j => ‖y i - y j‖) s l' (start y)).G (π i) := by
  have hxd : ∀ i j, ‖(y ∘ π) i - (y ∘ π) j‖ ≤ d i j := fun i j => (hd i j).ge
  set l₀ := l.filter fun e => d e.1 e.2 = 0 with hl₀
  have h0 : ∀ e ∈ l₀, d e.1 e.2 = 0 := by
    intro e he; simpa using (List.mem_filter.1 he).2
  have hO : Ordered d (l₀ ++ l) := List.pairwise_append.2 ⟨hl.sublist List.filter_sublist, hl,
    fun e he f _ => (h0 e he).trans_le ((norm_nonneg _).trans (hxd _ _))⟩
  rw [run_start_eq hxd hl hO (by simp [hc]), run_append]
  obtain ⟨I, h2, -, h4⟩ := run_zero (s := s) hxd l₀ (start (y ∘ π)) (start_inv _)
    (fun _ => rfl) h0
  have P : Pull π (run d s l₀ (start (y ∘ π))) (start y) := by
    refine ⟨fun i j => ?_, fun i => I.zero_S i, fun i => I.zero_F (I.self i), h2⟩
    simp only [start, Finset.mem_singleton]
    constructor
    · intro hj
      have h5 := I.zero_F hj
      rw [I.zero_F (I.self i)] at h5
      exact (hy h5).symm
    · intro hj
      refine h4 (i, j) (List.mem_filter.2 ⟨hc _, ?_⟩)
      simp [hd, hj]
  rw [(P.run (d' := fun i j => ‖y i - y j‖) hd l).G i]
  congr 1
  rw [run_start_eq (d := fun i j => ‖y i - y j‖) (fun _ _ => le_rfl) _ hl']
  · intro f
    obtain ⟨a, ha⟩ := hπ f.1
    obtain ⟨b, hb⟩ := hπ f.2
    refine ⟨fun _ => hc' _, fun _ => List.mem_map.2 ⟨(a, b), hc _, ?_⟩⟩
    simp [ha, hb]
  · refine List.pairwise_map.2 (hl.imp ?_)
    intro e f h
    simpa only [← hd] using h

end Pullback

/-! ## The cut scale -/

section CutScale

/-- At threshold `t` there are at most `k` components. -/
def Covers (d : ι → ι → ℝ) (k : ℕ) (t : ℝ) : Prop :=
  ∃ T : Finset ι, T.card ≤ k ∧ ∀ i, ∃ j ∈ T, Relation.ReflTransGen (fun a b => d a b ≤ t) i j

/-- The first threshold with at most `k` components. -/
noncomputable def cutScale (d : ι → ι → ℝ) (k : ℕ) : ℝ := sInf {t | 0 ≤ t ∧ Covers d k t}

lemma Covers.mono {d d' : ι → ι → ℝ} {k : ℕ} {t t' : ℝ} (h : Covers d k t)
    (hd : ∀ i j, d i j ≤ t → d' i j ≤ t') : Covers d' k t' := by
  obtain ⟨T, hT, h⟩ := h
  refine ⟨T, hT, fun i => ?_⟩
  obtain ⟨j, hj, hij⟩ := h i
  exact ⟨j, hj, Relation.ReflTransGen.mono (fun a b => hd a b) _ _ hij⟩

lemma cutScale_nonneg (d : ι → ι → ℝ) (k : ℕ) : 0 ≤ cutScale d k :=
  Real.sInf_nonneg fun _ h => h.1

lemma cutScale_le {d : ι → ι → ℝ} {k : ℕ} {t : ℝ} (ht : 0 ≤ t) (h : Covers d k t) :
    cutScale d k ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht, h⟩

lemma covers_cutScale [Finite ι] [Nonempty ι] (d : ι → ι → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    Covers d k (cutScale d k) := by
  have hne : {t | 0 ≤ t ∧ Covers d k t}.Nonempty := by
    obtain ⟨M, hM⟩ := Finite.bddAbove_range fun p : ι × ι => d p.1 p.2
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨max M 0, le_max_right _ _, {i₀}, by simpa using hk, fun i => ⟨i₀, by simp, ?_⟩⟩
    exact .single ((hM ⟨(i, i₀), rfl⟩).trans (le_max_left _ _))
  have hev : ∀ᶠ t in nhdsWithin (cutScale d k) (Set.Ioi (cutScale d k)),
      ∀ p : ι × ι, d p.1 p.2 ≤ t → d p.1 p.2 ≤ cutScale d k := by
    rw [Filter.eventually_all]
    intro p
    rcases le_or_gt (d p.1 p.2) (cutScale d k) with h | h
    · exact Filter.Eventually.of_forall fun _ _ => h
    · filter_upwards [Ioo_mem_nhdsGT h] with t ht ht'
      exact absurd ht' (not_le.2 ht.2)
  obtain ⟨u, hu, hus⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  obtain ⟨t, ht, htu⟩ := exists_lt_of_csInf_lt hne (show sInf _ < u from hu)
  rcases (cutScale_le ht.1 ht.2).eq_or_lt with h | h
  · rw [h]; exact ht.2
  · exact ht.2.mono fun i j hij => hus ⟨h, htu⟩ (i, j) hij

lemma cutScale_sub_le [Finite ι] [Nonempty ι] {d d' : ι → ι → ℝ} {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, d' i j ≤ d i j + δ) : cutScale d' k ≤ cutScale d k + δ :=
  cutScale_le (add_nonneg (cutScale_nonneg _ _) hδ)
    ((covers_cutScale d hk).mono fun i j hij => (h i j).trans (by linarith))

lemma cutScale_abs_sub_le [Finite ι] [Nonempty ι] {d d' : ι → ι → ℝ} {k : ℕ} (hk : 1 ≤ k) {δ : ℝ}
    (hδ : 0 ≤ δ) (h : ∀ i j, |d i j - d' i j| ≤ δ) : |cutScale d k - cutScale d' k| ≤ δ := by
  have h1 := cutScale_sub_le (d := d) (d' := d') hk hδ fun i j => by
    have := abs_le.1 (h i j); linarith
  have h2 := cutScale_sub_le (d := d') (d' := d) hk hδ fun i j => by
    have := abs_le.1 (h i j); linarith
  rw [abs_le]; constructor <;> linarith

lemma cutScale_eq_zero [Fintype ι] (d : ι → ι → ℝ) {k : ℕ} (hk : Fintype.card ι ≤ k) :
    cutScale d k = 0 :=
  le_antisymm (cutScale_le le_rfl ⟨Finset.univ, hk, fun i => ⟨i, Finset.mem_univ i, .refl⟩⟩)
    (cutScale_nonneg _ _)

lemma cutScale_pull {d : ι → ι → ℝ} {d' : κ → κ → ℝ} {π : ι → κ} (hπ : Function.Surjective π)
    (hd : ∀ i j, d i j = d' (π i) (π j)) (h0 : ∀ i, d' i i = 0) (k : ℕ) :
    cutScale d k = cutScale d' k := by
  unfold cutScale
  congr 1
  ext t
  refine and_congr_right fun ht => ⟨?_, ?_⟩
  · rintro ⟨T, hT, h⟩
    refine ⟨T.image π, Finset.card_image_le.trans hT, fun i => ?_⟩
    obtain ⟨a, rfl⟩ := hπ i
    obtain ⟨j, hj, hij⟩ := h a
    exact ⟨π j, Finset.mem_image_of_mem _ hj, hij.lift π fun a b hab => by
      simpa only [Function.onFun, ← hd] using hab⟩
  · rintro ⟨T, hT, h⟩
    obtain ⟨σ, hσ⟩ := hπ.hasRightInverse
    refine ⟨T.image σ, Finset.card_image_le.trans hT, fun i => ?_⟩
    obtain ⟨j, hj, hij⟩ := h (π i)
    refine ⟨σ j, Finset.mem_image_of_mem _ hj, ?_⟩
    have h1 := hij.lift (p := fun a b => d a b ≤ t) σ fun a b hab => by
      simpa only [Function.onFun, hd, hσ _] using hab
    refine Relation.ReflTransGen.head ?_ h1
    rw [hd, hσ, h0]; exact ht

end CutScale

/-! ## The averaging weights -/

section Fade

variable {s s' h h' ε : ℝ}

lemma fade_of_le (hs : h ≤ s) : fade s h = 0 := if_pos hs

lemma fade_spec (_hs : 0 ≤ s) :
    0 ≤ fade s h ∧ fade s h ≤ 1 ∧ (0 < fade s h → (1 + fade s h) * s ≤ h) ∧
      (fade s h < 1 → h ≤ (1 + fade s h) * s) := by
  unfold fade
  split_ifs with h1 h2
  · refine ⟨le_rfl, zero_le_one, fun h => absurd h (lt_irrefl _), fun _ => by linarith⟩
  · refine ⟨zero_le_one, le_rfl, fun _ => by linarith, fun h => absurd h (lt_irrefl _)⟩
  · push Not at h1 h2
    have hs0 : 0 < s := by linarith
    have h3 : (1 + (h / s - 1)) * s = h := by field_simp; ring
    refine ⟨?_, ?_, fun _ => h3.le, fun _ => h3.ge⟩
    · rw [sub_nonneg, one_le_div hs0]; exact h1.le
    · rw [sub_le_iff_le_add, div_le_iff₀ hs0]; linarith

lemma fade_mono (hs : 0 ≤ s) (hh : h ≤ h') : fade s h ≤ fade s h' := by
  obtain ⟨h1, h2, h3, h4⟩ := fade_spec (h := h) hs
  obtain ⟨h1', h2', h3', h4'⟩ := fade_spec (h := h') hs
  by_contra hlt
  push Not at hlt
  have h5 := h3 (h1'.trans_lt hlt)
  have h6 := h4' (hlt.trans_le h2)
  have h7 : s = 0 := by
    by_contra hne
    have : 0 < s := lt_of_le_of_ne hs (Ne.symm hne)
    nlinarith
  have h8 : h ≤ s := by rw [h7] at h5 h6 ⊢; linarith
  rw [fade_of_le h8] at hlt
  linarith

lemma fade_sub_le (hs : 0 ≤ s) (hs' : 0 ≤ s') (hε : 0 ≤ ε) (h1 : |h - h'| ≤ 2 * ε)
    (h2 : |s - s'| ≤ 2 * ε) : |fade s h - fade s' h'| * s' ≤ 6 * ε := by
  obtain ⟨a1, a2, a3, a4⟩ := fade_spec (h := h) hs
  obtain ⟨b1, b2, b3, b4⟩ := fade_spec (h := h') hs'
  rw [abs_le] at h1 h2
  rcases lt_trichotomy (fade s h) (fade s' h') with h | h | h
  · have c1 := a4 (h.trans_le b2)
    have c2 := b3 (a1.trans_lt h)
    rw [abs_of_neg (by linarith)]
    nlinarith
  · rw [h]; simpa using hε
  · have c1 := a3 (b1.trans_lt h)
    have c2 := b4 (h.trans_le a2)
    rw [abs_of_pos (by linarith)]
    nlinarith

end Fade

/-! ## Properties of the representatives -/

section Properties

variable {d : ι → ι → ℝ} {x : ι → E} {s : ℝ}

lemma step_G (s h : ℝ) (a b : ι) (Z : State ι E) (i : ι) :
    (step s h a b Z).G i = Z.G i + (1 - fade s h) • ((step s h a b Z).F i - Z.F i) := by
  unfold step
  split_ifs with h1
  · simp
  · by_cases hi : i ∈ Z.K a ∪ Z.K b <;> simp [hi]

lemma step_jump {t h : ℝ} {a b : ι} {Z : State ι E} (H : Inv x t Z) (hth : t ≤ h) (hh : 0 ≤ h)
    (hx : ‖x a - x b‖ ≤ h) (i : ι) :
    ‖(step s h a b Z).F i - Z.F i‖ ≤ (step s h a b Z).S i - Z.S i := by
  by_cases hab : b ∈ Z.K a
  · simp [Inv.step_pos hab]
  rw [step_neg hab]
  by_cases hi : i ∈ Z.K a ∪ Z.K b
  · simp only [hi, ite_true]
    rcases Finset.mem_union.1 hi with hi | hi
    · rw [H.fcls _ _ hi, H.scls _ _ hi]
      linarith [H.merge_sub hh hx]
    · rw [H.fcls _ _ hi, H.scls _ _ hi,
        (H.mono hth).merge_symm hh (Inv.zero_of_norm_le hx)]
      linarith [H.merge_sub hh (by rwa [norm_sub_rev] : ‖x b - x a‖ ≤ h)]
  · simp [hi]

/-- Joined labels with the same average keep the same average. -/
lemma run_joined_eq (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (l : List (ι × ι)) {a b : ι} :
    ∀ (t : ℝ) (Z : State ι E), Inv x t Z → Ordered d l → (∀ f ∈ l, t ≤ d f.1 f.2) →
      b ∈ Z.K a → Z.G a = Z.G b → (run d s l Z).G a = (run d s l Z).G b := by
  induction l with
  | nil => intro t Z _ _ _ _ h; exact h
  | cons f l ih =>
    intro t Z H hl ht hab hG
    have hl' := List.pairwise_cons.1 hl
    have I := H.step_inv (s := s) (ht f List.mem_cons_self) ((norm_nonneg _).trans (hxd _ _))
      (hxd f.1 f.2)
    have hab' := H.step_joined (s := s) (h := d f.1 f.2) (a := f.1) (b := f.2) hab
    refine ih _ _ I hl'.2 hl'.1 hab' ?_
    rw [step_G, step_G _ _ _ _ _ b, hG, I.fcls _ _ hab', H.fcls _ _ hab]

/-- Labels at distance at most the cut scale have the same average. -/
lemma run_eq_of_le (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (l : List (ι × ι)) {e : ι × ι}
    (hs : d e.1 e.2 ≤ s) :
    ∀ (t : ℝ) (Z : State ι E), Inv x t Z → Ordered d l → (∀ f ∈ l, t ≤ d f.1 f.2) →
      e ∈ l → (∀ i, Z.G i = Z.F i) → (run d s l Z).G e.1 = (run d s l Z).G e.2 := by
  induction l with
  | nil => intro t Z _ _ _ h; simp at h
  | cons f l ih =>
    intro t Z H hl ht he hG
    have hl' := List.pairwise_cons.1 hl
    have I := H.step_inv (s := s) (ht f List.mem_cons_self) ((norm_nonneg _).trans (hxd _ _))
      (hxd f.1 f.2)
    have hfe : d f.1 f.2 ≤ d e.1 e.2 := by
      rcases List.mem_cons.1 he with rfl | h
      · exact le_rfl
      · exact hl'.1 e h
    have hG' : ∀ i, (step s (d f.1 f.2) f.1 f.2 Z).G i = (step s (d f.1 f.2) f.1 f.2 Z).F i := by
      intro i
      rw [step_G, fade_of_le (hfe.trans hs), hG]; simp
    rcases List.mem_cons.1 he with rfl | h
    · refine run_joined_eq hxd l _ _ I hl'.2 hl'.1 H.step_self_joined ?_
      rw [hG', hG', I.fcls _ _ H.step_self_joined]
    · exact ih _ _ I hl'.2 hl'.1 h hG'

/-- At cut scale zero nothing moves. -/
lemma run_fixed (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (l : List (ι × ι)) :
    ∀ (t : ℝ) (Z : State ι E), 0 ≤ t → Inv x t Z → Ordered d l → (∀ f ∈ l, t ≤ d f.1 f.2) →
      (∀ i, Z.G i = x i) → ∀ i, (run d 0 l Z).G i = x i := by
  induction l with
  | nil => intro t Z _ _ _ _ h; exact h
  | cons f l ih =>
    intro t Z h0 H hl ht hG
    have hl' := List.pairwise_cons.1 hl
    have htf := ht f List.mem_cons_self
    have I := H.step_inv (s := 0) htf (h0.trans htf) (hxd f.1 f.2)
    refine ih _ _ (h0.trans htf) I hl'.2 hl'.1 fun i => ?_
    rw [step_G, hG]
    rcases (h0.trans htf).eq_or_lt with h1 | h1
    · have ht0 : t = 0 := le_antisymm (h1 ▸ htf) h0
      subst ht0
      rw [← h1] at I ⊢
      rw [I.zero_F (I.self i), H.zero_F (H.self i)]; simp
    · have : fade 0 (d f.1 f.2) = 1 := by
        rw [fade, if_neg (not_le.2 h1), if_pos (by simpa using h1.le)]
      simp [this]

/-- The averages are convex combinations of the positions. -/
lemma run_mem_convexHull (hd : ∀ i j, 0 ≤ d i j) (hs : 0 ≤ s) (l : List (ι × ι)) :
    ∀ (φ : ℝ) (Z : State ι E), 0 ≤ φ → φ ≤ 1 → (∀ f ∈ l, φ ≤ fade s (d f.1 f.2)) →
      Ordered d l → (∀ i, 0 ≤ Z.S i) → (∀ i, Z.F i ∈ convexHull ℝ (Set.range x)) →
      (∀ i, ∃ q ∈ convexHull ℝ (Set.range x), Z.G i = φ • q + (1 - φ) • Z.F i) →
      ∀ i, (run d s l Z).G i ∈ convexHull ℝ (Set.range x) := by
  have hc := convex_convexHull ℝ (Set.range x)
  induction l with
  | nil =>
    intro φ Z h0 h1 _ _ _ hF hG i
    obtain ⟨q, hq, h⟩ := hG i
    rw [run_nil, h]
    exact hc hq (hF i) h0 (by linarith) (by ring)
  | cons f l ih =>
    intro φ Z h0 h1 hφ hl hS hF hG
    have hl' := List.pairwise_cons.1 hl
    have hφf := hφ f List.mem_cons_self
    obtain ⟨-, hφ1, -, -⟩ := fade_spec (h := d f.1 f.2) hs
    refine ih (fade s (d f.1 f.2)) (step s (d f.1 f.2) f.1 f.2 Z) (h0.trans hφf) hφ1
      (fun g hg => fade_mono hs (hl'.1 g hg)) hl'.2 ?_ ?_ ?_
    · intro i
      by_cases hab : f.2 ∈ Z.K f.1
      · rw [Inv.step_pos hab]; exact hS i
      · rw [step_neg hab]
        dsimp only
        split_ifs
        · linarith [hS f.1, hS f.2, hd f.1 f.2]
        · exact hS i
    · intro i
      by_cases hab : f.2 ∈ Z.K f.1
      · rw [Inv.step_pos hab]; exact hF i
      · rw [step_neg hab]
        dsimp only
        split_ifs
        · have hw := weight_nonneg (hd f.1 f.2) (hS f.1) (hS f.2)
          have hw' := weight_le_one (hd f.1 f.2) (hS f.1) (hS f.2)
          have := hc (hF f.1) (hF f.2) (sub_nonneg.2 hw') hw (by ring)
          convert this using 1
          unfold mergeF
          module
        · exact hF i
    · intro i
      obtain ⟨q, hq, h⟩ := hG i
      obtain ⟨q', hq', h'⟩ := hc.exists_mem_add_smul_eq hq (hF i) h0 (sub_nonneg.2 hφf)
      refine ⟨q', hq', ?_⟩
      rw [add_sub_cancel] at h'
      rw [step_G, h, h']
      module

end Properties

/-! ## Finite differences for a fixed edge order -/

section Compare

variable [Fintype ι]

/-- Comparison of two states obtained from the same edge list.  Here `s'` is the cut scale of the
second state and `φ` is the current weight `fade` of the first one. -/
structure Close (ε s' φ : ℝ) (Z Z' : State ι E) : Prop where
  K : Z.K = Z'.K
  S : ∀ i, |Z.S i - Z'.S i| ≤ 2 * ε * ((Z.K i).card - 1)
  F : ∀ i, ‖Z.F i - Z'.F i‖ ≤ ε + 2 * ε * ((Z.K i).card - 1)
  G : ∀ i, ∃ u r : E, ∃ w : ℝ, ‖u‖ ≤ φ * (ε + 2 * ε * (Fintype.card ι - 1)) ∧ ‖r‖ ≤ w ∧
    w * s' ≤ 6 * ε * Z'.S i ∧ w ≤ 12 * ε * (Fintype.card ι - 1) ∧
    Z.G i - Z'.G i = u + (1 - φ) • (Z.F i - Z'.F i) + r

omit [DecidableEq ι] in
lemma card_sub_one_le (A : Finset ι) : (A.card : ℝ) - 1 ≤ Fintype.card ι - 1 := by
  have : (A.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ A
  linarith

lemma weight_sub_le {h h' p p' q q' : ℝ} (hh : 0 ≤ h) (hp : 0 ≤ p) (hq : 0 ≤ q) (hh' : 0 ≤ h')
    (hp' : 0 ≤ p') (hq' : 0 ≤ q') :
    |weight h p q - weight h' p' q'| * (p + h + q) ≤
      weight h' p' q' * |(h + p) - (h' + p')| +
        (1 - weight h' p' q') * |(h + q) - (h' + q')| := by
  have hw := weight_nonneg hh' hp' hq'
  have hw' := weight_le_one hh' hp' hq'
  have a1 := abs_nonneg ((h + p) - (h' + p'))
  have a2 := abs_nonneg ((h + q) - (h' + q'))
  rcases (show 0 ≤ 2 * h + p + q by positivity).eq_or_lt with h0 | h0
  · have : p + h + q = 0 := by linarith
    rw [this, mul_zero]
    exact add_nonneg (mul_nonneg hw a1) (mul_nonneg (sub_nonneg.2 hw') a2)
  rcases (show 0 ≤ 2 * h' + p' + q' by positivity).eq_or_lt with h1 | h1
  · have e1 : h' = 0 := by linarith
    have e2 : q' = 0 := by linarith
    have e3 : p' = 0 := by linarith
    have e4 : weight h' p' q' = 0 := by simp [weight, e1, e2]
    rw [e4, sub_zero, abs_of_nonneg (weight_nonneg hh hp hq), e1, e2]
    simp only [zero_mul, sub_zero, one_mul, zero_add, add_zero]
    exact (weight_mul_le hh hp hq).trans (le_abs_self _)
  · have key : weight h p q - weight h' p' q' =
        (-(weight h' p' q' * ((h + p) - (h' + p'))) +
          (1 - weight h' p' q') * ((h + q) - (h' + q'))) / (2 * h + p + q) := by
      have e1 : weight h p q * (2 * h + p + q) = h + q := div_mul_cancel₀ _ h0.ne'
      have e2 : weight h' p' q' * (2 * h' + p' + q') = h' + q' := div_mul_cancel₀ _ h1.ne'
      rw [eq_div_iff h0.ne']
      linear_combination e1 - e2
    have h2 : |weight h p q - weight h' p' q'| * (2 * h + p + q) ≤
        weight h' p' q' * |(h + p) - (h' + p')| +
          (1 - weight h' p' q') * |(h + q) - (h' + q')| := by
      rw [key, abs_div, abs_of_pos h0, div_mul_cancel₀ _ h0.ne']
      refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_mul, abs_mul, abs_of_nonneg hw, abs_of_nonneg (sub_nonneg.2 hw')]
    exact (mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)).trans h2

variable {x x' : ι → E} {t t' h h' s s' ε φ : ℝ} {Z Z' : State ι E} {a b : ι}

lemma merge_close (H : Inv x t Z) (H' : Inv x' t' Z') (hh : 0 ≤ h) (hh' : 0 ≤ h')
    (hx : ‖x a - x b‖ ≤ h) (hd : |h - h'| ≤ 2 * ε) {p q : ℝ}
    (hSa : |Z.S a - Z'.S a| ≤ 2 * ε * p) (hSb : |Z.S b - Z'.S b| ≤ 2 * ε * q)
    (hFa : ‖Z.F a - Z'.F a‖ ≤ ε + 2 * ε * p) (hFb : ‖Z.F b - Z'.F b‖ ≤ ε + 2 * ε * q) :
    ‖mergeF h a b Z - mergeF h' a b Z'‖ ≤ ε + 2 * ε * (p + q + 1) := by
  set W := weight h (Z.S a) (Z.S b) with hW
  set W' := weight h' (Z'.S a) (Z'.S b) with hW'
  have w0 : 0 ≤ W' := weight_nonneg hh' (H'.nonneg a) (H'.nonneg b)
  have w1 : 0 ≤ 1 - W' := sub_nonneg.2 (weight_le_one hh' (H'.nonneg a) (H'.nonneg b))
  have e : mergeF h a b Z - mergeF h' a b Z' =
      (1 - W') • (Z.F a - Z'.F a) + W' • (Z.F b - Z'.F b) + (W - W') • (Z.F b - Z.F a) := by
    simp only [mergeF, ← hW, ← hW']
    module
  have h1 : ‖(W - W') • (Z.F b - Z.F a)‖ ≤
      W' * (2 * ε + 2 * ε * p) + (1 - W') * (2 * ε + 2 * ε * q) := by
    rw [norm_smul, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_left (H.dist_le hx) (abs_nonneg _)).trans
      ((weight_sub_le hh (H.nonneg a) (H.nonneg b) hh' (H'.nonneg a) (H'.nonneg b)).trans ?_)
    refine add_le_add (mul_le_mul_of_nonneg_left ?_ w0) (mul_le_mul_of_nonneg_left ?_ w1)
    · rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add hd hSa)
    · rw [add_sub_add_comm]; exact (abs_add_le _ _).trans (add_le_add hd hSb)
  rw [e]
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg w0, Real.norm_of_nonneg w1]
  have h2 := mul_le_mul_of_nonneg_left hFa w1
  have h3 := mul_le_mul_of_nonneg_left hFb w0
  linarith

lemma Close.step (C : Close ε s' φ Z Z') (H : Inv x t Z) (H' : Inv x' t' Z') (hth : t ≤ h)
    (hth' : t' ≤ h') (hh : 0 ≤ h) (hh' : 0 ≤ h') (hx : ‖x a - x b‖ ≤ h)
    (hx' : ‖x' a - x' b‖ ≤ h') (hε : 0 ≤ ε) (hs' : 0 ≤ s') (hd : |h - h'| ≤ 2 * ε)
    (hφ : φ ≤ fade s h) (hf : |fade s h - fade s' h'| * s' ≤ 6 * ε)
    (hne : fade s h ≠ fade s' h' → h' ≤ 2 * s') :
    Close ε s' (fade s h) (step s h a b Z) (step s' h' a b Z') := by
  have I := H.step_inv (s := s) hth hh hx
  have I' := H'.step_inv (s := s') hth' hh' hx'
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold KovalevLipschitzClustering.step
    rw [C.K]
    split_ifs
    · exact C.K
    · rfl
  · intro i
    by_cases hab : b ∈ Z.K a
    · rw [Inv.step_pos hab, Inv.step_pos (C.K ▸ hab)]; exact C.S i
    · rw [step_neg hab, step_neg (C.K ▸ hab), ← C.K]
      by_cases hi : i ∈ Z.K a ∪ Z.K b
      · simp only [hi, ite_true, Finset.card_union_of_disjoint (H.disj hab), Nat.cast_add]
        have h1 := abs_le.1 (C.S a)
        have h2 := abs_le.1 (C.S b)
        have h3 := abs_le.1 hd
        rw [abs_le]; constructor <;> linarith
      · simp only [hi, ite_false]; exact C.S i
  · intro i
    by_cases hab : b ∈ Z.K a
    · rw [Inv.step_pos hab, Inv.step_pos (C.K ▸ hab)]; exact C.F i
    · rw [step_neg hab, step_neg (C.K ▸ hab), ← C.K]
      by_cases hi : i ∈ Z.K a ∪ Z.K b
      · simp only [hi, ite_true, Finset.card_union_of_disjoint (H.disj hab), Nat.cast_add]
        refine (merge_close H H' hh hh' hx hd (C.S a) (C.S b) (C.F a) (C.F b)).trans (le_of_eq ?_)
        ring
      · simp only [hi, ite_false]; exact C.F i
  · intro i
    obtain ⟨u, r, w, hu, hr, hws, hw, hG⟩ := C.G i
    have hj := step_jump (s := s') H' hth' hh' hx' i
    set δ := (KovalevLipschitzClustering.step s' h' a b Z').F i - Z'.F i with hδ
    set c := (KovalevLipschitzClustering.step s' h' a b Z').S i - Z'.S i with hc
    have hc0 : 0 ≤ c := (norm_nonneg _).trans hj
    have hm := card_sub_one_le (Z.K i)
    have hws' : (w + |fade s h - fade s' h'| * c) * s' ≤
        6 * ε * (KovalevLipschitzClustering.step s' h' a b Z').S i := by
      have := mul_le_mul_of_nonneg_right hf hc0
      have e : (KovalevLipschitzClustering.step s' h' a b Z').S i = c + Z'.S i := by rw [hc]; ring
      rw [e]
      linarith
    refine ⟨u + (fade s h - φ) • (Z.F i - Z'.F i), r + (fade s' h' - fade s h) • δ,
      w + |fade s h - fade s' h'| * c, ?_, ?_, hws', ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hφ)]
      have h1 : ‖Z.F i - Z'.F i‖ ≤ ε + 2 * ε * (Fintype.card ι - 1) :=
        (C.F i).trans (by gcongr)
      have h2 := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 hφ)
      linarith
    · refine (norm_add_le _ _).trans (add_le_add hr ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    · by_cases heq : fade s h = fade s' h'
      · rw [heq]; simpa using hw
      · have h1 := hne heq
        have h2 := I'.le i
        have h3 := card_sub_one_le ((KovalevLipschitzClustering.step s' h' a b Z').K i)
        have h4 : (0 : ℝ) ≤ ((KovalevLipschitzClustering.step s' h' a b Z').K i).card - 1 := by
          have : (1 : ℝ) ≤ ((KovalevLipschitzClustering.step s' h' a b Z').K i).card := by
            exact_mod_cast Finset.card_pos.2 ⟨i, I'.self i⟩
          linarith
        have h5 : (KovalevLipschitzClustering.step s' h' a b Z').S i ≤
            (Fintype.card ι - 1) * (2 * s') :=
          h2.trans (mul_le_mul h3 h1 hh' (h4.trans h3))
        rcases hs'.eq_or_lt with h6 | h6
        · have h7 : c ≤ 0 := by
            have h8 : ((Fintype.card ι : ℝ) - 1) * (2 * s') = 0 := by rw [← h6]; ring
            have := H'.nonneg i
            rw [hc]; linarith
          rw [le_antisymm h7 hc0]; simpa using hw
        · refine le_of_mul_le_mul_right (hws'.trans ?_) h6
          have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ 6 * ε)
          linarith
    · rw [step_G, step_G]
      have e1 : Z.G i = Z'.G i + (u + (1 - φ) • (Z.F i - Z'.F i) + r) := by rw [← hG]; abel
      rw [e1, hδ]
      module

variable {d d' : ι → ι → ℝ}

lemma run_close (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (hxd' : ∀ i j, ‖x' i - x' j‖ ≤ d' i j)
    (hε : 0 ≤ ε) (hs : 0 ≤ s) (hs' : 0 ≤ s') (hd : ∀ i j, |d i j - d' i j| ≤ 2 * ε)
    (hss : |s - s'| ≤ 2 * ε) (l : List (ι × ι)) :
    ∀ (t t' φ : ℝ) (Z Z' : State ι E), Inv x t Z → Inv x' t' Z' → Close ε s' φ Z Z' →
      Ordered d l → Ordered d' l → (∀ f ∈ l, t ≤ d f.1 f.2) → (∀ f ∈ l, t' ≤ d' f.1 f.2) →
      0 ≤ φ → φ ≤ 1 → (∀ f ∈ l, φ ≤ fade s (d f.1 f.2)) →
      (∀ f ∈ l, fade s (d f.1 f.2) ≠ fade s' (d' f.1 f.2) → d' f.1 f.2 ≤ 2 * s') →
      ∀ i, ‖(run d s l Z).G i - (run d' s' l Z').G i‖ ≤
        (1 + 14 * ((Fintype.card ι : ℝ) - 1)) * ε := by
  induction l with
  | nil =>
    intro t t' φ Z Z' H _ C _ _ _ _ h0 h1 _ _ i
    obtain ⟨u, r, w, hu, hr, -, hw, hG⟩ := C.G i
    rw [run_nil, run_nil, hG]
    have h2 : ‖Z.F i - Z'.F i‖ ≤ ε + 2 * ε * (Fintype.card ι - 1) := by
      have := card_sub_one_le (Z.K i)
      exact (C.F i).trans (by gcongr)
    refine norm_add₃_le.trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h1)]
    have := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 h1)
    linarith
  | cons f l ih =>
    intro t t' φ Z Z' H H' C hl hl' ht ht' h0 h1 hφ hne
    have hm : f ∈ f :: l := List.mem_cons_self
    have hl1 := List.pairwise_cons.1 hl
    have hl1' := List.pairwise_cons.1 hl'
    have a0 := (norm_nonneg _).trans (hxd f.1 f.2)
    have a0' := (norm_nonneg _).trans (hxd' f.1 f.2)
    obtain ⟨b0, b1, -, -⟩ := fade_spec (h := d f.1 f.2) hs
    rw [run_cons, run_cons]
    exact ih _ _ _ _ _ (H.step_inv (ht f hm) a0 (hxd _ _)) (H'.step_inv (ht' f hm) a0' (hxd' _ _))
      (C.step H H' (ht f hm) (ht' f hm) a0 a0' (hxd _ _) (hxd' _ _) hε hs' (hd _ _) (hφ f hm)
        (fade_sub_le hs hs' hε (hd _ _) hss) (hne f hm))
      hl1.2 hl1'.2 hl1.1 hl1'.1 b0 b1 (fun g hg => fade_mono hs (hl1.1 g hg))
      (fun g hg => hne g (List.mem_cons_of_mem _ hg))

/-- The estimate for two configurations with the same edge order. -/
lemma run_start_close (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j) (hxd' : ∀ i j, ‖x' i - x' j‖ ≤ d' i j)
    (hx : ∀ i, ‖x i - x' i‖ ≤ ε) (hs : 0 ≤ s) (hs' : 0 ≤ s')
    (hd : ∀ i j, |d i j - d' i j| ≤ 2 * ε) (hss : |s - s'| ≤ 2 * ε) {l : List (ι × ι)}
    (hl : Ordered d l) (hl' : Ordered d' l) (i : ι) :
    ‖(run d s l (start x)).G i - (run d' s' l (start x')).G i‖ ≤
      (1 + 14 * ((Fintype.card ι : ℝ) - 1)) * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hx i)
  have hcard : (0 : ℝ) ≤ Fintype.card ι - 1 := by
    simpa using card_sub_one_le ({i} : Finset ι)
  have aux : ∀ {x x' : ι → E} {s s' : ℝ} (_ : ∀ i, ‖x i - x' i‖ ≤ ε),
      Close ε s' 0 (start x) (start x') := by
    intro x x' s s' hx
    refine ⟨rfl, by simp [start], by simpa [start] using hx, fun i => ⟨0, 0, 0, ?_⟩⟩
    refine ⟨by simp, by simp, by simp [start], by positivity, by simp [start]⟩
  have hf0 : ∀ {s : ℝ} (h : ℝ), 0 ≤ s → 0 ≤ fade s h := fun h hs => (fade_spec hs).1
  have h0 : ∀ i j, 0 ≤ d i j := fun i j => (norm_nonneg _).trans (hxd i j)
  have h0' : ∀ i j, 0 ≤ d' i j := fun i j => (norm_nonneg _).trans (hxd' i j)
  by_cases hA : ∀ f ∈ l, fade s (d f.1 f.2) ≠ fade s' (d' f.1 f.2) → d' f.1 f.2 ≤ 2 * s'
  · exact run_close hxd hxd' hε hs hs' hd hss l 0 0 0 _ _ (start_inv x) (start_inv x')
      (aux (s := s) hx) hl hl' (fun _ _ => h0 _ _) (fun _ _ => h0' _ _) le_rfl zero_le_one
      (fun _ _ => hf0 _ hs) hA i
  have hone : ∀ {s h : ℝ}, 0 ≤ s → 2 * s < h → fade s h = 1 := fun hs h => by
    rw [fade, if_neg (by linarith), if_pos h.le]
  have hB : ∀ f ∈ l, fade s' (d' f.1 f.2) ≠ fade s (d f.1 f.2) → d f.1 f.2 ≤ 2 * s := by
    intro g hg hgne
    push Not at hA
    obtain ⟨f, hf, hfne, hf2⟩ := hA
    by_contra hg2
    push Not at hg2
    let R : ι × ι → ι × ι → Prop := fun e f =>
      (d e.1 e.2 ≤ d f.1 f.2 ∧ d' e.1 e.2 ≤ d' f.1 f.2) ∨
        (d f.1 f.2 ≤ d e.1 e.2 ∧ d' f.1 f.2 ≤ d' e.1 e.2)
    have : Std.Symm R := ⟨fun _ _ h => h.symm⟩
    have hR : l.Pairwise R := (hl.and hl').imp fun h => Or.inl h
    rcases List.Pairwise.forall_of_forall (R := R) (fun _ _ => Or.inl ⟨le_rfl, le_rfl⟩) hR hf hg with h | h
    · exact hgne ((hone hs' (hf2.trans_le h.2)).trans (hone hs hg2).symm)
    · exact hfne ((hone hs (hg2.trans_le h.1)).trans (hone hs' hf2).symm)
  rw [norm_sub_rev]
  exact run_close hxd' hxd hε hs' hs (fun i j => by rw [abs_sub_comm]; exact hd i j)
    (by rwa [abs_sub_comm]) l 0 0 0 _ _ (start_inv x') (start_inv x)
    (aux (s := s') fun i => by rw [norm_sub_rev]; exact hx i) hl' hl (fun _ _ => h0' _ _)
    (fun _ _ => h0 _ _) le_rfl zero_le_one (fun _ _ => hf0 _ hs') hB i

end Compare

/-! ## Moving the configuration along a segment -/

/-- A map on `[0, 1]` that is `L`-Lipschitz on each member of a finite closed cover satisfies
the same bound between the endpoints. -/
lemma norm_sub_le_of_cover {σ : Type*} [Finite σ] {f : ℝ → E} {C : σ → Set ℝ}
    (hC : ∀ j, IsClosed (C j)) (hcov : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ j, τ ∈ C j) {L : ℝ}
    (hL : ∀ j, ∀ u ∈ C j ∩ Set.Icc 0 1, ∀ v ∈ C j ∩ Set.Icc 0 1, ‖f u - f v‖ ≤ L * |u - v|) :
    ‖f 1 - f 0‖ ≤ L := by
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    have h1 : ContinuousOn f (⋃ j, C j ∩ Set.Icc 0 1) := by
      refine (locallyFinite_of_finite _).continuousOn_iUnion
        (fun j => (hC j).inter isClosed_Icc) fun j => ?_
      refine LipschitzOnWith.continuousOn (K := L.toNNReal)
        (LipschitzOnWith.of_dist_le_mul fun u hu v hv => ?_)
      rw [dist_eq_norm, Real.dist_eq]
      exact (hL j u hu v hv).trans
        (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal L) (abs_nonneg _))
    refine h1.mono fun τ hτ => ?_
    obtain ⟨j, hj⟩ := hcov τ hτ
    exact Set.mem_iUnion.2 ⟨j, hj, hτ⟩
  have key : Set.Icc (0 : ℝ) 1 ⊆ {τ | ‖f τ - f 0‖ ≤ L * τ} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ (by simp) ?_
    · rw [Set.inter_comm]
      exact ((hcont.sub continuousOn_const).norm.prodMk
        (continuousOn_const.mul continuousOn_id)).preimage_isClosed_of_isClosed isClosed_Icc
          (OrderClosedTopology.isClosed_le')
    · rintro τ ⟨hτ, h0, h1⟩
      have hev : ∀ᶠ u in nhds τ, ∀ j, u ∈ C j → τ ∈ C j := by
        rw [Filter.eventually_all]
        intro j
        by_cases h : τ ∈ C j
        · exact Filter.Eventually.of_forall fun _ _ => h
        · filter_upwards [(hC j).isOpen_compl.mem_nhds h] with u hu hu'
          exact absurd hu' hu
      filter_upwards [mem_nhdsWithin_of_mem_nhds hev, Ioo_mem_nhdsGT h1] with u hu hu1
      have huI : u ∈ Set.Icc (0 : ℝ) 1 := ⟨h0.trans hu1.1.le, hu1.2.le⟩
      obtain ⟨j, hj⟩ := hcov u huI
      have h2 := hL j u ⟨hj, huI⟩ τ ⟨hu j hj, h0, h1.le⟩
      rw [abs_of_pos (sub_pos.2 hu1.1)] at h2
      have h3 := norm_sub_le_norm_sub_add_norm_sub (f u) (f τ) (f 0)
      simp only [Set.mem_ofPred_eq] at hτ ⊢
      linarith
  simpa using key (Set.right_mem_Icc.2 zero_le_one)

section Path

variable [Fintype ι]

open scoped Classical in
/-- All pairs of labels, ordered by distance. -/
noncomputable def sortedEdges (d : ι → ι → ℝ) : List (ι × ι) :=
  (Finset.univ : Finset (ι × ι)).toList.insertionSort fun e f => d e.1 e.2 ≤ d f.1 f.2

lemma sortedEdges_ordered (d : ι → ι → ℝ) : Ordered d (sortedEdges d) := by
  classical
  have : Std.Total fun e f : ι × ι => d e.1 e.2 ≤ d f.1 f.2 := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans (ι × ι) fun e f => d e.1 e.2 ≤ d f.1 f.2 := ⟨fun _ _ _ => le_trans⟩
  exact List.pairwise_insertionSort _ _

lemma sortedEdges_perm (d : ι → ι → ℝ) :
    (sortedEdges d).Perm (Finset.univ : Finset (ι × ι)).toList := List.perm_insertionSort _ _

lemma mem_sortedEdges (d : ι → ι → ℝ) (e : ι × ι) : e ∈ sortedEdges d :=
  (sortedEdges_perm d).mem_iff.2 (by simp)

/-- The averaged representative of each label. -/
noncomputable def rep (k : ℕ) (d : ι → ι → ℝ) (x : ι → E) : ι → E :=
  (run d (cutScale d k) (sortedEdges d) (start x)).G

lemma rep_eq {k : ℕ} {d : ι → ι → ℝ} {x : ι → E} (hxd : ∀ i j, ‖x i - x j‖ ≤ d i j)
    {l : List (ι × ι)} (hl : Ordered d l) (hc : ∀ e, e ∈ l) :
    rep k d x = (run d (cutScale d k) l (start x)).G := by
  rw [rep, run_start_eq hxd (sortedEdges_ordered d) hl (by simp [hc, mem_sortedEdges])]

/-- Moving each labelled point by at most `ε` moves its representative by at most
`(1 + 14 (m - 1)) ε`, where `m` is the number of labels. -/
theorem rep_sub_le {k : ℕ} (hk : 1 ≤ k) {x y : ι → E} {ε : ℝ} (hxy : ∀ i, ‖x i - y i‖ ≤ ε)
    (i : ι) :
    ‖rep k (fun i j => ‖x i - x j‖) x i - rep k (fun i j => ‖y i - y j‖) y i‖ ≤
      (1 + 14 * ((Fintype.card ι : ℝ) - 1)) * ε := by
  have : Nonempty ι := ⟨i⟩
  have hε : 0 ≤ ε := (norm_nonneg _).trans (hxy i)
  set D : ℝ → ι → ι → ℝ := fun τ i j => (1 - τ) * ‖y i - y j‖ + τ * ‖x i - x j‖ with hD
  set X : ℝ → ι → E := fun τ i => (1 - τ) • y i + τ • x i with hX
  have hXD : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∀ i j, ‖X τ i - X τ j‖ ≤ D τ i j := by
    intro τ hτ i j
    have e : X τ i - X τ j = (1 - τ) • (y i - y j) + τ • (x i - x j) := by
      simp only [hX]; module
    rw [e]
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hτ.1, Real.norm_of_nonneg (sub_nonneg.2 hτ.2)]
  have hDd : ∀ u v i j, |D u i j - D v i j| ≤ 2 * (ε * |u - v|) := by
    intro u v i j
    have e : D u i j - D v i j = (‖x i - x j‖ - ‖y i - y j‖) * (u - v) := by
      simp only [hD]; ring
    have h1 : |‖x i - x j‖ - ‖y i - y j‖| ≤ 2 * ε := by
      refine (abs_norm_sub_norm_le _ _).trans ?_
      have e : x i - x j - (y i - y j) = (x i - y i) - (x j - y j) := by abel
      rw [e]
      exact (norm_sub_le _ _).trans (by linarith [hxy i, hxy j])
    rw [e, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
  have hXX : ∀ u v i, ‖X u i - X v i‖ ≤ ε * |u - v| := by
    intro u v i
    have e : X u i - X v i = (u - v) • (x i - y i) := by simp only [hX]; module
    rw [e, norm_smul, Real.norm_eq_abs, mul_comm]
    exact mul_le_mul_of_nonneg_right (hxy i) (abs_nonneg _)
  let P : List (List (ι × ι)) := (Finset.univ : Finset (ι × ι)).toList.permutations
  have hfin : Finite {l // l ∈ P} := (List.finite_toSet P).to_subtype
  have hmem : ∀ l : {l // l ∈ P}, ∀ e, e ∈ l.1 := fun l e =>
    (List.mem_permutations.1 l.2).mem_iff.2 (by simp)
  have hDc : ∀ i j, Continuous fun τ => D τ i j := fun i j => by simp only [hD]; fun_prop
  have main := norm_sub_le_of_cover (f := fun τ => rep k (D τ) (X τ) i)
    (C := fun l : {l // l ∈ P} => {τ | Ordered (D τ) l.1})
    (L := (1 + 14 * ((Fintype.card ι : ℝ) - 1)) * ε) ?_ ?_ ?_
  · have e1 : D 1 = fun i j => ‖x i - x j‖ := by funext i j; simp [hD]
    have e0 : D 0 = fun i j => ‖y i - y j‖ := by funext i j; simp [hD]
    have f1 : X 1 = x := by funext i; simp [hX]
    have f0 : X 0 = y := by funext i; simp [hX]
    simpa only [e1, e0, f1, f0] using main
  · intro l
    simp only [Ordered, List.pairwise_iff_getElem, Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun b => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_le (hDc _ _) (hDc _ _)
  · intro τ _
    exact ⟨⟨sortedEdges (D τ), List.mem_permutations.2 (sortedEdges_perm _)⟩,
      sortedEdges_ordered _⟩
  · rintro l u ⟨hu, hu1⟩ v ⟨hv, hv1⟩
    rw [rep_eq (hXD u hu1) hu (hmem l), rep_eq (hXD v hv1) hv (hmem l), mul_assoc]
    exact run_start_close (hXD u hu1) (hXD v hv1) (hXX u v) (cutScale_nonneg _ _)
      (cutScale_nonneg _ _) (hDd u v)
      (cutScale_abs_sub_le hk (by positivity) (hDd u v)) hu hv i

end Path

/-! ## The retraction -/

section Retract

variable [DecidableEq E]

/-- The retraction on finite sets. -/
noncomputable def retract (k : ℕ) (A : Finset E) : Finset E :=
  Finset.univ.image (rep k (fun a b : A => ‖(a : E) - b‖) fun a : A => (a : E))

lemma retract_image [Fintype ι] (k : ℕ) (x : ι → E) :
    retract k (Finset.univ.image x) =
      Finset.univ.image (rep k (fun i j => ‖x i - x j‖) x) := by
  let π : ι → ↥(Finset.univ.image x) :=
    fun i => ⟨x i, Finset.mem_image_of_mem x (Finset.mem_univ i)⟩
  have hπ : Function.Surjective π := by
    rintro ⟨a, ha⟩
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨i, rfl⟩
  have key : ∀ i, rep k (fun i j => ‖x i - x j‖) x i =
      rep k (fun a b : ↥(Finset.univ.image x) => ‖(a : E) - b‖) (fun a => (a : E)) (π i) := by
    intro i
    have h1 := cutScale_pull (d := fun i j => ‖x i - x j‖)
      (d' := fun a b : ↥(Finset.univ.image x) => ‖(a : E) - b‖) hπ (fun _ _ => rfl)
      (fun a => by simp) k
    unfold rep
    rw [← h1]
    exact run_pull (y := fun a : ↥(Finset.univ.image x) => (a : E)) hπ Subtype.val_injective
      (fun _ _ => rfl) (sortedEdges_ordered _) (mem_sortedEdges _) (sortedEdges_ordered _)
      (mem_sortedEdges _) i
  ext e
  simp only [retract, Finset.mem_image, Finset.mem_univ, true_and, key]
  exact (hπ.exists (p := fun a => rep k (fun a b : ↥(Finset.univ.image x) => ‖(a : E) - b‖)
    (fun a => (a : E)) a = e))

lemma retract_nonempty (k : ℕ) {A : Finset E} (hA : A.Nonempty) : (retract k A).Nonempty := by
  have := hA.to_subtype
  exact Finset.univ_nonempty.image _

lemma retract_card_le {k : ℕ} (hk : 1 ≤ k) {A : Finset E} (hA : A.Nonempty) :
    (retract k A).card ≤ k := by
  have := hA.to_subtype
  obtain ⟨T, hT, h⟩ := covers_cutScale (fun a b : A => ‖(a : E) - b‖) hk
  refine (Finset.card_le_card fun e he => ?_).trans ((Finset.card_image_le
    (f := rep k (fun a b : A => ‖(a : E) - b‖) fun a : A => (a : E))).trans hT)
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨j, hj, hij⟩ := h i
  refine Finset.mem_image.2 ⟨j, hj, ?_⟩
  clear hj
  induction hij with
  | refl => rfl
  | tail _ hab ih =>
    rw [← ih]
    exact (run_eq_of_le (e := (_, _)) (fun _ _ => le_rfl) _ hab 0 _ (start_inv _)
      (sortedEdges_ordered _) (fun _ _ => norm_nonneg _) (mem_sortedEdges _ _)
      fun _ => rfl).symm

lemma retract_eq_self {k : ℕ} {A : Finset E} (hA : A.card ≤ k) : retract k A = A := by
  have h0 := cutScale_eq_zero (fun a b : A => ‖(a : E) - b‖) (k := k) (by simpa using hA)
  have h1 : rep k (fun a b : A => ‖(a : E) - b‖) (fun a : A => (a : E)) = fun a : A => (a : E) := by
    funext a
    rw [rep, h0]
    exact run_fixed (fun _ _ => le_rfl) _ 0 _ le_rfl (start_inv _) (sortedEdges_ordered _)
      (fun _ _ => norm_nonneg _) (fun _ => rfl) a
  rw [retract, h1]
  ext e
  simp

lemma retract_subset_convexHull (k : ℕ) (A : Finset E) :
    (retract k A : Set E) ⊆ convexHull ℝ (A : Set E) := by
  intro e he
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
  have hs := cutScale_nonneg (fun a b : A => ‖(a : E) - b‖) k
  have h := run_mem_convexHull (x := fun a : A => (a : E)) (fun a b => norm_nonneg ((a : E) - b))
    hs (sortedEdges fun a b : A => ‖(a : E) - b‖) 0 (start fun a : A => (a : E)) le_rfl zero_le_one
    (fun _ _ => (fade_spec hs).1) (sortedEdges_ordered _) (fun _ => le_rfl)
    (fun i => subset_convexHull ℝ _ ⟨i, rfl⟩)
    (fun i => ⟨i, subset_convexHull ℝ _ ⟨i, rfl⟩, by simp [start]⟩) i
  simpa [rep] using h

/-- Two nonempty finite sets with at most `n` points at Hausdorff distance `ε` are the two
projections of a relation with at most `2n - 1` pairs, each of length at most `ε`. -/
lemma exists_relation {A B : Finset E} (hA : A.Nonempty) (hB : B.Nonempty) :
    ∃ R : Finset (E × E), R.card + 1 ≤ A.card + B.card ∧ R.image Prod.fst = A ∧
      R.image Prod.snd = B ∧
      ∀ p ∈ R, ‖p.1 - p.2‖ ≤ Metric.hausdorffDist (A : Set E) (B : Set E) := by
  have near : ∀ {A B : Finset E}, A.Nonempty → B.Nonempty → ∀ a ∈ A, ∃ b ∈ B,
      ‖a - b‖ ≤ Metric.hausdorffDist (A : Set E) (B : Set E) := by
    intro A B hA hB a ha
    obtain ⟨b, hb, h⟩ := B.finite_toSet.isCompact.exists_infDist_eq_dist hB a
    refine ⟨b, hb, ?_⟩
    rw [← dist_eq_norm, ← h]
    exact Metric.infDist_le_hausdorffDist_of_mem ha
      (Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hA hB
        A.finite_toSet.isBounded B.finite_toSet.isBounded)
  have near' : ∀ b ∈ B, ∃ a ∈ A, ‖a - b‖ ≤ Metric.hausdorffDist (A : Set E) (B : Set E) := by
    intro b hb
    obtain ⟨a, ha, h⟩ := near hB hA b hb
    exact ⟨a, ha, by rwa [norm_sub_rev, Metric.hausdorffDist_comm]⟩
  obtain ⟨a₀, ha₀⟩ := hA
  obtain ⟨b₀, hb₀, h₀⟩ := near ⟨a₀, ha₀⟩ hB a₀ ha₀
  choose! φ hφ hφ' using near ⟨a₀, ha₀⟩ hB
  choose! ψ hψ hψ' using near'
  let φ' := Function.update φ a₀ b₀
  have hφ1 : ∀ a ∈ A, φ' a ∈ B ∧
      ‖a - φ' a‖ ≤ Metric.hausdorffDist (A : Set E) (B : Set E) := by
    intro a ha
    by_cases h : a = a₀
    · subst h; simpa [φ'] using ⟨hb₀, h₀⟩
    · simpa [φ', h] using ⟨hφ a ha, hφ' a ha⟩
  refine ⟨A.image (fun a => (a, φ' a)) ∪ (B.erase b₀).image fun b => (ψ b, b), ?_, ?_, ?_, ?_⟩
  · have h1 := Finset.card_union_le (A.image fun a => (a, φ' a))
      ((B.erase b₀).image fun b => (ψ b, b))
    have h2 := Finset.card_image_le (s := A) (f := fun a => (a, φ' a))
    have h3 := Finset.card_image_le (s := B.erase b₀) (f := fun b => (ψ b, b))
    have h4 := Finset.card_erase_add_one hb₀
    omega
  · ext a
    simp only [Finset.image_union, Finset.image_image, Finset.mem_union, Finset.mem_image,
      Function.comp_apply, exists_eq_right, Finset.mem_erase]
    constructor
    · rintro (h | ⟨b, ⟨-, hb⟩, rfl⟩)
      · exact h
      · exact hψ b hb
    · exact Or.inl
  · ext b
    simp only [Finset.image_union, Finset.image_image, Finset.mem_union, Finset.mem_image,
      Function.comp_apply, exists_eq_right, Finset.mem_erase]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨-, hb⟩)
      · exact (hφ1 a ha).1
      · exact hb
    · intro hb
      by_cases h : b = b₀
      · exact Or.inl ⟨a₀, ha₀, by simp [φ', h]⟩
      · exact Or.inr ⟨h, hb⟩
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hp
      exact (hφ1 a ha).2
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hp
      exact hψ' b (Finset.mem_of_mem_erase hb)

/-- The Lipschitz estimate, with the constant that the argument gives. -/
theorem hausdorffDist_retract_le {k n : ℕ} (hk : 1 ≤ k) {A B : Finset E} (hA : A.Nonempty)
    (hB : B.Nonempty) (hAn : A.card ≤ n) (hBn : B.card ≤ n) :
    Metric.hausdorffDist (retract k A : Set E) (retract k B : Set E) ≤
      (1 + 28 * ((n : ℝ) - 1)) * Metric.hausdorffDist (A : Set E) (B : Set E) := by
  obtain ⟨R, hR, h1, h2, h3⟩ := exists_relation hA hB
  set ε := Metric.hausdorffDist (A : Set E) (B : Set E) with hε
  have hε0 : 0 ≤ ε := Metric.hausdorffDist_nonneg
  let x : R → E := fun p => p.1.1
  let y : R → E := fun p => p.1.2
  have hx : Finset.univ.image x = A := by
    rw [← h1]; ext a; simp [x]
  have hy : Finset.univ.image y = B := by
    rw [← h2]; ext a; simp [y]
  have hn : 1 ≤ n := (Finset.card_pos.2 hA).trans_le hAn
  have hc : (Fintype.card R : ℝ) - 1 ≤ 2 * ((n : ℝ) - 1) := by
    have : R.card + 1 ≤ 2 * n := by omega
    have : (R.card : ℝ) + 1 ≤ 2 * n := by exact_mod_cast this
    rw [Fintype.card_coe]; linarith
  have key : ∀ i, dist (rep k (fun i j => ‖x i - x j‖) x i) (rep k (fun i j => ‖y i - y j‖) y i) ≤
      (1 + 28 * ((n : ℝ) - 1)) * ε := by
    intro i
    rw [dist_eq_norm]
    refine (rep_sub_le hk (fun p : R => h3 p.1 p.2) i).trans
      (mul_le_mul_of_nonneg_right (by linarith) hε0)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e1 := retract_image k x
  have e2 := retract_image k y
  rw [hx] at e1
  rw [hy] at e2
  rw [e1, e2]
  refine Metric.hausdorffDist_le_of_mem_dist (mul_nonneg (by linarith) hε0) ?_ ?_
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    exact ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)), key i⟩
  · intro e he
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 he)
    refine ⟨_, Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ i)), ?_⟩
    rw [dist_comm]; exact key i

end Retract

/-- The construction with the constant `1 + 28 (n - 1)` given by the finite-difference proof. -/
theorem linear_retraction_sharper {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (1 + 28 * ((n : ℝ) - 1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) := by
  classical
  exact ⟨fun A => ⟨retract k A.1, retract_nonempty k A.2.1, retract_card_le hk A.2.1⟩,
    fun A hA => retract_eq_self hA, fun A => retract_subset_convexHull k A.1,
    fun A B => hausdorffDist_retract_le hk A.2.1 B.2.1 A.2.2 B.2.2⟩

/-- **Linear Lipschitz clustering** (Kovalev's Questions 6.5 and 6.6).  For every real normed
space `E` and all `1 ≤ k < n` there is a retraction from the nonempty subsets of `E` with at most
`n` points onto those with at most `k` points which maps each set into its convex hull and is
Lipschitz with constant `2 + 32 (n - 1)` for the Hausdorff distance. -/
theorem linear_retraction {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ) - 1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) := by
  obtain ⟨r, h1, h2, h3⟩ := linear_retraction_sharper (E := E) k n hk
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast hk.trans hkn.le
  exact ⟨r, h1, h2, fun A B => (h3 A B).trans
    (mul_le_mul_of_nonneg_right (by linarith) Metric.hausdorffDist_nonneg)⟩

/-- The complex case, obtained by restricting the scalars to `ℝ`. -/
theorem linear_retraction_complex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : FiniteCluster E n → FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ) - 1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) :=
  linear_retraction k n hk hkn

end KovalevLipschitzClustering


theorem solution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k n : ℕ) (hk : 1 ≤ k) (hkn : k < n) :
    ∃ r : Prove2MeLipschitzClustering.FiniteCluster E n →
        Prove2MeLipschitzClustering.FiniteCluster E k,
      (∀ A, A.val.card ≤ k → (r A).val = A.val) ∧
      (∀ A, ((r A).val : Set E) ⊆ convexHull ℝ (A.val : Set E)) ∧
      ∀ A B, Metric.hausdorffDist ((r A).val : Set E) ((r B).val : Set E) ≤
        (2 + 32 * ((n : ℝ)-1)) * Metric.hausdorffDist (A.val : Set E) (B.val : Set E) :=
  KovalevLipschitzClustering.linear_retraction k n hk hkn
