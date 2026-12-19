module

public import Conjectures.MajorityRegular.Crossing

/-!
# Partially active threshold constraints

Each index prescribes one word, a distinguished coordinate (the center)
and a set of possible trials. A violation requires a center match and
at least s+1 trial matches. While proving a bound, any subset of the
indices and any subset of their trials may be active.
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical
variable {V I : Type*} [Fintype V] {s B n : ℕ}

/-- The full family of tests. -/
structure Tests (V I : Type*) where
  center : I → V
  word : I → Draw V
  trials : I → Finset V

structure Limited (t : Tests V I) (s B : ℕ) : Prop where
  loopless : ∀ i, t.center i ∉ t.trials i
  width : ∀ i, (t.trials i).card ≤ 2*s+1
  centers : ∀ v a, ∃ K : Finset I, K.card ≤ 2 ∧
    ∀ i, t.center i = v → t.word i v ≠ a → i ∈ K
  trials : ∀ v a, ∃ K : Finset I, K.card ≤ 2*B ∧
    ∀ i, v ∈ t.trials i → t.word i v ≠ a → i ∈ K

structure System (V I : Type*) where
  keys : Finset I
  active : I → Finset V

def Fits (t : Tests V I) (S : System V I) : Prop := ∀ i, S.active i ⊆ t.trials i

def violation (t : Tests V I) (s : ℕ) (i : I) (T : Finset V) (c : Draw V) : Prop :=
  c (t.center i) = t.word i (t.center i) ∧ reaches T (t.word i) (s+1) c

def accepts (t : Tests V I) (s : ℕ) (S : System V I) (c : Draw V) : Prop :=
  ∀ i ∈ S.keys, ¬violation t s i (S.active i) c

def Z (t : Tests V I) (s : ℕ) (S : System V I) : ℝ := mass (accepts t s S)

def pivot (t : Tests V I) (s : ℕ) (i : I) (T : Finset V) (u : V) (c : Draw V) : Prop :=
  hits T (t.word i) c = s ∧ fixedAt (t.word i) {t.center i, u} c

/-- Bounds for dropping constraints and deactivating trials. -/
structure Account (s B : ℕ) (w : ℕ → ℝ) (X Y L : ℝ) : Prop where
  nx : 0 ≤ X
  ny : 0 ≤ Y
  small : X < 1
  large : 1 ≤ L
  cost : (1 / (1-X))^2 * (1 + Y/(1-X))^(2*B) ≤ L
  nn : ∀ m, 0 ≤ w m
  total : ∑ m ∈ range (2*s+1), w m ≤ X
  largest : ∀ m ≤ 2*s, w m ≤ Y

/-- A uniform crossing bound in addition to the common price assumptions. -/
structure Budget (s B : ℕ) (w : ℕ → ℝ) (X Y L : ℝ) : Prop extends Account s B w X Y L where
  count : ∀ m, s ≤ m → m ≤ 2*s → 0 < levelCount m s ∧
    ∃ d ≤ s, ∃ g H, Shift (m-d) (s-d) g H ∧
      (layer m s : ℝ) * ((1 + ((m-d : ℕ) : ℝ) * H * (L-1)) * L^(2+d)) ≤
        9 * levelCount m s * w m

variable {t : Tests V I} {S : System V I} {w : ℕ → ℝ} {X Y L : ℝ}

def Controlled (t : Tests V I) (s : ℕ) (w : ℕ → ℝ) (S : System V I) : Prop :=
  ∀ i ∉ S.keys, ∀ (T : Finset V), T ⊆ t.trials i → ∀ u ∈ t.trials i, u ∉ T →
    mass (fun c => pivot t s i T u c ∧ accepts t s S c) ≤ w T.card * Z t s S

lemma mass_cover {Ω : Type*} [Fintype Ω] {P Q R : Ω → Prop}
    (h : ∀ c, P c → Q c ∨ R c) : mass P ≤ mass Q + mass R := by
  unfold mass
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro c _
  by_cases hp : P c
  · rcases h c hp with hq|hr
    · simpa [hp,hq,mark] using mark_nn (R c)
    · simpa [hp,hr,mark] using mark_nn (Q c)
  · simpa [hp,mark] using add_nonneg (mark_nn (Q c)) (mark_nn (R c))

omit [Fintype V] in
lemma new_violation {i : I} {T : Finset V} {u : V} (hu : u ∉ T)
    {c : Draw V} (h : violation t s i (insert u T) c) :
    violation t s i T c ∨ pivot t s i T u c := by
  by_cases he : c u = t.word i u
  · have hh : s ≤ hits T (t.word i) c := by
      simpa [reaches,hits,filter_insert,hu,he] using h.2
    by_cases hs : s < hits T (t.word i) c
    · exact Or.inl ⟨h.1,hs⟩
    · exact Or.inr ⟨by omega, by simp [fixedAt,h.1,he]⟩
  · refine Or.inl ⟨h.1,?_⟩
    simpa [reaches,hits,filter_insert,he] using h.2

/-- Activate the trials in any order and sum their pivotal bounds. -/
theorem whole (ht : Limited t s B) (hb : Account s B w X Y L) (h : Controlled t s w S)
    {i : I} (hi : i ∉ S.keys) {T : Finset V} (hT : T ⊆ t.trials i) :
    mass (fun c => violation t s i T c ∧ accepts t s S c) ≤ X * Z t s S := by
  have pre : mass (fun c => violation t s i T c ∧ accepts t s S c) ≤
      (∑ m ∈ range T.card, w m) * Z t s S := by
    induction T using Finset.induction_on with
    | empty => simp [violation, reaches, hits, mass, mark]
    | @insert u T hu ih =>
      obtain ⟨hu',hT'⟩ := insert_subset_iff.mp hT
      rw [card_insert_of_notMem hu, sum_range_succ, add_mul]
      refine le_trans ?_ (add_le_add (ih hT') (h i hi T hT' u hu' hu))
      apply mass_cover
      intro c hc
      exact (new_violation hu hc.1).imp (fun hh => ⟨hh,hc.2⟩) (fun hh => ⟨hh,hc.2⟩)
  refine pre.trans (mul_le_mul_of_nonneg_right (le_trans ?_ hb.total) (mass_nn _))
  exact sum_le_sum_of_subset_of_nonneg (range_mono ((card_le_card hT).trans (ht.width i)))
    (fun m _ _ => hb.nn m)

end
end RegularMajority
