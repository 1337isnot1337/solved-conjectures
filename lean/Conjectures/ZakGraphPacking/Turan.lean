import Conjectures.ZakGraphPacking.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.LinearCombination

/-!
# Independent sets and average degree

`turan`: a set `T` without independent subsets of more than `k` vertices satisfies
`|T|² ≤ k (∑ d + |T|)`, where `d` is the degree inside `T`; equality forces `k` disjoint cliques
of the same size.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

variable {α : Type*} {G : SimpleGraph α}

/-- The number of neighbours of `x` in `T`. -/
def dIn (G : SimpleGraph α) (T : Finset α) (x : α) : ℕ := (T.filter fun y => G.Adj x y).card

/-- `T` is a disjoint union of cliques of order `q`. -/
structure CliqueUnion (G : SimpleGraph α) (T : Finset α) (q : ℕ) : Prop where
  deg : ∀ x ∈ T, dIn G T x + 1 = q
  trans : ∀ x ∈ T, ∀ y ∈ T, ∀ z ∈ T, G.Adj x y → G.Adj y z → x ≠ z → G.Adj x z

lemma dIn_mono {T T' : Finset α} (h : T ⊆ T') (x : α) : dIn G T x ≤ dIn G T' x :=
  card_le_card (filter_subset_filter _ h)

lemma turan (k : ℕ) (T : Finset α)
    (h : ∀ I ⊆ T, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ k) :
    T.card * T.card ≤ k * ∑ x ∈ T, (dIn G T x + 1) ∧
      (T.card * T.card = k * ∑ x ∈ T, (dIn G T x + 1) → ∃ q, k * q = T.card ∧
        CliqueUnion G T q) := by
  induction k generalizing T with
  | zero =>
    have : T = ∅ := by
      by_contra hne
      obtain ⟨u, hu⟩ := nonempty_iff_ne_empty.mpr hne
      have := h {u} (by simpa using hu) (by simp)
      simp at this
    subst this
    exact ⟨by simp, fun _ => ⟨0, by simp, by simp, by simp⟩⟩
  | succ k ih =>
    rcases T.eq_empty_or_nonempty with rfl | hT
    · exact ⟨by simp, fun _ => ⟨0, by simp, by simp, by simp⟩⟩
    obtain ⟨u, hu, hmin⟩ := exists_min_image T (dIn G T) hT
    set C := T.filter fun z => z = u ∨ G.Adj u z with hC
    set R := T.filter fun z => ¬ (z = u ∨ G.Adj u z) with hR
    have hCc : C.card = dIn G T u + 1 := by
      have : C = insert u (T.filter fun z => G.Adj u z) := by
        ext z; simp only [hC, mem_filter, mem_insert]
        constructor
        · rintro ⟨h1, h2 | h2⟩
          exacts [Or.inl h2, Or.inr ⟨h1, h2⟩]
        · rintro (rfl | h2)
          exacts [⟨hu, Or.inl rfl⟩, ⟨h2.1, Or.inr h2.2⟩]
      rw [this, card_insert_of_notMem (by simp)]
      rfl
    have hcard : C.card + R.card = T.card := card_filter_add_card_filter_not _
    have hRT : R ⊆ T := filter_subset _ _
    have hCT : C ⊆ T := filter_subset _ _
    obtain ⟨h1, h2⟩ := ih R (fun I hI hind => by
      have h3 : ∀ y ∈ I, ¬ (y = u ∨ G.Adj u y) := fun y hy => (mem_filter.mp (hI hy)).2
      have huI : u ∉ I := fun h' => h3 u h' (Or.inl rfl)
      have := h (insert u I) (insert_subset hu (hI.trans hRT)) (by
        intro x hx y hy hxy
        rcases mem_insert.mp hx with e | hx1 <;> rcases mem_insert.mp hy with e' | hy1
        · rw [e, e'] at hxy; exact G.irrefl hxy
        · rw [e] at hxy; exact h3 y hy1 (Or.inr hxy)
        · rw [e'] at hxy; exact h3 x hx1 (Or.inr hxy.symm)
        · exact hind x hx1 y hy1 hxy)
      rw [card_insert_of_notMem huI] at this
      omega)
    have hsum : ∑ x ∈ C, (dIn G T x + 1) + ∑ x ∈ R, (dIn G T x + 1) = ∑ x ∈ T, (dIn G T x + 1) :=
      sum_filter_add_sum_filter_not _ _ _
    have h3 : C.card * C.card ≤ ∑ x ∈ C, (dIn G T x + 1) := by
      refine card_nsmul_le_sum _ _ _ fun x hx => ?_
      rw [hCc]
      exact Nat.add_le_add_right (hmin x (hCT hx)) 1
    have h4 : ∑ x ∈ R, (dIn G R x + 1) ≤ ∑ x ∈ R, (dIn G T x + 1) :=
      sum_le_sum fun x _ => Nat.add_le_add_right (dIn_mono hRT x) 1
    have hCpos : 0 < C.card := by omega
    set c := C.card
    set ρ := R.card
    set W := ∑ x ∈ R, (dIn G R x + 1)
    set W' := ∑ x ∈ R, (dIn G T x + 1)
    set V := ∑ x ∈ C, (dIn G T x + 1)
    rw [← hsum, ← hcard]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hρ : ρ = 0 := by
        rw [zero_mul] at h1
        exact mul_self_eq_zero.mp (Nat.le_zero.mp h1)
      rw [hρ]
      refine ⟨by nlinarith, fun he => ?_⟩
      have hV : V = c * c := by simp only [zero_add, one_mul, add_zero] at he; omega
      have hRe : R = ∅ := card_eq_zero.mp hρ
      have hTC : T = C := (eq_of_subset_of_card_le hCT (by omega)).symm
      have hall : ∀ x ∈ C, C.card = dIn G T x + 1 := by
        refine (sum_eq_sum_iff_of_le fun x hx => ?_).mp ?_
        · exact hCc.le.trans (Nat.add_le_add_right (hmin x (hCT hx)) 1)
        · rw [sum_const, smul_eq_mul]; exact hV.symm
      refine ⟨c, by simp, fun x hx => (hall x (by rwa [hTC] at hx)).symm, ?_⟩
      intro x hx y _ z hz _ _ hxz
      have h5 := hall x (by rwa [hTC] at hx)
      have h6 : T.filter (fun y => G.Adj x y) = T.erase x := by
        refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
        · obtain ⟨a1, a2⟩ := mem_filter.mp hy
          exact mem_erase.mpr ⟨a2.ne', a1⟩
        · rw [card_erase_of_mem hx]
          unfold dIn at h5
          have : T.card = C.card := congrArg _ hTC
          omega
      have : z ∈ T.erase x := mem_erase.mpr ⟨hxz.symm, hz⟩
      rw [← h6] at this
      exact (mem_filter.mp this).2
    · have key : k * ((c + ρ) * (c + ρ)) + (k * c - ρ : ℤ) ^ 2 =
          ((k + 1 : ℤ) * (k * (c * c) + ρ * ρ)) := by ring
      have key2 : ((k : ℤ) + 1) * (k * (c * c) + ρ * ρ) ≤ (k + 1) * (k * (V + W')) := by
        have a1 : (ρ * ρ : ℤ) ≤ k * W := by exact_mod_cast h1
        have a2 : (c * c : ℤ) ≤ V := by exact_mod_cast h3
        have a3 : (W : ℤ) ≤ W' := by exact_mod_cast h4
        have a4 : (k : ℤ) * W ≤ k * W' := by gcongr
        have a5 : (k : ℤ) * (c * c) ≤ k * V := by gcongr
        have : (k : ℤ) * (c * c) + ρ * ρ ≤ k * (V + W') := by linarith
        gcongr
      have hk' : (0 : ℤ) < k := by exact_mod_cast hk
      constructor
      · have : (k : ℤ) * ((c + ρ) * (c + ρ)) ≤ k * ((k + 1) * (V + W')) := by
          nlinarith [sq_nonneg (k * c - ρ : ℤ)]
        have := le_of_mul_le_mul_left this hk'
        exact_mod_cast this
      · intro he
        have he' : ((c + ρ) * (c + ρ) : ℤ) = (k + 1) * (V + W') := by exact_mod_cast he
        have a1 : (ρ * ρ : ℤ) ≤ k * W := by exact_mod_cast h1
        have a2 : (c * c : ℤ) ≤ V := by exact_mod_cast h3
        have a3 : (W : ℤ) ≤ W' := by exact_mod_cast h4
        have a4 : (k : ℤ) * W ≤ k * W' := by gcongr
        have a5 : (k : ℤ) * (c * c) ≤ k * V := by gcongr
        have b0 : (k * c - ρ : ℤ) ^ 2 +
            (k + 1) * ((k * V - k * (c * c)) + (k * W' - k * W) + (k * W - ρ * ρ)) = 0 := by
          linear_combination key - k * he'
        have b1 : (0 : ℤ) ≤ (k + 1) * ((k * V - k * (c * c)) + (k * W' - k * W) +
          (k * W - ρ * ρ)) := by
          refine mul_nonneg (by linarith) (by linarith)
        have b2 : (k * c - ρ : ℤ) ^ 2 = 0 := by nlinarith [sq_nonneg (k * c - ρ : ℤ)]
        have b3 : ((k * V - k * (c * c)) + (k * W' - k * W) + (k * W - ρ * ρ) : ℤ) = 0 := by
          have : ((k : ℤ) + 1) * ((k * V - k * (c * c)) + (k * W' - k * W) + (k * W - ρ * ρ)) = 0 :=
            by linarith
          rcases mul_eq_zero.mp this with h | h
          · linarith
          · exact h
        have c1 : k * c = ρ := by
          have := pow_eq_zero_iff (two_ne_zero) |>.mp b2
          have : ((k * c : ℕ) : ℤ) = ρ := by push_cast; linarith
          exact_mod_cast this
        have c2 : V = c * c := by
          have : (k : ℤ) * V = k * (c * c) := by linarith
          have := mul_left_cancel₀ hk'.ne' this
          exact_mod_cast this
        have c3 : W' = W := by
          have : (k : ℤ) * W' = k * W := by linarith
          have := mul_left_cancel₀ hk'.ne' this
          exact_mod_cast this
        have c4 : ρ * ρ = k * W := by
          have : (ρ * ρ : ℤ) = k * W := by linarith
          exact_mod_cast this
        obtain ⟨q, q1, q2⟩ := h2 c4
        have hq : q = c := Nat.eq_of_mul_eq_mul_left hk (q1.trans c1.symm)
        rw [hq] at q2
        have dC : ∀ x ∈ C, C.card = dIn G T x + 1 := by
          refine (sum_eq_sum_iff_of_le fun x hx => ?_).mp ?_
          · exact hCc.le.trans (Nat.add_le_add_right (hmin x (hCT hx)) 1)
          · rw [sum_const, smul_eq_mul]; exact c2.symm
        have dR : ∀ x ∈ R, dIn G R x + 1 = dIn G T x + 1 :=
          (sum_eq_sum_iff_of_le fun x _ => Nat.add_le_add_right (dIn_mono hRT x) 1).mp c3.symm
        have sep : ∀ x ∈ R, ∀ y ∈ T, G.Adj x y → y ∈ R := by
          intro x hx y hy hxy
          have h5 : R.filter (fun y => G.Adj x y) = T.filter fun y => G.Adj x y :=
            eq_of_subset_of_card_le (filter_subset_filter _ hRT)
              (Nat.le_of_succ_le_succ (dR x hx).ge)
          have : y ∈ T.filter fun y => G.Adj x y := mem_filter.mpr ⟨hy, hxy⟩
          rw [← h5] at this
          exact (mem_filter.mp this).1
        have hor : ∀ x ∈ T, x ∈ C ∨ x ∈ R := fun x hx => by
          by_cases h : x = u ∨ G.Adj u x
          · exact Or.inl (mem_filter.mpr ⟨hx, h⟩)
          · exact Or.inr (mem_filter.mpr ⟨hx, h⟩)
        have hdisj : ∀ x ∈ C, x ∉ R := fun x hx hx' => (mem_filter.mp hx').2 (mem_filter.mp hx).2
        have sepC : ∀ x ∈ C, ∀ y ∈ T, G.Adj x y → y ∈ C := fun x hx y hy hxy =>
          (hor y hy).resolve_right fun h => hdisj x hx (sep y h x (hCT hx) hxy.symm)
        have cliq : ∀ x ∈ C, ∀ z ∈ C, x ≠ z → G.Adj x z := by
          intro x hx z hz hxz
          have h6 : T.filter (fun y => G.Adj x y) = C.erase x := by
            refine eq_of_subset_of_card_le (fun y hy => ?_) ?_
            · obtain ⟨a1, a2⟩ := mem_filter.mp hy
              exact mem_erase.mpr ⟨a2.ne', sepC x hx y a1 a2⟩
            · rw [card_erase_of_mem hx]
              have := dC x hx
              unfold dIn at this
              omega
          have : z ∈ C.erase x := mem_erase.mpr ⟨hxz.symm, hz⟩
          rw [← h6] at this
          exact (mem_filter.mp this).2
        refine ⟨c, by rw [add_mul, one_mul, c1]; omega, fun x hx => ?_, ?_⟩
        · rcases hor x hx with h | h
          · exact (dC x h).symm
          · rw [← dR x h]; exact q2.deg x h
        · intro x hx y hy z hz hxy hyz hxz
          rcases hor x hx with h | h
          · have hy' := sepC x h y hy hxy
            exact cliq x h z (sepC y hy' z hz hyz) hxz
          · have hy' := sep x h y hy hxy
            exact q2.trans x h y hy' z (sep y hy' z hz hyz) hxy hyz hxz

/-- Few edges inside `T` leave an independent set of size `g`. -/
lemma exists_indep (g : ℕ) (T : Finset α) (h : ∑ x ∈ T, dIn G T x + 2 * g ≤ 2 * T.card) :
    ∃ I ⊆ T, I.card = g ∧ ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
  induction hm : T.card using Nat.strong_induction_on generalizing T with
  | _ m ih =>
  subst hm
  by_cases hi : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y
  · obtain ⟨I, h1, h2⟩ := exists_subset_card_eq (by omega : g ≤ T.card)
    exact ⟨I, h1, h2, fun x hx y hy => hi x (h1 hx) y (h1 hy)⟩
  push Not at hi
  obtain ⟨x, hx, y, hy, hxy⟩ := hi
  have hlt : (T.erase x).card < T.card := card_erase_lt_of_mem hx
  have hc : (T.erase x).card + 1 = T.card := card_erase_add_one hx
  have h1 : ∑ z ∈ T.erase x, dIn G (T.erase x) z + dIn G T x + dIn G T x = ∑ z ∈ T, dIn G T z := by
    rw [← add_sum_erase T _ hx]
    have h2 : ∀ z ∈ T.erase x, dIn G T z = dIn G (T.erase x) z + if G.Adj x z then 1 else 0 := by
      intro z hz
      unfold dIn
      rw [filter_erase]
      split_ifs with h
      · rw [card_erase_add_one (mem_filter.mpr ⟨hx, h.symm⟩)]
      · rw [erase_eq_of_notMem (fun h' => h (mem_filter.mp h').2.symm), add_zero]
    rw [sum_congr rfl h2, sum_add_distrib, sum_boole]
    have h3 : (T.erase x).filter (fun z => G.Adj x z) = T.filter fun z => G.Adj x z := by
      rw [filter_erase, erase_eq_of_notMem (by simp)]
    rw [h3]
    simp only [dIn, Nat.cast_id]
    ring
  have h4 : 0 < dIn G T x := card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
  obtain ⟨I, i1, i2⟩ := ih _ hlt (T.erase x) (by omega) rfl
  exact ⟨I, i1.trans (erase_subset _ _), i2⟩

end

end ZakGraphPacking
