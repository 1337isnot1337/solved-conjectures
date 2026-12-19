import Conjectures.RuzsaBlocksHamming
import Conjectures.RuzsaBlocksNorm

/-! The part of the color that reads block norms and selected full blocks. -/

noncomputable section
namespace RuzsaUniform.Blocks
open Finset

variable {m n q r t d : ℕ}

def Selects (m t d : ℕ) (T : Finset (Fin m) → Finset (Fin m)) : Prop :=
  (∀ A, (T A).card ≤ t) ∧ ∀ A B, A ⊆ B → d ≤ (B \ A).card →
    ∃ i ∈ B \ A, i ∈ T A ∨ i ∈ T B

abbrev Level (n q : ℕ) := Fin (n*q^2+1)

def level (x : Block n q) : Level n q :=
  ⟨(energy x).toNat, by have := energy_bounds x; omega⟩

theorem level_eq {x y : Block n q} (h : level x = level y) : energy x = energy y := by
  have e : (energy x).toNat = (energy y).toNat := congrArg Fin.val h
  have := (energy_bounds x).1
  have := (energy_bounds y).1
  omega

def above (x : Word m n q) (j : Level n q) : Finset (Fin m) :=
  univ.filter fun i => (j.val : ℤ) ≤ energy (x i)

abbrev Aux (m n q r : ℕ) := Fin (2^m * (Fintype.card (Block n q))^r + 1)
abbrev Palette (m n q r t : ℕ) :=
  Aux m n q r × (Fin m → Level n q) × (Level n q → Fin t → Block n q)

variable [NeZero q]

def paint (T : Finset (Fin m) → Finset (Fin m)) (f : Word m n q → Aux m n q r)
    (t : ℕ) (x : Word m n q) : Palette m n q r t :=
  (f x, fun i => level (x i), fun j => record t (T (above x j)) x)

theorem paint_energy {T : Finset (Fin m) → Finset (Fin m)} {f : Word m n q → Aux m n q r}
    {x y : Word m n q} (h : paint T f t x = paint T f t y) (i : Fin m) :
    energy (x i) = energy (y i) :=
  level_eq (congrFun (congrArg (fun p => p.2.1) h) i)

theorem paint_read {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    {f : Word m n q → Aux m n q r} {x y : Word m n q} (h : paint T f t x = paint T f t y)
    (j : Level n q) {i : Fin m} (hi : i ∈ T (above x j)) : x i = y i := by
  have e : above x j = above y j := by ext k; simp [above, paint_energy h]
  have hr := congrFun (congrArg (fun p => p.2.2) h) j
  change record t (T (above x j)) x = record t (T (above y j)) y at hr
  rw [← e] at hr
  exact record_eq (hT.1 _) hr hi

/-- The first pair must be constant if there are two different pairs with
affine digits. A changed block crosses at least one integer threshold. -/
theorem paint_unique {T : Finset (Fin m) → Finset (Fin m)} (hT : Selects m t d T)
    (hr : (n*q^2+1)*d ≤ r)
    {f : Word m n q → Aux m n q r} (hf : ∀ x y, f x = f y → (diff x y).card ≤ r → x = y)
    {a b c e : ℕ} (hab : a < b) (hce : c < e) (hac : a ≤ c) (hne : ¬ (a = c ∧ b = e))
    {x y z w : Word m n q} (hxy : paint T f t x = paint T f t y)
    (hzw : paint T f t z = paint T f t w)
    (hl : ∀ i j, ∃ u v : ℤ,
      ((x i j).val : ℤ) = u + a*v ∧ ((y i j).val : ℤ) = u + b*v ∧
      ((z i j).val : ℤ) = u + c*v ∧ ((w i j).val : ℤ) = u + e*v) :
    x = y := by
  have ho (i : Fin m) := ordered hab hce hac hne _ _ _ _ (paint_energy hxy i)
    (paint_energy hzw i) (hl i)
  have hsub (j : Level n q) : above z j ⊆ above x j := by
    intro i hi
    have h := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, h.trans ((ho i).elim (fun h => h.2.2.le) (fun h => h.2.2.le))⟩
  let D (j : Level n q) := above x j \ above z j
  have hsmall (j : Level n q) : (D j).card ≤ d := by
    by_contra! hn
    obtain ⟨i,hi,ht⟩ := hT.2 _ _ (hsub j) hn.le
    have hl : energy (z i) < energy (x i) := by
      simp [above] at hi
      exact hi.2.trans_le hi.1
    rcases ho i with h|h
    · exact hl.ne h.2.2
    · rcases ht with ht|ht
      · exact h.2.1 (paint_read hT hzw j ht)
      · exact h.1 (paint_read hT hxy j ht)
  have hc : diff x y ⊆ univ.biUnion D := by
    intro i hi
    have hne' := (mem_filter.mp hi).2
    have hlt := ((ho i).resolve_left (fun h => hne' h.1)).2.2
    refine mem_biUnion.mpr ⟨level (x i), mem_univ _, ?_⟩
    simp [D, above, level, Int.toNat_of_nonneg (energy_bounds (x i)).1, hlt]
  apply hf _ _ (congrArg Prod.fst hxy)
  refine (card_le_card hc).trans (card_biUnion_le.trans ?_)
  refine (sum_le_sum (fun j _ => hsmall j)).trans ?_
  simpa [Level] using hr

end RuzsaUniform.Blocks
