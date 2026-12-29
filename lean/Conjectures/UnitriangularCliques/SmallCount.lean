import Conjectures.UnitriangularCliques.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.FieldTheory.Finiteness
import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Choose.Basic

/-!
# Counting strictly upper triangular matrices by index and nullity

Adding one column at a time, the index stays the same only if the new column satisfies a
nontrivial linear condition, and the nullity increases only if the new column lies in the image of
the previous matrix. This gives the bound `3^n q^(N - (n-d))` for index `d`, with one further
factor `q` saved if the nullity is at least three.
-/

namespace UnitriangularCliques

open Finset Matrix

variable {F : Type*} [Field F]

/-- Strictly upper triangular matrices of size `m`, index `h` and nullity `r`. -/
def Cls (F : Type*) [Field F] (m h r : ℕ) : Set (Matrix (Fin m) (Fin m) F) :=
  {X | StrictUpper X ∧ X ^ h = 0 ∧ X ^ (h - 1) ≠ 0 ∧ X.rank + r = m}

section Blocks

variable {m : ℕ}

/-- The leading principal block. -/
def lead (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Matrix (Fin m) (Fin m) F :=
  X.submatrix Fin.castSucc Fin.castSucc

/-- The last column without its last entry. -/
def lastCol (X : Matrix (Fin (m + 1)) (Fin (m + 1)) F) : Fin m → F :=
  fun i => X i.castSucc (Fin.last m)

variable {X : Matrix (Fin (m + 1)) (Fin (m + 1)) F}

theorem lead_strictUpper (hX : StrictUpper X) : StrictUpper (lead X) :=
  fun i j h => hX i.castSucc j.castSucc h

theorem ext_lead {Y : Matrix (Fin (m + 1)) (Fin (m + 1)) F} (hX : StrictUpper X)
    (hY : StrictUpper Y) (h : lead X = lead Y) (h' : lastCol X = lastCol Y) : X = Y := by
  ext i j
  induction i using Fin.lastCases with
  | last => rw [hX _ _ (Fin.le_last _), hY _ _ (Fin.le_last _)]
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact congrFun h' i
    | cast j => exact congrFun (congrFun h i) j

theorem lead_pow (hX : StrictUpper X) (j : ℕ) :
    lead (X ^ (j + 1)) = lead X ^ (j + 1) ∧ lastCol (X ^ (j + 1)) = lead X ^ j *ᵥ lastCol X := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hl : ∀ k, (X ^ (j + 1)) (Fin.last m) k = 0 := fun k =>
      hX.pow (Nat.succ_ne_zero j) _ _ (Fin.le_last _)
    constructor
    · ext i k
      rw [pow_succ' (lead X), ← ih.1, pow_succ']
      simp only [lead, submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc, hl, mul_zero,
        add_zero]
    · ext i
      rw [pow_succ' (lead X), ← mulVec_mulVec, ← ih.2, pow_succ']
      simp only [lastCol, lead, Matrix.mul_apply, Fin.sum_univ_castSucc, hl, mul_zero, add_zero,
        mulVec, dotProduct, submatrix_apply]

theorem pow_succ_eq_zero_iff (hX : StrictUpper X) (j : ℕ) :
    X ^ (j + 1) = 0 ↔ lead X ^ (j + 1) = 0 ∧ lead X ^ j *ᵥ lastCol X = 0 := by
  rw [← (lead_pow hX j).1, ← (lead_pow hX j).2]
  constructor
  · intro h; rw [h]; exact ⟨rfl, rfl⟩
  · rintro ⟨h, h'⟩
    exact ext_lead (hX.pow (Nat.succ_ne_zero j)) StrictUpper.zero h h'

/-- Extension of a vector by a zero coordinate. -/
def snocZero (F : Type*) [Field F] (m : ℕ) : (Fin m → F) →ₗ[F] (Fin (m + 1) → F) where
  toFun v := Fin.snoc v 0
  map_add' v w := by
    ext i; induction i using Fin.lastCases <;> simp
  map_smul' c v := by
    ext i; induction i using Fin.lastCases <;> simp

theorem snocZero_injective : Function.Injective (snocZero F m) := by
  intro v w h
  ext i
  have := congrFun h i.castSucc
  simpa [snocZero] using this

theorem mulVec_eq_snocZero (hX : StrictUpper X) (x : Fin (m + 1) → F) :
    X *ᵥ x = snocZero F m (lead X *ᵥ (fun i => x i.castSucc) + x (Fin.last m) • lastCol X) := by
  ext i
  induction i using Fin.lastCases with
  | last =>
    simp only [snocZero, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_last, mulVec, dotProduct]
    exact sum_eq_zero fun j _ => by rw [hX _ _ (Fin.le_last _), zero_mul]
  | cast i =>
    simp only [snocZero, LinearMap.coe_mk, AddHom.coe_mk, Fin.snoc_castSucc, mulVec, dotProduct,
      Fin.sum_univ_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul, lead, lastCol,
      submatrix_apply]
    ring

theorem range_eq_map (hX : StrictUpper X) : LinearMap.range X.mulVecLin =
    (LinearMap.range (lead X).mulVecLin ⊔ Submodule.span F {lastCol X}).map (snocZero F m) := by
  ext y
  simp only [LinearMap.mem_range, Submodule.mem_map, mulVecLin_apply, Submodule.mem_sup,
    Submodule.mem_span_singleton]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨_, ⟨_, ⟨fun i => x i.castSucc, rfl⟩, _, ⟨x (Fin.last m), rfl⟩, rfl⟩,
      (mulVec_eq_snocZero hX x).symm⟩
  · rintro ⟨_, ⟨_, ⟨x, rfl⟩, _, ⟨t, rfl⟩, rfl⟩, rfl⟩
    refine ⟨Fin.snoc x t, ?_⟩
    rw [mulVec_eq_snocZero hX]
    simp

theorem rank_eq_finrank_sup (hX : StrictUpper X) : X.rank = Module.finrank F
    (LinearMap.range (lead X).mulVecLin ⊔ Submodule.span F {lastCol X} : Submodule F _) := by
  rw [Matrix.rank, range_eq_map hX]
  exact (Submodule.equivMapOfInjective _ snocZero_injective _).finrank_eq.symm

theorem rank_of_mem (hX : StrictUpper X) (h : lastCol X ∈ LinearMap.range (lead X).mulVecLin) :
    X.rank = (lead X).rank := by
  rw [rank_eq_finrank_sup hX, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 h)]
  rfl

theorem rank_of_notMem (hX : StrictUpper X) (h : lastCol X ∉ LinearMap.range (lead X).mulVecLin) :
    X.rank = (lead X).rank + 1 := by
  rw [rank_eq_finrank_sup hX, Submodule.finrank_sup_span_singleton h]
  rfl

end Blocks

theorem StrictUpper.rank_lt {m : ℕ} (hm : 0 < m) {X : Matrix (Fin m) (Fin m) F}
    (hX : StrictUpper X) : X.rank < m := by
  have h1 := LinearMap.finrank_range_add_finrank_ker X.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : 0 < Module.finrank F (LinearMap.ker X.mulVecLin) := by
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨Pi.single ⟨0, hm⟩ 1, ?_⟩, ?_⟩
    · rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_single_one]
      ext i
      exact hX i _ (Nat.zero_le _)
    · intro h
      have := congrFun (congrArg Subtype.val h) ⟨0, hm⟩
      simp at this
  rw [Matrix.rank]
  omega

section Finite

variable [Fintype F]

theorem ncard_fibre_le {α β : Type*} [Finite α] [Finite β] (A : Set α) (B : α → Set β) (b : ℕ)
    (h : ∀ a ∈ A, (B a).ncard ≤ b) :
    {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1}.ncard ≤ A.ncard * b := by
  classical
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  let T : Finset (α × β) := univ.filter fun p => p.1 ∈ A ∧ p.2 ∈ B p.1
  have hT : {p : α × β | p.1 ∈ A ∧ p.2 ∈ B p.1} = (T : Set _) := by ext p; simp [T]
  let A' : Finset α := univ.filter (· ∈ A)
  have hA : A = (A' : Set _) := by ext p; simp [A']
  rw [hT, Set.ncard_coe_finset]
  conv_rhs => rw [hA, Set.ncard_coe_finset, mul_comm]
  calc T.card ≤ b * (T.image Prod.fst).card := by
        refine card_le_mul_card_image T b fun a ha => ?_
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        have hpA : p.1 ∈ A := (mem_filter.1 hp).2.1
        refine le_trans ?_ (h p.1 hpA)
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard_of_injOn Prod.snd ?_ ?_ (Set.toFinite _)
        · intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.1 (mem_coe.1 hx)
          rw [← hx2]
          exact (mem_filter.1 hx1).2.2
        · intro x hx y hy hxy
          have h1 := (mem_filter.1 (mem_coe.1 hx)).2
          have h2 := (mem_filter.1 (mem_coe.1 hy)).2
          exact Prod.ext (h1.trans h2.symm) hxy
    _ ≤ b * A'.card := by
        refine Nat.mul_le_mul_left _ (card_le_card fun a ha => ?_)
        obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
        exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.1⟩

theorem ncard_submodule {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    (p : Submodule F V) : (p : Set V).ncard = Fintype.card F ^ Module.finrank F p := by
  rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe, Module.natCard_eq_pow_finrank (K := F),
    Nat.card_eq_fintype_card]

theorem ncard_solutions_le {m : ℕ} {S : Matrix (Fin m) (Fin m) F} (hS : S ≠ 0) :
    {z : Fin m → F | S *ᵥ z = 0}.ncard ≤ Fintype.card F ^ (m - 1) := by
  have h : {z : Fin m → F | S *ᵥ z = 0} = (LinearMap.ker S.mulVecLin : Set _) := by
    ext z; simp
  rw [h, ncard_submodule]
  refine Nat.pow_le_pow_right Fintype.card_pos ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker S.mulVecLin
  rw [Module.finrank_fin_fun] at h1
  have h2 : 0 < Module.finrank F (LinearMap.range S.mulVecLin) := by
    rw [Nat.pos_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
    intro h0
    apply hS
    ext i j
    have := congrFun (LinearMap.congr_fun h0 (Pi.single j 1)) i
    simpa [mulVecLin_apply, mulVec_single_one] using this
  omega

omit [Fintype F] in
theorem cls_empty_of_lt {m h r : ℕ} (hh : m < h) : Cls F m h r = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro X ⟨hX, -, h1, -⟩
  exact h1 (pow_eq_zero_of_le hX (by omega))

/-- The recursive bound: passing to the leading block. -/
theorem ncard_cls_succ_le {m : ℕ} (hm : 0 < m) (h r : ℕ) (hh : 0 < h) :
    (Cls F (m + 1) h r).ncard ≤
      (if 2 ≤ h then (Cls F m (h - 1) r).ncard else 0) * Fintype.card F ^ m +
      (Cls F m h r).ncard * Fintype.card F ^ (m - 1) +
      (if 2 ≤ r then (Cls F m h (r - 1)).ncard else 0) * Fintype.card F ^ (m - (r - 1)) := by
  classical
  let V := Fin m → F
  let Mt := Matrix (Fin m) (Fin m) F
  let A₁ : Set Mt := if 2 ≤ h then Cls F m (h - 1) r else ∅
  let A₃ : Set Mt := if 2 ≤ r then Cls F m h (r - 1) else ∅
  let T₁ : Set (Mt × V) := {p | p.1 ∈ A₁ ∧ p.2 ∈ (Set.univ : Set V)}
  let T₂ : Set (Mt × V) := {p | p.1 ∈ Cls F m h r ∧ p.2 ∈ {z : V | p.1 ^ (h - 1) *ᵥ z = 0}}
  let T₃ : Set (Mt × V) := {p | p.1 ∈ A₃ ∧ p.2 ∈ (LinearMap.range p.1.mulVecLin : Set V)}
  have hmaps : ∀ X ∈ Cls F (m + 1) h r, (lead X, lastCol X) ∈ T₁ ∪ T₂ ∪ T₃ := by
    rintro X ⟨hX, h0, h1, hr⟩
    have hS := lead_strictUpper hX
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hh
    rw [Nat.add_sub_cancel] at h1
    obtain ⟨h2, h3⟩ := (pow_succ_eq_zero_iff hX k).1 h0
    by_cases h4 : lead X ^ k = 0
    · -- the index increases
      left; left
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := by
        refine Nat.exists_eq_succ_of_ne_zero fun e => ?_
        subst e
        have := congrFun (congrFun h4 ⟨0, hm⟩) ⟨0, hm⟩
        simp at this
      have h5 : lead X ^ j *ᵥ lastCol X ≠ 0 := fun e => h1 ((pow_succ_eq_zero_iff hX j).2 ⟨h4, e⟩)
      have h6 : lastCol X ∉ LinearMap.range (lead X).mulVecLin := by
        rintro ⟨y, hy⟩
        rw [mulVecLin_apply] at hy
        rw [← hy, mulVec_mulVec, ← pow_succ, h4, zero_mulVec] at h5
        exact h5 rfl
      have h7 := rank_of_notMem hX h6
      refine ⟨?_, trivial⟩
      simp only [A₁]
      rw [ite_eq_left (by omega)]
      refine ⟨hS, h4, ?_, by omega⟩
      intro e
      rw [show j + 1 + 1 - 1 - 1 = j by omega] at e
      rw [e, zero_mulVec] at h5
      exact h5 rfl
    · by_cases h6 : lastCol X ∈ LinearMap.range (lead X).mulVecLin
      · -- the nullity increases
        right
        have h7 := rank_of_mem hX h6
        have h8 := hS.rank_lt hm
        refine ⟨?_, h6⟩
        simp only [A₃]
        rw [ite_eq_left (by omega)]
        exact ⟨hS, h2, h4, by omega⟩
      · left; right
        have h7 := rank_of_notMem hX h6
        exact ⟨⟨hS, h2, h4, show (lead X).rank + r = m by omega⟩, h3⟩
  have hinj : Set.InjOn (fun X => (lead X, lastCol X)) (Cls F (m + 1) h r) := by
    intro X hX Y hY e
    obtain ⟨e1, e2⟩ := Prod.mk.inj e
    exact ext_lead hX.1 hY.1 e1 e2
  refine (Set.ncard_le_ncard_of_injOn _ hmaps hinj (Set.toFinite _)).trans ?_
  refine (Set.ncard_union_le _ _).trans (Nat.add_le_add ((Set.ncard_union_le _ _).trans
    (Nat.add_le_add ?_ ?_)) ?_)
  · have := ncard_fibre_le A₁ (fun _ => (Set.univ : Set V)) (Fintype.card F ^ m) (fun _ _ => by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin])
    refine this.trans (le_of_eq ?_)
    simp only [A₁]
    split_ifs <;> simp
  · refine ncard_fibre_le _ (fun S : Mt => {z : V | S ^ (h - 1) *ᵥ z = 0}) _ fun S hS => ?_
    exact ncard_solutions_le hS.2.2.1
  · have := ncard_fibre_le A₃ (fun S : Mt => (LinearMap.range S.mulVecLin : Set V))
      (Fintype.card F ^ (m - (r - 1))) (fun S hS => by
        rw [ncard_submodule]
        refine Nat.pow_le_pow_right Fintype.card_pos ?_
        simp only [A₃] at hS
        split_ifs at hS
        · exact Nat.le_sub_of_add_le (le_of_eq hS.2.2.2)
        · exact hS.elim)
    refine this.trans (le_of_eq ?_)
    simp only [A₃]
    split_ifs <;> simp

/-- The bounds for the number of matrices of given index `h` and nullity `r`. -/
theorem ncard_cls_mul_le {m : ℕ} (hm : 0 < m) (h r : ℕ) (hh : 0 < h) :
    (Cls F m h r).ncard * Fintype.card F ^ ((m - h) + if 3 ≤ r then 1 else 0) ≤
      3 ^ m * Fintype.card F ^ m.choose 2 := by
  have hq : 0 < Fintype.card F := Fintype.card_pos
  induction m, hm using Nat.le_induction generalizing h r with
  | base =>
    rcases lt_or_ge 1 h with h1 | h1
    · rw [cls_empty_of_lt h1]; simp
    · have h2 : Cls F 1 h r ⊆ {0} := by
        rintro X ⟨hX, -⟩
        rw [Set.mem_singleton_iff]
        ext i j
        exact hX i j (by omega)
      have h3 : (Cls F 1 h r).ncard ≤ 1 := (Set.ncard_le_ncard h2).trans (by simp)
      have h4 : ¬ 3 ≤ r ∨ Cls F 1 h r = ∅ := by
        rcases Set.eq_empty_or_nonempty (Cls F 1 h r) with e | ⟨X, hX⟩
        · exact Or.inr e
        · left; have := hX.2.2.2; omega
      rcases h4 with h4 | h4
      · rw [ite_eq_right h4, show 1 - h + 0 = 0 by omega]
        simp; omega
      · rw [h4]; simp
  | succ m hm ih =>
    have hm : 0 < m := hm
    set q := Fintype.card F
    have hC : (m + 1).choose 2 = m.choose 2 + m := by
      rw [Nat.choose_succ_succ' m 1, Nat.choose_one_right, add_comm]
    rcases lt_or_ge (m + 1) h with h1 | h1
    · rw [cls_empty_of_lt h1]; simp
    refine (Nat.mul_le_mul_right _ (ncard_cls_succ_le hm h r hh)).trans ?_
    set ε : ℕ → ℕ := fun r => if 3 ≤ r then 1 else 0 with hε
    change _ * q ^ (m + 1 - h + ε r) ≤ _
    have e1 : (if 2 ≤ h then (Cls F m (h - 1) r).ncard else 0) * q ^ m * q ^ (m + 1 - h + ε r) ≤
        3 ^ m * q ^ m.choose 2 * q ^ m := by
      split_ifs with h2
      · have := Nat.mul_le_mul_right (q ^ m) (ih (h - 1) r (by omega))
        rw [show m - (h - 1) = m + 1 - h by omega] at this
        calc _ = _ := by ring
          _ ≤ _ := this
      · simp
    have e2 : (Cls F m h r).ncard * q ^ (m - 1) * q ^ (m + 1 - h + ε r) ≤
        3 ^ m * q ^ m.choose 2 * q ^ m := by
      rcases lt_or_ge m h with h2 | h2
      · rw [cls_empty_of_lt h2]; simp
      · have := Nat.mul_le_mul_right (q ^ m) (ih h r hh)
        calc _ = (Cls F m h r).ncard * q ^ (m - h + ε r) * q ^ m := by
              rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
              congr 2; omega
          _ ≤ _ := this
    have e3 : (if 2 ≤ r then (Cls F m h (r - 1)).ncard else 0) * q ^ (m - (r - 1)) *
        q ^ (m + 1 - h + ε r) ≤ 3 ^ m * q ^ m.choose 2 * q ^ m := by
      split_ifs with h3
      · rcases lt_or_ge m h with h2 | h2
        · rw [cls_empty_of_lt h2]; simp
        rcases Set.eq_empty_or_nonempty (Cls F m h (r - 1)) with e | ⟨X, hX⟩
        · rw [e]; simp
        have h4 : r - 1 ≤ m := by have := hX.2.2.2; omega
        have := Nat.mul_le_mul_right (q ^ m) (ih h (r - 1) hh)
        refine le_trans ?_ this
        rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add]
        refine Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq ?_)
        simp only [hε]
        split_ifs <;> omega
      · simp
    rw [add_mul, add_mul, hC, pow_succ, pow_add q (m.choose 2)]
    calc _ ≤ 3 ^ m * q ^ m.choose 2 * q ^ m + 3 ^ m * q ^ m.choose 2 * q ^ m +
          3 ^ m * q ^ m.choose 2 * q ^ m := Nat.add_le_add (Nat.add_le_add e1 e2) e3
      _ = _ := by ring

end Finite

end UnitriangularCliques
