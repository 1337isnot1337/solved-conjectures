import Conjectures.FuTangHanZengGamma.Statement
import Conjectures.FuTangHanZengGamma.Words

/-!
# Encoding 123-avoiding permutations by pairs of words

Colour a position `j` of `π` with A (`true`) when it starts an ascent, i.e. some later value
is larger. For a 123-avoiding permutation this happens exactly when `π j + j + 1 < n`
(`encode`), and the two colour classes are decreasing subsequences (`Chains`). Conversely,
every balanced pair of words is realised by a unique permutation made of two decreasing
chains, and that permutation is canonically encoded by the pair if and only if the Dyck
condition holds.

The excedances and fixed points of `π` are read on the words (`Chains.lt_iff`,
`Chains.eq_iff`), which gives (`map_G_eq`)

`G n = ∑_{x ∈ goodWords n} X ^ excW x`.
-/

namespace FtzGamma

open Finset Polynomial

variable {n : ℕ}

/-- The canonical colouring: position `j` has colour A iff `π j + j + 1 < n`, and a value has
the colour of its position. -/
def encode (π : Equiv.Perm (Fin n)) : Word n :=
  (fun j => decide ((π j : ℕ) + j + 1 < n), fun v => decide ((v : ℕ) + (π.symm v : ℕ) + 1 < n))

/-- `π` is the union of two decreasing subsequences, coloured by `x`. -/
structure Chains (π : Equiv.Perm (Fin n)) (x : Word n) : Prop where
  val_color : ∀ j, x.2 (π j) = x.1 j
  anti : ∀ j l, j < l → x.1 j = x.1 l → π l < π j

/-! ### Interval counts on `Fin n` -/

lemma cnt_add_cnt_not (p : Fin n → Bool) {a b : ℕ} (hb : b ≤ n) :
    cnt p a b + cnt (fun v => !p v) a b = b - a := by
  unfold cnt
  rw [← sum_add_distrib, sum_congr rfl fun j hj => show bit p j + bit (fun v => !p v) j = 1 by
    have : j < n := by simp at hj; omega
    simp only [bit, this, dite_true]; cases p ⟨j, this⟩ <;> rfl]
  simp

lemma card_interval_true (p : Fin n → Bool) (a b : ℕ) :
    (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b ∧ p v = true).card = cnt p a b :=
  (cnt_eq_card p a b).symm

lemma card_interval_false (p : Fin n → Bool) {a b : ℕ} (hb : b ≤ n) :
    (univ.filter fun v : Fin n => a ≤ v.val ∧ v.val < b ∧ p v = false).card + cnt p a b
      = b - a := by
  have h1 := cnt_eq_card (fun v => !p v) a b
  have h2 := cnt_add_cnt_not p (a := a) hb
  simp only [Bool.not_eq_true'] at h1
  omega

lemma card_lt_true (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = true ∧ l < j).card = cnt p 0 j := by
  rw [← card_interval_true]
  congr 1; ext l; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := l.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_lt_false (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = false ∧ l < j).card + cnt p 0 j = j := by
  have := card_interval_false p (a := 0) (b := j) (by omega)
  rw [Nat.sub_zero] at this
  rw [← this]
  congr 2; ext l; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := l.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_gt_true (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = true ∧ j < v).card = cnt p (j + 1) n := by
  rw [← card_interval_true]
  congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := v.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_gt_false (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ j < v).card + cnt p (j + 1) n + (j + 1) = n := by
  have := card_interval_false p (a := j + 1) (b := n) le_rfl
  have hj := j.isLt
  rw [show (univ.filter fun v : Fin n => p v = false ∧ j < v)
      = univ.filter fun v : Fin n => (j : ℕ) + 1 ≤ v.val ∧ v.val < n ∧ p v = false by
    ext v; simp only [mem_filter, mem_univ, true_and, Fin.lt_def]; have := v.isLt
    exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩]
  omega

lemma card_lt_false' (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun l : Fin n => p l = false ∧ l < j).card = j - cnt p 0 j := by
  have := card_lt_false p j; omega

lemma card_gt_false' (p : Fin n → Bool) (j : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ j < v).card = n - (j + 1) - cnt p (j + 1) n := by
  have := card_gt_false p j; omega

lemma card_ge_true (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = true ∧ θ ≤ v).card = cnt p θ n := by
  rw [← card_interval_true]
  congr 1; ext v; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; have := v.isLt
  exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩

lemma card_ge_false (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v).card + cnt p θ n + θ = n := by
  have := card_interval_false p (a := θ) (b := n) le_rfl
  have hθ := θ.isLt
  rw [show (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v)
      = univ.filter fun v : Fin n => (θ : ℕ) ≤ v.val ∧ v.val < n ∧ p v = false by
    ext v; simp only [mem_filter, mem_univ, true_and, Fin.le_def]; have := v.isLt
    exact ⟨fun h => ⟨by omega, by omega, h.1⟩, fun h => ⟨h.2.2, by omega⟩⟩]
  omega

lemma card_ge_false' (p : Fin n → Bool) (θ : Fin n) :
    (univ.filter fun v : Fin n => p v = false ∧ θ ≤ v).card = n - θ - cnt p θ n := by
  have := card_ge_false p θ; omega

lemma cnt_full (p : Fin n → Bool) : cnt p 0 n = (univ.filter fun v => p v = true).card := by
  rw [cnt_eq_card]; congr 1; ext v; simp

/-! ### Ranks in a finite set -/

section rank

variable {q : Fin n → Prop} [DecidablePred q] {v₀ θ : Fin n}

lemma lt_iff_rank (hq : q v₀) :
    θ < v₀ ↔ (univ.filter fun v => q v ∧ v₀ < v).card + 1
      ≤ (univ.filter fun v => q v ∧ θ < v).card := by
  constructor
  · intro h
    have hsub : insert v₀ (univ.filter fun v => q v ∧ v₀ < v)
        ⊆ univ.filter fun v => q v ∧ θ < v := by
      intro v hv
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨h1, h2⟩
      · exact ⟨hq, h⟩
      · exact ⟨h1, h.trans h2⟩
    have := card_le_card hsub
    rwa [card_insert_of_notMem (by simp)] at this
  · intro h
    by_contra hc
    have hsub : (univ.filter fun v => q v ∧ θ < v) ⊆ univ.filter fun v => q v ∧ v₀ < v := by
      intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lt_of_le_of_lt (not_lt.mp hc) hv.2⟩
    have := card_le_card hsub
    omega

lemma lt_iff_rank' (hq : q v₀) :
    v₀ < θ ↔ (univ.filter fun v => q v ∧ θ ≤ v).card
      ≤ (univ.filter fun v => q v ∧ v₀ < v).card := by
  constructor
  · intro h
    exact card_le_card fun v hv => by
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      exact ⟨hv.1, lt_of_lt_of_le h hv.2⟩
  · intro h
    by_contra hc
    have hsub : insert v₀ (univ.filter fun v => q v ∧ v₀ < v)
        ⊆ univ.filter fun v => q v ∧ θ ≤ v := by
      intro v hv
      simp only [mem_insert, mem_filter, mem_univ, true_and] at hv ⊢
      rcases hv with rfl | ⟨h1, h2⟩
      · exact ⟨hq, not_lt.mp hc⟩
      · exact ⟨h1, (not_lt.mp hc).trans h2.le⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp)] at this
    omega

lemma eq_iff_rank (hq : q v₀) :
    v₀ = θ ↔ q θ ∧ (univ.filter fun v => q v ∧ θ < v).card
      = (univ.filter fun v => q v ∧ v₀ < v).card := by
  constructor
  · rintro rfl; exact ⟨hq, rfl⟩
  · rintro ⟨hθ, h⟩
    rcases lt_trichotomy θ v₀ with h1 | h1 | h1
    · have := (lt_iff_rank hq).mp h1; omega
    · exact h1.symm
    · have := (lt_iff_rank hθ (θ := v₀)).mp h1; omega

end rank

/-! ### Two decreasing chains -/

namespace Chains

variable {π : Equiv.Perm (Fin n)} {x : Word n}

lemma balanced (hc : Chains π x) : Balanced x := by
  unfold Balanced
  rw [cnt_full, cnt_full]
  refine card_nbij' π π.symm (fun j hj => ?_) (fun v hv => ?_) (fun j _ => by simp)
    (fun v _ => by simp)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hj ⊢
    rw [hc.val_color, hj]
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
    rw [← hc.val_color, Equiv.apply_symm_apply, hv]

/-- The values above `π j` in its colour are the images of the earlier positions of that
colour. -/
lemma rank (hc : Chains π x) (j : Fin n) :
    (univ.filter fun v => x.2 v = x.1 j ∧ π j < v).card
      = (univ.filter fun l => x.1 l = x.1 j ∧ l < j).card := by
  refine card_nbij' π.symm π (fun v hv => ?_) (fun l hl => ?_) (fun v _ => by simp)
    (fun l _ => by simp)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hv ⊢
    have hcol : x.1 (π.symm v) = x.1 j := by rw [← hc.val_color, Equiv.apply_symm_apply, hv.1]
    refine ⟨hcol, ?_⟩
    rcases lt_trichotomy (π.symm v) j with h | h | h
    · exact h
    · exact absurd (by rw [← h, Equiv.apply_symm_apply]) (ne_of_lt hv.2)
    · have := hc.anti j (π.symm v) h hcol.symm
      rw [Equiv.apply_symm_apply] at this
      exact absurd hv.2 (not_lt.mpr this.le)
  · simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and] at hl ⊢
    exact ⟨by rw [hc.val_color, hl.1], hc.anti l j hl.2 hl.1⟩

/-- A union of two decreasing chains avoids 123. -/
lemma not_contains123 (hc : Chains π x) : ¬Contains123 π := by
  rintro ⟨i, j, k, hij, hjk, h1, h2⟩
  have a1 := hc.anti i j hij
  have a2 := hc.anti j k hjk
  have a3 := hc.anti i k (hij.trans hjk)
  cases hi : x.1 i <;> cases hj : x.1 j <;> cases hk : x.1 k <;> simp_all <;>
    first
    | exact absurd h1 (not_lt.mpr a1.le)
    | exact absurd h2 (not_lt.mpr a2.le)
    | exact absurd (h1.trans h2) (not_lt.mpr a3.le)

/-- A permutation made of two decreasing chains is determined by its colouring. -/
lemma unique {σ : Equiv.Perm (Fin n)} (hπ : Chains π x) (hσ : Chains σ x) : π = σ := by
  ext1 j
  have hq : x.2 (π j) = x.1 j := hπ.val_color j
  refine (eq_iff_rank (q := fun v => x.2 v = x.1 j) hq).mpr ⟨hσ.val_color j, ?_⟩
  rw [hπ.rank, hσ.rank]

lemma toNat_eq (b : Bool) : (b.toNat = 1 ↔ b = true) ∧ (b.toNat = 0 ↔ b = false) := by
  cases b <;> simp

/-- Excedances of `π` read on the words. -/
lemma lt_iff (hc : Chains π x) (j : Fin n) : j < π j ↔ ePos x j = 1 := by
  have hb := hc.balanced
  rw [lt_iff_rank (q := fun v => x.2 v = x.1 j) (hc.val_color j), hc.rank]
  have p1 := cnt_succ x.1 (Nat.zero_le (j : ℕ))
  have w1 := cnt_add x.2 (Nat.zero_le ((j : ℕ) + 1)) (show (j : ℕ) + 1 ≤ n by omega)
  unfold Balanced at hb
  unfold ePos Psi Phi kA
  rw [bit_fin] at p1 ⊢
  have l1 := cnt_le x.1 0 j
  have l2 := cnt_le x.2 (j + 1) n
  cases hx : x.1 j
  · have e1 := card_lt_false x.1 j
    have e2 := card_gt_false x.2 j
    generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 ⊢
    generalize (univ.filter fun v : Fin n => x.2 v = false ∧ j < v).card = B at e2 ⊢
    simp only [hx, Bool.toNat_false] at p1 ⊢
    rw [ite_eq_right (show ¬(0 : ℕ) = 1 by decide)]
    have hk : (cnt x.1 0 n : ℤ) = cnt x.2 0 (j + 1) + cnt x.2 (j + 1) n := by omega
    have t1 : (A : ℤ) + cnt x.1 0 j = j := by exact_mod_cast e1
    have t2 : (B : ℤ) + cnt x.2 (j + 1) n + (j + 1) = n := by exact_mod_cast e2
    have t4 : (cnt x.1 0 (j + 1) : ℤ) = cnt x.1 0 j := by exact_mod_cast p1
    push_cast
    split_ifs <;> constructor <;> intro <;> first | rfl | contradiction | (exfalso; linarith) | (zify; linarith)
  · rw [card_lt_true, card_gt_true]
    simp only [hx, Bool.toNat_true] at p1 ⊢
    rw [ite_eq_left trivial]
    have hk : (cnt x.1 0 n : ℤ) = cnt x.2 0 (j + 1) + cnt x.2 (j + 1) n := by omega
    have t4 : (cnt x.1 0 (j + 1) : ℤ) = cnt x.1 0 j + 1 := by exact_mod_cast p1
    split_ifs <;> constructor <;> intro <;> first | rfl | contradiction | (exfalso; linarith) | (zify; linarith)

/-- Fixed points of `π` read on the words. -/
lemma eq_iff (hc : Chains π x) (j : Fin n) :
    π j = j ↔ (bit x.1 j = 1 ∧ bit x.2 j = 1 ∧ Phi x j = -1) ∨
      (bit x.1 j = 0 ∧ bit x.2 j = 0 ∧ Psi x j = 1) := by
  have hb := hc.balanced
  rw [eq_iff_rank (q := fun v => x.2 v = x.1 j) (hc.val_color j), hc.rank]
  have w2 := cnt_succ x.2 (Nat.zero_le (j : ℕ))
  have w1 := cnt_add x.2 (Nat.zero_le ((j : ℕ) + 1)) (show (j : ℕ) + 1 ≤ n by omega)
  unfold Balanced at hb
  unfold Psi Phi kA
  rw [bit_fin, bit_fin]
  rw [bit_fin] at w2
  cases hx : x.1 j <;> cases hy : x.2 j <;> simp only [hy, Bool.toNat_true, Bool.toNat_false] at w2
  · have l1 := cnt_le x.1 0 j
    have l2 := cnt_le x.2 (j + 1) n
    have e1 := card_lt_false x.1 j
    have e2 := card_gt_false x.2 j
    generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 ⊢
    generalize (univ.filter fun v : Fin n => x.2 v = false ∧ j < v).card = B at e2 ⊢
    simp only [Bool.toNat_false, true_and]
    constructor <;> intro h <;> omega
  · simp
  · simp
  · rw [card_lt_true, card_gt_true]
    simp only [Bool.toNat_true, true_and]
    constructor <;> intro h <;> omega

/-- Under the Dyck condition the chains are coloured canonically. -/
lemma encode_eq (hc : Chains π x) (hd : Dyck x) : encode π = x := by
  have h1 : ∀ j, (encode π).1 j = x.1 j := by
    intro j
    have hdj := hd j j.isLt
    unfold DyckAt at hdj
    have hθ : n - 1 - (j : ℕ) < n := by omega
    have key := lt_iff_rank' (q := fun v => x.2 v = x.1 j) (θ := ⟨n - 1 - j, hθ⟩)
      (hc.val_color j)
    rw [hc.rank] at key
    rw [show n - (j + 1) = n - 1 - j by omega] at hdj
    have hiff : (π j : ℕ) + j + 1 < n ↔ π j < ⟨n - 1 - j, hθ⟩ := by
      rw [Fin.lt_def]; have := (π j).isLt; simp only; omega
    simp only [encode]
    have l1 := cnt_le x.1 0 j
    have l2 := cnt_le x.2 (n - 1 - j) n
    cases hx : x.1 j
    · simp only [hx] at key
      have e1 := card_lt_false x.1 j
      have e2 := card_ge_false x.2 ⟨n - 1 - j, hθ⟩
      generalize (univ.filter fun l : Fin n => x.1 l = false ∧ l < j).card = A at e1 key
      generalize (univ.filter fun v : Fin n => x.2 v = false ∧ (⟨n - 1 - j, hθ⟩ : Fin n) ≤ v).card
        = B at e2 key
      simp only [decide_eq_false_iff_not, hiff, key]
      try simp only at *
      omega
    · simp only [hx] at key
      rw [card_lt_true, card_ge_true] at key
      simp only [decide_eq_true_eq, hiff, key]
      try simp only at *
      omega
  refine Prod.ext (funext h1) (funext fun v => ?_)
  have := h1 (π.symm v)
  simp only [encode, Equiv.apply_symm_apply] at this ⊢
  rw [this, ← hc.val_color, Equiv.apply_symm_apply]

end Chains

/-! ### Every balanced pair is realised -/

/-- The decreasing bijection between two finite sets of the same size. -/
noncomputable def revIso (S T : Finset (Fin n)) (h : S.card = T.card) : S ≃ T :=
  (S.orderIsoOfFin rfl).symm.toEquiv.trans (Fin.revPerm.trans (T.orderIsoOfFin h.symm).toEquiv)

lemma revIso_lt {S T : Finset (Fin n)} (h : S.card = T.card) {a b : S} (hab : a < b) :
    (revIso S T h b : Fin n) < revIso S T h a := by
  change ((T.orderIsoOfFin h.symm) (Fin.rev ((S.orderIsoOfFin rfl).symm b)) : Fin n)
    < (T.orderIsoOfFin h.symm) (Fin.rev ((S.orderIsoOfFin rfl).symm a))
  rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Fin.rev_lt_rev, OrderIso.lt_iff_lt]
  exact hab

/-- A permutation realising a balanced pair of words as two decreasing chains. -/
lemma exists_chains {x : Word n} (hb : Balanced x) : ∃ π, Chains π x := by
  classical
  set P := univ.filter fun j => x.1 j = true
  set V := univ.filter fun v => x.2 v = true
  set P' := Pᶜ
  set V' := Vᶜ
  have hPV : P.card = V.card := by unfold Balanced at hb; rwa [cnt_full, cnt_full] at hb
  have hPV' : P'.card = V'.card := by rw [card_compl, card_compl, hPV]
  let e : {j // x.1 j = true} ≃ {v // x.2 v = true} :=
    (Equiv.subtypeEquivRight fun j => by simp [P]).trans
      ((revIso P V hPV).trans (Equiv.subtypeEquivRight fun v => by simp [V]))
  let f : {j // ¬x.1 j = true} ≃ {v // ¬x.2 v = true} :=
    (Equiv.subtypeEquivRight fun j => by simp [P', P]).trans
      ((revIso P' V' hPV').trans (Equiv.subtypeEquivRight fun v => by simp [V', V]))
  have happ : ∀ j, Equiv.subtypeCongr e f j
      = if h : x.1 j = true then (e ⟨j, h⟩ : Fin n) else (f ⟨j, h⟩ : Fin n) := by
    intro j
    by_cases h : x.1 j = true <;> simp [Equiv.subtypeCongr, Equiv.sumCompl, h]
  refine ⟨Equiv.subtypeCongr e f, ⟨fun j => ?_, fun j l hjl hcol => ?_⟩⟩
  · rw [happ]
    by_cases h : x.1 j = true
    · rw [dite_eq_left h, h]; exact (e ⟨j, h⟩).2
    · rw [dite_eq_right h]
      have := (f ⟨j, h⟩).2
      simp only [Bool.not_eq_true] at this h
      rw [this, h]
  · rw [happ, happ]
    by_cases h : x.1 j = true
    · have h' : x.1 l = true := hcol ▸ h
      rw [dite_eq_left h, dite_eq_left h']
      exact revIso_lt hPV (a := ⟨j, by simp [P, h]⟩) (b := ⟨l, by simp [P, h']⟩) hjl
    · have h' : ¬x.1 l = true := hcol ▸ h
      rw [dite_eq_right h, dite_eq_right h']
      exact revIso_lt hPV' (a := ⟨j, by simp [P', P, h]⟩) (b := ⟨l, by simp [P', P, h']⟩) hjl

/-! ### The canonical colouring of a 123-avoiding permutation -/

/-- A right-to-left maximum at `j` forces `π j + j + 1 ≥ n`. -/
lemma le_of_rlMax (π : Equiv.Perm (Fin n)) {j : Fin n} (h : ∀ m, j < m → π m < π j) :
    n ≤ (π j : ℕ) + j + 1 := by
  have := card_le_card_of_injOn π (s := Ioi j) (t := Iio (π j))
    (fun m hm => by simp only [coe_Ioi, Set.mem_Ioi, coe_Iio, Set.mem_Iio] at hm ⊢; exact h m hm)
    (π.injective.injOn)
  rw [Fin.card_Ioi, Fin.card_Iio] at this
  omega

/-- In a 123-avoiding permutation, the start of an ascent satisfies `π j + j + 1 < n`. -/
lemma lt_of_ascent {π : Equiv.Perm (Fin n)} (hπ : ¬Contains123 π) {j l : Fin n} (hjl : j < l)
    (h : π j < π l) : (π j : ℕ) + j + 1 < n := by
  by_contra hc
  have hbig : ∀ i, i < j → π j < π i := by
    intro i hi
    rcases lt_trichotomy (π i) (π j) with h' | h' | h'
    · exact absurd ⟨i, j, l, hi, hjl, h', h⟩ hπ
    · exact absurd (π.injective h') (ne_of_lt hi)
    · exact h'
  have := card_le_card_of_injOn π (s := insert l (Iio j)) (t := Ioi (π j))
    (fun m hm => by
      simp only [coe_insert, coe_Iio, Set.mem_insert_iff, Set.mem_Iio, coe_Ioi,
        Set.mem_Ioi] at hm ⊢
      rcases hm with rfl | hm
      · exact h
      · exact hbig m hm)
    (π.injective.injOn)
  rw [card_insert_of_notMem (by simp [not_lt.mpr hjl.le]), Fin.card_Iio, Fin.card_Ioi] at this
  omega

lemma chains_encode {π : Equiv.Perm (Fin n)} (hπ : ¬Contains123 π) : Chains π (encode π) := by
  refine ⟨fun j => by simp [encode], fun j l hjl hcol => ?_⟩
  simp only [encode, decide_eq_decide] at hcol
  rcases lt_trichotomy (π l) (π j) with h | h | h
  · exact h
  · exact absurd (π.injective h) (ne_of_gt hjl)
  · by_cases hA : (π l : ℕ) + l + 1 < n
    · -- `l` starts an ascent, which completes `π j < π l` into a 123
      have : ¬∀ m, l < m → π m < π l := fun hm => by have := le_of_rlMax π hm; omega
      simp only [not_forall, not_lt] at this
      obtain ⟨m, hlm, hm⟩ := this
      exact absurd ⟨j, l, m, hjl, hlm, h, lt_of_le_of_ne hm (fun e => absurd (π.injective e)
        (ne_of_lt hlm))⟩ hπ
    · exact absurd (hcol.mp (lt_of_ascent hπ hjl h)) hA

/-- The encoding of any permutation satisfies the Dyck condition. -/
lemma dyck_encode (π : Equiv.Perm (Fin n)) : Dyck (encode π) := by
  intro i hi
  unfold DyckAt
  rw [cnt_eq_card, cnt_eq_card]
  refine card_le_card_of_injOn π.symm (fun v hv => ?_) (π.symm.injective.injOn)
  simp only [coe_filter, Set.mem_ofPred_eq, mem_univ, true_and, encode, decide_eq_true_eq,
    Equiv.apply_symm_apply] at hv ⊢
  omega

/-! ### The excedance polynomial on words -/

/-- The excedance polynomial of the 123-avoiding derangements, read on the words. -/
theorem map_G_eq (n : ℕ) :
    (G n).map (Int.castRingHom ℚ) = ∑ x ∈ goodWords n, (X : ℚ[X]) ^ excW x := by
  classical
  let decode : Word n → Equiv.Perm (Fin n) := fun x =>
    if hb : Balanced x then Classical.choose (exists_chains hb) else 1
  have hdecode : ∀ x, Balanced x → Chains (decode x) x := fun x hb => by
    simp only [decode, dite_eq_left hb]; exact Classical.choose_spec (exists_chains hb)
  have hexc : ∀ (π : Equiv.Perm (Fin n)) (x : Word n), Chains π x → exc π = excW x := by
    intro π x hc
    rw [exc, card_filter, excW, ← Fin.sum_univ_eq_sum_range]
    refine sum_congr rfl fun j _ => ?_
    have h01 : ePos x j ≤ 1 := by unfold ePos; split_ifs <;> simp
    by_cases h : j < π j
    · rw [ite_eq_left h, (hc.lt_iff j).mp h]
    · rw [ite_eq_right h]; have := (hc.lt_iff j).not.mp h; omega
  have hder : ∀ (π : Equiv.Perm (Fin n)) (x : Word n), Chains π x → ((∀ i, π i ≠ i) ↔ NoFix x) := by
    intro π x hc
    constructor
    · intro h j hj
      have := (hc.eq_iff ⟨j, hj⟩).not.mp (h ⟨j, hj⟩)
      exact not_or.mp this
    · intro h i hi
      rcases (hc.eq_iff i).mp hi with h' | h'
      · exact (h i i.isLt).1 h'
      · exact (h i i.isLt).2 h'
  simp only [G, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X]
  refine sum_nbij' encode decode (fun π hπ => ?_) (fun x hx => ?_) (fun π hπ => ?_)
    (fun x hx => ?_) (fun π hπ => ?_)
  · simp only [mem_filter, mem_univ, true_and, goodWords] at hπ ⊢
    have hc := chains_encode hπ.2
    exact ⟨hc.balanced, dyck_encode π, (hder π _ hc).mp hπ.1⟩
  · simp only [mem_filter, mem_univ, true_and, goodWords] at hx ⊢
    have hc := hdecode x hx.1
    exact ⟨(hder _ x hc).mpr hx.2.2, hc.not_contains123⟩
  · simp only [mem_filter, mem_univ, true_and] at hπ
    have hc := chains_encode hπ.2
    exact (hdecode _ hc.balanced).unique hc
  · simp only [mem_filter, mem_univ, true_and, goodWords] at hx
    exact (hdecode x hx.1).encode_eq hx.2.1
  · simp only [mem_filter, mem_univ, true_and] at hπ
    rw [hexc π _ (chains_encode hπ.2)]

end FtzGamma
