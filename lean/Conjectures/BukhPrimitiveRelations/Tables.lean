import Conjectures.BukhPrimitiveRelations.Seed

/-!
# Vectors with coefficients one and minus one

The eight-by-eight table turns the vector of `attainable_seed` into the vector with three negative
and four positive units, and the second table adds one negative unit at a time.
-/

namespace BukhPrimitiveRelations

open Finset

/-- The vector with `s + 1` positive units and `s` negative units on distinct labels. -/
def units (s : ℕ) : Fin (s + 1) ⊕ Fin s → ℤ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem sum_units (s : ℕ) : ∑ i, units s i = 1 := by
  simp [units, Fintype.sum_sum_type]

section EightTable

/-- The labels of the eight-by-eight table. The labels `U, V, W` are negative and `Y, R, S, T` are
positive in the corner vector. -/
def eightLabel : Option (Fin 7) → Option (Fin 7) → Fin 4 ⊕ Fin 3 :=
  let U : Fin 4 ⊕ Fin 3 := .inr 0
  let V : Fin 4 ⊕ Fin 3 := .inr 1
  let W : Fin 4 ⊕ Fin 3 := .inr 2
  let Y : Fin 4 ⊕ Fin 3 := .inl 0
  let R : Fin 4 ⊕ Fin 3 := .inl 1
  let S : Fin 4 ⊕ Fin 3 := .inl 2
  let T : Fin 4 ⊕ Fin 3 := .inl 3
  let t : Fin 8 → Fin 8 → Fin 4 ⊕ Fin 3 :=
    ![![W, W, U, W, Y, W, Y, U],
      ![W, W, W, V, Y, Y, W, V],
      ![U, W, U, R, Y, U, Y, R],
      ![W, V, Y, V, S, Y, V, S],
      ![Y, Y, T, Y, W, Y, Y, T],
      ![W, Y, U, Y, Y, Y, Y, U],
      ![Y, W, Y, V, Y, Y, Y, V],
      ![U, V, T, R, S, U, V, Y]]
  fun x y => t (x.elim 7 Fin.castSucc) (y.elim 7 Fin.castSucc)

/-- The eight-by-eight table with the vector `units 3` in the corner. -/
def eightTable (x y : Option (Fin 7)) : Fin 4 ⊕ Fin 3 → ℤ :=
  if x = none ∧ y = none then units 3 else Pi.single (eightLabel x y) 1

theorem attainable_three : Attainable (units 3) := by
  refine attainable_seed.product (by decide) eightTable
    (Pi.single (.inr 2) 1 - Pi.single (.inl 0) 1) ?_ ?_ ?_
  · intro x y h
    refine ⟨eightLabel x y, ite_eq_right ?_⟩
    rintro ⟨rfl, rfl⟩
    exact h rfl
  · decide +kernel
  · decide +kernel

end EightTable

section Step

variable {s : ℕ}

/-- The unit vector of a label. -/
def unitVec (l : Fin (s + 2) ⊕ Fin (s + 1)) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ := Pi.single l 1

theorem isUnitVec_unitVec (l : Fin (s + 2) ⊕ Fin (s + 1)) : IsUnitVec (unitVec l) := ⟨l, rfl⟩

/-- Neighbours in the path `0, 1, …, s`. -/
def Adj (i k : Fin (s + 1)) : Prop := i.val + 1 = k.val ∨ k.val + 1 = i.val

instance (i k : Fin (s + 1)) : Decidable (Adj i k) := by unfold Adj; infer_instance

/-- The block of the table on two positive indices. -/
def blockPP (σ : Equiv.Perm (Fin (s + 1))) (i k : Fin (s + 1)) :
    Fin (s + 2) ⊕ Fin (s + 1) → ℤ :=
  unitVec (if i = k then .inr i else if Adj i k then .inr (Fin.last s) else
    if k = σ i then .inl i.castSucc else .inl (Fin.last (s + 1)))

/-- The block of the table on a negative and a positive index. -/
def blockNP (j : Fin s) (i : Fin (s + 1)) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ :=
  unitVec (if i = j.castSucc then .inr j.castSucc else if i = j.succ then .inr (Fin.last s) else
    .inl (Fin.last (s + 1)))

/-- The table that adds a negative unit. The labels `X_j`, `X`, `Z_i`, `Y` of the written proof are
`inr j.castSucc`, `inr (last s)`, `inl i.castSucc`, `inl (last (s + 1))`. -/
def stepTable (σ : Equiv.Perm (Fin (s + 1))) :
    Option (Fin (s + 1) ⊕ Fin s) → Option (Fin (s + 1) ⊕ Fin s) →
      Fin (s + 2) ⊕ Fin (s + 1) → ℤ
  | some (.inl i), some (.inl k) => blockPP σ i k
  | some (.inl i), some (.inr j) => blockNP j i
  | some (.inr j), some (.inl i) => blockNP j i
  | some (.inr _), some (.inr _) => unitVec (.inl (Fin.last (s + 1)))
  | some (.inl i), none => unitVec (.inl i.castSucc)
  | none, some (.inl k) => unitVec (.inl (σ.symm k).castSucc)
  | some (.inr j), none => unitVec (.inr j.castSucc)
  | none, some (.inr j) => unitVec (.inr j.castSucc)
  | none, none => units (s + 1)

theorem blockNP_eq (j : Fin s) (i : Fin (s + 1)) (l : Fin (s + 2) ⊕ Fin (s + 1)) :
    blockNP j i l = unitVec (.inl (Fin.last (s + 1))) l +
      (if i = j.castSucc then
        unitVec (.inr j.castSucc) l - unitVec (.inl (Fin.last (s + 1))) l else 0) +
      (if i = j.succ then
        unitVec (.inr (Fin.last s)) l - unitVec (.inl (Fin.last (s + 1))) l else 0) := by
  unfold blockNP
  by_cases h1 : i = j.castSucc
  · have h2 : i ≠ j.succ := by rw [h1]; simp [Fin.ext_iff]
    simp only [ite_eq_left h1, ite_eq_right h2]; ring
  · by_cases h2 : i = j.succ
    · simp only [ite_eq_right h1, ite_eq_left h2]; ring
    · simp only [ite_eq_right h1, ite_eq_right h2]; ring

theorem path_sum (i k : Fin (s + 1)) (c : ℤ) :
    (∑ j : Fin s, ((if i = j.castSucc then if k = j.succ then c else 0 else 0) +
      if i = j.succ then if k = j.castSucc then c else 0 else 0)) = if Adj i k then c else 0 := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ j : Fin s, if i = j.castSucc then if k = j.succ then c else 0 else 0) =
      if i.val + 1 = k.val then c else 0 := by
    by_cases h : i.val + 1 = k.val
    · have hi : i.val < s := by omega
      rw [ite_eq_left h, Finset.sum_eq_single ⟨i, hi⟩]
      · rw [ite_eq_left (by ext; rfl), ite_eq_left (by ext; simpa using h.symm)]
      · intro b _ hb
        exact ite_eq_right fun h' => hb (by ext; simp [h'])
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · subst h1; subst h2; simp at h
      · rfl
      · rfl
  have h2 : (∑ j : Fin s, if i = j.succ then if k = j.castSucc then c else 0 else 0) =
      if k.val + 1 = i.val then c else 0 := by
    by_cases h : k.val + 1 = i.val
    · have hi : k.val < s := by omega
      rw [ite_eq_left h, Finset.sum_eq_single ⟨k, hi⟩]
      · rw [ite_eq_left (by ext; simpa using h.symm), ite_eq_left (by ext; rfl)]
      · intro b _ hb
        split_ifs with h1 h2
        · exact absurd (by ext; simp [h2]) hb
        · rfl
        · rfl
      · simp
    · rw [ite_eq_right h]
      refine Finset.sum_eq_zero fun j _ => ?_
      split_ifs with h1 h2
      · subst h1; subst h2; simp at h
      · rfl
      · rfl
  rw [h1, h2]
  unfold Adj
  split_ifs <;> omega

theorem blockPP_eq {σ : Equiv.Perm (Fin (s + 1))} (hσ : ∀ i, σ i ≠ i ∧ ¬ Adj i (σ i))
    (i k : Fin (s + 1)) (l : Fin (s + 2) ⊕ Fin (s + 1)) :
    blockPP σ i k l = unitVec (.inl (Fin.last (s + 1))) l +
      (if i = k then unitVec (.inr i) l - unitVec (.inl (Fin.last (s + 1))) l else 0) +
      (∑ j : Fin s, ((if i = j.castSucc then if k = j.succ then
        unitVec (.inr (Fin.last s)) l - unitVec (.inl (Fin.last (s + 1))) l else 0 else 0) +
        if i = j.succ then if k = j.castSucc then
          unitVec (.inr (Fin.last s)) l - unitVec (.inl (Fin.last (s + 1))) l else 0 else 0)) +
      (if k = σ i then
        unitVec (.inl i.castSucc) l - unitVec (.inl (Fin.last (s + 1))) l else 0) := by
  rw [path_sum]
  unfold blockPP
  by_cases h1 : i = k
  · have h2 : ¬ Adj i k := by unfold Adj; rw [h1]; omega
    have h3 : k ≠ σ i := fun h => (hσ i).1 (h ▸ h1.symm)
    simp only [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3]; ring
  · by_cases h2 : Adj i k
    · have h3 : k ≠ σ i := fun h => (hσ i).2 (h ▸ h2)
      simp only [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3]; ring
    · by_cases h3 : k = σ i
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]; ring
      · simp only [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]; ring

/-- The diagonal entry of a positive index, split according to whether the index is the last. -/
theorem diag_split (i : Fin (s + 1)) (f : Fin (s + 1) → ℤ) (c : ℤ) :
    f i - c = (∑ j : Fin s, if i = j.castSucc then f j.castSucc - c else 0) +
      if i = Fin.last s then f (Fin.last s) - c else 0 := by
  have := Fin.sum_univ_castSucc (fun k : Fin (s + 1) => if i = k then f k - c else 0)
  simpa using this

theorem units_succ (l : Fin (s + 2) ⊕ Fin (s + 1)) :
    units (s + 1) l = (∑ i : Fin (s + 1), unitVec (.inl i.castSucc) l) +
      unitVec (.inl (Fin.last (s + 1))) l - (∑ j : Fin s, unitVec (.inr j.castSucc) l) -
      unitVec (.inr (Fin.last s)) l := by
  have h1 := Fin.sum_univ_castSucc
    (fun k : Fin (s + 2) => (unitVec (.inl k) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
  have h2 := Fin.sum_univ_castSucc
    (fun k : Fin (s + 1) => (unitVec (.inr k) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
  rw [← h1, sub_sub, ← h2]
  rcases l with l | l <;> simp [units, unitVec, Pi.single_apply]

theorem weight_sum (f : Option (Fin (s + 1) ⊕ Fin s) → ℤ) :
    ∑ y, weight (units s) y * f y =
      (∑ i, f (some (.inl i))) - (∑ j, f (some (.inr j))) - f none := by
  simp only [Fintype.sum_option, Fintype.sum_sum_type, weight, units, Option.elim, Sum.elim_inl,
    Sum.elim_inr, neg_one_mul, one_mul, Finset.sum_neg_distrib]
  ring

theorem attainable_step (hs : Attainable (units s)) (σ : Equiv.Perm (Fin (s + 1)))
    (hσ : ∀ i, σ i ≠ i ∧ ¬ Adj i (σ i)) : Attainable (units (s + 1)) := by
  refine hs.product (sum_units s) (stepTable σ)
    (unitVec (.inr (Fin.last s)) - unitVec (.inl (Fin.last (s + 1)))) ?_ ?_ ?_
  · rintro (_ | _ | _) (_ | _ | _) h
    · exact absurd rfl h
    all_goals exact isUnitVec_unitVec _
  · intro x l
    rw [weight_sum, Pi.sub_apply]
    rcases x with _ | i | j
    · simp only [stepTable]
      rw [units_succ, Equiv.sum_comp σ.symm
        fun k => (unitVec (.inl k.castSucc) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l]
      ring
    · simp only [stepTable, blockPP_eq hσ, blockNP_eq]
      have h := diag_split i (fun k => (unitVec (.inr k) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
        (unitVec (.inl (Fin.last (s + 1))) l)
      have h' := diag_split i
        (fun _ => (unitVec (.inr (Fin.last s)) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
        (unitVec (.inl (Fin.last (s + 1))) l)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (s := (univ : Finset (Fin (s + 1)))),
        Finset.sum_comm (s := (univ : Finset (Fin (s + 1))))]
      simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, nsmul_eq_mul]
      push_cast
      linarith
    · simp only [stepTable, blockNP_eq, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        nsmul_eq_mul]
      push_cast
      ring
  · intro y l
    rw [weight_sum, Pi.sub_apply]
    rcases y with _ | k | j
    · simp only [stepTable]
      rw [units_succ]
      ring
    · simp only [stepTable, blockPP_eq hσ, blockNP_eq]
      have h := diag_split k (fun k => (unitVec (.inr k) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
        (unitVec (.inl (Fin.last (s + 1))) l)
      have h' := diag_split k
        (fun _ => (unitVec (.inr (Fin.last s)) : Fin (s + 2) ⊕ Fin (s + 1) → ℤ) l)
        (unitVec (.inl (Fin.last (s + 1))) l)
      have h3 : ∀ i, (k = σ i) = (i = σ.symm k) := fun i => propext
        ⟨fun h => by rw [h, Equiv.symm_apply_apply], fun h => by rw [h, Equiv.apply_symm_apply]⟩
      simp only [h3, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [Finset.sum_comm (s := (univ : Finset (Fin (s + 1)))),
        Finset.sum_comm (s := (univ : Finset (Fin (s + 1))))]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, nsmul_eq_mul]
      push_cast
      linarith
    · simp only [stepTable, blockNP_eq, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        nsmul_eq_mul]
      push_cast
      ring

end Step

/-- For every `s ≥ 3` the vector with `s` negative and `s + 1` positive units is attainable. -/
theorem attainable_units {s : ℕ} (hs : 3 ≤ s) : Attainable (units s) := by
  induction s, hs using Nat.le_induction with
  | base => exact attainable_three
  | succ s hs ih =>
    refine attainable_step ih (Equiv.addRight 2) fun i => ?_
    have h2 : ((2 : Fin (s + 1)) : ℕ) = 2 := by
      rw [Fin.coe_ofNat_eq_mod]; exact Nat.mod_eq_of_lt (by omega)
    have hv : ((i + 2 : Fin (s + 1)) : ℕ) = i + 2 ∨
        ((i + 2 : Fin (s + 1)) : ℕ) + (s + 1) = i + 2 := by
      rw [Fin.val_add, h2]
      by_cases h : i.val + 2 < s + 1
      · left; exact Nat.mod_eq_of_lt h
      · right
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    constructor
    · intro h
      have := congrArg Fin.val h
      simp only [Equiv.coe_addRight] at this
      omega
    · simp only [Adj, Equiv.coe_addRight]
      omega

end BukhPrimitiveRelations
