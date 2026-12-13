import Mathlib

/-!
# Ruzsa uniform progressions: choosing positions from one set at a time

Section 1 of `results/ruzsa-uniform-progressions/coloring.md`.

We assign to each subset `A ⊆ [m]` a small set `T A` such that whenever `A ⊆ B` and
`B \ A` is large, `T A ∪ T B` meets `B \ A`.

The proof is the probabilistic argument of the written proof, carried out by counting.
For one size rule we sample a left family of lists, a right family of lists and an
orientation of the complete bipartite graph between their indices. A left index is good
for `X` if its list avoids `X` and it beats every right index whose list lies inside `X`.
The written proof first fixes families with many lists outside every set and then
randomizes the orientation; here the left lists and the orientation rows are sampled
together, so the event that no left index is good for `X` factors over the left indices
once the right family is fixed. This avoids the binomial lower tail.
-/

namespace RuzsaUniform.Coloring

open Finset

section Lists

variable {m l : ℕ}

/-- A list lies inside `S`. -/
def Inside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∈ S

/-- A list avoids `S`. -/
def Outside (w : Fin l → Fin m) (S : Finset (Fin m)) : Prop := ∀ c, w c ∉ S

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Inside w S) := by
  unfold Inside; infer_instance

instance (w : Fin l → Fin m) (S : Finset (Fin m)) : Decidable (Outside w S) := by
  unfold Outside; infer_instance

lemma card_inside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Inside w S) = #S ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Inside w S) = Fintype.piFinset fun _ => S := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]; rfl
  rw [this, Fintype.card_piFinset_const]

lemma card_outside (S : Finset (Fin m)) :
    #(univ.filter fun w : Fin l → Fin m => Outside w S) = (m - #S) ^ l := by
  have : (univ.filter fun w : Fin l → Fin m => Outside w S) =
      Fintype.piFinset fun _ => Sᶜ := by
    ext w; simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_compl]; rfl
  rw [this, Fintype.card_piFinset_const, card_compl, Fintype.card_fin]

/-- Sum of an indicator over a finite type, as a cardinality. -/
lemma sum_ite_one {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x, if p x then (1 : ℝ) else 0) = #(univ.filter p) := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- Number of families in which all members indexed by `S` lie inside `X`. -/
lemma card_inside_on {MR : ℕ} (X : Finset (Fin m)) (S : Finset (Fin MR)) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      (#X ^ l) ^ #S * (m ^ l) ^ (MR - #S) := by
  classical
  have : (univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) =
      Fintype.piFinset fun j =>
        if j ∈ S then univ.filter (fun w : Fin l → Fin m => Inside w X) else univ := by
    ext b
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hj
      · simpa using h j hj
      · simp
    · intro h j hj
      have := h j
      rw [if_pos hj] at this
      simpa using this
  rw [this, Fintype.card_piFinset]
  simp only [apply_ite Finset.card]
  rw [Finset.prod_ite]
  simp only [card_inside, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const]
  congr 2
  · simp
  · rw [Finset.filter_not, Finset.card_sdiff_of_subset (by simp)]
    simp

/-- Families with at least `t` members inside `X` are rare. -/
lemma card_many_inside {MR : ℕ} (X : Finset (Fin m)) (t : ℕ) :
    #(univ.filter fun b : Fin MR → Fin l → Fin m =>
        t ≤ #(univ.filter fun j => Inside (b j) X)) ≤
      MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) := by
  classical
  calc _ ≤ #((powersetCard t (univ : Finset (Fin MR))).biUnion fun S =>
        univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) := by
        apply card_le_card
        intro b hb
        simp only [mem_filter, mem_univ, true_and] at hb
        obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq hb
        simp only [mem_biUnion, mem_powersetCard, mem_filter, mem_univ, true_and]
        refine ⟨S, ⟨subset_univ _, hcard⟩, fun j hj => ?_⟩
        have := hS hj
        simpa using this
    _ ≤ ∑ S ∈ powersetCard t (univ : Finset (Fin MR)),
        #(univ.filter fun b : Fin MR → Fin l → Fin m => ∀ j ∈ S, Inside (b j) X) :=
        card_biUnion_le
    _ = ∑ S ∈ powersetCard t (univ : Finset (Fin MR)), (#X ^ l) ^ t * (m ^ l) ^ (MR - t) := by
        apply sum_congr rfl
        intro S hS
        rw [mem_powersetCard] at hS
        rw [card_inside_on, hS.2]
    _ = _ := by rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

end Lists

section Rules

variable {m l : ℕ}

/-- Left index `i` is good for `X`: its list avoids `X` and it beats every right index whose
list lies inside `X`. -/
def GoodL {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) : Prop :=
  Outside (a i) X ∧ ∀ j, Inside (b j) X → o i j = true

instance {ML MR : ℕ} (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
    (o : Fin ML → Fin MR → Bool) (X : Finset (Fin m)) (i : Fin ML) :
    Decidable (GoodL a b o X i) := by unfold GoodL; infer_instance

/-- Decidability instances do not matter in an indicator. -/
lemma ite_inst {p : Prop} (i₁ i₂ : Decidable p) (a b : ℝ) :
    @ite ℝ p i₁ a b = @ite ℝ p i₂ a b := by
  rw [Subsingleton.elim i₁ i₂]

/-- Indicator sums over a pi type factor. -/
lemma sum_pi_boole {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (Q : ι → κ → Prop)
    [∀ i x, Decidable (Q i x)] :
    (∑ r : ι → κ, if ∀ i, Q i (r i) then (1 : ℝ) else 0) =
      ∏ i, ∑ x : κ, if Q i x then (1 : ℝ) else 0 := by
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro r _
  rw [Fintype.prod_boole]

lemma sum_bool_imp (P : Prop) [Decidable P] :
    (∑ x : Bool, if (P → x = true) then (1 : ℝ) else 0) = if P then 1 else 2 := by
  by_cases hP : P <;> simp [hP]

/-- Orientation rows beating a given set of right indices. -/
lemma sum_rows {MR : ℕ} (P : Fin MR → Prop) [DecidablePred P] :
    (∑ r : Fin MR → Bool, if ∀ j, P j → r j = true then (1 : ℝ) else 0) =
      2 ^ #(univ.filter fun j => ¬ P j) := by
  have h := sum_pi_boole (fun j (x : Bool) => P j → x = true)
  simp only [sum_bool_imp] at h
  rw [Finset.prod_ite] at h
  simp only [prod_const_one, prod_const, one_mul] at h
  refine Eq.trans (Finset.sum_congr rfl fun r _ => ?_) h
  exact ite_inst _ _ _ _

/-- The count for one left index, for a fixed right family. -/
lemma sum_one_left {MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ w : Fin l → Fin m, ∑ r : Fin MR → Bool,
      if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
  have h1 : ∀ w : Fin l → Fin m, ∀ r : Fin MR → Bool,
      (if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0) =
      1 - (if Outside w X then (1 : ℝ) else 0) *
        (if ∀ j, Inside (b j) X → r j = true then (1 : ℝ) else 0) := by
    intro w r
    rw [ite_zero_mul_ite_zero, one_mul]
    split_ifs <;> simp_all
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_pi, Fintype.card_fin, Fintype.card_bool, Finset.prod_const, nsmul_eq_mul,
    mul_one]
  rw [← Finset.sum_mul_sum, sum_ite_one, card_outside, sum_rows]
  push_cast
  ring

/-- The count of left families and orientations with no good left index, for a fixed right
family. -/
lemma sum_no_good {ML MR : ℕ} (b : Fin MR → Fin l → Fin m) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
      if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ((m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X)) ^ ML := by
  rw [← sum_one_left b X]
  have h1 : ∀ a : Fin ML → Fin l → Fin m,
      (∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) =
      ∏ i, ∑ r : Fin MR → Bool,
        if ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0 := by
    intro a
    refine Eq.trans (Finset.sum_congr rfl fun o _ => ?_) (sum_pi_boole (fun i (r : Fin MR → Bool) =>
      ¬ (Outside (a i) X ∧ ∀ j, Inside (b j) X → r j = true)))
    exact ite_inst _ _ _ _
  simp only [h1]
  rw [← Fintype.prod_sum (fun (_ : Fin ML) (w : Fin l → Fin m) => ∑ r : Fin MR → Bool,
        if ¬ (Outside w X ∧ ∀ j, Inside (b j) X → r j = true) then (1 : ℝ) else 0)]
  simp

/-- With fewer than `t` right lists inside `X`, one left index fails with probability at
most `1 - ((m - |X|)/m)^l / 2^(t-1)`. -/
lemma one_left_le {MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (b : Fin MR → Fin l → Fin m)
    (X : Finset (Fin m)) (hb : #(univ.filter fun j => Inside (b j) X) < t) :
    (m : ℝ) ^ l * 2 ^ MR -
        ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) ≤
      (m : ℝ) ^ l * 2 ^ MR * (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin MR))) (fun j => Inside (b j) X)
  rw [card_univ, Fintype.card_fin] at hsplit
  set A := #(univ.filter fun j => Inside (b j) X)
  set B := #(univ.filter fun j => ¬ Inside (b j) X)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (2 : ℝ) ^ MR = 2 ^ B * 2 ^ A := by rw [← pow_add, ← hsplit, add_comm]
  have h3 : (2 : ℝ) ^ A ≤ 2 ^ (t - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h4 : ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l = ((m - #X : ℕ) : ℝ) ^ l := by
    rw [div_pow, div_mul_cancel₀]; positivity
  have h5 : (0 : ℝ) ≤ ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by positivity
  have h6 : ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) * ((m : ℝ) ^ l * 2 ^ MR) ≤
      ((m - #X : ℕ) : ℝ) ^ l * 2 ^ B := by
    rw [h2, ← h4]
    have : (0 : ℝ) < 2 ^ (t - 1) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ this]
    have h7 : (0 : ℝ) ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B := by positivity
    calc ((m - #X : ℕ) / (m : ℝ)) ^ l * ((m : ℝ) ^ l * (2 ^ B * 2 ^ A))
        = ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ A := by ring
      _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l * (m : ℝ) ^ l * 2 ^ B * 2 ^ (t - 1) :=
        mul_le_mul_of_nonneg_left h3 h7
  nlinarith

lemma rho_le_one (hm : 0 < m) (t : ℕ) (X : Finset (Fin m)) :
    ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) ≤ 1 := by
  have hX : #X ≤ m := by
    calc #X ≤ #(univ : Finset (Fin m)) := card_le_univ X
      _ = m := by simp
  have h1 : ((m - #X : ℕ) / (m : ℝ)) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hm)]; exact_mod_cast Nat.sub_le m #X
  have h2 : ((m - #X : ℕ) / (m : ℝ)) ^ l ≤ 1 := pow_le_one₀ (by positivity) h1
  have h3 : (1 : ℝ) ≤ 2 ^ (t - 1) := one_le_pow₀ (by norm_num)
  calc _ ≤ ((m - #X : ℕ) / (m : ℝ)) ^ l := div_le_self (by positivity) h3
    _ ≤ 1 := h2

/-- The bad event for one set `X`: no left index is good. -/
lemma sum_badL_le {ML MR t : ℕ} (hm : 0 < m) (ht : 1 ≤ t) (X : Finset (Fin m)) :
    (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML *
        ((MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
          (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML) := by
  set ρ := ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1) with hρ
  have hρ1 : 0 ≤ 1 - ρ := by have := rho_le_one (l := l) hm t X; rw [hρ]; linarith
  set C := ((m : ℝ) ^ l) ^ ML * ((2 : ℝ) ^ MR) ^ ML with hC
  set Dd := ((m : ℝ) ^ l * 2 ^ MR * (1 - ρ)) ^ ML with hDd'
  have hDd : 0 ≤ Dd := by positivity
  rw [Finset.sum_comm]
  have hb : ∀ b : Fin MR → Fin l → Fin m,
      (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
        if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
      (if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd := by
    intro b
    split_ifs with hbig
    · have : (∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool,
          if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤
          ∑ a : Fin ML → Fin l → Fin m, ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
        apply Finset.sum_le_sum; intro a _
        apply Finset.sum_le_sum; intro o _
        split_ifs <;> norm_num
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
        Fintype.card_bool, Finset.prod_const, nsmul_eq_mul, mul_one] at this
      calc _ ≤ _ := this
        _ = 1 * C + 0 := by rw [hC]; push_cast; ring
        _ ≤ 1 * C + Dd := by linarith
    · rw [sum_no_good b X]
      have := one_left_le (MR := MR) hm ht b X (by omega)
      have h0 : (0 : ℝ) ≤ (m : ℝ) ^ l * 2 ^ MR -
          ((m - #X : ℕ) : ℝ) ^ l * 2 ^ #(univ.filter fun j => ¬ Inside (b j) X) := by
        rw [← sum_one_left b X]
        apply Finset.sum_nonneg; intro w _
        apply Finset.sum_nonneg; intro r _
        split_ifs <;> norm_num
      calc _ ≤ Dd := pow_le_pow_left₀ h0 this ML
        _ = 0 * C + Dd := by ring
  calc _ ≤ ∑ b : Fin MR → Fin l → Fin m,
        ((if t ≤ #(univ.filter fun j => Inside (b j) X) then (1 : ℝ) else 0) * C + Dd) :=
        Finset.sum_le_sum fun b _ => hb b
    _ = #(univ.filter fun b : Fin MR → Fin l → Fin m =>
          t ≤ #(univ.filter fun j => Inside (b j) X)) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_ite_one]
        simp [Finset.card_univ, Fintype.card_pi]
    _ ≤ (MR.choose t * ((#X ^ l) ^ t * (m ^ l) ^ (MR - t)) : ℕ) * C +
          ((m : ℝ) ^ l) ^ MR * Dd := by
        gcongr
        exact_mod_cast card_many_inside X t
    _ = _ := by
        have hmR : (0 : ℝ) < m := by exact_mod_cast hm
        have hsecond : ((m : ℝ) ^ l) ^ MR * Dd = ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR *
            ((2 : ℝ) ^ MR) ^ ML * (1 - ρ) ^ ML := by
          rw [hDd', mul_pow, mul_pow]; ring
        rcases Nat.lt_or_ge MR t with hlt | hle
        · rw [Nat.choose_eq_zero_of_lt hlt, hsecond]
          push_cast
          ring
        · have e1 : ((m : ℝ) ^ l) ^ MR = ((m : ℝ) ^ l) ^ (MR - t) * ((m : ℝ) ^ l) ^ t := by
            rw [← pow_add, Nat.sub_add_cancel hle]
          have e2 : ((#X : ℝ) / m) ^ (l * t) * ((m : ℝ) ^ l) ^ t = ((#X : ℝ) ^ l) ^ t := by
            rw [pow_mul, ← mul_pow, ← mul_pow, div_mul_cancel₀ _ (by positivity)]
          have key : ((#X : ℝ) ^ l) ^ t * ((m : ℝ) ^ l) ^ (MR - t) =
              ((m : ℝ) ^ l) ^ MR * ((#X : ℝ) / m) ^ (l * t) := by
            rw [e1, ← e2]; ring
          rw [hsecond]
          push_cast
          rw [key, hC]
          ring

lemma sum_comm4 {α β γ δ : Type*} [Fintype α] [Fintype β] [Fintype γ] (S : Finset δ)
    (F : α → β → γ → δ → ℝ) :
    (∑ a, ∑ b, ∑ c, ∑ x ∈ S, F a b c x) = ∑ x ∈ S, ∑ a, ∑ b, ∑ c, F a b c x := by
  calc _ = ∑ a, ∑ b, ∑ x ∈ S, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _
          apply Finset.sum_congr rfl; intro b _
          exact Finset.sum_comm
    _ = ∑ a, ∑ x ∈ S, ∑ b, ∑ c, F a b c x := by
          apply Finset.sum_congr rfl; intro a _; exact Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Existence of a good outcome: for every `X` with `|X| ≤ x₀` a good left index, and for
every `Y` with `|Y| ≤ y₀` a good right index. -/
theorem exists_good_outcome {ML MR t x₀ y₀ : ℕ} (hm : 0 < m) (ht : 1 ≤ t) {εL εR : ℝ}
    (hεL0 : 0 ≤ εL) (hεR0 : 0 ≤ εR)
    (hL : ∀ X : Finset (Fin m), #X ≤ x₀ →
      (MR.choose t : ℝ) * ((#X : ℝ) / m) ^ (l * t) +
        (1 - ((m - #X : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ ML ≤ εL)
    (hR : ∀ Y : Finset (Fin m), #Y ≤ y₀ →
      (ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
        (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR ≤ εR)
    (hε : 2 ^ m * (εL + εR) < 1) :
    ∃ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m) (o : Fin ML → Fin MR → Bool),
      (∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i) ∧
      (∀ Y : Finset (Fin m), #Y ≤ y₀ → ∃ j, GoodL b a (fun j i => !o i j) Y j) := by
  by_contra hcon
  push Not at hcon
  set SX := (univ : Finset (Finset (Fin m))).filter fun X => #X ≤ x₀
  set SY := (univ : Finset (Finset (Fin m))).filter fun Y => #Y ≤ y₀
  set Ω := ((m : ℝ) ^ l) ^ ML * ((m : ℝ) ^ l) ^ MR * ((2 : ℝ) ^ MR) ^ ML with hΩ
  have hΩpos : 0 < Ω := by positivity
  -- the transpose-negate equivalence on orientations
  let e : (Fin ML → Fin MR → Bool) ≃ (Fin MR → Fin ML → Bool) :=
    { toFun := fun o j i => !o i j
      invFun := fun o' i j => !o' j i
      left_inv := fun o => by funext i j; simp
      right_inv := fun o' => by funext j i; simp }
  -- pointwise: some bad event happens
  have hpt : ∀ (a : Fin ML → Fin l → Fin m) (b : Fin MR → Fin l → Fin m)
      (o : Fin ML → Fin MR → Bool),
      (1 : ℝ) ≤ (∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
        ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
    intro a b o
    have hn0 : ∀ (s : Finset (Finset (Fin m))) (P : Finset (Fin m) → Prop) [DecidablePred P],
        0 ≤ ∑ X ∈ s, if P X then (1 : ℝ) else 0 := by
      intro s P _; apply Finset.sum_nonneg; intro X _; split_ifs <;> norm_num
    by_cases hXall : ∀ X : Finset (Fin m), #X ≤ x₀ → ∃ i, GoodL a b o X i
    · obtain ⟨Y, hY, hbad⟩ := hcon a b o hXall
      have h1 : (1 : ℝ) ≤ ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
        have hmem : Y ∈ SY := by simp [SY, hY]
        have := Finset.single_le_sum
          (f := fun Y => if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0)
          (fun Y _ => by split_ifs <;> norm_num) hmem
        have hb' : ∀ j, ¬ GoodL b a (e o) Y j := hbad
        simpa [hb'] using this
      linarith [hn0 SX (fun X => ∀ i, ¬ GoodL a b o X i)]
    · push Not at hXall
      obtain ⟨X, hX, hbad⟩ := hXall
      have h1 : (1 : ℝ) ≤ ∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0 := by
        have hmem : X ∈ SX := by simp [SX, hX]
        have := Finset.single_le_sum (f := fun X => if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0)
          (fun X _ => by split_ifs <;> norm_num) hmem
        simpa [hbad] using this
      linarith [hn0 SY (fun Y => ∀ j, ¬ GoodL b a (e o) Y j)]
  -- left bad sums
  have hXsum : ∀ X ∈ SX, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) ≤ Ω * εL := by
    intro X hX
    have hX' : #X ≤ x₀ := by simpa [SX] using hX
    calc _ ≤ _ := sum_badL_le (ML := ML) (MR := MR) hm ht X
      _ ≤ Ω * εL := by rw [hΩ]; gcongr; exact hL X hX'
  -- right bad sums, by symmetry
  have hYsum : ∀ Y ∈ SY, (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
      ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) ≤
      Ω * εR := by
    intro Y hY
    have hY' : #Y ≤ y₀ := by simpa [SY] using hY
    have hre : (∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
        ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) =
        ∑ b : Fin MR → Fin l → Fin m, ∑ a : Fin ML → Fin l → Fin m,
          ∑ o' : Fin MR → Fin ML → Bool, if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro b _
      apply Finset.sum_congr rfl; intro a _
      exact Equiv.sum_comp e (fun o' => if ∀ j, ¬ GoodL b a o' Y j then (1 : ℝ) else 0)
    rw [hre]
    calc _ ≤ _ := sum_badL_le (ML := MR) (MR := ML) hm ht Y
      _ = Ω * ((ML.choose t : ℝ) * ((#Y : ℝ) / m) ^ (l * t) +
            (1 - ((m - #Y : ℕ) / (m : ℝ)) ^ l / 2 ^ (t - 1)) ^ MR) := by
          rw [hΩ]; ring
      _ ≤ Ω * εR := by gcongr; exact hR Y hY'
  -- sum everything
  have hcardS : ∀ (P : Finset (Fin m) → Prop) [DecidablePred P],
      (#((univ : Finset (Finset (Fin m))).filter P) : ℝ) ≤ 2 ^ m := by
    intro P _
    have := card_le_univ ((univ : Finset (Finset (Fin m))).filter P)
    simp only [Fintype.card_finset, Fintype.card_fin] at this
    exact_mod_cast this
  have htot : Ω ≤ Ω * (2 ^ m * (εL + εR)) := by
    calc Ω = ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool, (1 : ℝ) := by
          simp [hΩ, Finset.card_univ, Fintype.card_pi]
          ring
      _ ≤ ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
          ∑ o : Fin ML → Fin MR → Bool,
            ((∑ X ∈ SX, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
              ∑ Y ∈ SY, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum; intro a _
          apply Finset.sum_le_sum; intro b _
          apply Finset.sum_le_sum; intro o _
          exact hpt a b o
      _ = (∑ X ∈ SX, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ i, ¬ GoodL a b o X i then (1 : ℝ) else 0) +
          ∑ Y ∈ SY, ∑ a : Fin ML → Fin l → Fin m, ∑ b : Fin MR → Fin l → Fin m,
            ∑ o : Fin ML → Fin MR → Bool, if ∀ j, ¬ GoodL b a (e o) Y j then (1 : ℝ) else 0 := by
          simp only [Finset.sum_add_distrib]
          rw [sum_comm4, sum_comm4]
      _ ≤ (∑ X ∈ SX, Ω * εL) + ∑ Y ∈ SY, Ω * εR := by
          gcongr with X hX Y hY
          · exact hXsum X hX
          · exact hYsum Y hY
      _ = #SX * (Ω * εL) + #SY * (Ω * εR) := by simp
      _ ≤ 2 ^ m * (Ω * εL) + 2 ^ m * (Ω * εR) := by
          gcongr
          · exact hcardS _
          · exact hcardS _
      _ = Ω * (2 ^ m * (εL + εR)) := by ring
  have : Ω * (2 ^ m * (εL + εR)) < Ω := by
    calc Ω * (2 ^ m * (εL + εR)) < Ω * 1 := mul_lt_mul_of_pos_left hε hΩpos
      _ = Ω := mul_one Ω
  linarith

end Rules

end RuzsaUniform.Coloring
