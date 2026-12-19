module

public import Conjectures.MajorityRegular.Transfer

/-!
# A weighted crossing estimate
-/

@[expose] public section

namespace RegularMajority
noncomputable section
open Finset
open scoped Classical

section Crossing

variable {V : Type*} [Fintype V] {T D U : Finset V} {s d : ℕ} {g : ℕ → ℝ}

/-- Integrate a function of the mask against a restricted counting measure. -/
lemma mask_integral (T : Finset V) (b : Draw V) (P : Draw V → Prop) (F : Finset V → ℝ) :
    (∑ R ∈ T.powerset, F R * mass (fun c => mask T b c = R ∧ P c)) =
      ∑ c, F (mask T b c) * mark (P c) := by
  unfold mass
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  have hm : mask T b c ∈ T.powerset := mem_powerset.mpr (filter_subset _ _)
  rw [sum_eq_single_of_mem (mask T b c) hm]
  · simp
  · intro i _ hi
    simp [mark, Ne.symm hi]

lemma mask_all (T : Finset V) (b : Draw V) (F : Finset V → ℝ) :
    (∑ R ∈ T.powerset, (2:ℝ)^(T.card-R.card) * F R) * spaceSize V =
      3^T.card * ∑ c, F (mask T b c) := by
  have h := mask_integral T b (fun _ => True) F
  simp only [and_true, show mark True = 1 by simp [mark], mul_one] at h
  rw [← h,sum_mul,mul_sum]
  apply sum_congr rfl
  intro R hR
  rw [mul_left_comm, mass_mask (mem_powerset.mp hR)]
  ring

omit [Fintype V] in
lemma unmarked_hits (T D : Finset V) (b c : Draw V) :
    (mask T b c \ D).card = hits (T \ D) b c := by
  unfold hits
  congr 1
  ext x
  simp [mask,and_assoc,and_left_comm,and_comm]

def levelCount (m s : ℕ) : ℝ := 3^m - (ways m (s+1) : ℝ)

/-- All mass below the crossing is moved onto its bottom level. Words
with more than s hits retain weight one. -/
lemma weighted_words (T D : Finset V) (s : ℕ) (b : Draw V)
    (h0 : ∀ j, j + D.card < s → rate (T \ D).card g j = 0)
    (h1 : ∀ j, s < j + D.card → rate (T \ D).card g j = 1) :
    (∑ R ∈ T.powerset, if crosses s R D then
      (2:ℝ)^(T.card-R.card) * rate (T \ D).card g (R \ D).card else 0) =
      levelCount T.card s := by
  let F := fun R => if crosses s R D then rate (T \ D).card g (R \ D).card else 0
  have eq (c : Draw V) : F (mask T b c) =
      rate (T \ D).card g (hits (T \ D) b c) - mark (reaches T b (s+1) c) := by
    have hsize : hits T b c - D.card ≤ hits (T \ D) b c :=
      ((cross_alternative T D (mask T b c).card b c).mp
        ⟨le_rfl,card_le_card subset_union_left⟩).1
    simp only [F,unmarked_hits,cross_alternative,reaches]
    by_cases hi : s+1 ≤ hits T b c
    · simp [hi,h1 _ (show s < hits (T \ D) b c + D.card by omega),mark]
    · by_cases hj : s-D.card ≤ hits (T \ D) b c
      · simp [hj,hi,mark]
      · simp [hj,hi,mark,h0 _ (show hits (T \ D) b c + D.card < s by omega)]
  apply mul_right_cancel₀ (space_pos V).ne'
  have count := mask_all T b F
  simp_rw [eq] at count
  rw [sum_sub_distrib, rate_total, mul_sub,
    show (∑ c, mark (reaches T b (s+1) c)) = mass (reaches T b (s+1)) from rfl,
    mass_reaches, ← sub_mul] at count
  refine Eq.trans ?_ count
  congr 1
  apply sum_congr rfl
  intro R _
  unfold F
  split <;> simp

/-- Parameters for a shift from levels below r, on a set of n trials. -/
structure Shift (n r : ℕ) (g : ℕ → ℝ) (H : ℝ) : Prop where
  bounds : ∀ j, 0 ≤ g j ∧ g j ≤ H
  below : ∀ j, j < r → rate n g j = 0
  stop : ∀ j, r < j → g j = 0

variable {n r : ℕ} {H : ℝ}

lemma Shift.above (p : Shift n r g H) {j : ℕ} (hj : r < j) :
    rate n g j = 1 := by
  simp [rate, p.stop j hj, p.stop (j+1) (by omega)]

lemma Shift.nn (p : Shift n r g H) (j : ℕ) : 0 ≤ rate n g j := by
  by_cases hj : j < r
  · rw [p.below _ hj]
  have := (p.bounds j).1
  simp only [rate,p.stop (j+1) (by omega),neg_zero,mul_zero,add_zero]
  positivity

/-- Transfer lower levels to the crossing. Only the average over marks
needs to satisfy the bound on the right. -/
theorem averaged_crossing (b : Draw V) (hu : Disjoint U T) (hd : d ≤ T.card) (hds : d ≤ s)
    (p : Shift (T.card-d) (s-d) g H)
    (P : Draw V → Prop) (Q : Finset V → Draw V → Prop) (M : ℝ)
    (hQ : (∑ D ∈ T.powersetCard d,
      (∑ c, rate (T \ D).card g (hits (T \ D) b c) * mark (Q D c))) ≤ ((T.powersetCard d).card : ℝ) * M)
    (relax : ∀ D ∈ T.powersetCard d, ∀ c c', P c → fixedAt b U c →
      outside (U ∪ D) c c' →
      (∀ x ∈ D, c x ≠ b x → c x = c' x) → Q D c') :
    (3:ℝ)^U.card * levelCount T.card s *
      mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ P c) ≤ layer T.card s * M := by
  let f := rate (T.card-d) g
  let W := fun D R : Finset V => (3:ℝ)^U.card * (2^(T.card-R.card) * f (R \ D).card)
  let G := fun D R => 2^(T.card-s) * (f (R \ D).card * mass (fun c => mask T b c = R ∧ Q D c))
  let B := fun I => mass (fun c => mask T b c = I ∧ fixedAt b U c ∧ P c)
  have key : ∀ D ∈ T.powersetCard d, ∀ R ∈ T.powerset,
      ∀ I ∈ T.powersetCard s, R ⊆ I → I ⊆ R ∪ D → W D R * B I ≤ G D R := by
    intro D hD R _ I hi hr hsub
    obtain ⟨ht,hc⟩ := mem_powersetCard.mp hi
    have he : I \ R ⊆ D := fun x hx => (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_left
      (mem_sdiff.mp hx).2
    unfold W B G
    rw [← hc, ← mul_assoc, mul_right_comm _ (f _) _, mul_left_comm _ (f _) _,
      mul_comm _ (f _)]
    apply mul_le_mul_of_nonneg_left _ (p.nn _)
    -- At a newly marked success the replacement may use either alternative.
    apply release_middle b hu ht hr
    intro c c' hp hf hmask ho
    have change (x : V) (_hx : x ∈ D) (h : c x ≠ b x) : c x = c' x := by
      apply ho
      intro h'
      rcases mem_union.mp h' with hU|he'
      · exact h (hf _ hU)
      · exact h (((mask_iff ht b c).mp hmask).1 x (mem_sdiff.mp he').1)
    apply relax D hD c c' hp hf _ change
    · intro x hx
      exact ho x (fun hm => hx (union_subset_union_right he hm))
  have lhs : (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, if crosses s R D then W D R else 0) =
      ((T.powersetCard d).card : ℝ) * (3^U.card * levelCount T.card s) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_congr rfl
    intro D hD
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
    have size : (T \ D).card = T.card-d := by rw [card_sdiff_of_subset hs,hc]
    have count := weighted_words (g := g) T D s b
      (fun j hj => by rw [size]; exact p.below j (by omega))
      (fun j hj => by rw [size]; exact p.above (by omega))
    rw [← count,mul_sum,size]
    apply sum_congr rfl
    intro R _
    split <;> simp [W,f]
  have rhs : (∑ D ∈ T.powersetCard d, ∑ R ∈ T.powerset, G D R) ≤
      ((T.powersetCard d).card : ℝ) * (2^(T.card-s) * M) := by
    rw [mul_left_comm _ ((2:ℝ)^_)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hQ (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro D hD
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hD
    have size : (T \ D).card = T.card-d := by rw [card_sdiff_of_subset hs,hc]
    unfold G
    rw [← mul_sum, mask_integral T b (Q D) (fun R => f (R \ D).card)]
    simp_rw [unmarked_hits]
    unfold f
    rw [← size]
  have bound := (compare_weighted T s d B W G
    (fun D R => mul_nonneg (by positivity) (mul_nonneg (p.nn _) (mass_nn _)))
    (by intro σ D R; simp [W,← map_sdiff]) key).trans
      (mul_le_mul_of_nonneg_left rhs (by positivity))
  unfold B at bound
  rw [lhs, sum_pivotal, mul_assoc, mul_left_comm (T.card.choose s : ℝ)] at bound
  have hp : (0:ℝ) < (T.powersetCard d).card := by
    rw [card_powersetCard]
    exact_mod_cast Nat.choose_pos hd
  refine (le_of_mul_le_mul_left bound hp).trans ?_
  unfold layer
  push_cast
  exact le_of_eq (by ring)

/-- Weight the crossing by the number of hits outside D. The normalizer is independent of d. -/
theorem weighted_crossing (b : Draw V) (hu : Disjoint U T) (hd : d ≤ T.card) (hds : d ≤ s)
    (p : Shift (T.card-d) (s-d) g H)
    (P : Draw V → Prop) (Q : Finset V → Draw V → Prop) (M : ℝ)
    (hQ : ∀ D ∈ T.powersetCard d,
      (∑ c, rate (T \ D).card g (hits (T \ D) b c) * mark (Q D c)) ≤ M)
    (relax : ∀ D ∈ T.powersetCard d, ∀ c c', P c → fixedAt b U c →
      outside (U ∪ D) c c' →
      (∀ x ∈ D, c x ≠ b x → c x = c' x) → Q D c') :
    (3:ℝ)^U.card * levelCount T.card s *
      mass (fun c => hits T b c = s ∧ fixedAt b U c ∧ P c) ≤ layer T.card s * M := by
  apply averaged_crossing b hu hd hds p P Q M _ relax
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hQ

end Crossing
end
end RegularMajority
