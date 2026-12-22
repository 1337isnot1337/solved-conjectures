import Conjectures.LocRamJanson
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.Positivity

/-!
# Four-cliques in a random graph

The chance that independent edges of probability `u` on `q` vertices contain no
four-clique is at most `exp (-c min (q²u, q³u³, q⁴u⁶))`.
-/

namespace LocRam

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I] {u : ℝ}

/-- The indicator that no four vertices have all six edges present. -/
def noFour (x : Finset I → Bool) : ℝ :=
  if ∀ Q ∈ powersetCard 4 (univ : Finset I), ∃ e ∈ powersetCard 2 Q, x e = false then 1 else 0

theorem noFour_anti : Antitone (noFour (I := I)) := by
  intro x y h
  unfold noFour
  split_ifs with h1 h2 h2
  · exact le_rfl
  · refine absurd (fun i hi => ?_) h2
    obtain ⟨k, hk, hy⟩ := h1 i hi
    have := h k
    rw [hy] at this
    exact ⟨k, hk, le_bot_iff.mp this⟩
  · exact zero_le_one
  · exact le_rfl

/-- Few four-sets meet a given one in `r` points. -/
theorem card_meet (Q : Finset I) (r : ℕ) (hQ : #Q = 4) :
    #{R ∈ powersetCard 4 (univ : Finset I) | #(Q ∩ R) = r} ≤
      (4).choose r*(Fintype.card I).choose (4-r) := by
  have e : (4).choose r*(Fintype.card I).choose (4-r) =
      #(powersetCard r Q ×ˢ powersetCard (4-r) (univ : Finset I)) := by
    rw [card_product, card_powersetCard, card_powersetCard, hQ, card_univ]
  rw [e]
  refine card_le_card_of_injOn (fun R => (Q ∩ R, R \ Q)) (fun R hR => ?_) fun R _ R' _ h => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hR
    have h3 := card_sdiff_add_card_inter R Q
    rw [inter_comm] at h3
    rw [(mem_powersetCard.mp h1).2] at h3
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powersetCard]
    exact ⟨⟨inter_subset_left, h2⟩, subset_univ _, by omega⟩
  · simp only [Prod.mk.injEq] at h
    rw [← sdiff_union_inter R Q, ← sdiff_union_inter R' Q, h.2, inter_comm R, inter_comm R', h.1]

omit [Fintype I] in
theorem corr_le (u0 : 0 ≤ u) {Q R : Finset I} (hQ : #Q = 4) (hR : #R = 4) (hne : R ≠ Q) :
    corr (fun _ => u) (powersetCard 2) Q R ≤
      (if #(Q ∩ R) = 2 then u^11 else 0)+(if #(Q ∩ R) = 3 then u^9 else 0) := by
  have hi : powersetCard 2 Q ∩ powersetCard 2 R = powersetCard 2 (Q ∩ R) := by
    ext e; simp only [mem_inter, mem_powersetCard, subset_inter_iff]; tauto
  have hc : #(powersetCard 2 Q ∪ powersetCard 2 R)+(#(Q ∩ R)).choose 2 = 12 := by
    have := card_union_add_card_inter (powersetCard 2 Q) (powersetCard 2 R)
    rwa [hi, card_powersetCard, card_powersetCard, card_powersetCard, hQ, hR] at this
  have hlt : #(Q ∩ R) < 4 := by
    by_contra! h
    have h1 := eq_of_subset_of_card_le (inter_subset_left (s₁ := Q) (s₂ := R)) (by omega)
    have h2 := eq_of_subset_of_card_le (inter_subset_right (s₁ := Q) (s₂ := R)) (by omega)
    exact hne (h2.symm.trans h1)
  unfold corr
  split_ifs with hd h2 h3 h3 h2 h3 h3
  all_goals try positivity
  all_goals rw [prod_const]
  · omega
  · rw [h2] at hc
    rw [show #(powersetCard 2 Q ∪ powersetCard 2 R) = 11 by simpa using hc]; simp
  · rw [h3] at hc
    have : Nat.choose 3 2 = 3 := rfl
    rw [show #(powersetCard 2 Q ∪ powersetCard 2 R) = 9 by omega]; simp
  · refine absurd ?_ hd
    rw [disjoint_iff_inter_eq_empty, hi, powersetCard_eq_empty]
    omega

theorem four_pow_le (q : ℕ) (hq : 4 ≤ q) : (q:ℝ)^4 ≤ 6144*(q.choose 4 : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hq
  have h := Nat.descFactorial_eq_factorial_mul_choose (4+m) 4
  have h2 : (4+m).descFactorial 4 = (m+1)*(m+2)*(m+3)*(m+4) := by
    simp only [Nat.descFactorial_succ, Nat.descFactorial_zero]
    rw [show 4+m-3 = m+1 by omega, show 4+m-2 = m+2 by omega, show 4+m-1 = m+3 by omega,
      Nat.sub_zero]
    ring
  rw [h2, show Nat.factorial 4 = 24 from rfl] at h
  have h3 : ((m:ℝ)+1)*(m+2)*(m+3)*(m+4) = 24*((4+m).choose 4 : ℝ) := by exact_mod_cast h
  have hm : (0:ℝ) ≤ m := m.cast_nonneg
  push_cast
  nlinarith [mul_nonneg hm hm, mul_nonneg (mul_nonneg hm hm) hm,
    mul_nonneg (mul_nonneg (mul_nonneg hm hm) hm) hm]

theorem no_four (u0 : 0 ≤ u) (u1 : u ≤ 1) {l : ℝ} (hq : 4 ≤ Fintype.card I)
    (h1 : l ≤ (Fintype.card I:ℝ)^2*u) (h2 : l ≤ (Fintype.card I:ℝ)^3*u^3)
    (h3 : l ≤ (Fintype.card I:ℝ)^4*u^6) :
    ex (fun _ : Finset I => u) noFour ≤ Real.exp (-(l/100000)) := by
  let ι := {Q // Q ∈ powersetCard 4 (univ : Finset I)}
  let C (i : ι) : Finset (Finset I) := powersetCard 2 i.1
  have card4 (i : ι) : #i.1 = 4 := (mem_powersetCard.mp i.2).2
  set q : ℝ := (Fintype.card I:ℝ)
  have q0 : 0 ≤ q := Nat.cast_nonneg _
  set N : ℝ := ((Fintype.card I).choose 4 : ℝ)
  have hN : q^4 ≤ 6144*N := four_pow_le _ hq
  have N0 : 0 ≤ N := Nat.cast_nonneg _
  have cι : (Fintype.card ι : ℝ) = N := by
    rw [Fintype.card_coe, card_powersetCard, card_univ]
  have s1 : ∑ i : ι, ∏ _k ∈ C i, u = N*u^6 := by
    rw [← cι, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_congr rfl fun i _ => ?_
    rw [prod_const, card_powersetCard, card4]; rfl
  let D := 3*q^2*u^5+4*q*u^3
  have D0 : 0 ≤ D := by positivity
  have s2 : ∑ i : ι, ∑ j ∈ univ.erase i, corr (fun _ => u) C i j ≤ N*(u^6*D) := by
    rw [← cι, ← nsmul_eq_mul, ← card_univ, ← sum_const]
    refine sum_le_sum fun i _ => ?_
    have e1 : ∑ j ∈ univ.erase i, corr (fun _ => u) C i j ≤
        ∑ j : ι, ((if #(i.1 ∩ j.1) = 2 then u^11 else 0)+
          (if #(i.1 ∩ j.1) = 3 then u^9 else 0)) := by
      refine (sum_le_sum fun j hj => corr_le u0 (card4 i) (card4 j)
        (fun h => ne_of_mem_erase hj (Subtype.ext h))).trans
        (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun j _ _ => by positivity)
    refine e1.trans ?_
    rw [sum_coe_sort (powersetCard 4 (univ : Finset I)) fun R =>
      ((if #(i.1 ∩ R) = 2 then u^11 else 0)+(if #(i.1 ∩ R) = 3 then u^9 else 0)),
      sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul]
    have c2 := card_meet i.1 2 (card4 i)
    have c3 := card_meet i.1 3 (card4 i)
    have c2' : (#{R ∈ powersetCard 4 (univ : Finset I) | #(i.1 ∩ R) = 2} : ℝ) ≤ 3*q^2 := by
      refine (Nat.cast_le.mpr c2).trans ?_
      have : ((Fintype.card I).choose 2 : ℝ) ≤ q^2/2 := by
        rw [Nat.cast_choose_two]; nlinarith
      rw [Nat.cast_mul, show Nat.choose 4 2 = 6 from rfl]
      push_cast; linarith
    have c3' : (#{R ∈ powersetCard 4 (univ : Finset I) | #(i.1 ∩ R) = 3} : ℝ) ≤ 4*q := by
      refine (Nat.cast_le.mpr c3).trans ?_
      rw [Nat.cast_mul, show Nat.choose 4 3 = 4 from rfl, show 4-3 = 1 from rfl,
        Nat.choose_one_right]
      push_cast; exact le_rfl
    have p11 : 0 ≤ u^11 := by positivity
    have p9 : 0 ≤ u^9 := by positivity
    calc _ ≤ 3*q^2*u^11+4*q*u^9 := add_le_add (mul_le_mul_of_nonneg_right c2' p11)
          (mul_le_mul_of_nonneg_right c3' p9)
      _ = u^6*D := by simp only [D]; ring
  let z := 1/(1+D)
  have z0 : 0 < z := by positivity
  have hz : z*(1+D) = 1 := one_div_mul_cancel (by positivity)
  have z1 : z ≤ 1 := by nlinarith
  have hT := none_thin (p := fun _ : Finset I => u) (fun _ => u0) (fun _ => u1) C z0.le z1
  have e : none C univ = noFour := by
    funext x; unfold none noFour
    split_ifs with a b b
    · rfl
    · exact absurd (fun Q hQ => a ⟨Q, hQ⟩ (mem_univ _)) b
    · exact absurd (fun (i : ι) _ => b i.1 i.2) a
    · rfl
  rw [e, s1] at hT
  refine hT.trans (Real.exp_le_exp.mpr (neg_le_neg ?_))
  have hu6 : 0 ≤ u^6 := by positivity
  have k1 : l*(1+D) ≤ 8*(q^4*u^6) := by
    have a1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 3*q^2*u^5 by positivity)
    have a2 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 4*q*u^3 by positivity)
    simp only [D]; nlinarith
  have k2 : l ≤ 8*(q^4*u^6)*z := by
    calc l = l*(1+D)*z := by rw [mul_assoc, mul_comm (1+D), hz, mul_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right k1 z0.le
  have k3 : q^4*u^6*z ≤ 6144*N*u^6*z := by gcongr
  have k4 : z^2*(∑ i : ι, ∑ j ∈ univ.erase i, corr (fun _ => u) C i j)/2 ≤ N*u^6*z/2 := by
    have a : z*D ≤ 1 := by nlinarith
    have b : z^2*(∑ i : ι, ∑ j ∈ univ.erase i, corr (fun _ => u) C i j) ≤ z^2*(N*(u^6*D)) :=
      mul_le_mul_of_nonneg_left s2 (sq_nonneg z)
    have c : z^2*(N*(u^6*D)) = N*u^6*z*(z*D) := by ring
    have d : N*u^6*z*(z*D) ≤ N*u^6*z*1 := mul_le_mul_of_nonneg_left a (by positivity)
    linarith
  have k5 : 0 ≤ N*u^6*z := by positivity
  nlinarith

end LocRam
