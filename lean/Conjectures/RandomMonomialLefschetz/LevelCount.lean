import Conjectures.RandomMonomialLefschetz.LemmaEight
import Conjectures.RandomMonomialLefschetz.LevelSmall

/-!
# The Hilbert function of a random level algebra

The number of monomials of degree `e` that are zero in the level algebra, its expectation and its
variance.
-/

namespace RandomMonomialLefschetz

open Finset

variable {n : ℕ}

/-- The multiples of degree `D` of a monomial. -/
noncomputable def mult (D : ℕ) (v : Fin n →₀ ℕ) : Finset (Fin n →₀ ℕ) := by
  classical
  exact (mons n D).filter fun b => v ≤ b

theorem mem_mult {D : ℕ} {v b : Fin n →₀ ℕ} : b ∈ mult D v ↔ b.degree = D ∧ v ≤ b := by
  classical
  rw [mult, mem_filter, mem_mons]

theorem card_mult {D : ℕ} {v : Fin n →₀ ℕ} (hv : v.degree ≤ D) :
    #(mult D v) = #(mons n (D - v.degree)) := by
  refine card_bij' (fun b _ => b - v) (fun u _ => u + v) (fun b hb => ?_) (fun u hu => ?_)
    (fun b hb => ?_) fun u _ => ?_
  · obtain ⟨h1, h2⟩ := mem_mult.mp hb
    have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le h2)
    rw [map_add, h1] at h3
    rw [mem_mons]; omega
  · rw [mem_mult, map_add, mem_mons.mp hu]
    exact ⟨by omega, le_add_self⟩
  · exact tsub_add_cancel_of_le (mem_mult.mp hb).2
  · exact add_tsub_cancel_right u v

/-- The number of divisors of degree `e` of a monomial of degree `D`. -/
theorem card_divisors_le {D e : ℕ} {b : Fin n →₀ ℕ} (hb : b.degree = D) [DecidableLE (Fin n →₀ ℕ)] :
    #((mons n e).filter fun v => v ≤ b) ≤ #(mons n (D - e)) := by
  refine card_le_card_of_injOn (fun v => b - v) (fun v hv => ?_) fun v hv w hw h => ?_
  · obtain ⟨h1, h2⟩ := mem_filter.mp hv
    have h3 := congrArg Finsupp.degree (tsub_add_cancel_of_le h2)
    rw [map_add, hb, mem_mons.mp h1] at h3
    have h4 : (b - v).degree = D - e := by omega
    exact mem_coe.mpr (mem_mons.mpr h4)
  · have h1 := (mem_filter.mp hv).2
    have h2 := (mem_filter.mp hw).2
    rw [← tsub_tsub_cancel_of_le h1, ← tsub_tsub_cancel_of_le h2]
    exact congrArg (b - ·) h

/-- The monomial `v` is zero in the level algebra. -/
def IsZero (B : Finset (Fin n →₀ ℕ)) (v : Fin n →₀ ℕ) : Prop := v ∈ nonDivisors (B : Set (Fin n →₀ ℕ))

/-- The number of monomials of degree `e` that are zero in the level algebra. -/
noncomputable def zc (e : ℕ) (B : Finset (Fin n →₀ ℕ)) : ℝ := by
  classical
  exact ∑ v ∈ mons n e, if IsZero B v then 1 else 0

theorem cnt_add_zc (e : ℕ) (B : Finset (Fin n →₀ ℕ)) :
    (cnt (nonDivisors (B : Set (Fin n →₀ ℕ))) e : ℝ) + zc e B = #(mons n e) := by
  classical
  rw [cnt_eq_sum, zc, ← sum_add_distrib, card_eq_sum_ones, Nat.cast_sum, up_nonDivisors]
  refine sum_congr rfl fun v _ => ?_
  by_cases h : v ∈ nonDivisors (B : Set (Fin n →₀ ℕ))
  · have h1 : IsZero B v := h
    simp [h, h1]
  · have h1 : ¬ IsZero B v := h
    simp [h, h1]

theorem isZero_iff {D : ℕ} {B : Finset (Fin n →₀ ℕ)} (hB : B ⊆ mons n D) (v : Fin n →₀ ℕ) :
    IsZero B v ↔ ∀ b ∈ mult D v, b ∉ B := by
  constructor
  · exact fun h b hb hbB => h b hbB (mem_mult.mp hb).2
  · exact fun h b hb hvb => h b (mem_mult.mpr ⟨mem_mons.mp (hB hb), hvb⟩) hb

theorem mult_subset (D : ℕ) (v : Fin n →₀ ℕ) : mult D v ⊆ mons n D := fun _ hb =>
  mem_mons.mpr (mem_mult.mp hb).1

theorem Pr_isZero {D : ℕ} {p : ℝ} {v : Fin n →₀ ℕ} (hv : v.degree ≤ D) :
    Pr (mons n D) p (fun B => IsZero B v) = (1 - p) ^ #(mons n (D - v.degree)) := by
  rw [Pr_congr fun B hB => isZero_iff hB v, Pr_avoid, inter_eq_left.mpr (mult_subset D v),
    card_mult hv]

theorem Ex_zc {D e : ℕ} {p : ℝ} (he : e ≤ D) :
    Ex (mons n D) p (zc e) = #(mons n e) * (1 - p) ^ #(mons n (D - e)) := by
  classical
  have h1 : Ex (mons n D) p (zc e) = ∑ v ∈ mons n e, Pr (mons n D) p (fun B => IsZero B v) := by
    unfold zc
    rw [Ex_sum]
    refine sum_congr rfl fun v _ => Ex_congr fun B _ => ?_
    by_cases h : IsZero B v <;> simp [h]
  rw [h1, sum_congr rfl fun v hv => by
    rw [Pr_isZero ((mem_mons.mp hv).trans_le he), mem_mons.mp hv], sum_const, nsmul_eq_mul]

/-- The variance of the number of zero monomials. -/
theorem variance_zc_le {D e : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (he : e ≤ D) :
    Ex (mons n D) p (fun B => (zc e B - Ex (mons n D) p (zc e)) ^ 2) ≤
      (#(mons n (D - e)) : ℝ) ^ 2 * Ex (mons n D) p (zc e) := by
  classical
  set U := mons n D
  set ν := #(mons n (D - e)) with hν
  set ρ := (1 - p) ^ ν with hρ
  have hρ0 : 0 ≤ ρ := pow_nonneg (by linarith) _
  set X : (Fin n →₀ ℕ) → Finset (Fin n →₀ ℕ) → ℝ := fun v B => if IsZero B v then 1 else 0 with hX
  have hEX : ∀ v ∈ mons n e, Ex U p (X v) = ρ := fun v hv => by
    have := Pr_isZero (n := n) (D := D) (p := p) ((mem_mons.mp hv).trans_le he)
    rw [mem_mons.mp hv] at this
    rw [hρ, hν, ← this, Pr]
  have hμ : Ex U p (zc e) = ∑ _v ∈ mons n e, ρ := by
    rw [Ex_zc he, sum_const, nsmul_eq_mul]
  have hexp : Ex U p (fun B => (zc e B - Ex U p (zc e)) ^ 2) =
      ∑ v ∈ mons n e, ∑ w ∈ mons n e, Ex U p (fun B => (X v B - ρ) * (X w B - ρ)) := by
    rw [sum_congr rfl fun v _ => (Ex_sum U p (mons n e) _).symm, ← Ex_sum]
    refine Ex_congr fun B _ => ?_
    have h2 : zc e B - Ex U p (zc e) = ∑ v ∈ mons n e, (X v B - ρ) := by
      rw [hμ, sum_sub_distrib, zc]
    rw [h2, sq, sum_mul_sum]
  have hcov : ∀ v ∈ mons n e, ∀ w ∈ mons n e, Ex U p (fun B => (X v B - ρ) * (X w B - ρ)) ≤
      if Disjoint (mult D v) (mult D w) then 0 else ρ := fun v hv w hw => by
    have h2 : Ex U p (fun B => (X v B - ρ) * (X w B - ρ)) =
        Ex U p (fun B => X v B * X w B) - ρ ^ 2 := by
      have h3 : ∀ B ⊆ U, (X v B - ρ) * (X w B - ρ) =
          (X v B * X w B - ρ * X v B) - (ρ * X w B - ρ ^ 2) := fun B _ => by ring
      rw [Ex_congr h3, Ex_sub, Ex_sub, Ex_sub, Ex_mul_left, Ex_mul_left, Ex_const, hEX v hv,
        hEX w hw]
      ring
    rw [h2]
    split_ifs with hd
    · have h4 : Ex U p (fun B => X v B * X w B) = Ex U p (X v) * Ex U p (X w) := by
        have h5 : ∀ u, ∀ B ⊆ U, X u B = if (∀ b ∈ mult D u, b ∉ B) then 1 else 0 := fun u B hB => by
          have := isZero_iff hB u
          by_cases h : IsZero B u
          · simp only [hX]; rw [ite_eq_left h, ite_eq_left (this.mp h)]
          · simp only [hX]; rw [ite_eq_right h, ite_eq_right (mt this.mpr h)]
        rw [Ex_congr (h5 v), Ex_congr (h5 w),
          Ex_congr fun B hB => by rw [h5 v B hB, h5 w B hB]]
        exact Ex_mul_of_disjoint p U (dependsOnlyOn_avoid (mult D v)).ite
          (dependsOnlyOn_avoid (mult D w)).ite (disjoint_coe.mpr hd)
      rw [h4, hEX v hv, hEX w hw]
      exact le_of_eq (by ring)
    · have h4 : Ex U p (fun B => X v B * X w B) ≤ Ex U p (X v) := Ex_mono h0 h1 fun B _ => by
        simp only [hX]
        by_cases h : IsZero B v <;> by_cases h' : IsZero B w <;> simp [h, h']
      rw [hEX v hv] at h4
      nlinarith [sq_nonneg ρ]
  rw [hexp]
  have hpart : ∀ v ∈ mons n e,
      #((mons n e).filter fun w => ¬ Disjoint (mult D v) (mult D w)) ≤ ν ^ 2 := fun v hv => by
    calc _ ≤ #((mult D v).biUnion fun b => (mons n e).filter fun w => w ≤ b) :=
          card_le_card fun w hw => by
            obtain ⟨h2, h3⟩ := mem_filter.mp hw
            obtain ⟨b, hb1, hb2⟩ := not_disjoint_iff.mp h3
            exact mem_biUnion.mpr ⟨b, hb1, mem_filter.mpr ⟨h2, (mem_mult.mp hb2).2⟩⟩
      _ ≤ ∑ b ∈ mult D v, #((mons n e).filter fun w => w ≤ b) := card_biUnion_le
      _ ≤ ∑ _b ∈ mult D v, ν := sum_le_sum fun b hb => card_divisors_le (mem_mult.mp hb).1
      _ = ν ^ 2 := by
          rw [sum_const, card_mult ((mem_mons.mp hv).trans_le he), mem_mons.mp hv, smul_eq_mul, sq]
  calc ∑ v ∈ mons n e, ∑ w ∈ mons n e, Ex U p (fun B => (X v B - ρ) * (X w B - ρ))
      ≤ ∑ v ∈ mons n e, ∑ w ∈ mons n e, if Disjoint (mult D v) (mult D w) then 0 else ρ :=
        sum_le_sum fun v hv => sum_le_sum fun w hw => hcov v hv w hw
    _ ≤ ∑ _v ∈ mons n e, (ν : ℝ) ^ 2 * ρ := sum_le_sum fun v hv => by
        rw [sum_congr rfl fun w _ => (ite_not (p := Disjoint (mult D v) (mult D w)) ρ 0).symm,
          ← sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hpart v hv) hρ0
    _ = _ := by rw [hμ, ← mul_sum]

/-- Chebyshev's inequality for the lower tail. -/
theorem Pr_le_of_variance {α : Type*} [DecidableEq α] {U : Finset α} {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) (X : Finset α → ℝ) {c : ℝ} (hc : c < Ex U p X) :
    Pr U p (fun B => X B ≤ c) ≤ Ex U p (fun B => (X B - Ex U p X) ^ 2) / (Ex U p X - c) ^ 2 := by
  refine le_trans (Pr_mono h0 h1 fun B _ h => ?_)
    (Pr_markov h0 h1 (fun B _ => sq_nonneg (X B - Ex U p X)) (pow_pos (sub_pos.mpr hc) 2))
  nlinarith

/-- The monomial `x_1^i x_2^k` in two chosen variables. -/
noncomputable def edge (i₀ i₁ : Fin n) (i k : ℕ) : Fin n →₀ ℕ :=
  Finsupp.single i₀ i + Finsupp.single i₁ k

theorem degree_edge (i₀ i₁ : Fin n) (i k : ℕ) : (edge i₀ i₁ i k).degree = i + k := by
  rw [edge, map_add, Finsupp.degree_single, Finsupp.degree_single]

theorem eq_edge {i₀ i₁ : Fin n} (hi : i₀ ≠ i₁) {u : Fin n →₀ ℕ}
    (hu : ∀ i, i ≠ i₀ → i ≠ i₁ → u i = 0) : u = edge i₀ i₁ (u i₀) (u i₁) := by
  classical
  ext i
  rw [edge, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h0 : i₀ = i
  · subst h0; simp [hi.symm]
  · by_cases h1 : i₁ = i
    · subst h1; simp [h0]
    · simp [h0, h1, hu i (Ne.symm h0) (Ne.symm h1)]

/-- Lemma 6 for level algebras: if every monomial of degree `d + 1` in two of the variables is nonzero
and the Hilbert function falls from `d` to `d + 1`, then the weak Lefschetz property fails. -/
theorem level_not_hasWLP (K : Type*) [Field K] {B : Set (Fin n →₀ ℕ)} {d : ℕ} {i₀ i₁ : Fin n}
    (hi : i₀ ≠ i₁) (hedge : ∀ i ≤ d + 1, edge i₀ i₁ i (d + 1 - i) ∉ nonDivisors B)
    (hfall : cnt (nonDivisors B) (d + 1) < cnt (nonDivisors B) d) : ¬ HasWLP (levelIdeal K B) := by
  rw [levelIdeal_eq]
  refine not_hasWLP hi (d := d) (fun u hu hud => ?_) (.inl ?_)
  · by_contra h
    push Not at h
    have h1 := eq_edge hi h
    have h2 : u i₀ + u i₁ = d + 1 := by rw [← hud, ← degree_edge i₀ i₁, ← h1]
    refine hedge (u i₀) (by omega) ?_
    rw [← h2, Nat.add_sub_cancel_left, ← h1, ← up_nonDivisors]
    exact hu
  · rw [hilb_monIdeal, hilb_monIdeal]
    exact hfall

theorem two_mul_card_mons_ge (k d : ℕ) : (d + 2) * (d + 1) ≤ 2 * #(mons (k + 3) d) := by
  rw [card_mons]
  have h1 : (d + 2).choose 2 ≤ (d + (k + 2)).choose (k + 2) := by
    rw [← Nat.choose_symm_add (a := d) (b := 2), ← Nat.choose_symm_add (a := d) (b := k + 2)]
    exact Nat.choose_le_choose d (by omega)
  have h3 : (d + 2).choose 2 * 2 = (d + 2) * (d + 1) := by
    have := Nat.add_one_mul_choose_eq (d + 1) 1
    rw [Nat.choose_one_right] at this
    exact this.symm
  omega

theorem card_mons_succ (k d : ℕ) :
    #(mons (k + 3) (d + 1)) = #(mons (k + 3) d) + (d + k + 2).choose (k + 1) := by
  rw [card_mons, card_mons, show d + 1 + (k + 2) = d + k + 2 + 1 by ring, Nat.choose_succ_succ',
    add_comm]
  rfl

theorem card_mons_succ_mul (k d : ℕ) : (d + 1 + (k + 2)) * (d + k + 2).choose (k + 1) =
    #(mons (k + 3) (d + 1)) * (k + 2) := by
  rw [card_mons, show d + 1 + (k + 2) = d + k + 2 + 1 by ring]
  exact Nat.add_one_mul_choose_eq _ _

theorem card_mons_add_le (k d : ℕ) : #(mons (k + 3) d) + d ≤ #(mons (k + 3) (d + 1)) := by
  rw [card_mons_succ]
  have h1 : (d + k + 2).choose (k + 1) = (d + k + 2).choose (d + 1) := by
    rw [← Nat.choose_symm (show d + 1 ≤ d + k + 2 by omega)]
    congr 1; omega
  have h2 : (d + 2).choose (d + 1) ≤ (d + k + 2).choose (d + 1) :=
    Nat.choose_le_choose _ (by omega)
  have h3 : (d + 2).choose (d + 1) = d + 2 := Nat.choose_succ_self_right (d + 1)
  omega

end RandomMonomialLefschetz
