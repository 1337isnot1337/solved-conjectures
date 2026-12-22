import Conjectures.UnavoidablePartite

/-!
# Sizes of the three test hosts in the dense upper bound

Use a clique on m vertices, a hitting set of b vertices, and blocks
of size s. The last two host bounds multiply. Ceilings and the two
additive margins 2r cost only a factor depending on r, c and Q.
-/

namespace UnavoidableScale
open UnavoidablePartite
noncomputable section

variable {r n e m : ℕ} {c Q x y : ℝ}

private theorem ceil_bounds (hq : 0 ≤ Q) (hc : 0 < c) (hx : c ≤ x) (m : ℕ) :
    let k := ⌈Q*x + (m:ℝ)⌉₊
    m ≤ k ∧ Q*x ≤ (k:ℝ) ∧ (k:ℝ) ≤ (Q + ((m:ℝ)+1)/c)*x := by
  have hu := mul_nonneg hq (hc.le.trans hx)
  have hl := Nat.le_ceil (Q*x + (m:ℝ))
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg _
  have hh := Nat.ceil_lt_add_one (add_nonneg hu hm)
  have hw := mul_le_mul_of_nonneg_left hx (show 0 ≤ ((m:ℝ)+1)/c by positivity)
  rw [div_mul_cancel₀ _ hc.ne'] at hw
  exact ⟨(Nat.cast_le (α := ℝ)).mp ((le_add_of_nonneg_left hu).trans hl),by linarith,by linarith⟩

private theorem scaled_power {k : ℕ} (hk : 0 < k) (hq : 1 ≤ Q) (hx : 0 ≤ x)
    (hy : Q*x^(1/(k:ℝ)) ≤ y) : Q*x ≤ y^k := by
  have ha : Q ≤ Q^k := by
    simpa using pow_le_pow_right₀ hq (show 1 ≤ k from hk)
  calc
    _ ≤ Q^k * x := mul_le_mul_of_nonneg_right ha hx
    _ = (Q*x^(1/(k:ℝ)))^k := by
      rw [mul_pow,one_div,Real.rpow_inv_natCast_pow hx hk.ne']
    _ ≤ _ := pow_le_pow_left₀
      (mul_nonneg (zero_le_one.trans hq) (Real.rpow_nonneg hx _)) hy _

theorem target_eq (hr : 2 ≤ r) (hn : 0 < n) (he : 0 < e) :
    target r n e = min (((e:ℝ) / (n:ℝ)^(r-1)) *
      ((e:ℝ)/n)^(1/((r-1:ℕ):ℝ))) ((e:ℝ)^(1/(r:ℝ))) := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have he' : (0:ℝ) < e := Nat.cast_pos.mpr he
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : 0 < (r:ℝ)-1 := by linarith
  have hh : (r:ℝ)/((r:ℝ)-1) = 1+1/((r:ℝ)-1) := by field_simp; ring
  have hc : ((r-1:ℕ):ℝ) = (r:ℝ)-1 := by rw [Nat.cast_sub (by omega),Nat.cast_one]
  unfold target
  congr 1
  rw [hh,← hc,Real.rpow_add he',Real.rpow_one,Real.rpow_add hn',
    Real.rpow_natCast,Real.div_rpow he'.le hn'.le]
  ring

/-- The three integer host sizes and the common upper bound on the
number of nonisolated vertices. Sizes are not capped by n. -/
theorem scale_bound (hr : 2 ≤ r) (hc : 0 < c) (hQ : 1 ≤ Q) :
    ∃ K : ℝ, 0 < K ∧ ∀ n e : ℕ, 1 < n → c * (n:ℝ)^(r-1) ≤ e →
      ∃ m b s : ℕ, 2*r ≤ m ∧ 2*r ≤ s ∧ Q*e ≤ (m:ℝ)^r ∧
        Q*e ≤ (b:ℝ) * (n:ℝ)^(r-1) ∧ 2*Q*e ≤ (n:ℝ) * (s:ℝ)^(r-1) ∧
        ((min m (b*s) : ℕ):ℝ) ≤ K * target r n e := by
  let R := r-1
  have hR : 1 ≤ R := by unfold R; omega
  let z := c^(1/(R:ℝ))
  have hz : 0 < z := Real.rpow_pos_of_pos hc _
  let A := Q + (((2*r:ℕ):ℝ)+1)/1
  let B := Q + (((0:ℕ):ℝ)+1)/c
  let D := 2*Q + (((2*r:ℕ):ℝ)+1)/z
  have hq := zero_lt_one.trans_le hQ
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 < B := by unfold B; positivity
  have hD : 0 < D := by unfold D; positivity
  let K := A+B*D
  have hK : 0 < K := add_pos hA (mul_pos hB hD)
  refine ⟨K,hK,?_⟩
  intro n e hn he
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn.le
  have hn0 := zero_lt_one.trans_le hn'
  have he0 := (mul_pos hc (pow_pos hn0 R)).trans_le he
  have he1 : (1:ℝ) ≤ e := by exact_mod_cast (show 1 ≤ e from Nat.cast_pos.mp he0)
  let x := (e:ℝ)^(1/(r:ℝ))
  let y := (e:ℝ)/(n:ℝ)^R
  let w := ((e:ℝ)/n)^(1/(R:ℝ))
  have hx : 1 ≤ x := Real.one_le_rpow he1 (by positivity)
  have hy : c ≤ y := (le_div_iff₀ (pow_pos hn0 R)).mpr he
  have hw : z ≤ w := by
    have hnR : (n:ℝ) ≤ (n:ℝ)^R := by simpa using pow_le_pow_right₀ hn' hR
    apply Real.rpow_le_rpow hc.le _ (by positivity)
    exact (le_div_iff₀ hn0).mpr ((mul_le_mul_of_nonneg_left hnR hc.le).trans he)
  let m := ⌈Q*x + ((2*r:ℕ):ℝ)⌉₊
  let b := ⌈Q*y + ((0:ℕ):ℝ)⌉₊
  let s := ⌈2*Q*w + ((2*r:ℕ):ℝ)⌉₊
  have hm : 2*r ≤ m ∧ Q*x ≤ (m:ℝ) ∧ (m:ℝ) ≤ A*x := ceil_bounds hq.le zero_lt_one hx _
  have hb : 0 ≤ b ∧ Q*y ≤ (b:ℝ) ∧ (b:ℝ) ≤ B*y := ceil_bounds hq.le hc hy _
  have hs : 2*r ≤ s ∧ 2*Q*w ≤ (s:ℝ) ∧ (s:ℝ) ≤ D*w := ceil_bounds (by linarith) hz hw _
  refine ⟨m,b,s,hm.1,hs.1,scaled_power (by omega) hQ he0.le hm.2.1,?_,?_,?_⟩
  · have h := hb.2.1
    unfold y at h
    rw [← mul_div_assoc] at h
    exact (div_le_iff₀ (pow_pos hn0 R)).mp h
  · have h := scaled_power hR (by linarith : 1 ≤ 2*Q) (div_nonneg he0.le hn0.le) hs.2.1
    rw [← mul_div_assoc] at h
    rw [mul_comm (n:ℝ)]
    exact (div_le_iff₀ hn0).mp h
  have hbs : (b:ℝ)*s ≤ B*D*(y*w) := by
    rw [mul_mul_mul_comm B]
    exact mul_le_mul hb.2.2 hs.2.2 (Nat.cast_nonneg _) (mul_nonneg hB.le (hc.le.trans hy))
  have hm' : (m:ℝ) ≤ K*x :=
    hm.2.2.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_pos hB hD).le)
      (zero_le_one.trans hx))
  have hbs' : (b:ℝ)*s ≤ K*(y*w) :=
    hbs.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (mul_nonneg (hc.le.trans hy) (hz.le.trans hw)))
  rw [Nat.cast_min,Nat.cast_mul,target_eq hr (by omega) (Nat.cast_pos.mp he0),
    mul_min_of_nonneg _ _ hK.le]
  exact le_min ((min_le_right _ _).trans hbs') ((min_le_left _ _).trans hm')

end
end UnavoidableScale
