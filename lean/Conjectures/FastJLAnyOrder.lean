import Conjectures.FastJLCopies

/-! Extension to all powers of two, using the 128th power to state
the small-submatrix estimate without fractional exponents. -/
namespace FastJL
open Real
noncomputable section
variable {b B p t s j : ℕ} {M D : ℝ}

theorem block_factor {a : ℕ} (h : 2^a = b) (hb : 1 < b) (n : ℕ) :
    ∃ p t : ℕ, 1 ≤ t ∧ t ≤ b^1024 ∧ 2^n = t*(b^1024)^p := by
  let d := a*1024
  have hd : 0 < d := by
    have ha : 0 < a := by
      by_contra! h₀
      rw [Nat.eq_zero_of_le_zero h₀,pow_zero] at h
      omega
    unfold d
    positivity
  have hd' : 2^d = b^1024 := by rw [show d = a*1024 from rfl,pow_mul,h]
  refine ⟨n/d,2^(n%d),one_le_pow₀ (by decide),?_,?_⟩
  · rw [← hd']
    exact Nat.pow_le_pow_right (by decide) (Nat.mod_lt n hd).le
  rw [← hd',← pow_mul,← pow_add,Nat.mod_add_div]

theorem add_identity (hM : 0 < M) (hD : 0 ≤ D)
    (h : ∀ n : ℕ, 0 < n →
      ∃ Q : Rotation (Fin (B^n)), Profile B n M (rate b 8) Q ∧
        Q.cost ≤ D*↑(B^n:ℕ)*log (2*↑(B^n:ℕ))) (p : ℕ) :
    ∃ Q : Rotation (Fin (B^p)), Profile B p (M+1) (rate b 8) Q ∧
      Q.cost ≤ D*↑(B^p:ℕ)*log (2*↑(B^p:ℕ)) := by
  rcases Nat.eq_zero_or_pos p with rfl|hp
  · refine ⟨Rotation.ident _,?_,?_⟩
    · intro j hj
      rw [Nat.eq_zero_of_le_zero hj,pow_zero (rate b 8),mul_one]
      exact (mix_one _ _).mono le_rfl (by linarith)
    change (0:ℝ) ≤ _
    simp only [pow_zero,Nat.cast_one,mul_one]
    exact mul_nonneg hD (log_nonneg (by norm_num))
  obtain ⟨Q,h₁,h₂⟩ := h p hp
  refine ⟨Q,fun j hj => (h₁ j hj).mono le_rfl ?_,h₂⟩
  exact mul_le_mul_of_nonneg_right (by linarith) (by unfold rate; positivity)

theorem rate_width (hb : 1 < b) (hj : j ≤ p) :
    (rate b 8 ^ j)^128 * (↑((b^1024)^p : ℕ):ℝ) = width (b^1024) p j := by
  have hb₀ : 0 < b := by omega
  have h : ((b:ℝ)^1024)^j * width (b^1024) p j = ↑((b^1024)^p:ℕ) := by
    rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul,width_ratio _ hj]
  rw [← h,rate,inv_pow,inv_pow,← pow_mul,← pow_mul,← pow_mul (b:ℝ) 1024 j,
    show 8*(j*128) = 1024*j by ring,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]

theorem rescale128 {x R : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ R)
    (ht : 1 ≤ t) (ht' : t ≤ B) (hs : s ≤ B*j) (hM : 0 ≤ M)
    (h : x ≤ t * (M*R)) (he : R^128 * (↑(B^p:ℕ):ℝ) = s) :
    x^128 * (↑(t*B^p:ℕ):ℝ) ≤ ((B:ℝ)^2*M)^128 * j := by
  have hb : 1 ≤ (B:ℝ) := by exact_mod_cast ht.trans ht'
  have h₁ : (t:ℝ) ≤ B := by exact_mod_cast ht'
  have h₂ : (s:ℝ) ≤ (B:ℝ)*j := by exact_mod_cast hs
  have hp : (B:ℝ)^2 ≤ (B:ℝ)^128 := pow_le_pow_right₀ hb (by decide)
  calc
    _ ≤ ((B:ℝ)*(M*R))^128 * (B*(↑(B^p:ℕ):ℝ)) := by
      rw [Nat.cast_mul]
      have hx' := h.trans (mul_le_mul_of_nonneg_right h₁ (mul_nonneg hM hr))
      exact mul_le_mul (pow_le_pow_left₀ hx hx' _) (mul_le_mul_of_nonneg_right h₁
        (by positivity)) (by positivity) (by positivity)
    _ = ((B:ℝ)*M)^128 * (B*(R^128*↑(B^p:ℕ))) := by rw [← mul_assoc,mul_pow]; ring
    _ ≤ ((B:ℝ)*M)^128 * (B*((B:ℝ)*j)) := by rw [he]; gcongr
    _ = ((B:ℝ)*M)^128 * (B^2*(j:ℝ)) := by ring
    _ ≤ ((B:ℝ)*M)^128 * ((B:ℝ)^128*(j:ℝ)) := by gcongr
    _ = _ := by rw [← mul_assoc,← mul_pow,show ((B:ℝ)*M)*B = (B:ℝ)^2*M by ring]

end
end FastJL
