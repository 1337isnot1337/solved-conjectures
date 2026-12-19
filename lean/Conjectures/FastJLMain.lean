import Conjectures.FastJLAnyOrder

/-! The submatrix proposition for every power-of-two order.
The estimate is raised to power 128 to keep all exponents integral.
A fixed matrix gives a distribution supported on good matrices. -/
namespace FastJL
open Real
noncomputable section

variable {N B b t p : ℕ} {M D : ℝ}

def OrderBound {N : ℕ} (Q : Rotation (Fin N)) (C : ℝ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ N → ∀ x y : V (Fin N), Ball k x → Ball k y →
    |ip (Q.act x) y|^128 * N ≤ C^128 * k

theorem repeat_order (hb : 1 < b) (hM : 0 < M) (ht : 1 ≤ t) (ht' : t ≤ b^1024)
    (hN : N = t*(b^1024)^p)
    {Q : Rotation (Fin ((b^1024)^p))} (hQ : Profile (b^1024) p M (rate b 8) Q)
    (e : Fin N ≃ Fin t × Fin ((b^1024)^p)) :
    OrderBound ((Q.copies (Fin t)).rename e) ((↑(b^1024:ℕ):ℝ)^2*M) := by
  intro k hk _ x y hx hy
  have h₁ : 1 ≤ (b^1024)^p := one_le_pow₀ (grid_big hb).le
  obtain ⟨j,hj,hm,hl⟩ := width_grid (grid_big hb) (le_min hk h₁) (min_le_right _ _)
  have he := (hQ j hj).copies (k:=k) (by rw [Fintype.card_fin]; exact hm) e hx hy
  rw [Fintype.card_fin] at he
  have hs := hl.trans (Nat.mul_le_mul_left _ (min_le_left _ _))
  have h := rescale128 (abs_nonneg _) (pow_nonneg (rate_pos hb 8).le _) ht ht' hs
    hM.le he (rate_width hb hj)
  rwa [← hN] at h

theorem repeat_cost (hB : 1 < B) (hD : 0 ≤ D) (ht : 1 ≤ t) (hN : N = t*B^p)
    {Q : Rotation (Fin (B^p))} (hc : Q.cost ≤ D*↑(B^p:ℕ)*log (2*↑(B^p:ℕ)))
    (e : Fin N ≃ Fin t × Fin (B^p)) :
    ((Q.copies (Fin t)).rename e).cost ≤ D*N*log (2*N) := by
  have h₁ : 0 < B^p := pow_pos (by omega) _
  have h₂ : (↑(B^p:ℕ):ℝ) ≤ N := by
    exact_mod_cast (show B^p ≤ N by rw [hN]; exact Nat.le_mul_of_pos_left _ ht)
  change (Fintype.card (Fin t):ℝ) * Q.cost ≤ _
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _)).trans ?_
  calc
    _ = D*N*log (2*↑(B^p:ℕ)) := by rw [hN,Nat.cast_mul]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (log_le_log (by positivity) (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by positivity)

/-- In every order N = 2^n the same rotation works for every row and column support. -/
theorem small_submatrices :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ n : ℕ, ∃ Q : Rotation (Fin (2^n)),
      OrderBound Q C ∧ Q.cost ≤ D*↑(2^n:ℕ)*log (2*↑(2^n:ℕ)) := by
  obtain ⟨a,b,ha,hb,M,D,hM,hD,h⟩ := mixer_grid
  have hg := grid_big hb
  have hb₀ : 0 < b^1024 := lt_trans (by decide) hg
  refine ⟨(↑(b^1024:ℕ):ℝ)^2*(M+1),D+1,by positivity,by linarith,?_⟩
  intro n
  obtain ⟨p,t,ht,ht',hN⟩ := block_factor ha hb n
  obtain ⟨Q,hQ,hc⟩ := add_identity hM hD h p
  let e : Fin (2^n) ≃ Fin t × Fin ((b^1024)^p) :=
    Fintype.equivOfCardEq (by simp only [Fintype.card_prod,Fintype.card_fin]; exact hN)
  have h₂ : 1 ≤ (↑(2^n:ℕ):ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n:=n))
  refine ⟨_,repeat_order hb (by positivity) ht ht' hN hQ e,(repeat_cost hg hD ht hN hc e).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (log_nonneg (by linarith))

end
end FastJL
