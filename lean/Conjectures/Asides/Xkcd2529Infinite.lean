import Conjectures.Asides.Xkcd2529Stick

/-! # The mean length of an irreducible bridge is infinite

A finite mean would supply three independent choices of linear mass.
The resulting bridge and one marked time have only quadratic mass.
This proof uses only sums with finite cutoffs.
-/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

private theorem gems_mono {a b : ℕ} (h : a ≤ b) : mass (gems a) ≤ mass (gems b) := by
  apply mass_le
  intro w hw
  obtain ⟨hw,hl⟩ := mem_gems.mp hw
  exact mem_gems.mpr ⟨hw,hl.trans h⟩

theorem gem_supply {C : ℕ} (hc : Bounded C) :
    ∃ D R : ℕ, 1 ≤ D ∧ ∀ n ≥ R, 5*(n:ℝ) ≤ mass (gems (D*n)) := by
  obtain ⟨R,K,h⟩ := buffered_bound hc
  obtain ⟨u,hu⟩ := pole (K+1)
  obtain ⟨F,hF⟩ := exists_nat_gt (10*(C:ℝ)/W u^2)
  have hw := W_pos u
  have hs : 0 < F := by exact_mod_cast (show (0:ℝ) < F by exact lt_of_le_of_lt (by positivity) hF)
  rw [div_lt_iff₀ (by positivity)] at hF
  refine ⟨F+2*(K+1),R+1,by omega,fun n hn => ?_⟩
  have h₁ : R ≤ F*n := le_trans (by omega : R ≤ n) (Nat.le_mul_of_pos_left _ hs)
  have h₂ := h _ h₁
  have h₃ := hc.linear (F*n)
  rw [Nat.cast_mul] at h₃
  have h₄ : F*n+2*(K+1) ≤ (F+2*(K+1))*n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega : 0 < n)) _
  apply le_trans _ ((pad_mass hu (F*n)).trans (gems_mono h₄))
  have h₅ : 0 < (C:ℝ) := by exact_mod_cast hc.pos
  apply le_of_mul_le_mul_right _ h₅
  have g := mul_le_mul_of_nonneg_right hF.le (Nat.cast_nonneg (α := ℝ) n)
  have g' := mul_le_mul_of_nonneg_right h₃ (sq_nonneg (W u))
  have g'' := mul_le_mul_of_nonneg_right h₂ (mul_nonneg (sq_nonneg (W u)) h₅.le)
  linarith

private theorem tall_supply {D R : ℕ} (hd : 1 ≤ D)
    (h : ∀ n ≥ R, 5*(n:ℝ) ≤ mass (gems (D*n))) {n : ℕ} (hn : R ≤ n) (hp : 1 ≤ n) :
    (n:ℝ) ≤ mass (tallGems (D*(D*n)) (D*n)) := by
  have sub : gems (D*(D*n)) ⊆ tallGems (D*(D*n)) (D*n) ∪ low (D*(D*n)) (2*(D*n)) := by
    intro w hw
    by_cases he : 2*(↑(D*n:ℕ):ℤ) < (tip w).2
    · exact mem_union_left _ (mem_filter.mpr ⟨hw,he⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨(mem_filter.mp hw).1,by rw [Nat.cast_mul]; norm_num; omega⟩)
  have h₀ : n ≤ D*n := Nat.le_mul_of_pos_left _ hd
  have h₁ := ((h _ (hn.trans h₀)).trans (mass_le sub)).trans (mass_union _ _)
  have h₂ := low_bound (D*(D*n)) (2*(D*n))
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  have h₃ : (n:ℝ) ≤ (↑(D*n:ℕ):ℝ) := by exact_mod_cast h₀
  have h₄ : (1:ℝ) ≤ n := by exact_mod_cast hp
  linarith

theorem no_finite_mean {C : ℕ} (hc : Bounded C) : False := by
  obtain ⟨D,R,hd,h⟩ := gem_supply hc
  let H := (2*D*D+D+1)*(D*D+1)
  let n := H+R+1
  have hn : R ≤ n := by unfold n; omega
  have hp : 1 ≤ n := by unfold n; omega
  have hn' : (0:ℝ) < n := by exact_mod_cast hp
  have ht := tall_supply hd h hn hp
  have hm : (n:ℝ) ≤ mass (gems (D*n)) := by linarith [h n hn]
  have g := stick_bound (D*(D*n)) (D*n)
  have g' : (n:ℝ)*n*n ≤ (↑(2*(D*(D*n))+D*n:ℕ)+1:ℝ) * ((↑(D*(D*n):ℕ):ℝ)+1) :=
    (mul_le_mul (mul_le_mul ht hm hn'.le (mass_nonneg _)) ht hn'.le
      (mul_nonneg (mass_nonneg _) (mass_nonneg _))).trans g
  have hnat : n*n*n ≤ (2*(D*(D*n))+D*n+1)*(D*(D*n)+1) := by exact_mod_cast g'
  have hi : n*n*n ≤ H*(n*n) := by
    apply hnat.trans
    unfold H
    rw [Nat.mul_mul_mul_comm]
    apply Nat.mul_le_mul
    · rw [Nat.add_mul,Nat.one_mul, Nat.add_mul,Nat.mul_assoc, Nat.mul_assoc]
      omega
    · rw [Nat.add_mul,Nat.one_mul, Nat.mul_assoc]
      omega
  rw [Nat.mul_assoc] at hi
  have := Nat.le_of_mul_le_mul_right hi (Nat.mul_pos hp hp)
  unfold n at this
  omega

theorem infinite_mean (A : ℝ) : ∃ K : ℕ, 0 < K ∧ A < truncated K := by
  obtain ⟨C,hC⟩ := exists_nat_gt (max A 0)
  by_contra! h
  apply no_finite_mean (C := C)
  have hp : 0 < (C:ℝ) := lt_of_le_of_lt (le_max_right _ _) hC
  refine ⟨by exact_mod_cast hp,fun n => ?_⟩
  by_cases hn : 0 < n
  · exact (h n hn).trans ((le_max_left _ _).trans hC.le)
  rw [Nat.eq_zero_of_not_pos hn]
  have h₀ : atoms 0 = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw => ?_
    obtain ⟨hw,hl⟩ := mem_atoms.mp hw
    exact hw.2.1.not_ge hl
  simp [truncated,moment,h₀]

end
end MarbleWalk.Bridges
