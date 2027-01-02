import Conjectures.ChromaticTuranSecondLayer.Optimum
import Conjectures.ChromaticTuranSecondLayer.SwapsLong

/-!
# A spectral maximizer admits no improving exchange
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

lemma cw_congr {c : ℕ} (hc : c ≤ 3) {e e' : Fin 4 → ℤ} (h : ∀ i ∈ parts c, e i = e' i) {x : Cell}
    (hx : x ∈ cells c) : cw c e x = cw c e' x := by
  rcases x with y | y
  · simp only [cw, cellWt, h _ (mem_parts.2 (mem_cells_inl hc hx))]
  · rfl

lemma bcoef_congr {A : Type*} [CommRing A] {c : ℕ} (hc : c ≤ 3) {e e' : Fin 4 → ℤ}
    (h : ∀ i ∈ parts c, e i = e' i) (g : A) (j : ℕ) : bcoef c e g j = bcoef c e' g j := by
  have h1 : bop c e g = bop c e' g := by
    funext f x
    rw [bop, bop, neg_inj]
    exact sum_congr rfl fun y hy => by rw [cw_congr hc h hy]
  rw [bcoef, bcoef, h1]
  exact sum_congr rfl fun x hx => by rw [cw_congr hc h hx]

section Join

open scoped Classical

variable {ι : Type*} [Fintype ι] {c : ι → ℕ}

/-- The multiplicities of the ordinary types for base size `p` and excesses `e`. -/
def ordOf (c : ι → ℕ) (p : ℕ) (e : ι → Fin 4 → ℕ) (b : ι) (i : Fin 4) : ℕ := p + e b i - mk (c b) i

lemma fullSize_ordOf (hc : ∀ b, c b ≤ 3) {p : ℕ} (hp : 4 ≤ p) (e : ι → Fin 4 → ℕ) (b : ι) (i : Fin 4) :
    fullSize c (ordOf c p e) b i = p + e b i ∧ 0 < ordOf c p e b i := by
  have := mk_le (hc b) i
  unfold fullSize ordOf; omega

lemma joinWeight_pos {n : ι → Fin 4 → ℕ} (hn : ∀ b i, 0 < n b i) (x : JoinCell c) :
    0 < joinWeight c n x := by
  obtain ⟨b, x, hx⟩ := x
  rcases x with y | e
  · simp only [joinWeight]; split_ifs
    · exact hn _ _
    · omega
  · simp [joinWeight]

/-- A bound for the number of cells of a join. -/
def cellBound (m : ℕ) : ℕ := 17 * m + 1

/-- The joins with excesses zero and one form a bounded family. -/
theorem join_sys [Nonempty ι] (hc : ∀ b, c b ≤ 3) {p : ℕ} (hp : 4 ≤ p) {e : ι → Fin 4 → ℕ}
    (he : ∀ b i, e b i ≤ 1) :
    Sys (cellBound (Fintype.card ι)) 4 (joinGraph c) (joinOrd c) (joinWeight c (ordOf c p e)) p := by
  have h17 : ∀ c ≤ 3, #(cells c) ≤ 17 := by intro c hc; interval_cases c <;> decide
  refine ⟨(join_shape hc (ordOf c p e)).ortho, ?_, ?_, fun x => ?_,
    joinWeight_pos fun b i => (fullSize_ordOf hc hp e b i).2, ?_⟩
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    have := sum_le_card_nsmul (univ : Finset ι) (fun b => #(cells (c b))) 17 fun b _ => h17 _ (hc b)
    rw [card_univ, smul_eq_mul] at this
    unfold cellBound; omega
  · rw [Fintype.card_sigma]
    simp only [Fintype.card_coe]
    have := sum_le_card_nsmul (univ : Finset ι) (fun b => #(parts (c b))) 4 fun b _ => by
      rw [card_parts (hc b)]; have := hc b; omega
    rw [card_univ, smul_eq_mul] at this
    unfold cellBound; omega
  · rw [corr_join hc]
    have h1 : |cw (c x.1) (fun i => (fullSize c (ordOf c p e) x.1 i : ℤ) - p) x.2.1| ≤ 4 := by
      obtain ⟨b, x, hx⟩ := x
      rcases x with y | y
      · simp only [cw, cellWt]
        have h2 := (fullSize_ordOf hc hp e b y.1).1
        have h3 := mk_le (hc b) y.1
        have h4 := he b y.1
        split_ifs
        · rw [h2, abs_le]; push_cast; omega
        · norm_num
      · simp [cw, cellWt]
    exact_mod_cast h1
  · obtain ⟨b⟩ := ‹Nonempty ι›
    exact ⟨⟨b, ordCell (c b) 0, ordCell_mem (by simp)⟩⟩

/-- The threshold for exchanges. -/
noncomputable def swapBound (m : ℕ) : ℝ :=
  2 * opBound (cellBound m) 4 + 64 * (expConst (cellBound m) 4 3 + expConst (cellBound m) 4 4)
    + 4 * expConst (cellBound m) 4 0 + 1

/-- **Exchanges.** If the coefficients of the excesses `e'` improve on those of `e` from order `m`
on, then the eigenvalue increases. -/
theorem lt_rho_exchange [Nonempty ι] (hc : ∀ b, c b ≤ 3) {p : ℕ} (hp : 4 ≤ p)
    {e e' : ι → Fin 4 → ℕ} (he : ∀ b i, e b i ≤ 1) (he' : ∀ b i, e' b i ≤ 1)
    (hr : 3 ≤ ∑ b, (c b + 1)) {t : ℝ} (ht : swapBound (Fintype.card ι) ≤ t)
    (hrho : rho (blow (joinGraph c) (joinWeight c (ordOf c p e))) = t) {m : ℕ} (hm2 : 2 ≤ m) (hm3 : m ≤ 3)
    (hlow : ∀ j < m, ∀ g : ℝ, ∑ b, bcoef (c b) (fun i => (e b i : ℤ)) g j
      = ∑ b, bcoef (c b) (fun i => (e' b i : ℤ)) g j)
    (hhigh : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 → ∑ b, bcoef (c b) (fun i => (e b i : ℤ)) g m + 1 / 32
      ≤ ∑ b, bcoef (c b) (fun i => (e' b i : ℤ)) g m) :
    t < rho (blow (joinGraph c) (joinWeight c (ordOf c p e'))) := by
  have S := join_sys hc hp he
  have S' := join_sys hc hp he'
  have hex : ∀ e : ι → Fin 4 → ℕ, ∀ (g : ℝ) (j : ℕ), coef (joinGraph c) (joinOrd c)
      (corr (joinOrd c) (joinWeight c (ordOf c p e)) p) g j
      = ∑ b, bcoef (c b) (fun i => (e b i : ℤ)) g j := fun e g j => by
    rw [coef_join hc]
    refine sum_congr rfl fun b _ => bcoef_congr (hc b) (fun i _ => ?_) g j
    rw [(fullSize_ordOf hc hp e b i).1]; push_cast; ring
  obtain ⟨M, hM⟩ : ∃ M, M = cellBound (Fintype.card ι) := ⟨_, rfl⟩
  unfold swapBound at ht
  rw [← hM] at S S' ht
  have hop : 0 ≤ opBound M 4 := by unfold opBound; positivity
  have hE : ∀ m, 0 ≤ expConst M 4 m := fun m => by unfold expConst; positivity
  have := hE 0
  have := hE 3
  have := hE 4
  have ht0 : 0 < t := by linarith
  have hz0 : 0 < t⁻¹ := by positivity
  have hzt : t⁻¹ * t = 1 := inv_mul_cancel₀ ht0.ne'
  have small : ∀ x : ℝ, x ≤ t → t⁻¹ * x ≤ 1 := fun x hx => by
    have := mul_le_mul_of_nonneg_left hx hz0.le; linarith
  have hz : t⁻¹ * opBound M 4 ≤ 1 / 2 := by
    have := small (2 * opBound M 4) (by linarith); linarith
  have hg := S.gPar_close ht0 hz hrho
  have hg0 := small (4 * expConst M 4 0) (by linarith)
  have hcard : (3 : ℝ) ≤ Fintype.card (PartIdx c) := by
    have : Fintype.card (PartIdx c) = ∑ b, (c b + 1) := by
      rw [Fintype.card_sigma]; simp only [Fintype.card_coe]
      exact sum_congr rfl fun b _ => card_parts (hc b)
    rw [this]; exact_mod_cast hr
  have g0 := gPar_nonneg (p := p) ht0
  have g1 : gPar p t ≤ 1 / 2 := by
    have h1 := (abs_le.1 hg).2
    have h2 := mul_le_mul_of_nonneg_right hcard g0
    linarith
  refine S.lt_rho S' rfl ht0 hz hrho (m := m) (fun j hj => by rw [hex, hex]; exact hlow j hj _) ?_
  rw [hex, hex]
  refine lt_of_lt_of_le ?_ (hhigh _ g0 g1)
  have h3 : t⁻¹ * expConst M 4 (m + 1) < 1 / 64 := by
    have h4 : t⁻¹ * (64 * expConst M 4 (m + 1)) < 1 := by
      rw [← hzt]
      refine mul_lt_mul_of_pos_left ?_ hz0
      interval_cases m <;> linarith
    linarith
  linarith

end Join

end ChromaticTuranSecondLayer
