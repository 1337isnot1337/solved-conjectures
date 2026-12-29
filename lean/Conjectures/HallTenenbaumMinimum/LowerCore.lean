import Conjectures.HallTenenbaumMinimum.Data
import Conjectures.HallTenenbaumMinimum.Draws
import Conjectures.HallTenenbaumMinimum.Sieve
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Hall–Tenenbaum minimum: the lower comparison before the choice of parameters

A vector `m` and a sequence of distinct primes, `m i` of them assigned to the shift `i`, give an
event for `n`: each assigned prime divides its shift exactly once, and no other prime of the pool
divides any shift. The sieve bounds the number of `n` from below, each `n` occurs for at most
`∏ (m i)!` sequences, and `lower_core` sums the resulting inequality over `m`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- Assigned primes divide their own shift exactly once and the other primes of `S` divide no
shift. -/
def Compat (S : Finset ℕ) (h : ι → ℕ) {m : ι → ℕ} (g : (Σ i, Fin (m i)) → ℕ) (n : ℕ) : Prop :=
  (∀ t ∈ (univ : Finset (Σ i, Fin (m i))), g t ∣ n + h t.1 ∧ ¬ g t ^ 2 ∣ n + h t.1) ∧
    ∀ p ∈ S \ univ.image g, ¬ ∃ i, p ∣ n + h i

/-- The primes of `S` that divide the shift `i` exactly once. -/
noncomputable def exactPrimes (S : Finset ℕ) (h : ι → ℕ) (n : ℕ) (i : ι) : Finset ℕ :=
  S.filter (fun p => p ∣ n + h i ∧ ¬ p ^ 2 ∣ n + h i)

set_option maxHeartbeats 1000000 in
/-- The number of integers compatible with one assignment. -/
theorem count_compat_ge [Nonempty ι] {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) (hPh : ∀ i, h i < P)
    {Y : ℝ} (hY : 2 ≤ Y) {X : ℝ} {u v : ℕ} (huv : u ≤ v) {m : ι → ℕ}
    {g : (Σ i, Fin (m i)) → ℕ} (hg : g ∈ draws (Σ i, Fin (m i)) (pool P Y) X)
    (hsmall : 4 * X ^ 2 * (⌊Y⌋₊ : ℝ) ^ E ≤
      ((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) :
    ((v : ℝ) - u) * (∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) / 4 * ∏ t, 1 / (g t : ℝ) ≤
      (((Ioc u v).filter (Compat (pool P Y) h g)).card : ℝ) := by
  set k := Fintype.card ι with hk
  have hk1 : 1 ≤ k := Fintype.card_pos
  set S := pool P Y with hS
  set W := ∏ p ∈ S, (1 - (k : ℝ) / p) with hW
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hgS, hginj, hgX⟩ := mem_draws.1 hg
  have hpS : ∀ p ∈ S, p.Prime ∧ P < p := fun p hp =>
    ⟨((mem_pool hY0).1 hp).1, ((mem_pool hY0).1 hp).2.1⟩
  have hgp : ∀ t, (g t).Prime := fun t => (hpS _ (hgS t)).1
  have himg : univ.image g ⊆ S := by
    intro p hp
    obtain ⟨t, _, rfl⟩ := mem_image.1 hp
    exact hgS t
  have hfac : ∀ p ∈ S, 0 < 1 - (k : ℝ) / p ∧ 1 - (k : ℝ) / p ≤ 1 := by
    intro p hp
    have h1 : 2 * k < p := lt_of_le_of_lt hPk (hpS p hp).2
    have h2 : (2 : ℝ) * k < p := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ k := by positivity
    have h4 : (k : ℝ) / p < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h5 : 0 ≤ (k : ℝ) / p := by positivity
    constructor <;> linarith
  -- the prescribed classes
  have hB : Classes (fun n => ∀ t ∈ (univ : Finset (Σ i, Fin (m i))),
      g t ∣ n + h t.1 ∧ ¬ g t ^ 2 ∣ n + h t.1) (∏ t, g t ^ 2) (∏ t, (g t - 1)) := by
    apply classes_forall univ (H := fun (t : Σ i, Fin (m i)) n =>
      g t ∣ n + h t.1 ∧ ¬ g t ^ 2 ∣ n + h t.1)
    · intro t _; exact classes_exact (hgp t).one_lt _
    · intro t _ t' _ hne
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hgp t) (hgp t')).2 (fun e => hne (hginj e)))
  have h2 := (hE ⌊Y⌋₊ (Nat.le_floor (by exact_mod_cast hY)) (S \ univ.image g)
    (fun p hp => (mem_filter.1 (mem_sdiff.1 hp).1).1)
    (fun p hp => lt_of_le_of_lt hPk (hpS p (mem_sdiff.1 hp).1).2)
    (fun p n => ∃ i, p ∣ n + h i) (fun _ => k)
    (fun p hp => ⟨classes_exists hh (hpS p (mem_sdiff.1 hp).1).1.pos
      (fun i => (hPh i).trans (hpS p (mem_sdiff.1 hp).1).2), le_rfl⟩) _ _ _ hB
    (fun p hp => by
      apply Nat.Coprime.prod_left
      intro t _
      apply Nat.Coprime.pow_left
      refine (Nat.coprime_primes (hgp t) (hpS p (mem_sdiff.1 hp).1).1).2 ?_
      rintro rfl
      exact (mem_sdiff.1 hp).2 (mem_image_of_mem g (mem_univ t))) u v huv).1
  have hvu : 0 ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hg0 : ∀ t, (0 : ℝ) < g t := fun t => by exact_mod_cast (hgp t).pos
  set d := ∏ t, (g t : ℝ) with hd
  have hd0 : 0 < d := prod_pos fun t _ => hg0 t
  have hd1 : ∏ t, 1 / (g t : ℝ) = 1 / d := by simp [hd]
  set r : ℝ := ((∏ t, (g t - 1) : ℕ) : ℝ) with hr
  have hrd : r ≤ d := by
    rw [hr, hd]; push_cast
    apply prod_le_prod₀ (fun t _ => by positivity)
    intro t _
    exact_mod_cast Nat.sub_le _ _
  have hrq : (1 / d) * ∏ p ∈ univ.image g, (1 - (k : ℝ) / p) ≤
      r / ((∏ t, g t ^ 2 : ℕ) : ℝ) := by
    rw [prod_image (fun a _ b _ hab => hginj hab), hr, ← hd1, ← prod_mul_distrib]
    push_cast
    rw [← prod_div_distrib]
    apply prod_le_prod₀
    · intro t _
      exact mul_nonneg (by have := hg0 t; positivity) (hfac _ (hgS t)).1.le
    · intro t _
      have := hg0 t
      rw [Nat.cast_sub (hgp t).one_lt.le]
      have e : (((g t : ℕ) : ℝ) - ((1 : ℕ) : ℝ)) / (g t : ℝ) ^ 2 =
          1 / (g t : ℝ) * (1 - 1 / g t) := by push_cast; field_simp
      rw [e]
      have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
      gcongr
  have hWs : (∏ p ∈ univ.image g, (1 - (k : ℝ) / p)) *
      ∏ p ∈ S \ univ.image g, (1 - (k : ℝ) / p) = W := by
    rw [mul_comm]; exact prod_sdiff himg
  have hWd0 : 0 ≤ ∏ p ∈ S \ univ.image g, (1 - (k : ℝ) / p) :=
    prod_nonneg fun p hp => (hfac p (mem_sdiff.1 hp).1).1.le
  have hmain : ((v : ℝ) - u) * W * (1 / d) ≤ r * (((v : ℝ) - u) / ((∏ t, g t ^ 2 : ℕ) : ℝ)) *
      ∏ p ∈ S \ univ.image g, (1 - (k : ℝ) / p) := by
    calc _ = ((v : ℝ) - u) * (((1 / d) * ∏ p ∈ univ.image g, (1 - (k : ℝ) / p)) *
          ∏ p ∈ S \ univ.image g, (1 - (k : ℝ) / p)) := by rw [← hWs]; ring
      _ ≤ ((v : ℝ) - u) * ((r / ((∏ t, g t ^ 2 : ℕ) : ℝ)) *
          ∏ p ∈ S \ univ.image g, (1 - (k : ℝ) / p)) := by gcongr
      _ = _ := by ring
  have herr : r * (⌊Y⌋₊ : ℝ) ^ E ≤ ((v : ℝ) - u) * W / 4 * (1 / d) := by
    have h3 : 4 * d ^ 2 * (⌊Y⌋₊ : ℝ) ^ E ≤ ((v : ℝ) - u) * W := by
      refine le_trans ?_ hsmall
      gcongr
    calc _ ≤ d * (⌊Y⌋₊ : ℝ) ^ E := by gcongr
      _ = (4 * d ^ 2 * (⌊Y⌋₊ : ℝ) ^ E) / 4 * (1 / d) := by field_simp
      _ ≤ _ := by gcongr
  rw [hd1]
  refine (le_trans ?_ h2).trans (le_of_eq (by unfold Compat; congr!))
  linarith

/-- A compatible assignment determines the vector of counts of `n`. -/
theorem compat_card {h : ι → ℕ} (hh : Function.Injective h) {S : Finset ℕ}
    (hSh : ∀ p ∈ S, ∀ i, h i < p) {m : ι → ℕ} {g : (Σ i, Fin (m i)) → ℕ}
    (hgS : ∀ t, g t ∈ S) (hinj : Function.Injective g) {n : ℕ} (hc : Compat S h g n) (i : ι) :
    (exactPrimes S h n i).card = m i := by
  have e : exactPrimes S h n i = univ.image (fun t : Fin (m i) => g ⟨i, t⟩) := by
    ext p
    simp only [exactPrimes, mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hp, h1, h2⟩
      by_cases h3 : p ∈ univ.image g
      · obtain ⟨⟨j, t⟩, _, rfl⟩ := mem_image.1 h3
        have h4 := (hc.1 ⟨j, t⟩ (mem_univ _)).1
        have : j = i := shift_unique hh (hSh _ hp) h4 h1
        subst this
        exact ⟨t, rfl⟩
      · exact absurd ⟨i, h1⟩ (hc.2 p (mem_sdiff.2 ⟨hp, h3⟩))
    · rintro ⟨t, rfl⟩
      exact ⟨hgS _, hc.1 ⟨i, t⟩ (mem_univ _)⟩
  rw [e, card_image_of_injective _ (fun a b hab => by simpa using hinj hab), card_univ,
    Fintype.card_fin]

/-- Each integer is compatible with at most `∏ (m i)!` assignments. -/
theorem card_compat_le {h : ι → ℕ} (hh : Function.Injective h) {S : Finset ℕ}
    (hSh : ∀ p ∈ S, ∀ i, h i < p) (m : ι → ℕ) (X : ℝ) (n : ℕ) :
    ((draws (Σ i, Fin (m i)) S X).filter (fun g => Compat S h g n)).card ≤
      if (fun i => (exactPrimes S h n i).card) = m then ∏ i, (m i).factorial else 0 := by
  have hdraw : ∀ g ∈ (draws (Σ i, Fin (m i)) S X).filter (fun g => Compat S h g n),
      (∀ t, g t ∈ S) ∧ Function.Injective g ∧ Compat S h g n := by
    intro g hg
    obtain ⟨h1, h2⟩ := mem_filter.1 hg
    obtain ⟨h3, h4, _⟩ := mem_draws.1 h1
    exact ⟨h3, h4, h2⟩
  split_ifs with hm
  · set G := (draws (Σ i, Fin (m i)) S X).filter (fun g => Compat S h g n)
    let φ : G → (∀ i, Fin (m i) ↪ exactPrimes S h n i) := fun g i =>
      ⟨fun t => ⟨g.1 ⟨i, t⟩, mem_filter.2 ⟨(hdraw g.1 g.2).1 _,
        (hdraw g.1 g.2).2.2.1 ⟨i, t⟩ (mem_univ _)⟩⟩,
        fun a b hab => by simpa using (hdraw g.1 g.2).2.1 (Subtype.ext_iff.1 hab)⟩
    have hφ : Function.Injective φ := by
      intro g g' hgg
      apply Subtype.ext
      funext ⟨i, t⟩
      have h1 := congrFun hgg i
      have h2 := DFunLike.congr_fun h1 t
      exact Subtype.ext_iff.1 h2
    have hcard := Fintype.card_le_of_injective φ hφ
    rw [Fintype.card_coe, Fintype.card_pi] at hcard
    refine hcard.trans (le_of_eq (prod_congr rfl fun i _ => ?_))
    rw [Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_fin, congrFun hm i,
      Nat.descFactorial_self]
  · rw [Nat.le_zero, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro g hg
    obtain ⟨h1, h2, h3⟩ := hdraw g hg
    exact hm (funext fun i => compat_card hh hSh h1 h2 h3 i)

theorem factorization_eq_one {p N : ℕ} (hp : p.Prime) (hN : N ≠ 0) (h1 : p ∣ N)
    (h2 : ¬ p ^ 2 ∣ N) : N.factorization p = 1 := by
  have h3 := (hp.dvd_iff_one_le_factorization hN).1 h1
  have h4 : ¬ 2 ≤ N.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hN).2 h)
  omega

/-- The lower comparison before the choice of parameters. -/
theorem lower_core [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D)
    {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {h : ι → ℕ}
    (hh : Function.Injective h) {P : ℕ} (hPk : 2 * Fintype.card ι ≤ P) (hPh : ∀ i, h i < P)
    {Y : ℝ} (hY : 2 ≤ Y) {X lam : ℝ} (hX : 1 < X) (hlam : lam = ∑ p ∈ pool P Y, 1 / (p : ℝ))
    (h0 : 0 < lam) {u v : ℕ} (huv : u ≤ v)
    (hsmall : 4 * X ^ 2 * (⌊Y⌋₊ : ℝ) ^ E ≤
      ((v : ℝ) - u) * ∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p))
    (Sf : Finset (ι → ℕ))
    (h1 : ∀ m ∈ Sf, (∑ i, (m i : ℝ)) ^ 2 / (lam ^ 2 * P) ≤ 1 / 4)
    (h2 : ∀ m ∈ Sf, (∑ i, (m i : ℝ)) * (∑ p ∈ pool P Y, Real.log p / p) /
      (lam * Real.log X) ≤ 1 / 4) :
    ((v : ℝ) - u) * (∏ p ∈ pool P Y, (1 - (Fintype.card ι : ℝ) / p)) / 8 *
      ∑ m ∈ Sf, (∏ i, lam ^ m i / (m i).factorial) * powFn F b m ≤
    ∑ n ∈ Ioc u v, F (fun i => f i (n + h i)) := by
  set S := pool P Y with hS
  set W := ∏ p ∈ S, (1 - (Fintype.card ι : ℝ) / p) with hW
  have hY0 : 0 ≤ Y := by linarith
  have hk1 : 1 ≤ Fintype.card ι := Fintype.card_pos
  have hPS : ∀ p ∈ S, p.Prime ∧ P < p := fun p hp =>
    ⟨((mem_pool hY0).1 hp).1, ((mem_pool hY0).1 hp).2.1⟩
  have hSh : ∀ p ∈ S, ∀ i, h i < p := fun p hp i => (hPh i).trans (hPS p hp).2
  have hvu : 0 ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  have hW0 : 0 ≤ W := by
    apply prod_nonneg
    intro p hp
    have h1 : 2 * Fintype.card ι < p := lt_of_le_of_lt hPk (hPS p hp).2
    have h2 : (2 : ℝ) * Fintype.card ι < p := by exact_mod_cast h1
    have h3 : (0 : ℝ) ≤ Fintype.card ι := by positivity
    have h4 : (Fintype.card ι : ℝ) / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith
  set mv : ℕ → ι → ℕ := fun n i => (exactPrimes S h n i).card with hmv
  have hb1 : ∀ (m : ι → ℕ) i, 1 ≤ b i ^ m i := fun m i => one_le_pow₀ (hf.one_lt i).le
  have hpow0 : ∀ m, 0 ≤ powFn F b m := fun m => hF.nonneg _ (hb1 m)
  -- one vector
  have hone : ∀ m ∈ Sf, ((v : ℝ) - u) * W / 8 * ∏ i, lam ^ m i / (m i).factorial ≤
      (((Ioc u v).filter (fun n => mv n = m)).card : ℝ) := by
    intro m hm
    have hcardJ : Fintype.card (Σ i, Fin (m i)) = ∑ i, m i := by simp
    have hcardJ' : (Fintype.card (Σ i, Fin (m i)) : ℝ) = ∑ i, (m i : ℝ) := by
      rw [hcardJ]; push_cast; rfl
    have h3 := sum_draws_ge (J := Σ i, Fin (m i)) (P := P) (by omega) S
      (fun p hp => (hPS p hp).2) hlam h0 hX (by rw [hcardJ']; exact h1 m hm)
      (by rw [hcardJ']; exact h2 m hm)
    have h4 : ∑ g ∈ draws (Σ i, Fin (m i)) S X, ((v : ℝ) - u) * W / 4 * ∏ t, 1 / (g t : ℝ) ≤
        ∑ g ∈ draws (Σ i, Fin (m i)) S X, (((Ioc u v).filter (Compat S h g)).card : ℝ) :=
      sum_le_sum fun g hg => count_compat_ge hE hh hPk hPh hY huv hg hsmall
    have h5 : ∑ g ∈ draws (Σ i, Fin (m i)) S X, (((Ioc u v).filter (Compat S h g)).card : ℝ) =
        ∑ n ∈ Ioc u v, (((draws (Σ i, Fin (m i)) S X).filter
          (fun g => Compat S h g n)).card : ℝ) := by
      simp_rw [card_filter]
      push_cast
      exact sum_comm
    have h6 : ∑ n ∈ Ioc u v, (((draws (Σ i, Fin (m i)) S X).filter
          (fun g => Compat S h g n)).card : ℝ) ≤
        (∏ i, ((m i).factorial : ℝ)) * (((Ioc u v).filter (fun n => mv n = m)).card : ℝ) := by
      rw [card_filter]
      push_cast
      rw [mul_sum]
      apply sum_le_sum
      intro n _
      have h7 := card_compat_le hh hSh m X n
      have h8 : (((draws (Σ i, Fin (m i)) S X).filter (fun g => Compat S h g n)).card : ℝ) ≤
          ((if mv n = m then ∏ i, (m i).factorial else 0 : ℕ) : ℝ) := by exact_mod_cast h7
      refine h8.trans (le_of_eq ?_)
      split_ifs <;> simp
    rw [← mul_sum] at h4
    have hfac : 0 < ∏ i, ((m i).factorial : ℝ) := prod_pos fun i _ => by positivity
    have h9 : ((v : ℝ) - u) * W / 4 * (lam ^ Fintype.card (Σ i, Fin (m i)) / 2) ≤
        (∏ i, ((m i).factorial : ℝ)) * (((Ioc u v).filter (fun n => mv n = m)).card : ℝ) := by
      refine le_trans (mul_le_mul_of_nonneg_left h3 (by positivity)) (h4.trans ?_)
      rw [h5]; exact h6
    rw [prod_div_distrib, prod_pow_eq_pow_sum, ← hcardJ, mul_div_assoc', div_le_iff₀ hfac]
    linarith
  -- each integer has one vector
  calc _ = ∑ m ∈ Sf, (((v : ℝ) - u) * W / 8 * ∏ i, lam ^ m i / (m i).factorial) *
        powFn F b m := by
        rw [mul_sum]; exact sum_congr rfl fun m _ => by ring
    _ ≤ ∑ m ∈ Sf, (((Ioc u v).filter (fun n => mv n = m)).card : ℝ) * powFn F b m :=
        sum_le_sum fun m hm => mul_le_mul_of_nonneg_right (hone m hm) (hpow0 m)
    _ = ∑ n ∈ Ioc u v, ∑ m ∈ Sf, if mv n = m then powFn F b m else 0 := by
        rw [sum_comm]
        apply sum_congr rfl
        intro m _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        apply sum_le_sum
        intro n hn
        have hn1 : 1 ≤ n := by have := (mem_Ioc.1 hn).1; omega
        rw [sum_ite_eq]
        have hFn : powFn F b (mv n) ≤ F (fun i => f i (n + h i)) := by
          apply hF.mono _ _ (hb1 _)
          intro i
          apply hf.pow_card_le i (by omega)
          intro p hp
          obtain ⟨hpS, h3, h4⟩ := mem_filter.1 hp
          exact ⟨(hPS p hpS).1, factorization_eq_one (hPS p hpS).1 (by omega) h3 h4⟩
        split_ifs
        · exact hFn
        · exact (hpow0 _).trans hFn

end HallTenenbaumMinimum
