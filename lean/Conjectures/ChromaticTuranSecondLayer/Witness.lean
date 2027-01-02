import Conjectures.ChromaticTuranSecondLayer.Bounds
import Mathlib.Data.Fintype.BigOperators

/-!
# Blow-ups and lower bounds from a fixed witness

A fixed admissible graph with a distinguished clique is enlarged by twins of the clique members.
This gives lower bounds for the edge maximum and for the spectral maximum at every large order.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- Replace every vertex `c` of `H` by an independent set of size `w c`. -/
def blow {C : Type*} (H : SimpleGraph C) (w : C → ℕ) : SimpleGraph (Σ c, Fin (w c)) :=
  H.comap Sigma.fst

section Blow

variable {C : Type*} {H : SimpleGraph C} {w : C → ℕ}

lemma blow_adj (a b : Σ c, Fin (w c)) : (blow H w).Adj a b ↔ H.Adj a.1 b.1 := Iff.rfl

lemma blow_cliqueFree {n : ℕ} (h : H.CliqueFree n) : (blow H w).CliqueFree n :=
  cliqueFree_of_hom (SimpleGraph.Hom.comap _ H) h

lemma blow_admissible {r s : ℕ} (h : Admissible r s H) (hw : ∀ c, 0 < w c) :
    Admissible r s (blow H w) := by
  refine ⟨blow_cliqueFree h.1, h.2.trans ?_⟩
  exact SimpleGraph.chromaticNumber_mono_of_hom
    (⟨fun c => ⟨c, ⟨0, hw c⟩⟩, fun h => h⟩ : H →g blow H w)

/-- A graph whose adjacency factors through a map to `H` is a blow-up of `H`. -/
theorem nonempty_iso_blow {V : Type*} [Fintype V] (G : SimpleGraph V) (g : V → C)
    (hg : ∀ u v, G.Adj u v ↔ H.Adj (g u) (g v)) (hw : ∀ c, #(univ.filter fun v => g v = c) = w c) :
    Nonempty (G ≃g blow H w) := by
  have e : ∀ c, {v // g v = c} ≃ Fin (w c) := fun c =>
    Fintype.equivFinOfCardEq (by rw [Fintype.card_subtype]; exact hw c)
  let E : V ≃ Σ c, Fin (w c) := (Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight e)
  refine ⟨⟨E, ?_⟩⟩
  intro u v
  rw [blow_adj, hg]
  rfl

variable [Fintype C]

lemma card_sigma_filter (S : Finset (Σ c, Fin (w c))) (T : Finset C)
    (h : ∀ a, a ∈ S ↔ a.1 ∈ T) : #S = ∑ c ∈ T, w c := by
  have h1 : S = T.sigma fun _ => univ := by ext a; simp [h]
  rw [h1, card_sigma]; simp

end Blow

namespace Frame

variable {V : Type*} [Fintype V] {r : ℕ} {G : SimpleGraph V} (F : Frame r G)

lemma missTwo_le_sq : F.missTwo ≤ (#F.sing : ℝ) ^ 2 := by
  rw [missTwo, sq, ← nsmul_eq_mul]
  have h1 : ∑ v ∈ F.excᶜ, (#(F.mlist v) : ℝ) = ∑ v ∈ F.sing, (#(F.mlist v) : ℝ) := by
    refine (sum_subset (fun v hv => mem_compl.2 (mem_filter.1 hv).2.1) fun v hv hs => ?_).symm
    rw [F.mlist_eq_empty (mem_compl.1 hv) hs]; simp
  rw [h1]
  refine sum_le_card_nsmul _ _ _ fun v hv => ?_
  exact_mod_cast card_le_card (F.mlist_subset (mem_filter.1 hv).2.1)

lemma kdeg_le (a : V) : (kdeg G F.c a : ℝ) ≤ r := by
  have : kdeg G F.c a ≤ r := by
    unfold kdeg; exact (card_filter_le _ _).trans (by simp)
  exact_mod_cast this

lemma le_regSum_one (hd : ∀ i, |F.dev i| ≤ 1) (a : V) :
    kdeg G F.c a * (F.reg / r) - r - #F.sing ≤ F.regSum (fun _ => 1) a := by
  have h1 := (abs_le.1 (F.abs_regSum_sub (fun _ => 1) (B := 1)
    (fun _ => ⟨zero_le_one, le_rfl⟩) a)).1
  have h2 : kdeg G F.c a * (F.reg / r) - r
      ≤ ∑ i, (if G.Adj a (F.c i) then F.wt (fun _ => 1) i else 0) := by
    have h3 : (r : ℝ) = ∑ _i : Fin r, (1 : ℝ) := by simp
    rw [kdeg_cast, sum_mul]
    conv_lhs => rw [h3]
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    have := (abs_le.1 (hd i)).1
    rw [F.wt_one, ← h3]
    split_ifs <;> linarith
  linarith

/-- The constant in the lower bounds. -/
noncomputable def slack : ℝ :=
  3 * (#F.exc : ℝ) ^ 2 + r + (#F.sing : ℝ) ^ 2 + 2 * #F.exc * (r + #F.sing)

/-- The quadratic form at the trial vector equal to one on the regular vertices. -/
lemma quad_trial (hc : G.CliqueFree (r + 1)) (hr : 0 < r) (hd : ∀ i, |F.dev i| ≤ 1) (t : V → ℝ)
    (ht : ∀ a, 0 ≤ t a ∧ t a ≤ 1) :
    dens r * F.reg ^ 2 - r - (#F.sing : ℝ) ^ 2
      + 2 * ∑ a ∈ F.exc, t a * (kdeg G F.c a * (F.reg / r)) - 2 * #F.exc * (r + #F.sing)
      ≤ quad G fun v => if v ∈ F.exc then t v else 1 := by
  set x : V → ℝ := fun v => if v ∈ F.exc then t v else 1 with hx
  have hx1 : ∀ v ∈ F.excᶜ, x v = 1 := fun v hv => by simp [hx, mem_compl.1 hv]
  have hx0 : ∀ v, 0 ≤ x v := fun v => by
    simp only [hx]; split_ifs
    · exact (ht v).1
    · exact zero_le_one
  have h1 := F.quad_split hc x
  have h2 : ∑ i, (F.reg / r + F.dev i) = F.reg := by
    rw [← sum_congr rfl fun i _ => F.wt_one i, F.sum_wt_univ, ← F.card_reg]; simp
  obtain ⟨-, h3⟩ := sum_mean_sq hr h2
  have h4 : ∑ i, F.wt x i ^ 2 = F.reg ^ 2 / r + F.devSq := by
    rw [devSq, ← h3]
    refine sum_congr rfl fun i _ => ?_
    rw [← F.wt_one]
    congr 1
    exact sum_congr rfl fun v hv => hx1 v (mem_compl.2 (mem_filter.1 hv).2.1)
  have h5 : F.devSq ≤ r := by
    have : ∀ i, F.dev i ^ 2 ≤ 1 := fun i => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hd i)
    refine (sum_le_sum fun i _ => this i).trans ?_
    simp
  have h6 : dens r * F.reg ^ 2 = F.reg ^ 2 - F.reg ^ 2 / r := by
    have : (r : ℝ) ≠ 0 := by positivity
    unfold dens; field_simp
  have h7 : ∑ v ∈ F.excᶜ, x v = F.reg := by
    rw [sum_congr rfl hx1, ← F.card_reg]; simp
  have h8 : ∑ v ∈ F.excᶜ, x v * ∑ w ∈ F.mlist v, x w = F.missTwo := by
    refine sum_congr rfl fun v hv => ?_
    rw [hx1 v hv, one_mul, sum_congr rfl fun w hw => hx1 w (mem_compl.2 (mem_filter.1 hw).2.1)]
    simp
  have h9 := F.missTwo_le_sq
  have h10 : 0 ≤ ∑ a ∈ F.exc, x a * ∑ b ∈ F.exc, if G.Adj a b then x b else 0 :=
    sum_nonneg fun a _ => mul_nonneg (hx0 a) (sum_nonneg fun b _ => by split_ifs <;> simp [hx0 b])
  have h11 : ∑ a ∈ F.exc, t a * (kdeg G F.c a * (F.reg / r)) - #F.exc * (r + #F.sing)
      ≤ ∑ a ∈ F.exc, x a * F.regSum x a := by
    rw [← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
    refine sum_le_sum fun a ha => ?_
    have h12 : F.regSum x a = F.regSum (fun _ => 1) a := by
      refine sum_congr rfl fun w hw => ?_
      rw [hx1 w hw]
    have h13 := F.le_regSum_one hd a
    have h14 : x a = t a := by simp [hx, ha]
    rw [h12, h14]
    have h15 := mul_le_mul_of_nonneg_left h13 (ht a).1
    have h16 : t a * (r + #F.sing) ≤ 1 * (r + #F.sing) := by
      gcongr; exact (ht a).2
    linarith
  rw [h1, h7, h4, h8, h6]
  linarith

/-- Lower bound for the number of edges of a balanced graph. -/
theorem edge_lower (hc : G.CliqueFree (r + 1)) (hr : 0 < r) (hd : ∀ i, |F.dev i| ≤ 1) :
    dens r * (Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V / r) * costL G F.c - F.slack
      ≤ 2 * (edges G : ℝ) := by
  have h1 := F.quad_trial hc hr hd (fun _ => 1) fun _ => ⟨zero_le_one, le_rfl⟩
  have h2 : (fun v => if v ∈ F.exc then (1 : ℝ) else 1) = fun _ => 1 := by ext; simp
  rw [h2, quad_one] at h1
  have hrR : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk : ∑ a ∈ F.exc, (kdeg G F.c a : ℝ) ≤ #F.exc * r := by
    rw [← nsmul_eq_mul]; exact sum_le_card_nsmul _ _ _ fun a _ => F.kdeg_le a
  have h3 : dens r * (Fintype.card V : ℝ) ^ 2 - 2 * (Fintype.card V / r) * costL G F.c
      - 3 * (#F.exc : ℝ) ^ 2 ≤ dens r * F.reg ^ 2
        + 2 * ∑ a ∈ F.exc, (1 : ℝ) * ((kdeg G F.c a : ℝ) * (F.reg / r)) := by
    rw [F.costL_cast]
    simp only [sum_sub_distrib, one_mul, ← sum_mul, sum_const, nsmul_eq_mul, reg, dens]
    have hf : (0 : ℝ) ≤ #F.exc := Nat.cast_nonneg _
    generalize (#F.exc : ℝ) = f at *
    generalize (Fintype.card V : ℝ) = n at *
    generalize ∑ a ∈ F.exc, (kdeg G F.c a : ℝ) = k at *
    have e : ((r : ℝ) - 1) / r * n ^ 2 - 2 * (n / r) * (f * r - f * 1 - k)
        - (((r : ℝ) - 1) / r * (n - f) ^ 2 + 2 * (k * ((n - f) / r)))
        = (f ^ 2 + 2 * k * f) / r - f ^ 2 := by field_simp; ring
    have h4 : (f ^ 2 + 2 * k * f) / r ≤ 3 * f ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right hk hf, mul_le_mul_of_nonneg_left hrR (sq_nonneg f)]
    nlinarith [sq_nonneg f]
  unfold slack
  linarith

/-- Lower bound for the spectral radius of a balanced graph. -/
theorem spec_lower [Nonempty V] (hc : G.CliqueFree (r + 1)) (hr : 2 ≤ r)
    (hd : ∀ i, |F.dev i| ≤ 1) (hN : (Fintype.card V : ℝ) / 2 ≤ F.reg) :
    dens r * Fintype.card V - costW G F.c / (r * (r - 1)) - 2 * F.slack / Fintype.card V
      ≤ rho G := by
  have hr0 : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  set t : V → ℝ := fun a => min ((kdeg G F.c a : ℝ) / (r - 1)) 1 with ht
  have htk : ∀ a ∈ F.exc, t a = (kdeg G F.c a : ℝ) / (r - 1) := fun a ha => by
    refine min_eq_left ?_
    rw [div_le_one hr1]
    have : ((kdeg G F.c a : ℝ) + 2) ≤ r := by exact_mod_cast F.kdeg_exc ha
    linarith
  have ht01 : ∀ a, 0 ≤ t a ∧ t a ≤ 1 := fun a => ⟨le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have h1 := F.quad_trial hc hr0 hd t ht01
  set x : V → ℝ := fun v => if v ∈ F.exc then t v else 1 with hx
  set J : ℝ := ∑ a ∈ F.exc, t a ^ 2 with hJ
  have hnorm : ∑ v, x v ^ 2 = F.reg + J := by
    rw [← sum_compl_add_sum F.exc, ← F.card_reg]
    congr 1
    · rw [sum_congr rfl (g := fun _ => (1 : ℝ)) fun v hv => by simp [hx, mem_compl.1 hv]]; simp
    · exact sum_congr rfl fun v hv => by simp [hx, hv]
  have hJ0 : 0 ≤ J := sum_nonneg fun _ _ => sq_nonneg _
  have hJf : J ≤ #F.exc := by
    have := sum_le_card_nsmul F.exc (fun a => t a ^ 2) 1 fun a _ =>
      pow_le_one₀ (ht01 a).1 (ht01 a).2
    simpa using this
  have h2 : ∑ a ∈ F.exc, t a * (kdeg G F.c a * (F.reg / r)) = dens r * F.reg * J := by
    rw [hJ, mul_sum]
    refine sum_congr rfl fun a ha => ?_
    rw [htk a ha]; unfold dens; field_simp
  rw [h2] at h1
  have hd1 : dens r ≤ 1 := by unfold dens; rw [div_le_one (by positivity)]; linarith
  have hd0 : 0 ≤ dens r := by unfold dens; positivity
  have h3 : dens r * Fintype.card V - costW G F.c / (r * (r - 1)) = dens r * (F.reg + J) := by
    have hJ' : J = (∑ a ∈ F.exc, (kdeg G F.c a : ℝ) ^ 2) / (r - 1) ^ 2 := by
      rw [hJ, sum_div]; exact sum_congr rfl fun a ha => by rw [htk a ha, div_pow]
    rw [F.costW_cast, sum_sub_distrib, sum_const, nsmul_eq_mul, hJ']
    unfold dens reg; field_simp; ring
  have hpos : 0 < F.reg + J := by linarith
  have hsl : 0 ≤ F.slack := by unfold slack; positivity
  refine le_rho_of_quad G (x := x) ?_ ?_
  · intro h0
    rw [h0] at hnorm
    simp at hnorm; linarith
  · rw [hnorm, h3]
    have h4 : F.slack ≤ 2 * F.slack / Fintype.card V * (F.reg + J) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hn]
      nlinarith
    have h5 : dens r * J ^ 2 ≤ (#F.exc : ℝ) ^ 2 := by
      have h6 : J ^ 2 ≤ (#F.exc : ℝ) ^ 2 := by gcongr
      nlinarith [sq_nonneg J]
    have h7 : 0 ≤ (#F.exc : ℝ) ^ 2 := sq_nonneg _
    have h8 : F.slack = 3 * (#F.exc : ℝ) ^ 2 + r + (#F.sing : ℝ) ^ 2
      + 2 * #F.exc * (r + #F.sing) := rfl
    nlinarith

end Frame

/-- The balanced part sizes. -/
def balanced (r N : ℕ) (i : Fin r) : ℕ := N / r + if i.val < N % r then 1 else 0

lemma sum_balanced (r N : ℕ) (hr : 0 < r) : ∑ i, balanced r N i = N := by
  simp only [balanced, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
    sum_boole]
  have h1 : #(univ.filter fun i : Fin r => i.val < N % r) = N % r := by
    have := Nat.mod_lt N hr
    rw [Fin.card_filter_val_lt]; omega
  rw [h1]; simp [Nat.div_add_mod]

lemma balanced_dev (r N : ℕ) (hr : 0 < r) (i : Fin r) : |(balanced r N i : ℝ) - N / r| ≤ 1 := by
  have h1 : (N : ℝ) = r * (N / r : ℕ) + (N % r : ℕ) := by exact_mod_cast (Nat.div_add_mod N r).symm
  have h2 : ((N % r : ℕ) : ℝ) < r := by exact_mod_cast Nat.mod_lt N hr
  have h3 : (0 : ℝ) ≤ ((N % r : ℕ) : ℝ) := by positivity
  have h4 : (0 : ℝ) < r := by exact_mod_cast hr
  have h5 : (N : ℝ) / r = (N / r : ℕ) + ((N % r : ℕ) : ℝ) / r := by
    rw [h1]; field_simp
  have h6 : ((N % r : ℕ) : ℝ) / r ≤ 1 := by rw [div_le_one h4]; exact h2.le
  have h7 : 0 ≤ ((N % r : ℕ) : ℝ) / r := by positivity
  rw [h5, abs_le, balanced]
  push_cast
  split_ifs <;> constructor <;> linarith

section Enlarge

variable {C : Type*} [Fintype C] {r s : ℕ} {H : SimpleGraph C} (F : Frame r H)

/-- The weights enlarging the clique members so that the parts get the prescribed sizes `q`. -/
noncomputable def fillWeight (q : Fin r → ℕ) (v : C) : ℕ :=
  if v = F.c (F.root v) then q (F.root v) - #(F.part (F.root v)) + 1 else 1

lemma fillWeight_pos (q : Fin r → ℕ) (v : C) : 0 < fillWeight F q v := by
  unfold fillWeight; split_ifs <;> omega

/-- The frame of a blow-up. -/
noncomputable def blowFrame (w : C → ℕ) (hw : ∀ v, 0 < w v) : Frame r (blow H w) where
  c i := ⟨F.c i, ⟨0, hw _⟩⟩
  frame i j hij := F.frame i j hij
  root a := F.root a.1
  root_spec a := F.root_spec a.1

variable {F} {w : C → ℕ} {hw : ∀ v, 0 < w v}

lemma blowFrame_exc (a : Σ c, Fin (w c)) : a ∈ (blowFrame F w hw).exc ↔ a.1 ∈ F.exc := by
  simp only [Frame.exc, mem_filter, mem_univ, true_and]; rfl

lemma blowFrame_kdeg (a : Σ c, Fin (w c)) :
    kdeg (blow H w) (blowFrame F w hw).c a = kdeg H F.c a.1 := by
  simp only [kdeg, blow_adj]; rfl

lemma blowFrame_part (i : Fin r) : #((blowFrame F w hw).part i) = ∑ c ∈ F.part i, w c := by
  refine card_sigma_filter _ _ fun a => ?_
  rw [Frame.mem_part, Frame.mem_part, blowFrame_exc]; rfl

lemma blowFrame_card_exc : #(blowFrame F w hw).exc = ∑ c ∈ F.exc, w c :=
  card_sigma_filter _ _ blowFrame_exc

lemma sum_blowFrame (g : C → ℕ) :
    ∑ a : Σ c, Fin (w c), g a.1 = ∑ c, w c * g c := by
  rw [← univ_sigma_univ, sum_sigma]; simp

lemma sum_exc_fillWeight (q : Fin r → ℕ) : ∑ c ∈ F.exc, fillWeight F q c = #F.exc := by
  rw [sum_congr rfl (g := fun _ => 1) fun v hv => ?_]
  · simp
  · unfold fillWeight
    rw [ite_eq_right]
    intro h; exact F.c_notMem _ (h ▸ hv)

lemma c_mem_part (i : Fin r) : F.c i ∈ F.part i :=
  mem_filter.2 ⟨mem_univ _, F.c_notMem i, F.root_c i⟩

lemma sum_part_fillWeight (q : Fin r → ℕ) (i : Fin r) (hq : #(F.part i) ≤ q i) :
    ∑ c ∈ F.part i, fillWeight F q c = q i := by
  rw [← add_sum_erase _ _ (c_mem_part i), sum_congr rfl (g := fun _ => 1) fun v hv => ?_]
  · have : 0 < #(F.part i) := card_pos.2 ⟨_, c_mem_part i⟩
    simp only [fillWeight, F.root_c, ite_true, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem (c_mem_part i)]
    omega
  · unfold fillWeight
    rw [ite_eq_right]
    obtain ⟨h1, h2⟩ := mem_erase.1 hv
    rw [(mem_filter.1 h2).2.2]; exact h1

lemma sum_parts (F : Frame r H) (w : C → ℕ) :
    ∑ c, w c = ∑ i, ∑ c ∈ F.part i, w c + ∑ c ∈ F.exc, w c := by
  rw [← sum_compl_add_sum F.exc]
  congr 1
  have := F.sum_wt_univ fun v => (w v : ℝ)
  simp only [Frame.wt] at this
  exact_mod_cast this.symm

/-- **Lower bounds from a fixed witness.** -/
theorem witness_bounds (hr : 2 ≤ r) (hH : Admissible r s H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      ∃ G : SimpleGraph V, Admissible r s G ∧
        dens r * (Fintype.card V : ℝ) ^ 2 / 2 - (Fintype.card V / r) * costL H F.c - K ≤ edges G ∧
        dens r * Fintype.card V - costW H F.c / (r * (r - 1)) - K / Fintype.card V ≤ rho G := by
  have hr0 : 0 < r := by omega
  set f := #F.exc with hf
  set m := Fintype.card C with hm
  refine ⟨2 * (3 * (f : ℝ) ^ 2 + r + (m : ℝ) ^ 2 + 2 * f * (r + m)), by positivity,
    2 * f + r * (m + 1) + f + 1, fun V _ hV => ?_⟩
  set n := Fintype.card V with hn
  set N := n - f with hN
  set q := balanced r N with hq
  have hqm : ∀ i, #(F.part i) ≤ q i := by
    intro i
    have h1 : #(F.part i) ≤ m := card_le_univ _
    have h2 : m + 1 ≤ N / r := by
      rw [Nat.le_div_iff_mul_le hr0]
      have : (m + 1) * r = r * (m + 1) := mul_comm _ _
      omega
    have : N / r ≤ q i := by simp [hq, balanced]
    omega
  set w := fillWeight F q with hw
  have hw0 : ∀ v, 0 < w v := fillWeight_pos F q
  have hcard : ∑ c, w c = n := by
    rw [sum_parts F, sum_exc_fillWeight, sum_congr rfl fun i _ => sum_part_fillWeight q i (hqm i),
      hq, sum_balanced r N hr0]
    omega
  set B := blowFrame F w hw0 with hB
  have hexc : #B.exc = f := by rw [hB, blowFrame_card_exc, sum_exc_fillWeight]
  have hpart : ∀ i, #(B.part i) = q i := fun i => by
    rw [hB, blowFrame_part, sum_part_fillWeight q i (hqm i)]
  have hcardB : Fintype.card (Σ c, Fin (w c)) = n := by simp [hcard]
  have hreg : B.reg = N := by
    unfold Frame.reg
    rw [hcardB, hexc, hN, Nat.cast_sub (by omega)]
  have hdev : ∀ i, |B.dev i| ≤ 1 := fun i => by
    unfold Frame.dev; rw [hreg, hpart]; exact balanced_dev r N hr0 i
  have hsing : #B.sing ≤ m := by
    have h1 : B.sing ⊆ (univ.filter fun v => v ≠ F.c (F.root v)).sigma fun _ => univ := by
      intro a ha
      obtain ⟨h2, h3⟩ := B.mem_sing.1 ha
      refine mem_sigma.2 ⟨mem_filter.2 ⟨mem_univ _, fun h => h3 fun b => ?_⟩, mem_univ _⟩
      have h4 : (B.c (B.root a)).1 = a.1 := h.symm
      rw [blow_adj, blow_adj, h4]
    refine (card_le_card h1).trans ?_
    rw [card_sigma_filter _ (univ.filter fun v => v ≠ F.c (F.root v)) (by simp),
      sum_congr rfl (g := fun _ => 1) fun v hv => ?_]
    · rw [sum_const, smul_eq_mul, mul_one]; exact card_le_univ _
    · rw [hw, fillWeight, ite_eq_right (mem_filter.1 hv).2]
  have hadm : Admissible r s (blow H w) := blow_admissible hH hw0
  have hL : costL (blow H w) B.c = costL H F.c := by
    rw [B.costL_eq, F.costL_eq]
    have h1 := sum_blowFrame (w := w) fun v => if v ∈ F.exc then r - 1 - kdeg H F.c v else 0
    have h2 : ∑ a ∈ B.exc, (r - 1 - kdeg (blow H w) B.c a)
        = ∑ a : Σ c, Fin (w c), if a.1 ∈ F.exc then r - 1 - kdeg H F.c a.1 else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun a _ => by rw [hB, blowFrame_kdeg]
      ext a; simp [hB, blowFrame_exc]
    rw [h2, h1]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr (by ext; simp) fun v hv => ?_
    rw [hw, fillWeight, ite_eq_right fun h => F.c_notMem _ (h ▸ hv), one_mul]
  have hW : costW (blow H w) B.c = costW H F.c := by
    rw [B.costW_eq, F.costW_eq]
    have h1 := sum_blowFrame (w := w) fun v => if v ∈ F.exc then (r - 1) ^ 2 - kdeg H F.c v ^ 2 else 0
    have h2 : ∑ a ∈ B.exc, ((r - 1) ^ 2 - kdeg (blow H w) B.c a ^ 2)
        = ∑ a : Σ c, Fin (w c), if a.1 ∈ F.exc then (r - 1) ^ 2 - kdeg H F.c a.1 ^ 2 else 0 := by
      rw [← sum_filter]
      refine sum_congr ?_ fun a _ => by rw [hB, blowFrame_kdeg]
      ext a; simp [hB, blowFrame_exc]
    rw [h2, h1]
    simp only [mul_ite, mul_zero]
    rw [← sum_filter]
    refine sum_congr (by ext; simp) fun v hv => ?_
    rw [hw, fillWeight, ite_eq_right fun h => F.c_notMem _ (h ▸ hv), one_mul]
  have hslack : B.slack ≤ 3 * (f : ℝ) ^ 2 + r + (m : ℝ) ^ 2 + 2 * f * (r + m) := by
    have : (#B.sing : ℝ) ≤ m := by exact_mod_cast hsing
    unfold Frame.slack; rw [hexc]; gcongr
  have hslack0 : 0 ≤ B.slack := by unfold Frame.slack; positivity
  have e1 := B.edge_lower hadm.1 hr0 hdev
  have hne : Nonempty (Σ c, Fin (w c)) := ⟨B.c ⟨0, hr0⟩⟩
  have hnR : (2 * f : ℝ) ≤ n := by exact_mod_cast (show 2 * f ≤ n by omega)
  have e2 := B.spec_lower hadm.1 hr hdev (by
    rw [hreg, hcardB, hN, Nat.cast_sub (by omega)]; linarith)
  rw [hL, hcardB] at e1
  rw [hW, hcardB] at e2
  obtain ⟨e⟩ : Nonempty ((Σ c, Fin (w c)) ≃ V) := Fintype.card_eq.1 (by rw [hcardB])
  let I : blow H w ≃g (blow H w).map e.toEmbedding := SimpleGraph.Iso.map e _
  refine ⟨(blow H w).map e.toEmbedding, hadm.of_iso I, ?_, ?_⟩
  · rw [← edges_eq_of_iso I]; linarith
  · rw [← rho_eq_of_iso I]
    refine le_trans ?_ e2
    have : 2 * B.slack / (n : ℝ)
        ≤ 2 * (3 * (f : ℝ) ^ 2 + r + (m : ℝ) ^ 2 + 2 * f * (r + m)) / n := by gcongr
    linarith

end Enlarge

end ChromaticTuranSecondLayer
