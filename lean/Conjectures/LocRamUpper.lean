import Conjectures.LocRamCost
import Conjectures.LocRamGlobal

/-!
# Locally Ramsey graphs from four-way merging

Write `T = ⌈log₂ n⌉` and `L = log₂ T`. There are graphs on `n` vertices in which
every `m` vertices contain a clique and an independent set of order `T`, with
`log₂ m ≤ (65/24 + o(1)) L²`. For all larger `m` the least possible order of the
largest homogeneous set is `Θ(T² / log₂ m)`.
-/

namespace LocRam

open Finset Filter Topology

theorem eventually_exp (a K : ℝ) (ha : 0 < a) : ∀ᶠ L : ℝ in atTop, K*L ≤ 2^(a*L) := by
  have hz : 0 < Real.log 2*a := mul_pos (Real.log_pos one_lt_two) ha
  filter_upwards [eventually_ge_atTop (2*K/(Real.log 2*a)^2), eventually_ge_atTop 0] with L h1 L0
  rw [div_le_iff₀ (by positivity)] at h1
  rw [Real.rpow_def_of_pos two_pos]
  have h2 := Real.quadratic_le_exp_of_nonneg (show 0 ≤ Real.log 2*a*L by positivity)
  rw [show Real.log 2*(a*L) = Real.log 2*a*L by ring]
  have h3 := mul_le_mul_of_nonneg_left h1 L0
  have h4 : 0 ≤ Real.log 2*a*L := by positivity
  nlinarith

theorem del_pos {e : ℝ} (e0 : 0 < e) : 0 < del e := by
  have : (2:ℝ)^(2-e/2) < 2^((2:ℕ):ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast; linarith)
  rw [Real.rpow_natCast] at this
  unfold del; linarith

theorem eventually_large {e : ℝ} (e0 : 0 < e) (e1 : e ≤ 1/10) : ∀ᶠ L : ℝ in atTop, Large e L := by
  have hd := del_pos e0
  let κ : ℝ := 2^(-(2-e))-2^(-(2-e/2))
  have hκ : 0 < κ := sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith))
  filter_upwards [eventually_ge_atTop 100, eventually_ge_atTop (100/e),
    eventually_exp (e/2) 1000 (by positivity), eventually_exp (2*e) (100/del e) (by positivity),
    eventually_exp (2*e) (1/κ) (by positivity)] with L h1 h2 h3 h4 h5
  refine ⟨e0, e1, h1, ?_, h3, ?_, ?_⟩
  · rwa [div_le_iff₀' e0] at h2
  · calc 100*L = del e*(100/del e*L) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hd.le
  · calc (1:ℝ) ≤ L := by linarith
      _ = 1/κ*L*κ := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right h5 hκ.le

/-- The graph of a colouring of the leaves, on a set of leaves. -/
def graph {T n : ℕ} (x : Coin T → Bool) (f : Fin n ↪ Leaf T) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ col (T+1) x (f a) (f b) = true
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [col_symm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem mono_clique {T n : ℕ} {x : Coin T → Bool} {f : Fin n ↪ Leaf T} {K : Finset (Fin n)} :
    Mono (T+1) x true (K.map f) ↔ (graph x f).IsClique K := by
  constructor
  · exact fun h u hu v hv huv => ⟨huv, h _ (mem_map_of_mem f hu) _ (mem_map_of_mem f hv)
      fun h => huv (f.injective h)⟩
  · intro h u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    exact (h ha hb fun h => huv (by rw [h])).2

theorem mono_indep {T n : ℕ} {x : Coin T → Bool} {f : Fin n ↪ Leaf T} {K : Finset (Fin n)} :
    Mono (T+1) x false (K.map f) ↔ (graph x f).IsIndepSet K := by
  constructor
  · intro h u hu v hv huv hadj
    have h1 := h _ (mem_map_of_mem f hu) _ (mem_map_of_mem f hv) fun h => huv (f.injective h)
    rw [hadj.2] at h1; exact Bool.noConfusion h1
  · intro h u hu v hv huv
    obtain ⟨a, ha, rfl⟩ := mem_map.mp hu
    obtain ⟨b, hb, rfl⟩ := mem_map.mp hv
    have hab : a ≠ b := fun h => huv (by rw [h])
    exact Bool.eq_false_of_not_eq_true fun h1 => h ha hb hab ⟨hab, h1⟩

/-- The construction at one value of `T`. -/
theorem exists_graph {e L w : ℝ} {T n : ℕ} (hl : Large e L) (hT : (T:ℝ) = 2^L) (T1 : 128 ≤ T)
    (hn : n ≤ 2^T) (w0 : 0 ≤ w) (w1 : w ≤ 1/2) (t : ℕ) :
    ∃ G : SimpleGraph (Fin n),
      (∀ m : ℕ, 0 < m → (65/24+70*e)*L^2+4*(lam w*T) ≤ Real.logb 2 m → LocallyRamsey G m T) ∧
      (0 < t → (1-w)^(t-1) ≤ (1/16:ℝ)^T → G.cliqueNum < t ∧ G.indepNum < t) := by
  obtain ⟨x, hx⟩ := exists_outcome hl.e0 hl.e1 hl.hL hl.heL hT T1 w0 w1 t
  obtain ⟨f⟩ : Nonempty (Fin n ↪ Leaf T) :=
    Function.Embedding.nonempty_of_card_le (by simpa [Leaf] using hn)
  refine ⟨graph x f, fun m m0 hm S hS => ?_, fun t0 ht => ?_⟩
  · have key (c : Bool) : ∃ K ⊆ S, #K = T ∧ Mono (T+1) x c (K.map f) := by
      obtain ⟨M, -, hM, hg⟩ := cost (c := c) hl hT w0 w1 hx
      have hMm : M ≤ m := by
        have h1 := (Real.le_logb_iff_rpow_le one_lt_two (by exact_mod_cast m0)).mp hm
        exact_mod_cast hM.trans h1
      obtain ⟨A, hA, hAc, hAm⟩ := hg (S.map f) (by rw [card_map]; exact hMm.trans hS)
      obtain ⟨K, hK, rfl⟩ := subset_map_iff.mp hA
      exact ⟨K, hK, by rwa [card_map] at hAc, hAm⟩
    obtain ⟨K, hK, hKc, hKm⟩ := key true
    obtain ⟨I, hI, hIc, hIm⟩ := key false
    exact ⟨⟨K, hK, mono_clique.mp hKm, hKc⟩, I, hI, mono_indep.mp hIm, hIc⟩
  · have hm := hx.mono t0 ht
    have key (c : Bool) (K : Finset (Fin n)) (hK : Mono (T+1) x c (K.map f)) : #K < t := by
      by_contra! hl
      obtain ⟨K', hK', hc⟩ := exists_subset_card_eq hl
      exact hm c (K'.map f) (by rw [card_map, hc]) (hK.subset (map_subset_map.mpr hK'))
    constructor
    · obtain ⟨K, hK⟩ := (graph x f).exists_isNClique_cliqueNum
      rw [← hK.card_eq]; exact key true K (mono_clique.mpr hK.isClique)
    · obtain ⟨K, hK⟩ := (graph x f).exists_isNIndepSet_indepNum
      rw [← hK.card_eq]; exact key false K (mono_indep.mpr hK.isIndepSet)

/-- `⌈log₂ n⌉`. -/
abbrev tt (n : ℕ) : ℕ := Nat.clog 2 n

/-- `log₂ ⌈log₂ n⌉`. -/
noncomputable abbrev ll (n : ℕ) : ℝ := Real.logb 2 (tt n)

theorem tendsto_tt : Tendsto tt atTop atTop :=
  tendsto_atTop.mpr fun T => eventually_atTop.mpr ⟨2^T, fun n hn => by
    rw [← Nat.clog_pow 2 T one_lt_two]; exact Nat.clog_mono_right 2 hn⟩

theorem tendsto_ll : Tendsto ll atTop atTop :=
  (Real.tendsto_logb_atTop one_lt_two).comp (tendsto_natCast_atTop_atTop.comp tendsto_tt)

/-- **Theorem 1.** For every `ε > 0` and all large `n`, some graph on `n` vertices has a clique
and an independent set of order `T = ⌈log₂ n⌉` in every set of `m` vertices, where
`log₂ m ≤ (65/24 + ε) (log₂ T)²`. -/
theorem exists_locallyRamsey {ε : ℝ} (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop,
    ∃ (G : SimpleGraph (Fin n)) (m : ℕ), 0 < m ∧
      Real.logb 2 m ≤ (65/24+ε)*Real.logb 2 (Nat.clog 2 n)^2 ∧
      LocallyRamsey G m (Nat.clog 2 n) := by
  let e : ℝ := min (1/10) (ε/140)
  have e0 : 0 < e := lt_min (by norm_num) (by positivity)
  have e2 : 70*e ≤ ε/2 := by have := min_le_right (1/10) (ε/140); linarith
  filter_upwards [tendsto_ll.eventually (eventually_large e0 (min_le_left _ _)),
    tendsto_tt.eventually_ge_atTop 128, tendsto_ll.eventually_ge_atTop (2/ε)] with n hl T1 h1
  have T0 : (0:ℝ) < tt n := by exact_mod_cast (show 0 < tt n by omega)
  have hT : (tt n:ℝ) = 2^ll n := (Real.rpow_logb two_pos (by norm_num) T0).symm
  obtain ⟨G, hG, -⟩ := exists_graph hl hT T1 (Nat.le_pow_clog one_lt_two n) le_rfl (by norm_num) 0
  have hL := hl.hL
  have y0 : 0 ≤ (65/24+70*e)*ll n^2 := by positivity
  obtain ⟨m1, m2⟩ := ceil_bounds y0
  set m := ⌈(2:ℝ)^((65/24+70*e)*ll n^2)⌉₊
  have m0 : (0:ℝ) < m := (e_pos _).trans_le m1
  refine ⟨G, m, by exact_mod_cast m0, ?_, hG m (by exact_mod_cast m0) ?_⟩
  · refine ((Real.logb_le_iff_le_rpow one_lt_two m0).mpr m2).trans ?_
    rw [div_le_iff₀' hε] at h1
    change _ ≤ (65/24+ε)*ll n^2
    nlinarith
  · rw [Real.le_logb_iff_rpow_le one_lt_two m0]
    refine le_trans (le_of_eq ?_) m1
    rw [show lam 0 = 0 by simp [lam]]; congr 1; ring

/-- **Theorem 2.** Fix `ε > 0`. Uniformly for `2 ^ ((65/24 + ε) (log₂ T)²) ≤ m ≤ n`, some graph
on `n` vertices with a clique and an independent set of order `T = ⌈log₂ n⌉` in every `m` vertices
has clique number and independence number `O(T² / log₂ m)`, and every such graph has both
numbers `Ω(T² / log₂ m)`. -/
theorem homogeneous_order {ε : ℝ} (hε : 0 < ε) : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ,
      (2:ℝ)^((65/24+ε)*Real.logb 2 (Nat.clog 2 n)^2) ≤ m → m ≤ n →
      (∃ G : SimpleGraph (Fin n), LocallyRamsey G m (Nat.clog 2 n) ∧
        G.cliqueNum ≤ C*(Nat.clog 2 n:ℝ)^2/Real.logb 2 m ∧
        G.indepNum ≤ C*(Nat.clog 2 n:ℝ)^2/Real.logb 2 m) ∧
      ∀ G : SimpleGraph (Fin n), LocallyRamsey G m (Nat.clog 2 n) →
        c*(Nat.clog 2 n:ℝ)^2/Real.logb 2 m ≤ G.cliqueNum ∧
        c*(Nat.clog 2 n:ℝ)^2/Real.logb 2 m ≤ G.indepNum := by
  let e : ℝ := min (1/10) (ε/140)
  have e0 : 0 < e := lt_min (by norm_num) (by positivity)
  have e2 : 70*e ≤ ε/2 := by have := min_le_right (1/10) (ε/140); linarith
  let η : ℝ := ε/(8*(65/24+ε))
  have η0 : 0 < η := by positivity
  have η1 : η ≤ 1/8 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  have hη : η*(8*(65/24+ε)) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨1/64, 4/η+1, by norm_num, by positivity, ?_⟩
  filter_upwards [tendsto_ll.eventually (eventually_large e0 (min_le_left _ _)),
    tendsto_tt.eventually_ge_atTop 128, eventually_ge_atTop 2] with n hl T1 n2 m hm hmn
  have T0 : (0:ℝ) < tt n := by exact_mod_cast (show 0 < tt n by omega)
  have hT : (tt n:ℝ) = 2^ll n := (Real.rpow_logb two_pos (by norm_num) T0).symm
  have hL := hl.hL
  have m0 : (0:ℝ) < m := (e_pos _).trans_le hm
  have x1 : (65/24+ε)*ll n^2 ≤ Real.logb 2 m := (Real.le_logb_iff_rpow_le one_lt_two m0).mpr hm
  have x2 : Real.logb 2 m ≤ tt n := by
    rw [Real.logb_le_iff_le_rpow one_lt_two m0, Real.rpow_natCast]
    exact_mod_cast hmn.trans (Nat.le_pow_clog one_lt_two n)
  have x3 : 1 < Real.logb 2 m := lt_of_lt_of_le (by nlinarith) x1
  have m2 : 2 ≤ m := by
    by_contra! h
    have : (m:ℝ) ≤ 1 := by exact_mod_cast (show m ≤ 1 by omega)
    have := Real.logb_nonpos one_lt_two m0.le this
    linarith
  constructor
  swap
  · intro G hG
    have hn2 : 2^(tt n-1) ≤ n := (Nat.pow_pred_clog_lt_self one_lt_two (by omega)).le
    have e3 : 1/64*(tt n:ℝ)^2/Real.logb 2 m = (tt n:ℝ)^2/(64*Real.logb 2 m) := by
      field_simp
    constructor
    · rw [← SimpleGraph.indepNum_compl]
      exact e3.le.trans (indep_lower Gᶜ hG.compl (by omega) hn2 m2 hmn)
    · exact e3.le.trans (indep_lower G hG (by omega) hn2 m2 hmn)
  -- the noise is as strong as the size `m` allows
  set y := Real.logb 2 m
  let lm : ℝ := η*y/tt n
  have lm0 : 0 < lm := by positivity
  have lm1 : lm ≤ 1/8 := by
    rw [div_le_iff₀ T0]
    exact mul_le_mul η1 x2 (by linarith) (by norm_num)
  have lT : lm*tt n = η*y := div_mul_cancel₀ _ T0.ne'
  let w : ℝ := 1-2^(-lm)
  have w0 : 0 ≤ w := sub_nonneg.mpr (Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by linarith))
  have w1 : w ≤ 1/2 := by
    have : (2:ℝ)^(-1:ℝ) ≤ 2^(-lm) := e_le (by linarith)
    rw [Real.rpow_neg_one] at this
    simp only [w]; linarith
  have hw : lam w = lm := by
    simp only [lam, w, sub_sub_cancel]; rw [Real.logb_rpow two_pos (by norm_num), neg_neg]
  let t := ⌈4*tt n/lm⌉₊+1
  obtain ⟨G, hG, ht⟩ := exists_graph hl hT T1 (Nat.le_pow_clog one_lt_two n) w0 w1 t
  have ht' := ht (Nat.succ_pos _) (by
    rw [lam_pow w1, hw]
    have h1 : 4*(tt n:ℝ) ≤ lm*(t-1 : ℕ) := by
      have := Nat.le_ceil (4*(tt n:ℝ)/lm)
      rwa [div_le_iff₀' lm0] at this
    calc (2:ℝ)^(-(lm*(t-1 : ℕ))) ≤ 2^(-(4:ℕ)*(tt n:ℝ)) := e_le (by push_cast; linarith)
      _ = _ := by
        rw [← e_pow, Real.rpow_neg two_pos.le, Real.rpow_natCast]; norm_num)
  have ht2 : ((t-1 : ℕ):ℝ) ≤ (4/η+1)*(tt n:ℝ)^2/y := by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ 4*(tt n:ℝ)/lm by positivity)).le
    have h2 : 4*(tt n:ℝ)/lm = 4/η*(tt n:ℝ)^2/y := by simp only [lm]; field_simp
    have h3 : 1 ≤ (tt n:ℝ)^2/y := by
      rw [one_le_div (by linarith)]
      have : (1:ℝ) ≤ tt n := by linarith
      nlinarith
    calc ((t-1 : ℕ):ℝ) ≤ 4*(tt n:ℝ)/lm+1 := h1
      _ ≤ 4/η*(tt n:ℝ)^2/y+(tt n:ℝ)^2/y := by rw [h2]; linarith
      _ = _ := by ring
  refine ⟨G, hG m (by omega) ?_, ?_, ?_⟩
  · rw [hw, lT]
    have h1 : ll n^2*(8*(65/24+ε)) ≤ 8*y := by linarith
    have h2 : (65/24+70*e)*ll n^2 ≤ (65/24+ε/2)*ll n^2 := by gcongr
    have h3 : (65/24+ε)*(4*(η*y)) = ε/2*y := by linear_combination (y/2)*hη
    have h4 : (65/24+ε)*((65/24+ε/2)*ll n^2+4*(η*y)) ≤ (65/24+ε)*y := by
      have := mul_le_mul_of_nonneg_left x1 (show 0 ≤ 65/24+ε/2 by positivity)
      linarith
    exact (add_le_add_left h2 _).trans (le_of_mul_le_mul_left h4 (by positivity))
  · refine le_trans ?_ ht2
    exact_mod_cast Nat.le_sub_one_of_lt ht'.1
  · refine le_trans ?_ ht2
    exact_mod_cast Nat.le_sub_one_of_lt ht'.2

end LocRam
