/-
The upper bound for link systems: the final embedding step of Theorem 1.
-/
import Conjectures.GtzExpansionMatching.Final

namespace GtzExpansionMatching

open Finset
open Filter (atTop eventually_ge_atTop Tendsto)
open scoped Topology

variable {r k : ℕ}
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- All the smallness conditions on `τ` hold for some positive `τ`. -/
lemma exists_tau {q d : ℕ} {β α c θ ε1 ρ e0 eM : ℝ} (hβ : 0 < β) (hε1 : 0 < ε1) (hc : 0 < c)
    (hθ : 0 < θ) (hq : 0 < q) (hρ : 0 < ρ)
    (he0 : degF q d e0 0 < β + α) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ β * ε1 / ρ ∧ τ ≤ 1 ∧ τ ≤ c ^ 2 / (64 * (q : ℝ) ^ 4)
      ∧ τ ≤ θ / (40 * (q : ℝ) ^ 2)
      ∧ degF q d eM τ - eM * d.factorial / (q : ℝ) ^ d
          ≤ θ * d.factorial / (6 * (q : ℝ) ^ d)
      ∧ degF q d e0 τ ≤ β + α := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hfac : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  have small : ∀ a : ℝ, 0 < a → ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ≤ a := fun a ha =>
    nhdsWithin_le_nhds (Iic_mem_nhds ha)
  have h5 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), degF q d eM τ - eM * d.factorial / (q : ℝ) ^ d
      ≤ θ * d.factorial / (6 * (q : ℝ) ^ d) := by
    have h := ((continuous_degF q d eM).sub continuous_const
      (g := fun _ => eM * d.factorial / (q : ℝ) ^ d)).tendsto 0
    rw [Pi.sub_apply, degF_zero, sub_self] at h
    exact nhdsWithin_le_nhds (h (Iic_mem_nhds (by positivity)))
  have h6 : ∀ᶠ τ in 𝓝[>] (0 : ℝ), degF q d e0 τ ≤ β + α :=
    nhdsWithin_le_nhds (((continuous_degF q d e0).tendsto 0) (Iic_mem_nhds he0))
  have hpos : ∀ᶠ τ in 𝓝[>] (0 : ℝ), 0 < τ := self_mem_nhdsWithin
  obtain ⟨τ, h0, h1, h2, h3, h4, h5, h6⟩ := (hpos.and ((small (β * ε1 / ρ) (by positivity)).and
    ((small 1 one_pos).and ((small (c ^ 2 / (64 * (q : ℝ) ^ 4)) (by positivity)).and
    ((small (θ / (40 * (q : ℝ) ^ 2)) (by positivity)).and (h5.and h6)))))).exists
  exact ⟨τ, h0, h1, h2, h3, h4, h5, h6⟩

set_option maxHeartbeats 1000000 in
-- the final counting and embedding argument
open scoped Classical in
/-- **The upper bound for link systems**: a sufficiently dense system of `s` links with large
weighted degrees contains the expansion. -/
theorem link_upper (hr : 3 ≤ r) (hk : r < k) {U : Finset V} (hU : G.IsIndepSet U)
    (hUne : U.Nonempty) (col : V → Fin (k - 1)) (hcol : ProperOff G U col) {i1 i2 : Fin (k - 1)}
    (hi : i1 ≠ i2) (hμ1 : 1 ≤ between G U col i1 i2) :
    ∃ s0 : ℕ, ∀ s ≥ s0, ∀ γ > (0 : ℝ), ∀ᶠ N : ℕ in atTop, ∀ (W : Type) [Fintype W]
      [DecidableEq W], Fintype.card W = N → ∀ L : Fin s → Finset (Finset W),
      (∀ a, ∀ e ∈ L a, e.card = r - 1) → ¬HasExpansion G r (hyper L) →
      ((between G U col i1 i2 : ℝ) - 1 + (s - between G U col i1 i2 + 1) * bet r k + γ)
          * N.choose (r - 1) ≤ ∑ e ∈ univ.powersetCard (r - 1), (dg L e : ℝ) →
      (∀ v, (s : ℝ) * bet r k * (N - 1).choose (r - 2) ≤ (wd r L v : ℝ)) → False := by
  have hβ := bet_pos hr hk
  have hβ1 := bet_le_one hr hk
  have hβq := bet_eq hr hk
  set β := bet r k with hβd
  set μ := between G U col i1 i2 with hμd
  obtain ⟨q, hq⟩ : ∃ q, q = k - 2 := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = r - 2 := ⟨_, rfl⟩
  rw [← hq, ← hd] at hβq
  have hd1 : 1 ≤ d := by omega
  have hdq : d ≤ q - 1 := by omega
  have hq1 : 1 ≤ q := by omega
  have hq2 : r - 1 ≤ q := by omega
  have hkq : k - 1 = q + 1 := by omega
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq1
  have hq1R : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have hfacd : (0 : ℝ) < d.factorial := by exact_mod_cast d.factorial_pos
  set u := U.card with hu
  have hu1 : 1 ≤ u := hUne.card_pos
  set ν := Fintype.card V with hν
  have huν : u ≤ ν := card_le_univ U
  have hν1 : 1 ≤ ν := hu1.trans huν
  have hνR : (0 : ℝ) < ν := by exact_mod_cast hν1
  set K := ν + G.edgeFinset.card + μ with hK
  have hKV : Fintype.card V + G.edgeFinset.card ≤ K := by rw [hK, hν]; omega
  set θ : ℝ := 1 / (8 * (q + 1) * ν) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ8 : θ ≤ 1 / 8 := by
    rw [hθ]
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have h1 : (1 : ℝ) ≤ (q + 1) * ν := by
      have : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
      nlinarith only [this, hq1R]
    linarith only [h1]
  set α : ℝ := β / (100 * ν) with hα
  have hα0 : 0 < α := by positivity
  set ch : ℝ := ((q - 1).choose (d - 1) : ℝ) with hch
  have hch0 : 0 < ch := by
    have : 0 < (q - 1).choose (d - 1) := Nat.choose_pos (by omega)
    rw [hch]; exact_mod_cast this
  set c3 : ℝ := min (θ / (3 * ch)) (min (α / 4) (1 / 2)) with hc3d
  have hc30 : 0 < c3 := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc32 : c3 ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hc31 : c3 ≤ 1 := hc32.trans (by norm_num)
  have hc3α : c3 ≤ α / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hc3θ : c3 * ch ≤ θ / 3 := by
    have h1 : c3 ≤ θ / (3 * ch) := min_le_left _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith only [h1]
  set c := cuniv ν q c3 with hc
  have hc0 : 0 < c := cuniv_pos hc30 hc31
  set ε1 : ℝ := β * c / (12 * u * q) with hε1
  have huR : (0 : ℝ) < u := by exact_mod_cast hu1
  have hε10 : 0 < ε1 := by positivity
  set e0 : ℝ := (q - 1).choose d + c3 * ch with he0d
  have he0 : degF q d e0 0 < β + α := by
    rw [degF_zero]
    have h1 := choose_mul_factorial_le_pow hd1 hdq
    have h2 : e0 * d.factorial / (q : ℝ) ^ d ≤ β + c3 := by
      rw [div_le_iff₀ (by positivity), he0d, hβq]
      have h3 := mul_le_mul_of_nonneg_left h1 hc30.le
      rw [← hch] at h3
      have e : ((q - 1).choose d * d.factorial / (q : ℝ) ^ d + c3) * (q : ℝ) ^ d
          = (q - 1).choose d * d.factorial + c3 * (q : ℝ) ^ d := by
        field_simp
      linarith only [h3, e]
    linarith only [h2, hc3α, hα0]
  obtain ⟨τ, hτ0, hτε, hτ1, hτc, hτθ, hτκ, hτF⟩ :=
    exists_tau (q := q) (d := d) (β := β) (α := α) (c := c) (θ := θ) (ε1 := ε1)
      (ρ := 300 * (r - 1).factorial) (e0 := e0) (eM := q.choose d) hβ hε10 hc0 hθ0 hq1
      (by have := (r - 1).factorial_pos; positivity) he0
  have hτ2q : τ ≤ 1 / (2 * q) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hτθ
    have h1 : (q : ℝ) ≤ (q : ℝ) ^ 2 := le_self_pow₀ hq1R two_ne_zero
    have h2 := mul_le_mul_of_nonneg_left h1 hτ0.le
    have h3 := mul_nonneg hτ0.le (sq_nonneg (q : ℝ))
    linarith only [hτθ, hθ8, h2, h3]
  obtain ⟨s1, h5⟩ := lemma5 (G := G) hr hk hU hUne col hcol (K := K) hKV hτ0 hτ1 hε10 hτε
  refine ⟨s1 + ⌈2 * (u : ℝ) / β⌉₊ + ⌈40 * (ν : ℝ) * K / β⌉₊
    + ⌈6 * (q : ℝ) ^ d * K / (θ * d.factorial)⌉₊ + 4 * (μ + u) + 1, fun s hs γ hγ => ?_⟩
  have ceil_le : ∀ x : ℝ, ⌈x⌉₊ ≤ s → x ≤ s := fun x h =>
    (Nat.le_ceil x).trans (by exact_mod_cast h)
  have hsu : 2 * (u : ℝ) ≤ β * s := by
    have h1 := ceil_le (2 * (u : ℝ) / β) (by omega)
    rw [div_le_iff₀ hβ] at h1
    linarith only [h1]
  have hsK : 40 * (ν : ℝ) * K ≤ β * s := by
    have h1 := ceil_le (40 * (ν : ℝ) * K / β) (by omega)
    rw [div_le_iff₀ hβ] at h1
    linarith only [h1]
  have hsK6 : 6 * (K : ℝ) ≤ β * s := by
    have h1 : (6 : ℝ) ≤ 40 * ν := by
      have : (1 : ℝ) ≤ ν := by exact_mod_cast hν1
      linarith only [this]
    exact (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg K)).trans hsK
  have hsθ : 6 * (q : ℝ) ^ d * K ≤ θ * d.factorial * s := by
    have h1 := ceil_le (6 * (q : ℝ) ^ d * K / (θ * d.factorial)) (by omega)
    rw [div_le_iff₀ (by positivity)] at h1
    linarith only [h1]
  have hs1 : 1 ≤ s := by omega
  have hsμ : 4 * (μ + u) ≤ s := by omega
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs1
  have hμR : (1 : ℝ) ≤ μ := by exact_mod_cast hμ1
  have hμs : (μ : ℝ) ≤ s := by exact_mod_cast (show μ ≤ s by omega)
  -- the constants of the last counting step
  have hcμ : (0 : ℝ) < s.choose μ := by exact_mod_cast Nat.choose_pos (show μ ≤ s by omega)
  have hfac1 : (0 : ℝ) < (r - 1).factorial := by exact_mod_cast (r - 1).factorial_pos
  set c0 : ℝ := γ / (4 * s) / (q * s.choose μ) / (2 * (r - 1).factorial * 2 ^ (r - 1)) with hc0d
  have hc00 : 0 < c0 := by positivity
  obtain ⟨N0, herd⟩ := erdos_box ν 2 (c0 / 2) (half_pos hc00)
  have hγ' : 0 < γ / (12 * s) := by positivity
  set η : ℝ := min (γ / (12 * s) / (β + γ / (12 * s))) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
  obtain ⟨N1, hN1⟩ := Filter.eventually_atTop.1 (eventually_le_choose (r - 1) hη0)
  have h6 := lemma6 (G := G) hr hk hU hUne col hcol (K := K) hKV hτ0 hc30 hc31
    (by rw [← hq]; exact hτ2q) (by rw [← hq, ← hν, ← hc]; exact hτc) hsu hsK6
    (ε := min τ (γ / (4 * s * (r - 1).factorial))) (lt_min hτ0 (by positivity))
  rw [← hq, ← hν, ← hc, ← hε1] at h6
  have h7 := lemma7 (G := G) (s := s) hr hk (K := K) (M := vexp G r) (ν := ν) (q := q) hq hν1
    (τ := τ) (c3 := c3) (θ := θ) hτ0 hτ1 hθ0 hθ8 hτθ hc32 (by rw [← hd]; exact hc3θ)
    (by rw [← hd]; exact hτκ) (by rw [← hd]; exact hτF) (by rw [← hd]; exact hsθ) hsK
  filter_upwards [h5 s (by omega), h6, h7, eventually_ge_atTop (2 * N1), eventually_ge_atTop N0,
    eventually_ge_atTop (4 * q * ν), eventually_ge_atTop 2,
    eventually_le_choose (r - 1) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_le_pow (2 * (μ * ((r - 3 : ℕ) * vexp G r)) / c0) (r - 2),
    eventually_le_choose_pred (r - 2) (show (0 : ℝ) < 1 / 2 by norm_num),
    eventually_mul_le_pow (8 * (r - 2).factorial * ((r - 2 : ℕ) * vexp G r + 1) / β) (r - 3)]
    with N g5 g6 g7 hNN1 hNN0 hNq hN2 hch2 herr hch3 herr3
  intro W _ _ hW L hunif hfree htot hdeg
  have hNR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hclean : Clean G r k L := by
    refine ⟨hunif, hfree, ?_, fun v => by rw [hW]; exact hdeg v⟩
    rw [hW]
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)) htot
    have h1 := mul_nonneg (show 0 ≤ (μ : ℝ) - 1 by linarith only [hμR]) (sub_nonneg.2 hβ1)
    rw [← hβd]
    linarith only [h1, hγ]
  have g5' := g5 W hW L hclean
  rw [← hq] at g5'
  obtain ⟨f, hbal, hsd, -, hbad⟩ := g5'
  have hBZf := (g6 W hW L hclean f hbal hsd hbad).2.2
  set M := vexp G r with hM
  set H := Γ r L M K with hH
  set BZ := Bset r L M K τ ∪ Zset r L M K τ c3 f with hBZd
  obtain ⟨g, hg⟩ := g7 W hW L hclean hs1 f hbal hsd
    (hBZf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNR.le))
  rw [← hBZd] at hg
  set C := univ \ BZ with hC
  set N' := C.card with hN'
  have hN'N : N' ≤ N := hW ▸ card_le_univ C
  have hBZτ : (BZ.card : ℝ) ≤ τ * N :=
    hBZf.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hNR.le)
  have hNN' : (N : ℝ) / 2 ≤ N' := by
    obtain ⟨j⟩ : Nonempty (Fin q) := ⟨⟨0, hq1⟩⟩
    have h1 : BZ.card + N' = N := by
      rw [hN', hC, add_comm, card_sdiff_add_card_eq_card (subset_univ _), card_univ, hW]
    have h2 : (BZ.card : ℝ) + N' = N := by exact_mod_cast h1
    have h3 : τ ≤ 1 / 2 := hτ2q.trans (by
      refine one_div_le_one_div_of_le two_pos ?_
      linarith only [hq1R])
    have h4 := mul_le_mul_of_nonneg_right h3 hNR.le
    linarith only [h2, h4, hBZτ]
  set C' : ℝ := (N'.choose (r - 1) : ℝ) with hC'
  set T := C.powersetCard (r - 1) with hT
  have hTc : (T.card : ℝ) = C' := by rw [hT, card_powersetCard]
  have hN'0 : (0 : ℝ) < N' := lt_of_lt_of_le (by positivity) hNN'
  have hC'l : (N' : ℝ) ^ (r - 1) ≤ 2 * (r - 1).factorial * C' := by
    have h1 := hN1 N' (by
      have h2 : (2 * N1 : ℝ) ≤ N := by exact_mod_cast hNN1
      have h3 : (N1 : ℝ) ≤ N' := by linarith only [h2, hNN']
      exact_mod_cast h3)
    have h4 : η ≤ 1 / 2 := min_le_right _ _
    rw [div_le_iff₀ hfac1] at h1
    have h6 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ (N' : ℝ) ^ (r - 1) by positivity)
    linarith only [h1, h6]
  have hC'0 : 0 < C' := by
    have : (0 : ℝ) < (N' : ℝ) ^ (r - 1) := by positivity
    exact pos_of_mul_pos_right (this.trans_le hC'l) (by positivity)
  have hCN : C' ≤ (N.choose (r - 1) : ℝ) := by
    rw [hC']; exact_mod_cast Nat.choose_le_choose _ hN'N
  have hdle : ∀ e, dg L e ≤ s := fun e => by
    simpa [dg] using card_filter_le (univ : Finset (Fin s)) fun a => e ∈ L a
  -- the weight carried by the cleaned vertex set
  have hsumT : ((μ : ℝ) - 1 + (s - μ + 1) * β + γ / 2) * C' ≤ ∑ e ∈ T, (dg L e : ℝ) := by
    set All := (univ : Finset W).powersetCard (r - 1) with hAll
    set Out := BZ.biUnion fun v => All.filter fun e => v ∈ e with hOut
    have h1 : All ⊆ T ∪ Out := by
      intro e he
      by_cases h : e ⊆ C
      · exact mem_union_left _ (mem_powersetCard.2 ⟨h, (mem_powersetCard.1 he).2⟩)
      · obtain ⟨v, hv, hvC⟩ := not_subset.1 h
        have hvB : v ∈ BZ := by
          by_contra hn
          exact hvC (mem_sdiff.2 ⟨mem_univ _, hn⟩)
        exact mem_union_right _ (mem_biUnion.2 ⟨v, hvB, mem_filter.2 ⟨he, hv⟩⟩)
    have h2 : Out.card ≤ BZ.card * N ^ (r - 2) := by
      refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
      have h3 := card_containing_le (univ : Finset W) (r - 1) v (mem_univ _)
      rw [card_univ, hW, show r - 1 - 1 = r - 2 by omega] at h3
      exact h3.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (Nat.sub_le _ _) _))
    have h3 : ∑ e ∈ All, dg L e ≤ ∑ e ∈ T, dg L e + Out.card * s := by
      refine (sum_le_sum_of_subset h1).trans ?_
      have h5 := sum_le_card_nsmul Out (dg L) s fun e _ => hdle e
      rw [smul_eq_mul] at h5
      exact (Nat.le_add_right _ _).trans (sum_union_inter.le.trans (Nat.add_le_add_left h5 _))
    have h4 := (Nat.cast_le (α := ℝ)).2 (h3.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right s h2) _))
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow] at h4
    have h5 : (BZ.card : ℝ) * (N : ℝ) ^ (r - 2) * s ≤ γ / 2 * N.choose (r - 1) := by
      have h6 := hBZf.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hNR.le)
      have h7 := mul_le_mul_of_nonneg_right h6
        (show (0 : ℝ) ≤ (N : ℝ) ^ (r - 2) * s by positivity)
      have e : γ / (4 * s * (r - 1).factorial) * N * ((N : ℝ) ^ (r - 2) * s)
          = γ / (4 * (r - 1).factorial) * (N : ℝ) ^ (r - 1) := by
        rw [show r - 1 = r - 2 + 1 by omega, pow_succ]
        field_simp
      have h8 : (N : ℝ) ^ (r - 1) ≤ 2 * (r - 1).factorial * N.choose (r - 1) := by
        have h9 := hch2
        rw [div_le_iff₀ hfac1] at h9
        linarith only [h9]
      have h10 := mul_le_mul_of_nonneg_left h8
        (show 0 ≤ γ / (4 * (r - 1).factorial) by positivity)
      have e2 : γ / (4 * (r - 1).factorial) * (2 * (r - 1).factorial * N.choose (r - 1))
          = γ / 2 * N.choose (r - 1) := by
        field_simp
        ring
      linarith only [h7, e, h10, e2]
    have h6 : ((μ : ℝ) - 1 + (s - μ + 1) * β + γ / 2) * C'
        ≤ ((μ : ℝ) - 1 + (s - μ + 1) * β + γ / 2) * N.choose (r - 1) := by
      refine mul_le_mul_of_nonneg_left hCN ?_
      have h7 := mul_nonneg (show 0 ≤ (s : ℝ) - μ + 1 by linarith only [hμs]) hβ.le
      linarith only [h7, hμR, hγ]
    linarith only [h4, h5, h6, htot]
  -- members of large multiplicity which are not transversal
  set Erb := T.filter fun e : Finset W => Set.InjOn g (e : Set W) with hErb
  set E1 := T.filter fun e => μ ≤ dg L e with hE1
  set F := E1 \ Erb with hFd
  have hF : γ / (4 * s) * C' ≤ (F.card : ℝ) := by
    have h1 : (Erb.card : ℝ) ≤ (β + γ / (12 * s)) * C' := by
      have h2 := card_transversal_le_maclaurin C g (r - 1)
      rw [← hT, ← hErb, ← hN'] at h2
      have e : (q.choose (r - 1) : ℝ) * ((N' : ℝ) / q) ^ (r - 1)
          = β * (N' : ℝ) ^ (r - 1) / (r - 1).factorial := by
        rw [hβd, bet, ← hq, div_pow]
        field_simp
      rw [e] at h2
      refine h2.trans ?_
      have h3 := hN1 N' (by
        have h2 : (2 * N1 : ℝ) ≤ N := by exact_mod_cast hNN1
        have h3 : (N1 : ℝ) ≤ N' := by linarith only [h2, hNN']
        exact_mod_cast h3)
      rw [← hC'] at h3
      set g1 : ℝ := γ / (12 * s) with hg1
      have h4 : β ≤ (β + g1) * (1 - η) := by
        have h5 : η ≤ g1 / (β + g1) := min_le_left _ _
        rw [le_div_iff₀ (by positivity)] at h5
        linarith only [h5]
      have h6 := mul_le_mul_of_nonneg_right h4
        (show (0 : ℝ) ≤ (N' : ℝ) ^ (r - 1) / (r - 1).factorial by positivity)
      have h7 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ β + g1 by positivity)
      have e1 : β * ((N' : ℝ) ^ (r - 1) / (r - 1).factorial)
          = β * (N' : ℝ) ^ (r - 1) / (r - 1).factorial := by ring
      have e2 : (β + g1) * (1 - η) * ((N' : ℝ) ^ (r - 1) / (r - 1).factorial)
          = (β + g1) * ((1 - η) * (N' : ℝ) ^ (r - 1) / (r - 1).factorial) := by ring
      linarith only [h6, h7, e1, e2]
    have h2 : (β + γ / (2 * s)) * C' ≤ (E1.card : ℝ) := by
      have h3 : ∑ e ∈ T, dg L e ≤ (μ - 1) * T.card + (s - μ + 1) * E1.card := by
        have h4 : ∀ e ∈ T, dg L e ≤ (μ - 1) + if μ ≤ dg L e then s - μ + 1 else 0 := by
          intro e _
          have := hdle e
          split_ifs with h <;> omega
        refine (sum_le_sum h4).trans (le_of_eq ?_)
        rw [sum_add_distrib, sum_const, smul_eq_mul, sum_ite, sum_const, sum_const_zero,
          add_zero, smul_eq_mul, ← hE1, mul_comm T.card, mul_comm E1.card]
      have h5 := (Nat.cast_le (α := ℝ)).2 h3
      have hμs' : μ ≤ s := by omega
      push_cast [Nat.cast_sub hμ1, Nat.cast_sub hμs'] at h5
      rw [hTc] at h5
      have h6 : (0 : ℝ) < s - μ + 1 := by linarith only [hμs]
      refine le_of_mul_le_mul_left ?_ h6
      have h7 : ((s : ℝ) - μ + 1) * (γ / (2 * s)) ≤ γ / 2 := by
        have h8 : (s : ℝ) - μ + 1 ≤ s := by linarith only [hμR]
        refine (mul_le_mul_of_nonneg_right h8 (by positivity)).trans (le_of_eq ?_)
        field_simp
      have h9 := mul_le_mul_of_nonneg_right h7 hC'0.le
      linarith only [hsumT, h5, h9]
    have h3 : E1.card ≤ F.card + Erb.card := card_le_card_sdiff_add_card
    have h4 := (Nat.cast_le (α := ℝ)).2 h3
    push_cast only [Nat.cast_add] at h4
    have e : (β + γ / (2 * s)) * C' - (β + γ / (12 * s)) * C'
        = γ / (4 * s) * C' + γ / (6 * s) * C' := by
      field_simp
      ring
    have h5 : (0 : ℝ) ≤ γ / (6 * s) * C' := by positivity
    linarith only [h1, h2, h4, e, h5]
  -- a common part and a common set of `μ` indices
  have hFe : ∀ e ∈ F, ∃ p ∈ (univ : Finset (Fin q)) ×ˢ (univ : Finset (Fin s)).powersetCard μ,
      (∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ g x = p.1 ∧ g y = p.1) ∧ (∀ a ∈ p.2, e ∈ L a) := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    obtain ⟨heT, hμe⟩ := mem_filter.1 he1
    have hni : ¬Set.InjOn g (e : Set W) := fun h => he2 (mem_filter.2 ⟨heT, h⟩)
    rw [Set.InjOn] at hni
    push Not at hni
    obtain ⟨x, hx, y, hy, hg', hxy⟩ := hni
    obtain ⟨A, hA, hAc⟩ := exists_subset_card_eq hμe
    exact ⟨(g x, A), mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, hAc⟩⟩,
      ⟨x, hx, y, hy, hxy, rfl, hg'.symm⟩, fun a ha => (mem_filter.1 (hA ha)).2⟩
  set Pairs := (univ : Finset (Fin q)) ×ˢ (univ : Finset (Fin s)).powersetCard μ with hPairs
  obtain ⟨p, hp, hpc⟩ : ∃ p ∈ Pairs, γ / (4 * s) * C' / (q * s.choose μ)
      ≤ ((F.filter fun e => (∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ g x = p.1 ∧ g y = p.1)
        ∧ ∀ a ∈ p.2, e ∈ L a).card : ℝ) := by
    have hPc : (Pairs.card : ℝ) = q * s.choose μ := by
      rw [hPairs, card_product, card_univ, Fintype.card_fin, card_powersetCard, card_univ,
        Fintype.card_fin, Nat.cast_mul]
    have hne : Pairs.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < Pairs.card := by rw [hPc]; positivity
      exact_mod_cast this
    have h1 : F ⊆ Pairs.biUnion fun p => F.filter fun e =>
        (∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ g x = p.1 ∧ g y = p.1) ∧ ∀ a ∈ p.2, e ∈ L a := by
      intro e he
      obtain ⟨p, hp, h⟩ := hFe e he
      exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨he, h⟩⟩
    have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card h1).trans card_biUnion_le)
    rw [Nat.cast_sum] at h2
    refine exists_le_of_sum_le hne (le_trans ?_ h2)
    rw [sum_const, nsmul_eq_mul, hPc, mul_div_cancel₀ _ (by positivity)]
    exact hF
  set i := p.1 with hi'
  set A0 := p.2 with hA0
  have hA0c : A0.card = μ := (mem_powersetCard.1 (mem_product.1 hp).2).2
  set F0 := F.filter fun e => (∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ g x = i ∧ g y = i)
    ∧ ∀ a ∈ A0, e ∈ L a with hF0
  set P : Fin q → Finset W := fun j => C.filter fun x => g x = j with hP
  -- pairs inside part `i` which are heavy for all indices of `A0`
  set J := (univ : Finset (Fin 2 → W)).filter fun w =>
    w 0 ∈ P i ∧ w 1 ∈ P i ∧ w 0 ≠ w 1 ∧ ∀ a ∈ A0, Heavy r L M a (w 0) (w 1) with hJ
  have hJc : c0 / 2 * (Fintype.card W : ℝ) ^ 2 ≤ J.card := by
    set Nh := A0.biUnion fun a => F0.filter fun e =>
      ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ ¬Heavy r L M a x y with hNh
    set F1 := F0 \ Nh with hF1
    have h1 : Nh.card ≤ μ * ((r - 3) * M * N ^ (r - 2)) := by
      refine hA0c ▸ card_biUnion_le_card_mul _ _ _ fun a ha => ?_
      have := card_nonheavy (r := r) (L := L) hr hunif M a
        (F0.filter fun e => ∃ x ∈ e, ∃ y ∈ e, x ≠ y ∧ ¬Heavy r L M a x y) fun e he => by
          obtain ⟨he1, he2⟩ := mem_filter.1 he
          exact ⟨(mem_filter.1 he1).2.2 a ha, he2⟩
      rwa [hW] at this
    have h2 : F1.card ≤ J.card * N ^ (r - 3) := by
      set PJ := J.image fun w => (w 0, w 1) with hPJ
      have h3 : F1.card ≤ PJ.card * N ^ (r - 1 - 2) := by
        rw [← hW]
        refine card_le_pairs F1 (r - 1) (fun e he => ?_) PJ fun e he => ?_
        · exact (mem_powersetCard.1 (mem_filter.1 (mem_sdiff.1 (mem_filter.1
            (mem_sdiff.1 he).1).1).1).1).2
        obtain ⟨he0, hn⟩ := mem_sdiff.1 he
        obtain ⟨heF, ⟨x, hx, y, hy, hxy, hgx, hgy⟩, -⟩ := mem_filter.1 he0
        have heC : e ⊆ C := by
          have := (mem_filter.1 (mem_sdiff.1 heF).1).1
          exact (mem_powersetCard.1 this).1
        refine ⟨(x, y), mem_image.2 ⟨![x, y], mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩, hx, hy, hxy⟩
        refine ⟨mem_filter.2 ⟨heC hx, hgx⟩, mem_filter.2 ⟨heC hy, hgy⟩, hxy, fun a ha => ?_⟩
        by_contra h
        exact hn (mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨he0, x, hx, y, hy, hxy, h⟩⟩)
      rw [show r - 1 - 2 = r - 3 by omega] at h3
      exact h3.trans (Nat.mul_le_mul_right _ card_image_le)
    have h3 : F0.card ≤ F1.card + Nh.card := card_le_card_sdiff_add_card
    have h4 := (Nat.cast_le (α := ℝ)).2 (h3.trans (Nat.add_le_add h2 h1))
    push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h4
    have h5 : c0 * (N : ℝ) ^ (r - 1) ≤ F0.card := by
      refine le_trans ?_ hpc
      have h6 : (N : ℝ) ^ (r - 1) ≤ 2 ^ (r - 1) * (N' : ℝ) ^ (r - 1) := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hNR.le (by linarith only [hNN']) _
      have h7 := h6.trans (mul_le_mul_of_nonneg_left hC'l (by positivity))
      have h8 := mul_le_mul_of_nonneg_left h7 hc00.le
      have e : c0 * (2 ^ (r - 1) * (2 * (r - 1).factorial * C'))
          = γ / (4 * s) * C' / (q * s.choose μ) := by
        rw [hc0d]
        field_simp
      linarith only [h8, e]
    have h6 : (μ : ℝ) * (((r - 3 : ℕ) : ℝ) * M * (N : ℝ) ^ (r - 2))
        ≤ c0 / 2 * (N : ℝ) ^ (r - 1) := by
      have h7 := mul_le_mul_of_nonneg_left herr (show 0 ≤ c0 / 2 by positivity)
      rw [show r - 2 + 1 = r - 1 by omega] at h7
      have e : c0 / 2 * (2 * (μ * (((r - 3 : ℕ) : ℝ) * M)) / c0 * (N : ℝ) ^ (r - 2))
          = μ * (((r - 3 : ℕ) : ℝ) * M * (N : ℝ) ^ (r - 2)) := by
        field_simp
      linarith only [h7, e]
    have h7 : c0 / 2 * (N : ℝ) ^ (r - 1) ≤ (J.card : ℝ) * (N : ℝ) ^ (r - 3) := by
      linarith only [h4, h5, h6]
    rw [hW]
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < (N : ℝ) ^ (r - 3) by positivity)
    have e : c0 / 2 * (N : ℝ) ^ 2 * (N : ℝ) ^ (r - 3) = c0 / 2 * (N : ℝ) ^ (r - 1) := by
      rw [mul_assoc, ← pow_add, show 2 + (r - 3) = r - 1 by omega]
    linarith only [h7, e]
  obtain ⟨Wb, hWb, hWbJ⟩ := herd W (by omega) J hJc
  have hne : ∀ l, (Wb l).Nonempty := fun l => card_pos.1 (by rw [hWb l]; omega)
  choose b0 hb0 using hne
  have hpair : ∀ x ∈ Wb 0, ∀ y ∈ Wb 1,
      x ∈ P i ∧ y ∈ P i ∧ x ≠ y ∧ ∀ a ∈ A0, Heavy r L M a x y := by
    intro x hx y hy
    have h := hWbJ ![x, y] fun l => by
      fin_cases l
      exacts [hx, hy]
    exact (mem_filter.1 h).2
  set W1 := Wb 0 with hW1
  set W2 := Wb 1 with hW2
  have hW1P : W1 ⊆ P i := fun x hx => (hpair x hx _ (hb0 1)).1
  have hW2P : W2 ⊆ P i := fun y hy => (hpair _ (hb0 0) y hy).2.1
  -- the other parts
  have hPlarge : ∀ j, (N : ℝ) / (2 * q) ≤ (P j).card := fun j => by
    have := hg.large j
    rwa [hW] at this
  have hPν : ∀ j, 2 * ν ≤ (P j).card := by
    intro j
    have h1 : (4 * q * ν : ℝ) ≤ N := by exact_mod_cast hNq
    have h2 : (2 * ν : ℝ) ≤ N / (2 * q) := by
      rw [le_div_iff₀ (by positivity)]
      linarith only [h1]
    exact_mod_cast h2.trans (hPlarge j)
  set Q0 := W1 ∪ W2 with hQ0
  have hQ0c : Q0.card ≤ 2 * ν := (card_union_le _ _).trans (by rw [hWb 0, hWb 1]; omega)
  have hQ0P : Q0 ⊆ P i := union_subset hW1P hW2P
  have hPmem : ∀ j, ∀ x ∈ P j, x ∈ C ∧ g x = j := fun j x hx => mem_filter.1 hx
  obtain ⟨Wf, hWf, hWfadj⟩ := greedy_parts H (q := q) (ν := ν) hν1 P i Q0 hQ0c g
    (fun j x hx => (hPmem j x hx).2) (fun y hy => (hPmem i y (hQ0P hy)).2) hPν
    (fun y j hyj hyP Q hQ => by
      obtain ⟨l, hl⟩ := hyP
      have h1 := hg.clean y (hPmem l y hl).1 j hyj.symm Q fun x hx => by
        obtain ⟨h2, h3⟩ := hQ x hx
        exact ⟨(hPmem j x h2).1, (hPmem j x h2).2, h3⟩
      refine h1.trans (le_of_eq ?_)
      show 2 * θ * ((P j).card : ℝ) = (P j).card / (4 * (q + 1) * ν)
      rw [hθ]
      field_simp
      ring)
    (fun y hy => ⟨i, hQ0P hy⟩) (univ.erase i) (notMem_erase _ _)
  -- assigning the colour classes
  obtain ⟨σ⟩ : Nonempty ({c : Fin (k - 1) // c ≠ i1 ∧ c ≠ i2} ↪ {j : Fin q // j ≠ i}) := by
    refine Function.Embedding.nonempty_of_card_le ?_
    have h1 : Fintype.card {c : Fin (k - 1) // c ≠ i1 ∧ c ≠ i2} = q - 1 := by
      rw [Fintype.card_subtype]
      have : (univ.filter fun c : Fin (k - 1) => c ≠ i1 ∧ c ≠ i2) = (univ.erase i1).erase i2 := by
        ext c
        simp [and_comm]
      rw [this, card_erase_of_mem (mem_erase.2 ⟨hi.symm, mem_univ _⟩),
        card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      omega
    have h2 : Fintype.card {j : Fin q // j ≠ i} = q - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    omega
  set Tc : Fin (k - 1) → Finset W := fun c =>
    if h1 : c = i1 then W1 else if h2 : c = i2 then W2 else Wf (σ ⟨c, h1, h2⟩).1 with hTcd
  have hT1 : Tc i1 = W1 := by simp [hTcd]
  have hT2 : Tc i2 = W2 := by simp [hTcd, hi.symm]
  have hTo : ∀ c (h1 : c ≠ i1) (h2 : c ≠ i2), Tc c = Wf (σ ⟨c, h1, h2⟩).1 := fun c h1 h2 => by
    simp [hTcd, h1, h2]
  have hσS : ∀ c (h : c ≠ i1 ∧ c ≠ i2), (σ ⟨c, h⟩).1 ∈ univ.erase i := fun c h =>
    mem_erase.2 ⟨(σ ⟨c, h⟩).2, mem_univ _⟩
  have hTcard : ∀ c, (Tc c).card = ν := by
    intro c
    by_cases h1 : c = i1
    · rw [h1, hT1]; exact hWb 0
    by_cases h2 : c = i2
    · rw [h2, hT2]; exact hWb 1
    rw [hTo c h1 h2]; exact (hWf _ (hσS c ⟨h1, h2⟩)).2.1
  have hTC : ∀ c, ∀ x ∈ Tc c, x ∈ C := by
    intro c x hx
    by_cases h1 : c = i1
    · rw [h1, hT1] at hx; exact (hPmem i x (hW1P hx)).1
    by_cases h2 : c = i2
    · rw [h2, hT2] at hx; exact (hPmem i x (hW2P hx)).1
    rw [hTo c h1 h2] at hx
    exact (hPmem _ x ((hWf _ (hσS c ⟨h1, h2⟩)).1 hx)).1
  have h12 : ∀ x ∈ W1, ∀ y ∈ W2, x ≠ y := fun x hx y hy => (hpair x hx y hy).2.2.1
  have hQadj : ∀ c, c ≠ i1 → c ≠ i2 → ∀ x ∈ Tc c, ∀ y ∈ Q0, H.Adj y x := by
    intro c h1 h2 x hx y hy
    rw [hTo c h1 h2] at hx
    exact (hWf _ (hσS c ⟨h1, h2⟩)).2.2 x hx y hy
  have hTQ : ∀ c, c = i1 ∨ c = i2 → Tc c ⊆ Q0 := by
    rintro c (rfl | rfl)
    · rw [hT1]; exact subset_union_left
    · rw [hT2]; exact subset_union_right
  have hTadj : ∀ c c', c ≠ c' → ¬((c = i1 ∨ c = i2) ∧ (c' = i1 ∨ c' = i2)) →
      ∀ x ∈ Tc c, ∀ y ∈ Tc c', H.Adj x y := by
    intro c c' hcc h x hx y hy
    by_cases hc1 : c = i1 ∨ c = i2
    · have hc' : ¬(c' = i1 ∨ c' = i2) := fun h' => h ⟨hc1, h'⟩
      rw [not_or] at hc'
      exact hQadj c' hc'.1 hc'.2 y hy x (hTQ c hc1 hx)
    rw [not_or] at hc1
    by_cases hc2 : c' = i1 ∨ c' = i2
    · exact (hQadj c hc1.1 hc1.2 x hx y (hTQ c' hc2 hy)).symm
    rw [not_or] at hc2
    rw [hTo c hc1.1 hc1.2] at hx
    rw [hTo c' hc2.1 hc2.2] at hy
    refine hWfadj _ (hσS c hc1) _ (hσS c' hc2) (fun e => hcc ?_) x hx y hy
    exact congrArg Subtype.val (σ.injective (Subtype.ext e))
  have hTne : ∀ c c', c ≠ c' → ∀ x ∈ Tc c, ∀ y ∈ Tc c', x ≠ y := by
    intro c c' hcc x hx y hy
    by_cases h : (c = i1 ∨ c = i2) ∧ (c' = i1 ∨ c' = i2)
    · obtain ⟨rfl | rfl, rfl | rfl⟩ := h
      · exact absurd rfl hcc
      · rw [hT1] at hx; rw [hT2] at hy; exact h12 x hx y hy
      · rw [hT2] at hx; rw [hT1] at hy; exact (h12 y hy x hx).symm
      · exact absurd rfl hcc
    · exact (hTadj c c' hcc h x hx y hy).ne
  have enum : ∀ c, Fin ν ≃ Tc c := fun c => (equivFinOfCardEq (hTcard c)).symm
  let ι := Fintype.equivFin V
  let βf : V → W := fun x => enum (col x) (ι x)
  have hβT : ∀ x, βf x ∈ Tc (col x) := fun x => (enum (col x) (ι x)).2
  -- the edges of `G - U` between the two chosen classes
  set Z : Finset G.edgeSet := univ.filter fun e =>
    ∃ x y, e.1 = s(x, y) ∧ x ∉ U ∧ y ∉ U ∧ col x = i1 ∧ col y = i2 with hZ
  have hZc : Z.card ≤ μ := by
    set S := univ.filter fun p : V × V =>
      p.1 ∉ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 ∧ col p.1 = i1 ∧ col p.2 = i2 with hS
    have h1 : Z.image Subtype.val ⊆ S.image fun p => s(p.1, p.2) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.1 hz
      obtain ⟨x, y, hxy, hx, hy, h1, h2⟩ := (mem_filter.1 he).2
      refine mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_univ _, hx, hy, ?_, h1, h2⟩, hxy.symm⟩
      have := e.2
      rwa [hxy] at this
    have h2 := card_le_card h1
    rw [card_image_of_injective _ Subtype.val_injective] at h2
    exact h2.trans card_image_le
  -- the indices
  set Low : W → Finset (Fin s) := fun v => univ.filter fun a =>
    (dv L a v : ℝ) < β / 2 * (N - 1).choose (r - 2) with hLow
  set Bad := (univ.image βf).biUnion Low with hBad
  have hBadc : (Bad.card : ℝ) ≤ s / 10 := by
    have h1 := (Nat.cast_le (α := ℝ)).2 (card_biUnion_le (s := univ.image βf) (t := Low))
    rw [Nat.cast_sum] at h1
    have h2 : ∀ v ∈ univ.image βf, ((Low v).card : ℝ) ≤ s / (10 * ν) := by
      intro v hv
      obtain ⟨x, -, rfl⟩ := mem_image.1 hv
      have := hg.low _ (hTC _ _ (hβT x))
      rwa [hW] at this
    have h3 := sum_le_card_nsmul _ (fun v => ((Low v).card : ℝ)) _ h2
    rw [nsmul_eq_mul] at h3
    have h4 : ((univ.image βf).card : ℝ) ≤ ν := by
      exact_mod_cast card_image_le.trans (le_of_eq card_univ)
    have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ s / (10 * ν) by positivity)
    have e : (ν : ℝ) * (s / (10 * ν)) = s / 10 := by field_simp
    linarith only [h1, h3, h5, e]
  set Avail := univ \ (A0 ∪ Bad) with hAvail
  have hAv : u ≤ Avail.card := by
    have h1 : s ≤ Avail.card + (A0 ∪ Bad).card := by
      have := card_le_card_sdiff_add_card (s := (univ : Finset (Fin s))) (t := A0 ∪ Bad)
      rwa [card_univ, Fintype.card_fin] at this
    have h2 := (Nat.cast_le (α := ℝ)).2 (h1.trans
      (Nat.add_le_add_left (card_union_le A0 Bad) _))
    push_cast only [Nat.cast_add] at h2
    rw [hA0c] at h2
    have h3 : (4 * (μ + u) : ℝ) ≤ s := by exact_mod_cast hsμ
    have h4 : (u : ℝ) ≤ Avail.card := by
      have h5 : (0 : ℝ) ≤ μ := Nat.cast_nonneg _
      have h6 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      linarith only [h2, h3, h5, h6, hBadc]
    exact_mod_cast h4
  obtain ⟨AU, hAU, hAUc⟩ := exists_subset_card_eq hAv
  have eU : U ≃ AU := equivOfCardEq (by omega)
  obtain ⟨a0, -⟩ : AU.Nonempty := card_pos.1 (by omega)
  let αf : V → Fin s := fun x => if h : x ∈ U then eU ⟨x, h⟩ else a0
  have hαA : ∀ x ∈ U, αf x ∈ AU := fun x hx => by
    simp only [αf, dite_eq_left hx]; exact (eU _).2
  obtain ⟨az, haz, hazA⟩ : ∃ az : G.edgeSet → Fin s, Set.InjOn az Z ∧ ∀ e ∈ Z, az e ∈ A0 := by
    obtain ⟨em⟩ : Nonempty (Z ↪ A0) := Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_coe, Fintype.card_coe, hA0c]; exact hZc)
    refine ⟨fun e => if h : e ∈ Z then em ⟨e, h⟩ else a0, fun e he e' he' h => ?_,
      fun e he => ?_⟩
    · simp only [dite_eq_left (mem_coe.1 he), dite_eq_left (mem_coe.1 he')] at h
      exact congrArg Subtype.val (em.injective (Subtype.ext h))
    · simp only [dite_eq_left he]; exact (em _).2
  apply hfree
  refine embed (K := K) (β := βf) hr hU αf (fun x hx y hy h => ?_) (fun x y _ _ h => ?_) Z az haz
    (fun e he x hx h => ?_) (fun x hx y _ _ => ?_) (fun e he x y hxy => ?_)
    (fun e he x y hxy hx hy => ?_) ?_
  · simp only [αf, dite_eq_left (mem_coe.1 hx), dite_eq_left (mem_coe.1 hy)] at h
    exact congrArg Subtype.val (eU.injective (Subtype.ext h))
  · have key : ∀ c c' (h : c = c') (a b : Fin ν), (enum c a : W) = enum c' b → a = b := by
      intro c c' h a b e
      subst h
      exact (enum c).injective (Subtype.ext e)
    by_cases hc : col x = col y
    · exact ι.injective (key _ _ hc _ _ h)
    · exact absurd h (hTne _ _ hc _ (hβT x) _ (hβT y))
  · have h1 := (mem_sdiff.1 (hAU (hαA x hx))).2
    exact h1 (mem_union_left _ (h ▸ hazA e he))
  · refine mem_supp_of_lt_dv hr hunif ?_
    rw [hW]
    have h1 := (mem_sdiff.1 (hAU (hαA x hx))).2
    have h2 : β / 2 * (N - 1).choose (r - 2) ≤ (dv L (αf x) (βf y) : ℝ) := by
      by_contra h
      exact h1 (mem_union_right _ (mem_biUnion.2 ⟨βf y, mem_image_of_mem _ (mem_univ _),
        mem_filter.2 ⟨mem_univ _, not_le.1 h⟩⟩))
    have h3 : ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 3)) < β / 2 * (N - 1).choose (r - 2) := by
      have hfac2 : (0 : ℝ) < (r - 2).factorial := by exact_mod_cast (r - 2).factorial_pos
      rw [show r - 3 + 1 = r - 2 by omega] at herr3
      rw [div_le_iff₀ hfac2] at hch3
      have h4 := herr3.trans (show (N : ℝ) ^ (r - 2)
          ≤ 2 * (r - 2).factorial * (N - 1).choose (r - 2) by linarith only [hch3])
      rw [div_mul_eq_mul_div, div_le_iff₀ hβ] at h4
      have h5 : (0 : ℝ) < (N : ℝ) ^ (r - 3) := by positivity
      refine lt_of_mul_lt_mul_left ?_ (show (0 : ℝ) ≤ 8 * (r - 2).factorial by positivity)
      have h6 := mul_pos hfac2 h5
      have h7 : (0 : ℝ) ≤ (r - 2).factorial * ((r - 2 : ℕ) * M * (N : ℝ) ^ (r - 3)) := by
        positivity
      linarith only [h4, h6, h7]
    exact_mod_cast h3.trans_le h2
  · obtain ⟨x', y', h', hx', hy', h1, h2⟩ := (mem_filter.1 he).2
    have hh := (hpair (βf x') (hT1 ▸ h1 ▸ hβT x') (βf y') (hT2 ▸ h2 ▸ hβT y')).2.2.2 _ (hazA e he)
    rcases Sym2.eq_iff.1 (hxy.symm.trans h') with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hx', hy', hh⟩
    · exact ⟨hy', hx', hh.symm⟩
  · have hadj : G.Adj x y := by
      have := e.2
      rwa [hxy] at this
    have hcc := hcol x y hx hy hadj
    refine (hTadj _ _ hcc (fun h => he (mem_filter.2 ⟨mem_univ _, ?_⟩)) _ (hβT x) _ (hβT y)).2
    obtain ⟨h1 | h1, h2 | h2⟩ := h
    · exact absurd (h1.trans h2.symm) hcc
    · exact ⟨x, y, hxy, hx, hy, h1, h2⟩
    · exact ⟨y, x, hxy.trans Sym2.eq_swap, hy, hx, h2, h1⟩
    · exact absurd (h1.trans h2.symm) hcc
  · have h1 : G.edgeFinset.card + ν + μ = K := by rw [hK]; omega
    omega

end GtzExpansionMatching
