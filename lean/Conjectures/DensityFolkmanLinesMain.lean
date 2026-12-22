import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push
import Conjectures.DensityFolkmanDefs
import Conjectures.DensityFolkmanWp
import Conjectures.DensityFolkmanLinesProb

/-!
# Uniform Hitting Theorem from the Coloring Lemma (`lines.md` §6)

Completes `results/bollobas-erdos-tuza-maximum-sets/lines.md` by assembling:
1. The Coloring Lemma interface (`ColoringLemmaStatement` from `coloring.md`).
2. Transferring `SympLn p × Fin s` to `Fin n₀` via `Fintype.equivFinOfCardEq`.
3. Selecting a prime `p` with `p ≍ (n / s)^(1/3)` via Bertrand's postulate
   (`Nat.exists_prime_lt_and_le_two_mul`).
4. Applying the symplectic quadrangle lift `exists_gq_lifted_graph` on `W(p)`
   and the balanced clique blow-up `cliqueBlowup_properties` to arbitrary
   orders `2 ≤ s ≤ n`.

Proves unconditionally:
- `uniformHitting_of_coloringLemma : ColoringLemmaStatement → UniformHittingStatement`
- `densityFolkman_of_coloringLemma` and `han_rodl_szabo_conjecture1_disproof_of_coloringLemma`.
-/

namespace DensityFolkman

open Finset SimpleGraph

noncomputable section

/-- Statement of the Coloring Lemma (`coloring.md`):
There exist absolute constants `a ≥ 1` and `N₀ ≥ 2` such that for every `N ≥ N₀`,
with `L = ⌈log₂(2N + 1)⌉`, there is a graph `F` on `V` vertices (`N ≤ V ≤ N * L^a`)
with `α(F) = N`, `h(F) ≥ N / L^a` (written `∃ h, N ≤ L^a * h ∧ HasHittingAtLeast F N h`),
and a proper `L^a`-coloring `col : Fin V → Fin (L^a)`. -/
def ColoringLemmaStatement : Prop :=
  ∃ (a N₀ : ℕ), 1 ≤ a ∧ 2 ≤ N₀ ∧
    ∀ N : ℕ, N₀ ≤ N →
      let L : ℕ := Nat.clog 2 (2 * N + 1)
      ∃ (V : ℕ) (F : SimpleGraph (Fin V)) (h : ℕ) (col : Fin V → Fin (L ^ a)),
        N ≤ V ∧ V ≤ N * L ^ a ∧
        HasIndepNum F N ∧
        N ≤ L ^ a * h ∧
        HasHittingAtLeast F N h ∧
        (∀ u v : Fin V, F.Adj u v → col u ≠ col v)

/-- Transfer a graph on a finite type `V` along an equivalence `e : Fin n ≃ V`,
preserving `HasIndepNum` and `AvoidsMaxIndep` bounds. -/
private def relabelGraph {V : Type*} {n : ℕ} (G : SimpleGraph V) (e : Fin n ≃ V) :
    SimpleGraph (Fin n) where
  Adj x y := G.Adj (e x) (e y)
  symm := ⟨fun _ _ h => (G.adj_comm _ _).mp h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

private lemma relabelGraph_properties {V : Type*} [Fintype V] [DecidableEq V] {n s : ℕ} {B : ℝ}
    (G : SimpleGraph V) (e : Fin n ≃ V)
    (hα : HasIndepNum G s)
    (havoid : ∀ W : Finset V, AvoidsMaxIndep G s W → (W.card : ℝ) ≤ B) :
    HasIndepNum (relabelGraph G e) s ∧
    (∀ W : Finset (Fin n), AvoidsMaxIndep (relabelGraph G e) s W → (W.card : ℝ) ≤ B) := by
  have himg_ind : ∀ I : Finset (Fin n),
      (relabelGraph G e).IsIndepSet (I : Set (Fin n)) ↔ G.IsIndepSet ((I.image e : Finset V) : Set V) := by
    intro I
    constructor
    · intro hI x hx y hy hxy hadj
      rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨v, hv, rfl⟩
      exact hI hu hv (fun h => hxy (congrArg e h)) hadj
    · intro hI u hu v hv huv hadj
      exact hI (Finset.mem_image_of_mem e hu) (Finset.mem_image_of_mem e hv)
        (fun h => huv (e.injective h)) hadj
  constructor
  · constructor
    · obtain ⟨I, hI, hcard⟩ := hα.1
      refine ⟨I.image e.symm, ?_, ?_⟩
      · rw [himg_ind]
        have heq : (I.image e.symm).image e = I := by
          ext v; simp [Finset.mem_image]
        rwa [heq]
      · rw [Finset.card_image_of_injective _ e.symm.injective, hcard]
    · intro I hI
      rw [← Finset.card_image_of_injective I e.injective]
      exact hα.2 (I.image e) ((himg_ind I).mp hI)
  · intro W hW
    have hW' : AvoidsMaxIndep G s (W.image e) := by
      intro I hsub hI
      have hsub' : I.image e.symm ⊆ W := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨v, hv, rfl⟩
        rcases Finset.mem_image.mp (hsub hv) with ⟨w, hw, hwe⟩
        simpa [← hwe] using hw
      have hI' : (relabelGraph G e).IsIndepSet ((I.image e.symm : Finset (Fin n)) : Set (Fin n)) := by
        rw [himg_ind]
        have heq : (I.image e.symm).image e = I := by ext v; simp [Finset.mem_image]
        rwa [heq]
      have hlt := hW (I.image e.symm) hsub' hI'
      rwa [Finset.card_image_of_injective _ e.symm.injective] at hlt
    have hcard := havoid (W.image e) hW'
    rwa [Finset.card_image_of_injective _ e.injective] at hcard

/-- Bound `Nat.clog 2 (2 * s + 1) ≤ 4 * Real.log (2 * s)` for all `s ≥ 2`. -/
lemma clog_two_le_four_log {s : ℕ} (hs : 2 ≤ s) :
    (Nat.clog 2 (2 * s + 1) : ℝ) ≤ 4 * Real.log (2 * (s : ℝ)) := by
  let m := Nat.clog 2 (2 * s + 1)
  have hm_pos : 0 < m := by
    apply Nat.clog_pos (by norm_num)
    omega
  have hlt : 2 ^ (m - 1) < 2 * s + 1 :=
    Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hle_sq : (2 : ℝ) ^ (m - 1) ≤ (2 * (s : ℝ)) ^ 2 := by
    have hnat : 2 ^ (m - 1) ≤ (2 * s) ^ 2 := by nlinarith
    exact_mod_cast hnat
  have hlog_ineq : ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * Real.log (2 * (s : ℝ)) := by
    have h1 := Real.log_le_log (by positivity) hle_sq
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    exact h1
  have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2s : 1 < Real.log (2 * (s : ℝ)) := one_lt_log_two_mul hs
  have hm1_le : ((m - 1 : ℕ) : ℝ) ≤ 3 * Real.log (2 * (s : ℝ)) := by
    nlinarith
  have hm_eq : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
    have : m = (m - 1) + 1 := by omega
    conv_lhs => rw [this]
    push_cast; rfl
  linarith

/-- Main assembly of `lines.md`: the Coloring Lemma (`coloring.md`) implies the
full Uniform Hitting Theorem (`lines.md`) for all `2 ≤ s ≤ n`. -/
theorem uniformHitting_of_coloringLemma
    (hcol : ColoringLemmaStatement) :
    UniformHittingStatement := by
  rcases hcol with ⟨a, N₀, ha, hN₀, hF⟩
  -- Uniform polylogarithmic constant `R₀` covering both `s ≥ N₀` and `2 ≤ s < N₀`.
  let R₀ : ℝ := max (N₀ : ℝ) ((4 : ℝ) ^ a)
  have hR₀_ge1 : 1 ≤ R₀ := le_trans (by exact_mod_cast (show 1 ≤ N₀ by omega)) (le_max_left _ _)
  let K_T : ℝ := 10000 * R₀ ^ 2 * (2 * R₀ + (a : ℝ) + 2)
  have hKT_ge1 : 1 ≤ K_T := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    dsimp only [K_T]; nlinarith
  let C : ℝ := 16 * K_T
  let A : ℕ := 2 * a + 1
  refine ⟨C, A, by dsimp only [C]; linarith, ?_⟩
  intro n s hs hsn
  have hs_pos : 0 < s := by omega
  have hlog2s : 1 < Real.log (2 * (s : ℝ)) := one_lt_log_two_mul hs
  have hlog2s_pos : 0 < Real.log (2 * (s : ℝ)) := by linarith
  -- Step 1 (`lines.md` §1): Obtain an equalized base graph with `1 ≤ r ≤ R₀ * (log(2s))^a`
  -- and `s ≤ r * h`.
  have hbase_ex : ∃ (r h : ℕ), 1 ≤ r ∧ s ≤ r * h ∧
      (r : ℝ) ≤ R₀ * (Real.log (2 * (s : ℝ))) ^ a ∧
      Nonempty (EqualizedBaseGraph r s h) := by
    by_cases hsN₀ : N₀ ≤ s
    · obtain ⟨V, F, h, col, _, _, hα, hrh, hhit, hproper⟩ := hF s hsN₀
      let L := Nat.clog 2 (2 * s + 1)
      have hL_pos : 0 < L := Nat.clog_pos (by norm_num) (by omega)
      have hr_pos : 1 ≤ L ^ a := Nat.one_le_pow a L hL_pos
      have hr_le : ((L ^ a : ℕ) : ℝ) ≤ R₀ * (Real.log (2 * (s : ℝ))) ^ a := by
        push_cast
        have hL_le := clog_two_le_four_log hs
        calc (L : ℝ) ^ a ≤ (4 * Real.log (2 * (s : ℝ))) ^ a :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) hL_le a
          _ = (4 : ℝ) ^ a * (Real.log (2 * (s : ℝ))) ^ a := mul_pow _ _ _
          _ ≤ R₀ * (Real.log (2 * (s : ℝ))) ^ a :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      exact ⟨L ^ a, h, hr_pos, hrh, hr_le,
        exists_equalizedBaseGraph (by omega) F col hproper hα hhit⟩
    · push Not at hsN₀
      refine ⟨s, s, by omega, by nlinarith, ?_, ⟨smallEqualizedBaseGraph s hs_pos⟩⟩
      have h1 : (s : ℝ) ≤ R₀ := le_trans (by exact_mod_cast le_of_lt hsN₀) (le_max_left _ _)
      have h2 : (1 : ℝ) ≤ (Real.log (2 * (s : ℝ))) ^ a := one_le_pow₀ (le_of_lt hlog2s)
      nlinarith
  obtain ⟨r, h, hr, hrh, hr_bound, ⟨base⟩⟩ := hbase_ex
  let T : ℝ := 10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))
  have hlog2rs : 1 < Real.log (2 * (r : ℝ) * (s : ℝ)) := by
    have h4 : (4 : ℝ) ≤ 2 * (r : ℝ) * (s : ℝ) := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hs2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    exact (Real.lt_log_iff_exp_lt (by linarith)).mpr
      (lt_of_lt_of_le (by linarith [Real.exp_one_lt_d9]) h4)
  have hT_ge : 10000 ≤ T := by
    have hr2 : (1 : ℝ) ≤ (r : ℝ) ^ 2 := by
      have hr1 : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    dsimp only [T]; nlinarith
  have hT_le : T ≤ K_T * (Real.log (2 * (s : ℝ))) ^ A := by
    -- `log (2 * r * s) = log r + log (2s) ≤ (2 * R₀ + a + 2) * log (2s)`.
    have hlog_r : Real.log (r : ℝ) ≤ (2 * R₀ + (a : ℝ) + 1) * Real.log (2 * (s : ℝ)) := by
      have h1 : Real.log (r : ℝ) ≤ Real.log (R₀ * (Real.log (2 * (s : ℝ))) ^ a) :=
        Real.log_le_log (by exact_mod_cast hr) hr_bound
      rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at h1
      have hlogR : Real.log R₀ ≤ R₀ := by linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < R₀)]
      have hloglog : Real.log (Real.log (2 * (s : ℝ))) ≤ Real.log (2 * (s : ℝ)) := by
        linarith [Real.log_le_sub_one_of_pos hlog2s_pos]
      have ha0 : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
      nlinarith
    have hlog_prod : Real.log (2 * (r : ℝ) * (s : ℝ)) ≤
        (2 * R₀ + (a : ℝ) + 2) * Real.log (2 * (s : ℝ)) := by
      have hsplit : 2 * (r : ℝ) * (s : ℝ) = (r : ℝ) * (2 * (s : ℝ)) := by ring
      rw [hsplit, Real.log_mul (by positivity) (by positivity)]
      linarith
    have hr2_le : (r : ℝ) ^ 2 ≤ R₀ ^ 2 * (Real.log (2 * (s : ℝ))) ^ (2 * a) := by
      calc (r : ℝ) ^ 2 ≤ (R₀ * (Real.log (2 * (s : ℝ))) ^ a) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg r) hr_bound 2
        _ = R₀ ^ 2 * ((Real.log (2 * (s : ℝ))) ^ a) ^ 2 := mul_pow _ _ _
        _ = R₀ ^ 2 * (Real.log (2 * (s : ℝ))) ^ (2 * a) := by rw [← pow_mul, mul_comm a 2]
    dsimp only [T, K_T, A]
    calc 10000 * (r : ℝ) ^ 2 * Real.log (2 * (r : ℝ) * (s : ℝ))
        ≤ 10000 * (R₀ ^ 2 * (Real.log (2 * (s : ℝ))) ^ (2 * a)) *
            ((2 * R₀ + (a : ℝ) + 2) * Real.log (2 * (s : ℝ))) := by gcongr
      _ = 10000 * R₀ ^ 2 * (2 * R₀ + (a : ℝ) + 2) *
            ((Real.log (2 * (s : ℝ))) ^ (2 * a) * Real.log (2 * (s : ℝ))) := by ring
      _ = 10000 * R₀ ^ 2 * (2 * R₀ + (a : ℝ) + 2) *
            (Real.log (2 * (s : ℝ))) ^ (2 * a + 1) := by rw [← pow_succ (Real.log (2 * (s : ℝ))) (2 * a)]
  -- Step 2 (`lines.md` §6): Split on whether `n ≤ 1000 * s * T^3`.
  by_cases hsmall : (n : ℝ) ≤ 1000 * (s : ℝ) * T ^ 3
  · -- Small-order case: disjoint union of `s` balanced cliques (`cliqueBlowup ⊥ balancedProj`).
    let G := cliqueBlowup (⊥ : SimpleGraph (Fin s)) (balancedProj (n := n) hs_pos)
    have hbot : HasIndepNum (⊥ : SimpleGraph (Fin s)) s := by
      refine ⟨⟨Finset.univ, fun _ _ _ _ _ h => h, by simp⟩,
        fun I _ => by simpa [Fintype.card_fin] using Finset.card_le_univ I⟩
    have hprops := cliqueBlowup_properties (⊥ : SimpleGraph (Fin s))
      (balancedProj (n := n) hs_pos)
      (balancedProj_surjective hs_pos hsn)
      (balancedProj_fiber_card_le hs_pos) hbot (fun W₀ _ => by
        simpa [Fintype.card_fin] using Finset.card_le_univ W₀)
    refine ⟨G, hprops.1, fun W _ => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hW_le_n : (W.card : ℝ) ≤ (n : ℝ) := by
      exact_mod_cast (by simpa [Fintype.card_fin] using Finset.card_le_univ W : W.card ≤ n)
    have hn_rpow : (n : ℝ) ^ (1 / 3 : ℝ) ≤ 10 * (s : ℝ) ^ (1 / 3 : ℝ) * T := by
      have h1 := Real.rpow_le_rpow (le_of_lt hn_pos) hsmall (by norm_num : (0 : ℝ) ≤ 1 / 3)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) (by positivity)] at h1
      have h1000 : (1000 : ℝ) ^ (1 / 3 : ℝ) = 10 := by
        rw [show (1000 : ℝ) = (10 : ℝ) ^ (3 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      have hT3 : (T ^ 3) ^ (1 / 3 : ℝ) = T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [h1000, hT3] at h1
      exact h1
    have hn_split : (n : ℝ) = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_add hn_pos]; norm_num
    calc (W.card : ℝ) ≤ (n : ℝ) := hW_le_n
      _ = (n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) := hn_split
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (10 * (s : ℝ) ^ (1 / 3 : ℝ) * T) :=
          mul_le_mul_of_nonneg_left hn_rpow (by positivity)
      _ ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (10 * (s : ℝ) ^ (1 / 3 : ℝ) * (K_T * (Real.log (2 * (s : ℝ))) ^ A)) := by
          gcongr
      _ ≤ C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (s : ℝ))) ^ A := by
          dsimp only [C]
          have hpos : 0 ≤ (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) *
              K_T * (Real.log (2 * (s : ℝ))) ^ A := by positivity
          linarith
  · -- Large-order case: choose a prime `p ≍ (n / s)^(1/3)` via Bertrand's postulate.
    push Not at hsmall
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hs_pos_r : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs_pos
    let X : ℝ := ((n : ℝ) / (8 * (s : ℝ))) ^ (1 / 3 : ℝ)
    have hX_ge : 5 * T < X := by
      have h1 : (5 * T) ^ 3 < (n : ℝ) / (8 * (s : ℝ)) := by
        rw [lt_div_iff₀ (by positivity)]
        have : (5 * T) ^ 3 * (8 * (s : ℝ)) = 1000 * (s : ℝ) * T ^ 3 := by ring
        linarith
      have h2 := Real.rpow_lt_rpow (by positivity) h1 (by norm_num : (0 : ℝ) < 1 / 3)
      have h3 : ((5 * T) ^ 3) ^ (1 / 3 : ℝ) = 5 * T := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rwa [h3] at h2
    let m : ℕ := Nat.floor X
    have hm_gt : X - 1 < (m : ℝ) := Nat.sub_one_lt_floor X
    have hm_le : (m : ℝ) ≤ X := Nat.floor_le (by positivity)
    have hm_ge_4T : 4 * T ≤ (m : ℝ) := by linarith
    have hm_ge_4 : 4 ≤ m := by
      have : (4 : ℝ) ≤ (m : ℝ) := by linarith
      exact_mod_cast this
    -- Bertrand's postulate gives a prime `p` with `m / 2 < p ≤ 2 * (m / 2) ≤ m`.
    obtain ⟨p, hp_prime, hp_gt, hp_le2⟩ := Nat.exists_prime_lt_and_le_two_mul (m / 2) (by omega)
    have : Fact p.Prime := ⟨hp_prime⟩
    have hp_ge2 : 2 ≤ p := hp_prime.two_le
    have hp_le_m : p ≤ m := by omega
    have hp_real_ge : (m : ℝ) / 2 ≤ (p : ℝ) := by
      have h1 : m ≤ 2 * p := by omega
      have h2 : (m : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast h1
      linarith
    have hT_le_p1 : T ≤ (p : ℝ) + 1 := by linarith
    -- Lift via `sympSpectralGQ p`.
    obtain ⟨G_raw, hα_raw, havoid_raw⟩ :=
      exists_gq_lifted_graph (sympSpectralGQ p) base hp_ge2 hr hs hrh hT_le_p1
    let t : ℕ := (p + 1) * (p ^ 2 + 1)
    let n₀ : ℕ := t * s
    have hcard_raw : Fintype.card (SympLn p × Fin s) = n₀ := by
      rw [Fintype.card_prod, card_sympLn, Fintype.card_fin]
    have hn₀_pos : 0 < n₀ := by
      have : 0 < t := by positivity
      exact Nat.mul_pos this hs_pos
    have hn₀_le_n : n₀ ≤ n := by
      have hreal : (n₀ : ℝ) ≤ (n : ℝ) := by
        have hp_le_X : (p : ℝ) ≤ X := le_trans (by exact_mod_cast hp_le_m) hm_le
        have hX3 : X ^ 3 = (n : ℝ) / (8 * (s : ℝ)) := by
          dsimp only [X]
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          norm_num
        have hp3_le : (p : ℝ) ^ 3 ≤ (n : ℝ) / (8 * (s : ℝ)) := by
          calc (p : ℝ) ^ 3 ≤ X ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg p) hp_le_X 3
            _ = (n : ℝ) / (8 * (s : ℝ)) := hX3
        have hp_ge2_r : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_ge2
        have ht_le : (t : ℝ) ≤ 4 * (p : ℝ) ^ 3 := by
          dsimp only [t]; push_cast; nlinarith
        have hn₀_eq : (n₀ : ℝ) = (t : ℝ) * (s : ℝ) := by dsimp only [n₀]; push_cast; rfl
        rw [hn₀_eq]
        have h4 : 4 * (p : ℝ) ^ 3 * (s : ℝ) ≤ (n : ℝ) / 2 := by
          have := (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * (s : ℝ))).mp hp3_le
          linarith
        nlinarith
      exact_mod_cast hreal
    -- Relabel `G_raw` to `Fin n₀`, then blow up to `Fin n`.
    let e : Fin n₀ ≃ (SympLn p × Fin s) := (Fintype.equivFinOfCardEq hcard_raw).symm
    let G₀ : SimpleGraph (Fin n₀) := relabelGraph G_raw e
    have hG₀ := relabelGraph_properties G_raw e hα_raw havoid_raw
    let m₀ : ℕ := Nat.floor ((T / ((p : ℝ) + 1)) * (n₀ : ℝ))
    have hG₀_avoid_nat : ∀ W₀ : Finset (Fin n₀), AvoidsMaxIndep G₀ s W₀ → W₀.card ≤ m₀ := by
      intro W₀ hW₀
      have hle := hG₀.2 W₀ hW₀
      rw [hcard_raw] at hle
      exact Nat.le_floor hle
    let G := cliqueBlowup G₀ (balancedProj (n := n) hn₀_pos)
    have hG := cliqueBlowup_properties G₀ (balancedProj (n := n) hn₀_pos)
      (balancedProj_surjective hn₀_pos hn₀_le_n)
      (balancedProj_fiber_card_le hn₀_pos) hG₀.1 hG₀_avoid_nat
    refine ⟨G, hG.1, ?_⟩
    intro W hW
    have hW_nat := hG.2 W hW
    have hW_real : (W.card : ℝ) ≤ (((n + n₀ - 1) / n₀ : ℕ) : ℝ) * (m₀ : ℝ) := by
      exact_mod_cast hW_nat
    have hceil_le : (((n + n₀ - 1) / n₀ : ℕ) : ℝ) ≤ 2 * (n : ℝ) / (n₀ : ℝ) := by
      have h1 : ((n + n₀ - 1) / n₀) * n₀ ≤ n + n₀ - 1 := Nat.div_mul_le_self _ _
      have h2 : ((n + n₀ - 1) / n₀) * n₀ ≤ 2 * n := by omega
      have h3 : (((n + n₀ - 1) / n₀ : ℕ) : ℝ) * (n₀ : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2
      rw [le_div_iff₀ (by exact_mod_cast hn₀_pos : (0 : ℝ) < n₀)]
      exact h3
    have hm₀_le : (m₀ : ℝ) ≤ (T / ((p : ℝ) + 1)) * (n₀ : ℝ) :=
      Nat.floor_le (by positivity)
    have hbound1 : (W.card : ℝ) ≤ 2 * T * (n : ℝ) / ((p : ℝ) + 1) := by
      calc (W.card : ℝ) ≤ (((n + n₀ - 1) / n₀ : ℕ) : ℝ) * (m₀ : ℝ) := hW_real
        _ ≤ (2 * (n : ℝ) / (n₀ : ℝ)) * ((T / ((p : ℝ) + 1)) * (n₀ : ℝ)) :=
            mul_le_mul hceil_le hm₀_le (Nat.cast_nonneg m₀) (by positivity)
        _ = 2 * T * (n : ℝ) / ((p : ℝ) + 1) := by
            have hn₀0 : (n₀ : ℝ) ≠ 0 := by positivity
            field_simp [hn₀0]
    -- Lower bound `p + 1 ≥ X / 4 = (n / s)^(1/3) / 8`.
    have hp1_ge : ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) / 8 ≤ (p : ℝ) + 1 := by
      have hX_split : X = ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) / 2 := by
        dsimp only [X]
        rw [show (n : ℝ) / (8 * (s : ℝ)) = ((n : ℝ) / (s : ℝ)) / 8 by ring,
          Real.div_rpow (by positivity) (by norm_num)]
        have h8 : (8 : ℝ) ^ (1 / 3 : ℝ) = 2 := by
          rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num,
            ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        rw [h8]
      have hX_ge4 : 4 ≤ X := by linarith
      have hm_ge_halfX : X / 2 ≤ (m : ℝ) := by linarith
      linarith
    have hbound2 : 2 * T * (n : ℝ) / ((p : ℝ) + 1) ≤
        16 * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * T := by
      have hns_pos : 0 < ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) := by positivity
      calc 2 * T * (n : ℝ) / ((p : ℝ) + 1)
          ≤ 2 * T * (n : ℝ) / (((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ) / 8) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp1_ge
        _ = 16 * ((n : ℝ) / ((n : ℝ) / (s : ℝ)) ^ (1 / 3 : ℝ)) * T := by ring
        _ = 16 * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * T := by
            rw [Real.div_rpow (le_of_lt hn_pos) (le_of_lt hs_pos_r)]
            have hn13 : (n : ℝ) ^ (1 / 3 : ℝ) ≠ 0 := ne_of_gt (by positivity)
            have hdiv : (n : ℝ) / ((n : ℝ) ^ (1 / 3 : ℝ) / (s : ℝ) ^ (1 / 3 : ℝ)) =
                (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) := by
              rw [div_div_eq_mul_div, div_eq_iff hn13, mul_right_comm, ← Real.rpow_add hn_pos]
              norm_num
            rw [hdiv]; ring
    calc (W.card : ℝ) ≤ 2 * T * (n : ℝ) / ((p : ℝ) + 1) := hbound1
      _ ≤ 16 * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * T := hbound2
      _ ≤ 16 * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) *
            (K_T * (Real.log (2 * (s : ℝ))) ^ A) := by gcongr
      _ = C * (n : ℝ) ^ (2 / 3 : ℝ) * (s : ℝ) ^ (1 / 3 : ℝ) * (Real.log (2 * (s : ℝ))) ^ A := by
          dsimp only [C]; ring

/-- Direct corollary: `ColoringLemmaStatement` implies the full Hàn–Rödl–Szabó
density Folkman bound (`density-folkman.md`). -/
theorem densityFolkman_of_coloringLemma (hcol : ColoringLemmaStatement) :
    ∃ B : ℕ, 0 < B ∧ ∀ r k : ℕ, 2 ≤ r → 2 ≤ k →
      ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
        r ∣ n ∧
        r * (k - 1) + 1 ≤ n ∧
        (n : ℝ) ≤ (B : ℝ) * (r : ℝ) ^ 3 * (k : ℝ) * (Real.log (2 * (k : ℝ))) ^ B ∧
        HasCliqueNum H k ∧
        DensityFolkmanGraph H r k ∧
        VertexFolkmanGraph H r k :=
  densityFolkman_of_uniformHitting (uniformHitting_of_coloringLemma hcol)

/-- Direct corollary: `ColoringLemmaStatement` implies the literal disproof of
Hàn–Rödl–Szabó Conjecture 1 for every `r ≥ 2` and `ε ∈ (0, 1)`. -/
theorem han_rodl_szabo_conjecture1_disproof_of_coloringLemma (hcol : ColoringLemmaStatement) :
    ∀ r : ℕ, 2 ≤ r → ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∃ K₀ : ℕ, ∀ k : ℕ, K₀ ≤ k →
        ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
          r ∣ n ∧
          (n : ℝ) < (k : ℝ) ^ (2 - ε) ∧
          HasCliqueNum H k ∧
          DensityFolkmanGraph H r k ∧
          VertexFolkmanGraph H r k :=
  han_rodl_szabo_conjecture1_disproof_of_uniformHitting (uniformHitting_of_coloringLemma hcol)

end

end DensityFolkman
