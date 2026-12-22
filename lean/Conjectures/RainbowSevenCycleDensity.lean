import Conjectures.RainbowSevenCycleWalkCore
import Conjectures.RainbowSevenCycleFiveClique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The sharp seven-cycle density curve (`WALKS.md` §4, Question 1)

Proves:
1. `exists_unique_density_param`: For every `q ∈ (1/4, 1/2)`, there is a unique `s ∈ (0, 1/2)`
   satisfying `q = 1/2 - 3s² + 4s³`.
2. `fiveClique_density_upper`: Matching upper bound `χ_S(n, ⌊q n²⌋, C_7) ≤ (q - s³ + ε) n²`
   eventually, from the five-clique rainbow coloring (`RainbowSevenCycleFiveClique`).
3. `density_lower_of_cleaning`: Lower bound `M(n, ⌊q n²⌋) ≥ (q - s³ - ε) n²` eventually,
   from `weighted_walk_theorem`, `scalar_density_inversion_bound`, `strictMonoOn_densityFn`,
   and `WalkToCycleCleaningProp`.
4. `sharp_seven_cycle_density_curve_of_cleaning`: Combined `Filter.Tendsto` statement for both
   `M(n, ⌊q n²⌋) / n² → q - s³` and `χ_S(n, ⌊q n²⌋, C_7) / n² → q - s³` (`WALKS.md` Main Theorem).
-/

namespace RainbowSevenCycle

open Finset Filter Topology
open scoped Classical

/-! ## 1. Parameter inversion `q = 1/2 - 3s² + 4s³` -/

/-- The five-clique edge density curve `q(s) = 1/2 - 3s² + 4s³`. -/
noncomputable def densityCurve (s : ℝ) : ℝ :=
  1 / 2 - 3 * s ^ 2 + 4 * s ^ 3

lemma densityCurve_strictAntiOn : StrictAntiOn densityCurve (Set.Icc 0 (1 / 2)) := by
  intro x hx y hy hxy
  unfold densityCurve
  have hid : (1 / 2 - 3 * x ^ 2 + 4 * x ^ 3) - (1 / 2 - 3 * y ^ 2 + 4 * y ^ 3) =
      (y - x) * ((1 - 2 * y) * (2 * y + x) + (1 - 2 * x) * (2 * x + y)) := by ring
  have h1 : 0 ≤ (1 - 2 * y) * (2 * y + x) := by nlinarith [hx.1, hy.1, hy.2]
  have h2 : 0 < (1 - 2 * x) * (2 * x + y) := by nlinarith [hx.1, hx.2, hy.1, hy.2]
  nlinarith

/-- For every `q ∈ (1/4, 1/2)`, there exists a unique `s ∈ (0, 1/2)` with `q = 1/2 - 3s² + 4s³`. -/
theorem exists_unique_density_param {q : ℝ} (hq_lo : 1 / 4 < q) (hq_hi : q < 1 / 2) :
    ∃! s : ℝ, (0 < s ∧ s < 1 / 2) ∧ densityCurve s = q := by
  have hcont : ContinuousOn densityCurve (Set.Icc 0 (1 / 2)) := by
    unfold densityCurve; fun_prop
  have h0 : densityCurve 0 = 1 / 2 := by unfold densityCurve; norm_num
  have hhalf : densityCurve (1 / 2) = 1 / 4 := by unfold densityCurve; norm_num
  have hmem : q ∈ Set.Icc (densityCurve (1 / 2)) (densityCurve 0) := by
    rw [h0, hhalf]; exact ⟨le_of_lt hq_lo, le_of_lt hq_hi⟩
  obtain ⟨s, hsIcc, hsq⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  have hs_pos : 0 < s := by
    rcases eq_or_lt_of_le hsIcc.1 with rfl | hlt
    · rw [h0] at hsq; linarith
    · exact hlt
  have hs_lt : s < 1 / 2 := by
    rcases eq_or_lt_of_le hsIcc.2 with rfl | hlt
    · rw [hhalf] at hsq; linarith
    · exact hlt
  refine ⟨s, ⟨⟨hs_pos, hs_lt⟩, hsq⟩, ?_⟩
  rintro s' ⟨⟨hs'0, hs'1⟩, hs'q⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := densityCurve_strictAntiOn ⟨le_of_lt hs'0, le_of_lt hs'1⟩ hsIcc hlt; linarith
  · have := densityCurve_strictAntiOn hsIcc ⟨le_of_lt hs'0, le_of_lt hs'1⟩ hgt; linarith

/-! ## 2. Transporting graphs across `Equiv` -/

private lemma minRainbowColors_comap_le {X Y : Type*} [Fintype X] [Fintype Y]
    (f : X ≃ Y) (H : SimpleGraph X) (ℓ : ℕ) :
    minRainbowColors (H.comap f.symm) ℓ ≤ minRainbowColors H ℓ := by
  obtain ⟨col, hcol⟩ := exists_minRainbowColoring H ℓ
  apply minRainbowColors_le_of_coloring (col := fun x => col (Sym2.map f.symm x))
  intro c hc i j hij
  let c' : Fin ℓ → X := fun k => f.symm (c k)
  have hc' : IsSimpleCycle H ℓ c' :=
    ⟨hc.1, f.symm.injective.comp hc.2.1, fun k => hc.2.2 k⟩
  have hce : ∀ k, Sym2.map f.symm (cycleEdge c k) = cycleEdge c' k := fun k => rfl
  dsimp only at hij
  rw [hce i, hce j] at hij
  exact hcol c' hc' hij

/-- Relabeling a simple graph along an equivalence `e : α ≃ β` preserves edge count and `χ_ℓ`. -/
private lemma minRainbowColors_comap_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (G : SimpleGraph α) (ℓ : ℕ) :
    let G' : SimpleGraph β := G.comap e.symm
    G'.edgeFinset.card = G.edgeFinset.card ∧ minRainbowColors G' ℓ = minRainbowColors G ℓ := by
  intro G'
  let mapE : Sym2 α ≃ Sym2 β := {
    toFun := Sym2.map e
    invFun := Sym2.map e.symm
    left_inv := fun x => by
      induction x using Sym2.ind with
      | _ u v => change s(e.symm (e u), e.symm (e v)) = s(u, v); simp
    right_inv := fun x => by
      induction x using Sym2.ind with
      | _ u v => change s(e (e.symm u), e (e.symm v)) = s(u, v); simp
  }
  have hcard : G'.edgeFinset.card = G.edgeFinset.card := by
    have himg : G.edgeFinset.image mapE = G'.edgeFinset := by
      ext x
      simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
      induction x using Sym2.ind with
      | _ u v =>
          constructor
          · rintro ⟨y, hy, hyx⟩
            induction y using Sym2.ind with
            | _ a b =>
                change s(e a, e b) = s(u, v) at hyx
                rw [Sym2.eq_iff] at hyx
                rcases hyx with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · simpa [G'] using hy
                · simpa [G'] using hy.symm
          · intro huv
            refine ⟨s(e.symm u, e.symm v), huv, ?_⟩
            change s(e (e.symm u), e (e.symm v)) = s(u, v)
            simp
    rw [← himg, Finset.card_image_of_injective _ mapE.injective]
  have hle1 : minRainbowColors G' ℓ ≤ minRainbowColors G ℓ := minRainbowColors_comap_le e G ℓ
  have hle2 : minRainbowColors G ℓ ≤ minRainbowColors G' ℓ := by
    have heq : G'.comap e = G := by
      ext u v; simp [G']
    simpa [heq] using minRainbowColors_comap_le e.symm G' ℓ
  exact ⟨hcard, le_antisymm hle1 hle2⟩

/-! ## 3. Matching upper bound from five-clique construction (`WALKS.md` §4) -/

/-- Quantitative rounding approximations for the five-clique edge count and rainbow savings. -/
private lemma fiveClique_approx {s' : ℝ} (hs'_pos : 0 < s') (hs'_lt_half : s' < 1 / 2)
    {n : ℕ} (hn20 : 20 ≤ n) :
    let v₀ : ℕ := Nat.floor (s' ^ 2 * (n : ℝ))
    let a₁ : ℕ := Nat.floor (s' * (1 - s') * (n : ℝ))
    let c₂ : ℕ := n - (2 * v₀ + 2 * a₁)
    v₀ ≤ a₁ ∧ 2 * v₀ + 2 * a₁ + c₂ = n ∧
    |((fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card : ℝ) - densityCurve s' * (n : ℝ) ^ 2| ≤ 10 * (n : ℝ) ∧
    |((v₀ * a₁ + 2 * v₀.choose 2 : ℕ) : ℝ) - s' ^ 3 * (n : ℝ) ^ 2| ≤ 6 * (n : ℝ) := by
  intro v₀ a₁ c₂
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
    have : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    linarith
  have h1ms'_pos : 0 < 1 - s' := by linarith
  have hv₀_le_R : (v₀ : ℝ) ≤ s' ^ 2 * n := Nat.floor_le (by positivity)
  have hv₀_gt_R : s' ^ 2 * n - 1 < (v₀ : ℝ) := by linarith [Nat.lt_floor_add_one (s' ^ 2 * n)]
  have ha₁_le_R : (a₁ : ℝ) ≤ s' * (1 - s') * n := Nat.floor_le (by positivity)
  have ha₁_gt_R : s' * (1 - s') * n - 1 < (a₁ : ℝ) := by linarith [Nat.lt_floor_add_one (s' * (1 - s') * n)]
  have hva : v₀ ≤ a₁ := by
    apply Nat.floor_mono
    have : s' ^ 2 ≤ s' * (1 - s') := by nlinarith
    exact mul_le_mul_of_nonneg_right this (le_of_lt hn_pos)
  have hsum_le_n : 2 * v₀ + 2 * a₁ ≤ n := by
    have hR : ((2 * v₀ + 2 * a₁ : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast
      have : 2 * (s' ^ 2 * n) + 2 * (s' * (1 - s') * n) = 2 * s' * n := by ring
      nlinarith
    exact_mod_cast hR
  have hN_eq : 2 * v₀ + 2 * a₁ + c₂ = n := by omega
  have hc₂_R : (c₂ : ℝ) = (n : ℝ) - 2 * (v₀ : ℝ) - 2 * (a₁ : ℝ) := by
    have : ((2 * v₀ + 2 * a₁ + c₂ : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hN_eq
    push_cast at this; linarith
  have h2ch : ∀ k : ℕ, (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
    intro k
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self k with ⟨r, hr⟩
    have hdiv : k * (k - 1) / 2 = r := by omega
    rw [hdiv]
    cases k with
    | zero =>
        have hr0 : r = 0 := by omega
        rw [hr0]; simp
    | succ k' =>
        have hcast : (((k' + 1) * k' : ℕ) : ℝ) = ((r + r : ℕ) : ℝ) := by exact_mod_cast hr
        push_cast at hcast ⊢; linarith
  have hE0_real : ((fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card : ℝ) =
      (v₀ : ℝ) * ((v₀ : ℝ) - 1) + (a₁ : ℝ) * ((a₁ : ℝ) - 1) +
      (c₂ : ℝ) * ((c₂ : ℝ) - 1) / 2 + 2 * (v₀ : ℝ) * (a₁ : ℝ) + 2 * (a₁ : ℝ) * (c₂ : ℝ) := by
    rw [fiveCliqueGraph_edgeCount]; push_cast [h2ch]; ring
  let δv : ℝ := s' ^ 2 * n - (v₀ : ℝ)
  let δa : ℝ := s' * (1 - s') * n - (a₁ : ℝ)
  have hδv : 0 ≤ δv ∧ δv ≤ 1 := ⟨by dsimp only [δv]; linarith, by dsimp only [δv]; linarith⟩
  have hδa : 0 ≤ δa ∧ δa ≤ 1 := ⟨by dsimp only [δa]; linarith, by dsimp only [δa]; linarith⟩
  have hs'2_le : s' ^ 2 ≤ 1 / 4 := by
    have := mul_le_mul (le_of_lt hs'_lt_half) (le_of_lt hs'_lt_half) (le_of_lt hs'_pos) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith [sq s']
  have hs'2_nn : 0 ≤ s' ^ 2 := sq_nonneg s'
  have hδv2_le : δv ^ 2 ≤ 1 := by
    have := mul_le_mul hδv.2 hδv.2 hδv.1 (by norm_num : (0 : ℝ) ≤ 1); linarith [sq δv]
  have hδa2_le : δa ^ 2 ≤ 1 := by
    have := mul_le_mul hδa.2 hδa.2 hδa.1 (by norm_num : (0 : ℝ) ≤ 1); linarith [sq δa]
  have hδva_le : δv * δa ≤ 1 := by
    have := mul_le_mul hδv.2 hδa.2 hδa.1 (by norm_num : (0 : ℝ) ≤ 1); linarith
  have hδv2_nn : 0 ≤ δv ^ 2 := sq_nonneg δv
  have hδa2_nn : 0 ≤ δa ^ 2 := sq_nonneg δa
  have hδva_nn : 0 ≤ δv * δa := mul_nonneg hδv.1 hδa.1
  have hE0_approx : |((fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card : ℝ) - densityCurve s' * (n : ℝ) ^ 2| ≤ 10 * (n : ℝ) := by
    have hv_eq : (v₀ : ℝ) = s' ^ 2 * n - δv := by dsimp only [δv]; ring
    have ha_eq : (a₁ : ℝ) = s' * (1 - s') * n - δa := by dsimp only [δa]; ring
    have hc_eq : (c₂ : ℝ) = (1 - 2 * s') * n + 2 * δv + 2 * δa := by rw [hc₂_R, hv_eq, ha_eq]; ring
    have hdiff : ((fiveCliqueGraph v₀ a₁ c₂).edgeFinset.card : ℝ) - densityCurve s' * (n : ℝ) ^ 2 =
        n * ((2 - 2 * s' - 4 * s' ^ 2) * δv + (2 * s' - 4 * s' ^ 2) * δa - 1 / 2) +
        (3 * δv ^ 2 + 2 * δv * δa - δa ^ 2) := by
      rw [hE0_real, hv_eq, ha_eq, hc_eq]; unfold densityCurve; ring
    rw [hdiff]
    have hc1_nn : 0 ≤ 2 - 2 * s' - 4 * s' ^ 2 := by linarith
    have hc1_le : 2 - 2 * s' - 4 * s' ^ 2 ≤ 2 := by linarith
    have hc2_nn : 0 ≤ 2 * s' - 4 * s' ^ 2 := by
      have : 2 * s' - 4 * s' ^ 2 = 2 * s' * (1 - 2 * s') := by ring
      rw [this]; exact mul_nonneg (by linarith) (by linarith)
    have hc2_le : 2 * s' - 4 * s' ^ 2 ≤ 1 := by linarith
    have ht1_nn : 0 ≤ (2 - 2 * s' - 4 * s' ^ 2) * δv := mul_nonneg hc1_nn hδv.1
    have ht1_le : (2 - 2 * s' - 4 * s' ^ 2) * δv ≤ 2 := by
      have := mul_le_mul hc1_le hδv.2 hδv.1 (by norm_num : (0 : ℝ) ≤ 2); linarith
    have ht2_nn : 0 ≤ (2 * s' - 4 * s' ^ 2) * δa := mul_nonneg hc2_nn hδa.1
    have ht2_le : (2 * s' - 4 * s' ^ 2) * δa ≤ 1 := by
      have := mul_le_mul hc2_le hδa.2 hδa.1 (by norm_num : (0 : ℝ) ≤ 1); linarith
    have h1 : |(2 - 2 * s' - 4 * s' ^ 2) * δv + (2 * s' - 4 * s' ^ 2) * δa - 1 / 2| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |3 * δv ^ 2 + 2 * δv * δa - δa ^ 2| ≤ 5 := by
      rw [abs_le]; constructor <;> linarith
    have htri := abs_add_le
      (n * ((2 - 2 * s' - 4 * s' ^ 2) * δv + (2 * s' - 4 * s' ^ 2) * δa - 1 / 2))
      (3 * δv ^ 2 + 2 * δv * δa - δa ^ 2)
    rw [abs_mul, abs_of_pos hn_pos] at htri
    have hmul1 : (n : ℝ) * |(2 - 2 * s' - 4 * s' ^ 2) * δv + (2 * s' - 4 * s' ^ 2) * δa - 1 / 2| ≤
        (n : ℝ) * 5 := mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
    linarith
  have hSave_approx : |((v₀ * a₁ + 2 * v₀.choose 2 : ℕ) : ℝ) - s' ^ 3 * (n : ℝ) ^ 2| ≤ 6 * (n : ℝ) := by
    have hsave_R : ((v₀ * a₁ + 2 * v₀.choose 2 : ℕ) : ℝ) =
        (v₀ : ℝ) * (a₁ : ℝ) + (v₀ : ℝ) * ((v₀ : ℝ) - 1) := by
      push_cast [h2ch]; ring
    have hv_eq : (v₀ : ℝ) = s' ^ 2 * n - δv := by dsimp only [δv]; ring
    have ha_eq : (a₁ : ℝ) = s' * (1 - s') * n - δa := by dsimp only [δa]; ring
    have hdiff : ((v₀ * a₁ + 2 * v₀.choose 2 : ℕ) : ℝ) - s' ^ 3 * (n : ℝ) ^ 2 =
        n * (-(s' * (1 + s') * δv + s' ^ 2 * δa + s' ^ 2)) + (δv ^ 2 + δv * δa + δv) := by
      rw [hsave_R, hv_eq, ha_eq]; ring
    rw [hdiff]
    have hp1_nn : 0 ≤ s' * (1 + s') * δv := mul_nonneg (mul_nonneg (le_of_lt hs'_pos) (by linarith)) hδv.1
    have hp1_le : s' * (1 + s') * δv ≤ 1 := by
      have ha : s' * (1 + s') ≤ 1 := by
        have := mul_le_mul (le_of_lt hs'_lt_half) (show 1 + s' ≤ 2 by linarith)
          (by linarith) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        linarith
      have := mul_le_mul ha hδv.2 hδv.1 (by norm_num : (0 : ℝ) ≤ 1); linarith
    have hp2_nn : 0 ≤ s' ^ 2 * δa := mul_nonneg hs'2_nn hδa.1
    have hp2_le : s' ^ 2 * δa ≤ 1 := by
      have := mul_le_mul hs'2_le hδa.2 hδa.1 (by norm_num : (0 : ℝ) ≤ 1 / 4); linarith
    have h1 : |-(s' * (1 + s') * δv + s' ^ 2 * δa + s' ^ 2)| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |δv ^ 2 + δv * δa + δv| ≤ 3 := by
      rw [abs_le]; constructor <;> linarith
    have htri := abs_add_le (n * (-(s' * (1 + s') * δv + s' ^ 2 * δa + s' ^ 2))) (δv ^ 2 + δv * δa + δv)
    rw [abs_mul, abs_of_pos hn_pos] at htri
    have hmul1 : (n : ℝ) * |-(s' * (1 + s') * δv + s' ^ 2 * δa + s' ^ 2)| ≤ (n : ℝ) * 3 :=
      mul_le_mul_of_nonneg_left h1 (le_of_lt hn_pos)
    linarith
  exact ⟨hva, hN_eq, hE0_approx, hSave_approx⟩

/-- Upper bound of `WALKS.md` §4: for `1/4 < q < 1/2`, `s ∈ (0, 1/2)` with `q = densityCurve s`,
and any `ε > 0`, eventually there exists an `n`-vertex graph with `⌊q n²⌋` edges and
`χ_S(n, ⌊q n²⌋, C_7) ≤ (q - s³ + ε) n²`. -/
theorem fiveClique_density_upper {q s : ℝ} (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hq : q = densityCurve s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀,
      (∃ G : SimpleGraph (Fin n), G.edgeFinset.card = Nat.floor (q * (n : ℝ) ^ 2)) ∧
      (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) ≤ (q - s ^ 3 + ε) * (n : ℝ) ^ 2 := by
  let pal : ℝ → ℝ := fun x => densityCurve x - x ^ 3
  have hcont : ContinuousAt pal s := by unfold pal densityCurve; fun_prop
  have hopen : ∀ᶠ x in nhds s, |pal x - pal s| < ε / 2 :=
    Metric.tendsto_nhds.mp hcont.tendsto (ε / 2) (by positivity)
  rw [Metric.eventually_nhds_iff] at hopen
  obtain ⟨δ, hδ_pos, hδ⟩ := hopen
  let s' : ℝ := s - min (s / 2) (δ / 2)
  have hs'_pos : 0 < s' := by
    have : min (s / 2) (δ / 2) ≤ s / 2 := min_le_left _ _
    dsimp only [s']; linarith
  have hs'_lt_s : s' < s := by
    have : 0 < min (s / 2) (δ / 2) := lt_min (by linarith) (by linarith)
    dsimp only [s']; linarith
  have hs'_lt_half : s' < 1 / 2 := by linarith
  have hdist : dist s' s < δ := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    have : min (s / 2) (δ / 2) ≤ δ / 2 := min_le_right _ _
    dsimp only [s']; linarith
  have hpal_close : pal s' < q - s ^ 3 + ε / 2 := by
    have := hδ hdist
    have hps : pal s = q - s ^ 3 := by dsimp only [pal]; rw [hq]
    rw [hps, abs_lt] at this
    linarith
  have hq'_gt : q < densityCurve s' := by
    rw [hq]
    exact densityCurve_strictAntiOn ⟨le_of_lt hs'_pos, le_of_lt hs'_lt_half⟩
      ⟨le_of_lt hs0, le_of_lt hs1⟩ hs'_lt_s
  let gap : ℝ := densityCurve s' - q
  have hgap_pos : 0 < gap := sub_pos.mpr hq'_gt
  let N₀ : ℕ := max 20 (max (Nat.ceil (20 / gap) + 1) (Nat.ceil (20 / (ε / 2)) + 1))
  refine ⟨N₀, fun n hn => ?_⟩
  have hn20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let v₀ : ℕ := Nat.floor (s' ^ 2 * (n : ℝ))
  let a₁ : ℕ := Nat.floor (s' * (1 - s') * (n : ℝ))
  let c₂ : ℕ := n - (2 * v₀ + 2 * a₁)
  let G0 := fiveCliqueGraph v₀ a₁ c₂
  obtain ⟨hva, hN_eq, hE0_approx, hSave_approx⟩ := fiveClique_approx hs'_pos hs'_lt_half hn20
  have hn_gap : 20 / gap < (n : ℝ) := by
    have h1 : Nat.ceil (20 / gap) + 1 ≤ n :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have h2 : (Nat.ceil (20 / gap) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (20 / gap)]
  have h10_lt_gap : 10 * (n : ℝ) < gap * (n : ℝ) ^ 2 := by
    have h20 : 20 < gap * (n : ℝ) := (div_lt_iff₀ hgap_pos).mp hn_gap |>.trans_eq (mul_comm _ _)
    calc
      10 * (n : ℝ) < 20 * (n : ℝ) := by linarith
      _ < gap * (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right h20 hn_pos
      _ = gap * (n : ℝ) ^ 2 := by ring
  have hq_gt_quarter : 1 / 4 < q := by
    rw [hq]
    have := densityCurve_strictAntiOn ⟨le_of_lt hs0, le_of_lt hs1⟩ ⟨by norm_num, le_rfl⟩ hs1
    have hhalf : densityCurve (1 / 2) = 1 / 4 := by unfold densityCurve; norm_num
    linarith
  have hE_ge_q : Nat.floor (q * (n : ℝ) ^ 2) ≤ G0.edgeFinset.card := by
    have hq_nn : 0 ≤ q * (n : ℝ) ^ 2 := by positivity
    have hleR : (Nat.floor (q * (n : ℝ) ^ 2) : ℝ) ≤ (G0.edgeFinset.card : ℝ) := by
      have hfl := Nat.floor_le hq_nn
      have hlo := (abs_le.mp hE0_approx).1
      have hgap_exp : gap * (n : ℝ) ^ 2 = densityCurve s' * (n : ℝ) ^ 2 - q * (n : ℝ) ^ 2 := by
        dsimp only [gap]; ring
      linarith
    exact_mod_cast hleR
  let eqv : Fin (2 * v₀ + 2 * a₁ + c₂) ≃ Fin n := finCongr hN_eq
  let G1 : SimpleGraph (Fin n) := G0.comap eqv.symm
  have hG1 := minRainbowColors_comap_equiv eqv G0 7
  obtain ⟨H, hHG1, hHcard⟩ := exists_subgraph_of_card_le G1 (e := Nat.floor (q * (n : ℝ) ^ 2))
    (le_of_le_of_eq hE_ge_q (by convert hG1.1.symm))
  refine ⟨⟨H, hHcard⟩, ?_⟩
  have hchi_le : chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) ≤ minRainbowColors G0 7 := by
    have h1 : chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) ≤ minRainbowColors H 7 :=
      Nat.sInf_le ⟨H, hHcard, rfl⟩
    have h2 : minRainbowColors H 7 ≤ minRainbowColors G1 7 := minRainbowColors_mono hHG1 7
    have hG1_chi : minRainbowColors G1 7 = minRainbowColors G0 7 := hG1.2
    omega
  have hG0_pos : 0 < G0.edgeFinset.card := by
    have h20 : (20 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn20
    have hn2 : (400 : ℝ) ≤ (n : ℝ) ^ 2 := by
      have := mul_le_mul h20 h20 (by norm_num : (0 : ℝ) ≤ 20) (le_of_lt hn_pos)
      linarith [sq (n : ℝ)]
    have h1 : ((1 : ℕ) : ℝ) ≤ q * (n : ℝ) ^ 2 := by
      have := mul_le_mul (le_of_lt hq_gt_quarter) hn2 (by norm_num : (0 : ℝ) ≤ 400) (by linarith)
      norm_num; linarith
    have hfl : 1 ≤ Nat.floor (q * (n : ℝ) ^ 2) := Nat.le_floor h1
    omega
  have hcol0 := fiveCliqueGraph_minRainbowColors_le hva hG0_pos
  have hchi_nat : chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) ≤
      G0.edgeFinset.card - (v₀ * a₁ + 2 * v₀.choose 2) := le_trans hchi_le hcol0
  have hsave_le_E : v₀ * a₁ + 2 * v₀.choose 2 ≤ G0.edgeFinset.card := by
    dsimp only [G0]; rw [fiveCliqueGraph_edgeCount]
    have h2va : 2 * v₀ * a₁ = v₀ * a₁ + v₀ * a₁ := by ring
    omega
  have hchi_real : (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) ≤
      (G0.edgeFinset.card : ℝ) - ((v₀ * a₁ + 2 * v₀.choose 2 : ℕ) : ℝ) := by
    have hcast : (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) ≤
        ((G0.edgeFinset.card - (v₀ * a₁ + 2 * v₀.choose 2) : ℕ) : ℝ) := Nat.cast_le.mpr hchi_nat
    rwa [Nat.cast_sub hsave_le_E] at hcast
  have hn_eps : 20 / (ε / 2) < (n : ℝ) := by
    have h1 : Nat.ceil (20 / (ε / 2)) + 1 ≤ n :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    have h2 : (Nat.ceil (20 / (ε / 2)) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
    linarith [Nat.le_ceil (20 / (ε / 2))]
  have h16_lt_eps : 16 * (n : ℝ) < (ε / 2) * (n : ℝ) ^ 2 := by
    have h20 : 20 < (ε / 2) * (n : ℝ) := (div_lt_iff₀ (by positivity)).mp hn_eps |>.trans_eq (mul_comm _ _)
    calc
      16 * (n : ℝ) < 20 * (n : ℝ) := by linarith
      _ < (ε / 2) * (n : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_right h20 hn_pos
      _ = (ε / 2) * (n : ℝ) ^ 2 := by ring
  have hE_hi := (abs_le.mp hE0_approx).2
  have hS_lo := (abs_le.mp hSave_approx).1
  dsimp only [pal] at hpal_close
  have hmul_pal : (densityCurve s' - s' ^ 3) * (n : ℝ) ^ 2 ≤ (q - s ^ 3 + ε / 2) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_of_lt hpal_close) (sq_nonneg _)
  have hexp1 : (densityCurve s' - s' ^ 3) * (n : ℝ) ^ 2 =
      densityCurve s' * (n : ℝ) ^ 2 - s' ^ 3 * (n : ℝ) ^ 2 := by ring
  have hexp2 : (q - s ^ 3 + ε) * (n : ℝ) ^ 2 =
      (q - s ^ 3 + ε / 2) * (n : ℝ) ^ 2 + (ε / 2) * (n : ℝ) ^ 2 := by ring
  linarith

/-! ## 4. Matching lower bound from Weighted Walk Theorem + Cleaning (`WALKS.md` §4) -/

/-- Lower bound of `WALKS.md` §4 conditional on `WalkToCycleCleaningProp`:
for `1/4 < q < 1/2`, `s ∈ (0, 1/2)` with `q = densityCurve s`, and `ε > 0`, eventually
every `n`-vertex graph with `⌊q n²⌋` edges has `maxCompatible G 7 ≥ (q - s³ - ε) n²`. -/
theorem density_lower_of_cleaning (hclean : WalkToCycleCleaningProp)
    {q s : ℝ} (hq_lo : 1 / 4 < q) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hq : q = densityCurve s) {ε : ℝ} (hε : 0 < ε) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ G : SimpleGraph (Fin n),
      G.edgeFinset.card = Nat.floor (q * (n : ℝ) ^ 2) →
      (q - s ^ 3 - ε) * (n : ℝ) ^ 2 ≤ (maxCompatible G 7 : ℝ) := by
  -- Set target loss cap `a₁ = min (s³ + ε / 2) (1 / 8)` if `s³ + ε/2 < 1/8`; handle `s³ + ε/2 ≥ 1/8` cleanly!
  let δ₀ : ℝ := 1 / 2 - q
  have hδ₀_eq : δ₀ = 3 * s ^ 2 - 4 * s ^ 3 := by dsimp only [δ₀]; rw [hq]; unfold densityCurve; ring
  have hs3_lt : s ^ 3 < 1 / 8 := by nlinarith [sq_nonneg s]
  let a₁ : ℝ := min (s ^ 3 + ε / 2) ((s ^ 3 + 1 / 8) / 2)
  have ha₁_gt : s ^ 3 < a₁ := lt_min (by linarith) (by linarith)
  have ha₁_le_eps : a₁ ≤ s ^ 3 + ε / 2 := min_le_left _ _
  have ha₁_lt_eighth : a₁ < 1 / 8 := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  -- By `strictMonoOn_densityFn`, `3 a₁^{2/3} - 4 a₁ > 3 (s³)^{2/3} - 4 s³ = δ₀`!
  have hs3_pow : (s ^ 3) ^ ((2 : ℝ) / 3) = s ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hs0)]; norm_num
  have hgap : δ₀ < 3 * a₁ ^ ((2 : ℝ) / 3) - 4 * a₁ := by
    have hmono := strictMonoOn_densityFn ⟨by positivity, le_of_lt hs3_lt⟩
      ⟨by linarith [pow_pos hs0 3], le_of_lt ha₁_lt_eighth⟩ ha₁_gt
    dsimp only at hmono
    rw [hs3_pow] at hmono
    linarith
  let η : ℝ := min ((3 * a₁ ^ ((2 : ℝ) / 3) - 4 * a₁ - δ₀) / 4) (min ((q - 1 / 4) / 4) (ε / 4))
  have hη_pos : 0 < η := lt_min (by linarith) (lt_min (by linarith) (by positivity))
  obtain ⟨n₁, hn₁⟩ := hclean η hη_pos
  let n₀ : ℕ := max n₁ (Nat.ceil (Real.sqrt (2 / η)) + 2)
  refine ⟨n₀, fun n hn G hGcard => ?_⟩
  have hn_ge1 : n₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 2 ≤ n := le_trans (by omega) (le_trans (le_max_right _ _) hn)
    positivity
  have hinv_le : 1 / (n : ℝ) ^ 2 ≤ η / 2 := by
    have h1 : Real.sqrt (2 / η) < (n : ℝ) := by
      have : (Nat.ceil (Real.sqrt (2 / η)) : ℝ) + 2 ≤ (n : ℝ) := by
        exact_mod_cast (le_trans (le_max_right _ _) hn)
      linarith [Nat.le_ceil (Real.sqrt (2 / η))]
    have h2 : 2 / η < (n : ℝ) ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 / η)]) h1
      rwa [Real.sq_sqrt (by positivity)] at this
    rw [div_le_div_iff₀ (sq_pos_of_pos hn_pos) (by positivity)]
    have := (div_lt_iff₀ hη_pos).mp h2
    linarith
  obtain ⟨H, hHG, hHdel, hHclean⟩ := hn₁ n hn_ge1 G
  -- Uniform vertex weights `w i = 1 / n`
  let w : Fin n → ℝ := fun _ => 1 / (n : ℝ)
  have hw_nn : ∀ i, 0 ≤ w i := fun _ => by positivity
  have hw_sum : ∑ i : Fin n, w i = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  -- Compute `edgeWeight H w = H.edgeFinset.card / n²`!
  have hQH_eq : edgeWeight H w = (H.edgeFinset.card : ℝ) / (n : ℝ) ^ 2 := by
    unfold edgeWeight
    have hshake : (∑ i : Fin n, (H.degree i : ℝ)) = 2 * (H.edgeFinset.card : ℝ) := by
      exact_mod_cast H.sum_degrees_eq_twice_card_edges
    have hsum : ∑ i : Fin n, ∑ _j ∈ H.neighborFinset i, w i * w _j =
        (∑ i : Fin n, (H.degree i : ℝ)) / (n : ℝ) ^ 2 := by
      have h1 : ∀ i : Fin n, ∑ _j ∈ H.neighborFinset i, (1 / (n : ℝ)) * (1 / (n : ℝ)) =
          (H.degree i : ℝ) / (n : ℝ) ^ 2 := by
        intro i
        simp only [Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree, nsmul_eq_mul]
        ring
      simp_rw [w, h1, ← Finset.sum_div]
    rw [hsum, hshake]; ring
  have hH_ge : (q - η - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 ≤ (H.edgeFinset.card : ℝ) := by
    have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
    have hcard_split : (G.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card = G.edgeFinset.card :=
      Finset.card_sdiff_add_card_eq_card hsub
    have hcast : ((G.edgeFinset \ H.edgeFinset).card : ℝ) + (H.edgeFinset.card : ℝ) =
        (G.edgeFinset.card : ℝ) := by exact_mod_cast hcard_split
    have hG_ge : q * (n : ℝ) ^ 2 - 1 < (G.edgeFinset.card : ℝ) := by
      rw [hGcard]; linarith [Nat.lt_floor_add_one (q * (n : ℝ) ^ 2)]
    have hmul : (q - η - 1 / (n : ℝ) ^ 2) * (n : ℝ) ^ 2 = q * (n : ℝ) ^ 2 - η * (n : ℝ) ^ 2 - 1 := by
      have hn2 : (n : ℝ) ^ 2 ≠ 0 := ne_of_gt (sq_pos_of_pos hn_pos)
      field_simp
    linarith
  have hQH_ge : q - η - 1 / (n : ℝ) ^ 2 ≤ edgeWeight H w := by
    rw [hQH_eq, le_div_iff₀ (sq_pos_of_pos hn_pos)]; linarith
  have hQH_gt : 1 / 4 < edgeWeight H w := by
    have hη_q : η ≤ (q - 1 / 4) / 4 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  -- Apply `weighted_walk_theorem` to `(H, w)`!
  obtain ⟨m, F, ⟨hm_ge, hm_le1⟩, hD_nn, hFsub, hFwalk, hFwt⟩ :=
    weighted_walk_theorem H hw_nn hw_sum hQH_gt
  let u := 1 - m
  let T := u / 2 * (u + Real.sqrt (1 / 2 - edgeWeight H w - u + u ^ 2))
  -- Show `T ≤ a₁` via `scalar_density_inversion_bound` + `strictMonoOn_densityFn`!
  have hu0 : 0 ≤ u := by dsimp only [u]; linarith
  have hT_bound := threshold_T_bound hQH_gt hu0 (by dsimp only [u]; linarith) hD_nn (rfl : T = _)
  have hT_le_eighth : T ≤ 1 / 8 := by linarith [Real.sqrt_nonneg (edgeWeight H w - 1 / 4)]
  have hT_nn : 0 ≤ T := mul_nonneg (by linarith) (add_nonneg hu0 (Real.sqrt_nonneg _))
  have hδH_nn : 0 ≤ 1 / 2 - edgeWeight H w := by
    have h2 := two_mul_edgeWeight_le H hw_nn
    rw [hw_sum] at h2
    have hsq : 0 ≤ ∑ i : Fin n, (w i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    linarith
  have hinv_T := scalar_density_inversion_bound hu0 hδH_nn hD_nn (rfl : T = _)
  have hδH_lt : 1 / 2 - edgeWeight H w < 3 * a₁ ^ ((2 : ℝ) / 3) - 4 * a₁ := by
    have hη1 : η ≤ (3 * a₁ ^ ((2 : ℝ) / 3) - 4 * a₁ - δ₀) / 4 := min_le_left _ _
    dsimp only [δ₀] at hη1; linarith
  have hT_le_a₁ : T ≤ a₁ := by
    by_contra hgt; push Not at hgt
    have hmono := strictMonoOn_densityFn ⟨by linarith [pow_pos hs0 3], le_of_lt ha₁_lt_eighth⟩
      ⟨hT_nn, hT_le_eighth⟩ hgt
    linarith
  -- Show `F` is a 7-compatible family in `G`!
  have hFcompat : IsCompatibleFamily G 7 F := by
    refine ⟨hFsub.trans (SimpleGraph.edgeFinset_mono hHG), fun e₁ h1 e₂ h2 hne => ?_⟩
    exact hHclean e₁ (hFsub h1) e₂ (hFsub h2) hne (hFwalk e₁ h1 e₂ h2 hne)
  have hFcard_le : (F.card : ℝ) ≤ (maxCompatible G 7 : ℝ) :=
    Nat.cast_le.mpr (card_le_maxCompatible hFcompat)
  have hFwt_eq : ∑ e ∈ F, sym2Weight w e = (F.card : ℝ) / (n : ℝ) ^ 2 := by
    have hpt : ∀ e ∈ F, sym2Weight w e = 1 / (n : ℝ) ^ 2 := by
      intro e _; induction e using Sym2.ind with | _ u v => simp [sym2Weight, w]; ring
    rw [Finset.sum_congr rfl hpt, Finset.sum_const, nsmul_eq_mul]; ring
  rw [hFwt_eq] at hFwt
  have hFcard_ge : (edgeWeight H w - T) * (n : ℝ) ^ 2 ≤ (F.card : ℝ) := by
    exact (le_div_iff₀ (sq_pos_of_pos hn_pos)).mp hFwt
  have hη_eps : η ≤ ε / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hfinal : q - s ^ 3 - ε ≤ edgeWeight H w - T := by linarith
  have hmul : (q - s ^ 3 - ε) * (n : ℝ) ^ 2 ≤ (edgeWeight H w - T) * (n : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right hfinal (sq_nonneg (n : ℝ))
  linarith

/-! ## 5. Main Density Curve Theorem (`WALKS.md`, Question 1) -/

/-- **Main Density Theorem (`WALKS.md`, Question 1)** (conditional on `WalkToCycleCleaningProp`,
discharged unconditionally in `Conjectures.RainbowSevenCycle`):
For fixed `1/4 < q < 1/2` and `s ∈ (0, 1/2)` satisfying `q = 1/2 - 3s² + 4s³`,
both `M(n, ⌊q n²⌋) / n²` and `χ_S(n, ⌊q n²⌋, C_7) / n²` converge to `q - s³` as `n → ∞`. -/
theorem sharp_seven_cycle_density_curve_of_cleaning (hclean : WalkToCycleCleaningProp)
    {q s : ℝ} (hq_lo : 1 / 4 < q) (hs0 : 0 < s) (hs1 : s < 1 / 2)
    (hq : q = densityCurve s) :
    Tendsto (fun n : ℕ => (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3)) ∧
    Tendsto (fun n : ℕ => (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2)
      atTop (nhds (q - s ^ 3)) := by
  have hboth : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      |(M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 - (q - s ^ 3)| < ε ∧
      |(chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 - (q - s ^ 3)| < ε := by
    intro ε hε
    obtain ⟨n₁, hn₁⟩ := fiveClique_density_upper hs0 hs1 hq (by positivity : 0 < ε / 2)
    obtain ⟨n₂, hn₂⟩ := density_lower_of_cleaning hclean hq_lo hs0 hs1 hq (by positivity : 0 < ε / 2)
    rw [Filter.eventually_atTop]
    refine ⟨max 1 (max n₁ n₂), fun n hn => ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := by
      have : 1 ≤ n := le_trans (le_max_left _ _) hn; positivity
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := sq_pos_of_pos hn_pos
    obtain ⟨hne, hchi_hi⟩ := hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn)
    have hM_le_chi : (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) ≤
        (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) :=
      Nat.cast_le.mpr (minMaxCompatible_le_minRainbowPalette hne)
    -- Lower bound on `M7`: `M7` is attained by some graph `G` with `⌊q n²⌋` edges!
    have hM_lo : (q - s ^ 3 - ε / 2) * (n : ℝ) ^ 2 ≤ (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) := by
      have hset_ne : {k : ℕ | ∃ G : SimpleGraph (Fin n),
          G.edgeFinset.card = Nat.floor (q * (n : ℝ) ^ 2) ∧ maxCompatible G 7 = k}.Nonempty := by
        obtain ⟨G, hG⟩ := hne; exact ⟨maxCompatible G 7, G, hG, rfl⟩
      obtain ⟨G, hGcard, hGk⟩ := Nat.sInf_mem hset_ne
      have hM_eq : M7 n (Nat.floor (q * (n : ℝ) ^ 2)) = maxCompatible G 7 := hGk.symm
      rw [hM_eq]
      exact hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) G hGcard
    have hM_div_lo : q - s ^ 3 - ε / 2 ≤ (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 :=
      (le_div_iff₀ hn2_pos).mpr hM_lo
    have hchi_div_hi : (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 ≤ q - s ^ 3 + ε / 2 :=
      (div_le_iff₀ hn2_pos).mpr hchi_hi
    have hM_div_le : (M7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 ≤
        (chiS7 n (Nat.floor (q * (n : ℝ) ^ 2)) : ℝ) / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right hM_le_chi (le_of_lt hn2_pos)
    constructor
    · rw [abs_lt]; constructor <;> linarith
    · rw [abs_lt]; constructor <;> linarith
  constructor
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hboth ε hε)
    exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).1⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hboth ε hε)
    exact ⟨N, fun n hn => by rw [Real.dist_eq]; exact (hN n hn).2⟩

end RainbowSevenCycle
