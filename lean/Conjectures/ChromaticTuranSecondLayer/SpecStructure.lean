import Conjectures.ChromaticTuranSecondLayer.Structure

/-!
# Bounded structure of the spectral maximizers
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

section

variable {V : Type} [Fintype V] {r s : ℕ} {G : SimpleGraph V}

/-- The error constant of the spectral bound. -/
noncomputable def specConst (r f₀ : ℕ) (A : ℝ) : ℝ :=
  18 * f₀ + 9 * f₀ * (A + f₀) + 9 * (f₀ : ℝ) ^ 2 + 18 * r * (f₀ : ℝ) ^ 2

lemma specConst_nonneg (r f₀ : ℕ) {A : ℝ} (hA : 0 ≤ A) : 0 ≤ specConst r f₀ A := by
  unfold specConst; positivity

/-- The spectral bound for a maximizer, with the eigenvector eliminated. -/
lemma rho_bound [Nonempty V] (h : SpecMax r s G) (hr : 2 ≤ r) (F : Frame r G) {A : ℝ}
    (hA : 0 ≤ A) (hlow : dens r * Fintype.card V - A ≤ rho G)
    (hn : 10 * A ≤ Fintype.card V)
    (hf : 1000 * (#F.exc : ℝ) ≤ Fintype.card V) (hs : 1000 * (#F.sing : ℝ) ≤ Fintype.card V)
    (hp : ∀ i, |(#(F.part i) : ℝ) - Fintype.card V / r| ≤ Fintype.card V / 500) {f₀ : ℕ}
    (hf₀ : #F.exc ≤ f₀) :
    rho G * F.reg ≤ (dens r * Fintype.card V - costW G F.c / (r * (r - 1))) * F.reg
      - F.devSq / 6 - F.missTwo / 100 + specConst r f₀ A * (#F.sing + 1) := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hnpos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hregeq : F.reg = Fintype.card V - #F.exc := rfl
  have hreg : 999 / 1000 * (Fintype.card V : ℝ) ≤ F.reg := by rw [hregeq]; linarith
  have hregpos : 0 < F.reg := by linarith
  have hf0 : (0 : ℝ) ≤ #F.exc := by positivity
  have hd : 1 / 2 ≤ dens r := by unfold dens; rw [le_div_iff₀ (by positivity)]; linarith
  have hd1 : dens r ≤ 1 := by unfold dens; rw [div_le_one (by positivity)]; linarith
  have hup := rho_le (by omega) h.1.1
  have hlam : 2 / 5 * (Fintype.card V : ℝ) ≤ rho G := by nlinarith
  have hlam2 : rho G ≤ Fintype.card V := by nlinarith
  obtain ⟨x, hx, h0, he⟩ := exists_perron G
  have hpos := h.pos hr hx h0 he
  have hsumpos : 0 < ∑ v ∈ F.excᶜ, x v := by
    refine sum_pos (fun v _ => hpos v) ?_
    rw [← card_pos]
    have : (0 : ℝ) < #F.excᶜ := by rw [F.card_reg]; exact hregpos
    exact_mod_cast this
  set t : ℝ := F.reg / ∑ v ∈ F.excᶜ, x v with ht
  have htpos : 0 < t := by positivity
  have he' : ∀ v, nsum G (fun v => t * x v) v = rho G * (t * x v) := by
    intro v
    have : nsum G (fun v => t * x v) v = t * nsum G x v := by
      simp only [nsum, mul_sum]; exact sum_congr rfl fun w _ => by split_ifs <;> simp
    rw [this, he]; ring
  have hN' : ∑ v ∈ F.excᶜ, t * x v = F.reg := by
    rw [← mul_sum, ht]; field_simp
  have hpart : ∀ i, (#(F.part i) : ℝ) ≤ 3 * F.reg / 5 := by
    intro i
    have h1 := (abs_le.1 (hp i)).2
    have h2 : (Fintype.card V : ℝ) / r ≤ Fintype.card V / 2 := by gcongr
    linarith
  obtain ⟨h3, h4⟩ := F.spec_coords h.1.1 (fun v => mul_pos htpos (hpos v)) he' hN' hregpos
    (by linarith) hlam2 hpart (by linarith) (by linarith)
  have hmain := F.spec_bound h.1.1 hr he' hN' hregpos (by linarith) hlow hup
    (fun v => (mul_pos htpos (hpos v)).le) h3 h4
  have hfR : (#F.exc : ℝ) ≤ f₀ := by exact_mod_cast hf₀
  have hs0 : (0 : ℝ) ≤ #F.sing := by positivity
  have herr : 18 * (#F.exc : ℝ) * #F.sing + 9 * #F.exc * (A + #F.exc) + 9 * (#F.exc : ℝ) ^ 2
      + 18 * r * (#F.exc : ℝ) ^ 2 ≤ specConst r f₀ A * (#F.sing + 1) := by
    have e1 : 18 * (#F.exc : ℝ) * #F.sing ≤ 18 * f₀ * #F.sing := by gcongr
    have e2 : 9 * (#F.exc : ℝ) * (A + #F.exc) + 9 * (#F.exc : ℝ) ^ 2 + 18 * r * (#F.exc : ℝ) ^ 2
        ≤ 9 * f₀ * (A + f₀) + 9 * (f₀ : ℝ) ^ 2 + 18 * r * (f₀ : ℝ) ^ 2 := by gcongr
    have e3 : 0 ≤ (9 * f₀ * (A + f₀) + 9 * (f₀ : ℝ) ^ 2 + 18 * r * (f₀ : ℝ) ^ 2) * #F.sing := by
      positivity
    have e4 : (0 : ℝ) ≤ 18 * f₀ := by positivity
    unfold specConst; linarith
  linarith

/-- The defects of a spectral maximizer, given the lower bound from a witness. -/
lemma spec_defects {g dn w w₀ R ρ n K₀ S m dv ms : ℝ} (hR : 0 < R) (hg : 0 < g) (hn : 0 < n)
    (hRn : n / 2 ≤ R) (hRn2 : R ≤ n) (hK₀ : 0 ≤ K₀) (hm : 0 ≤ m) (hw : w₀ ≤ w) (hdv : 0 ≤ dv)
    (hms : 0 ≤ ms) (hlow : dn - w₀ / g - K₀ / n ≤ ρ)
    (hup : ρ * R ≤ (dn - w / g) * R - dv / 6 - ms / 100 + S * (m + 1)) :
    dv + ms ≤ 100 * (S + K₀) * (m + 1) ∧ R / g * (w - w₀) ≤ S * (m + 1) + K₀ ∧
      ∀ E, 0 ≤ E → S * (m + 1) + K₀ ≤ E → |ρ - (dn - w₀ / g)| ≤ (2 * E + K₀) / n := by
  have h5 : K₀ / n * R ≤ K₀ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hn]; gcongr
  have h4 := mul_le_mul_of_nonneg_right hlow hR.le
  have hsplit : (dn - w / g) * R = (dn - w₀ / g) * R - R / g * (w - w₀) := by ring
  have hgap := mul_nonneg (show 0 ≤ R / g by positivity) (sub_nonneg.2 hw)
  have h6 : K₀ ≤ K₀ * (m + 1) := le_mul_of_one_le_right hK₀ (by linarith)
  rw [hsplit] at hup
  generalize R / g * (w - w₀) = y at *
  generalize dn - w₀ / g = z at *
  have h7 : (z - K₀ / n) * R = z * R - K₀ / n * R := by ring
  rw [h7] at h4
  refine ⟨by linarith, by linarith, fun E hE h => ?_⟩
  have h10 : (ρ - z) * R ≤ E := by linarith
  have h11 : ρ - z ≤ 2 * E / n := by
    rw [le_div_iff₀ hn]
    by_cases h12 : 0 ≤ ρ - z
    · nlinarith
    · push Not at h12; nlinarith
  have h13 : 0 ≤ K₀ / n := by positivity
  have h14 : 0 ≤ 2 * E / n := by positivity
  rw [add_div, abs_le]
  constructor <;> linarith

lemma dens_half (hr : 2 ≤ r) : 1 / 2 ≤ dens r := by
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  unfold dens; rw [le_div_iff₀ (by positivity)]; linarith

/-- A large spectral radius forces many edges. -/
lemma edges_of_rho [Nonempty V] (hr : 2 ≤ r) (h : G.CliqueFree (r + 1)) {A : ℝ}
    (hn : 2 * A ≤ Fintype.card V) (hlow : dens r * Fintype.card V - A ≤ rho G) :
    dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V ≤ edges G := by
  have hd := dens_half hr
  have h1 := rho_sq_le (by omega) h
  have h2 : 0 ≤ dens r * Fintype.card V - A := by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have h3 : (dens r * Fintype.card V - A) ^ 2 ≤ rho G ^ 2 := by gcongr
  have h4 : dens r * (dens r * (Fintype.card V : ℝ) ^ 2 / 2 - A * Fintype.card V)
      ≤ dens r * edges G := by nlinarith [sq_nonneg A]
  exact le_of_mul_le_mul_left h4 (by linarith)

lemma exists_specMax (hex : ∃ H : SimpleGraph V, Admissible r s H) :
    ∃ G : SimpleGraph V, SpecMax r s G := by
  have h1 : (univ.filter fun H : SimpleGraph V => Admissible r s H).Nonempty := by
    obtain ⟨H, hH⟩ := hex; exact ⟨H, by simp [hH]⟩
  obtain ⟨G, hG, hmax⟩ := exists_max_image _ rho h1
  exact ⟨G, (mem_filter.1 hG).2, fun H hH => hmax H (mem_filter.2 ⟨mem_univ _, hH⟩)⟩

end

/-- **Structure of the spectral maximizers.** Above a threshold every spectral maximizer has a
frame of repeated classes with bounded defects and minimum cost, and the maximum is
`(r-1)n/r - W_*/(r(r-1)) + O(1/n)`. -/
theorem spec_structure (r s : ℕ) (hr : 2 ≤ r) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V], n₀ ≤ Fintype.card V →
      (∀ G : SimpleGraph V, SpecMax r s G → Good r s G ∧
        ∃ F : Frame r G, Tight G F K ∧ costW G F.c = minW r s) ∧
      (∃ G : SimpleGraph V, SpecMax r s G) ∧
      ∀ G : SimpleGraph V, SpecMax r s G →
        |rho G - (dens r * Fintype.card V - minW r s / (r * (r - 1)))| ≤ K / Fintype.card V := by
  have hr0 : 0 < r := by omega
  have hrR : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hRpos : (0 : ℝ) < r * (r - 1) := mul_pos (by linarith) (by linarith)
  obtain ⟨C, _, H, c, hH1, hH2, hH3⟩ := minW_spec r s hr
  obtain ⟨F₀, rfl⟩ := exists_frame hH1.1 hH2
  obtain ⟨K₀, hK₀, n₁, hwit⟩ := witness_bounds (F := F₀) hr hH1
  rw [hH3] at hwit
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = minW r s / (r * (r - 1)) + K₀ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨n₂, hfr⟩ := eventually_frame r s hr _ hA0
  obtain ⟨f₀, hf₀⟩ := exists_nat_ge (2 * r * A)
  have hK₁ := specConst_nonneg r f₀ hA0
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 100 * (specConst r f₀ A + K₀) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity
  have hm₀0 := singConst_nonneg r f₀ Q
  obtain ⟨E, hE⟩ : ∃ E, E = specConst r f₀ A * (singConst r f₀ Q + 1) + K₀ := ⟨_, rfl⟩
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  obtain ⟨T, hT⟩ : ∃ T, T = Q * (singConst r f₀ Q + 1) + singConst r f₀ Q + f₀ + 1 := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  obtain ⟨n₃, hn₃⟩ := exists_nat_gt (2 * (r * (r - 1)) * E)
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge (10 * A)
  have core : ∀ (V : Type) [Fintype V], n₁ + n₂ + n₃ + n₄ + 1 ≤ Fintype.card V →
      ∀ G : SimpleGraph V, SpecMax r s G → Good r s G ∧
        ∃ F : Frame r G, Tight G F T ∧ costW G F.c = minW r s ∧
          |rho G - (dens r * Fintype.card V - minW r s / (r * (r - 1)))|
            ≤ (2 * E + K₀) / Fintype.card V := by
    intro V _ hV G hmax
    have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
    have hG := hmax.good hr
    refine ⟨hG, ?_⟩
    obtain ⟨G₁, hG₁, -, he₁⟩ := hwit V (by omega)
    have hlow := he₁.trans (hmax.2 G₁ hG₁)
    have hn1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    have hnpos : (0 : ℝ) < Fintype.card V := by linarith
    have hn3 : (n₃ : ℝ) ≤ Fintype.card V := by exact_mod_cast (show n₃ ≤ Fintype.card V by omega)
    have hn4 : (n₄ : ℝ) ≤ Fintype.card V := by exact_mod_cast (show n₄ ≤ Fintype.card V by omega)
    have hlowA : dens r * Fintype.card V - A ≤ rho G := by
      have : K₀ / (Fintype.card V : ℝ) ≤ K₀ := div_le_self hK₀ hn1
      rw [hA]; linarith
    have hedge := edges_of_rho hr hG.adm.1 (by linarith) hlowA
    obtain ⟨F, hrep, hcov, hexc, h1, h2, h3⟩ := hfr V G (by omega) hG hedge
    have hf : #F.exc ≤ f₀ := by exact_mod_cast hexc.trans hf₀
    have hup := rho_bound hmax hr F hA0 hlowA (by linarith) h1 h2 h3 hf
    have hregeq : F.reg = Fintype.card V - #F.exc := rfl
    have hexc0 : (0 : ℝ) ≤ #F.exc := by positivity
    have hs0 : (0 : ℝ) ≤ #F.sing := by positivity
    have hreg1 : (Fintype.card V : ℝ) / 2 ≤ F.reg := by rw [hregeq]; linarith
    have hregpos : 0 < F.reg := by linarith
    have hreg2 : F.reg ≤ Fintype.card V := by rw [hregeq]; linarith
    have hcost : (minW r s : ℝ) ≤ costW G F.c := by exact_mod_cast minW_le hG.adm F
    obtain ⟨h4, h5, h6⟩ := spec_defects hregpos hRpos hnpos hreg1 hreg2 hK₀ hs0 hcost
      F.devSq_nonneg F.missTwo_nonneg hlow hup
    rw [← hQ] at h4
    obtain ⟨h7, h8⟩ := tight_of_defects hG (by omega) hrep hcov hQ0 hf h4
    rw [← hT] at h8
    have h9 : specConst r f₀ A * (#F.sing + 1) + K₀ ≤ E := by rw [hE]; gcongr
    refine ⟨F, h8, cost_eq (minW_le hG.adm F) (show 0 ≤ F.reg / (r * (r - 1)) by positivity)
      (h5.trans h9) ?_, h6 E hE0 h9⟩
    rw [lt_div_iff₀ hRpos]; linarith
  refine ⟨T + 2 * E + K₀, by positivity, n₁ + n₂ + n₃ + n₄ + 1, fun V _ hV =>
    ⟨fun G h1 => ?_, ?_, fun G hG => ?_⟩⟩
  · obtain ⟨hG, F, hF, hF2, -⟩ := core V hV G h1
    exact ⟨hG, F, ⟨hF.1, hF.2, by linarith [hF.3], by linarith [hF.4],
      fun i => by linarith [hF.5 i]⟩, hF2⟩
  · obtain ⟨G, hG, -⟩ := hwit V (by omega)
    exact exists_specMax ⟨G, hG⟩
  · obtain ⟨-, F, -, -, h3⟩ := core V hV G hG
    refine h3.trans ?_
    gcongr; linarith

end ChromaticTuranSecondLayer
