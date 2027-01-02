import Conjectures.Erdos104UnitCircles.Algebraic
import Conjectures.Erdos104UnitCircles.Two

/-!
# Two supported sites and a free third site
-/

open MvPolynomial ComplexConjugate Finset

namespace Erdos104UnitCircles

/-- The unit circles that contain pairwise different points `r ∈ R`, `s ∈ S` and `p ∈ P`. -/
def unitCirclesThrough (R S P : Finset Plane) : Set (Set Plane) :=
  {C | (∃ c, C = Metric.sphere c 1) ∧
    ∃ r ∈ R, ∃ s ∈ S, ∃ p ∈ P, r ≠ s ∧ r ≠ p ∧ s ≠ p ∧ r ∈ C ∧ s ∈ C ∧ p ∈ C}

/-- A curve that differs from its conjugate has few real points. -/
lemma card_le_of_not_dvd {G : MvPolynomial (Fin 2) ℂ} (hG : Irreducible G) (h : ¬ G ∣ star2 G) {A : Finset ℂ}
    (hA : ∀ p ∈ A, aeval ![p, conj p] G = 0) : #A ≤ G.totalDegree ^ 2 := by
  obtain ⟨lam, mu, τ, hlam, htop, hτ, hinj⟩ := exists_coordinate A (fun _ => G) fun _ => hG.ne_zero
  exact card_le_of_not_dvd_star2 hG h hlam (htop 0) hτ hinj hA

/-- The bound for two sites on the zero sets of two polynomials, in complex form. -/
theorem card_le_two_supports (h : SharirZahl) {κ : ℕ → ℝ} (hκ : Admissible κ (12 / 7)) (D : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F G : MvPolynomial (Fin 2) ℂ, F ≠ 0 → G ≠ 0 →
      F.totalDegree ≤ D → G.totalDegree ≤ D → ∀ (R S P : Finset ℂ) (n : ℕ), #R ≤ n → #S ≤ n → #P ≤ n →
        (∀ r ∈ R, aeval ![r, conj r] F = 0) → (∀ s ∈ S, aeval ![s, conj s] G = 0) →
        ∀ T : Finset ℂ, (∀ c ∈ T, Spans ![R, S, P] c) → (#T : ℝ) ≤ C * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
  classical
  obtain ⟨C, hC0, hC⟩ := card_le_two_curves h hκ D hε
  refine ⟨D * D * (C + 2 * D ^ 2), by positivity,
    fun F G hF hG hdF hdG R S P n hR hS hP hRF hSG T hT => ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have : T = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
      obtain ⟨p, -, hp⟩ := hT c hc
      have h0 : p 0 ∈ R := (hp 0).1
      rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hR)] at h0
      exact Finset.notMem_empty _ h0
    rw [this, Finset.card_empty, Nat.cast_zero]; positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpow : (n : ℝ) ≤ (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hfac : ∀ {Q : MvPolynomial (Fin 2) ℂ}, Q ≠ 0 → Q.totalDegree ≤ D →
      ∃ 𝒮 : Finset (MvPolynomial (Fin 2) ℂ), #𝒮 ≤ D ∧ (∀ g ∈ 𝒮, Irreducible g ∧ g.totalDegree ≤ D) ∧
        ∀ x : Fin 2 → ℂ, aeval x Q = 0 → ∃ g ∈ 𝒮, aeval x g = 0 := by
    intro Q hQ hd
    obtain ⟨𝒮, h1, h2, h3⟩ := exists_factor_set hQ
    refine ⟨𝒮, ?_, fun g hg => ⟨h1 g hg, ?_⟩, h3⟩
    · have := Finset.card_nsmul_le_sum 𝒮 (fun g => g.totalDegree) 1 fun g hg => totalDegree_pos (h1 g hg)
      rw [smul_eq_mul, mul_one] at this; omega
    · have := Finset.single_le_sum (f := fun g : MvPolynomial (Fin 2) ℂ => g.totalDegree)
        (fun _ _ => Nat.zero_le _) hg
      exact (this.trans h2).trans hd
  obtain ⟨𝒮, hS1, hS2, hS3⟩ := hfac hF hdF
  obtain ⟨𝒮', hS1', hS2', hS3'⟩ := hfac hG hdG
  let On : Finset ℂ → MvPolynomial (Fin 2) ℂ → Finset ℂ := fun A g => {a ∈ A | aeval ![a, conj a] g = 0}
  have hOn : ∀ A g, #(On A g) ≤ #A := fun A g => Finset.card_filter_le _ _
  have hcover : T ⊆ (𝒮 ×ˢ 𝒮').biUnion fun g => {c ∈ T | Spans ![On R g.1, On S g.2, P] c} := by
    intro c hc
    obtain ⟨p, hp, h⟩ := hT c hc
    have h0 : p 0 ∈ R := (h 0).1
    have h1 : p 1 ∈ S := (h 1).1
    have h2 : p 2 ∈ P := (h 2).1
    obtain ⟨g, hg, hg0⟩ := hS3 _ (hRF _ h0)
    obtain ⟨g', hg', hg0'⟩ := hS3' _ (hSG _ h1)
    refine Finset.mem_biUnion.mpr ⟨(g, g'), Finset.mem_product.mpr ⟨hg, hg'⟩, Finset.mem_filter.mpr
      ⟨hc, p, hp, fun i => ⟨?_, (h i).2⟩⟩⟩
    fin_cases i
    · exact Finset.mem_filter.mpr ⟨h0, hg0⟩
    · exact Finset.mem_filter.mpr ⟨h1, hg0'⟩
    · exact h2
  have hone : ∀ g ∈ 𝒮 ×ˢ 𝒮', (#{c ∈ T | Spans ![On R g.1, On S g.2, P] c} : ℝ)
      ≤ (C + 2 * D ^ 2) * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
    rintro ⟨g, g'⟩ hg
    obtain ⟨hg, hg'⟩ := Finset.mem_product.mp hg
    obtain ⟨hi, hd⟩ := hS2 g hg
    obtain ⟨hi', hd'⟩ := hS2' g' hg'
    have hfew : ∀ {a b : ℕ}, a ≤ D ^ 2 → b ≤ n → #{c ∈ T | Spans ![On R g, On S g', P] c} ≤ 2 * (a * b) →
        (#{c ∈ T | Spans ![On R g, On S g', P] c} : ℝ) ≤ (C + 2 * D ^ 2) * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
      intro a b ha hb h1
      have h2 : (#{c ∈ T | Spans ![On R g, On S g', P] c} : ℝ) ≤ 2 * (D ^ 2 * n) := by
        exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb))
      have h3 := mul_le_mul_of_nonneg_left hpow (show (0 : ℝ) ≤ 2 * D ^ 2 by positivity)
      have h4 : 0 ≤ C * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by positivity
      linarith
    by_cases hs : g ∣ star2 g
    · by_cases hs' : g' ∣ star2 g'
      · refine (hC g g' hi hi' hs hs' hd hd' (On R g) (On S g') P n hn ((hOn _ _).trans hR) ((hOn _ _).trans hS) hP
          (fun r hr => (Finset.mem_filter.mp hr).2) (fun s hs => (Finset.mem_filter.mp hs).2) _
          fun c hc => (Finset.mem_filter.mp hc).2).trans ?_
        exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (D : ℝ)]) (by positivity)
      · refine hfew (a := #(On S g')) (b := #P)
          ((card_le_of_not_dvd hi' hs' fun p hp => (Finset.mem_filter.mp hp).2).trans (Nat.pow_le_pow_left hd' 2)) hP ?_
        exact card_le_of_pairs fun c hc =>
          (Finset.mem_filter.mp hc).2.exists_pair (show (1 : Fin 3) ≠ 2 by decide)
    · refine hfew (a := #(On R g)) (b := #P)
        ((card_le_of_not_dvd hi hs fun p hp => (Finset.mem_filter.mp hp).2).trans (Nat.pow_le_pow_left hd 2)) hP ?_
      exact card_le_of_pairs fun c hc =>
        (Finset.mem_filter.mp hc).2.exists_pair (show (0 : Fin 3) ≠ 2 by decide)
  calc (#T : ℝ) ≤ ∑ g ∈ 𝒮 ×ˢ 𝒮', (#{c ∈ T | Spans ![On R g.1, On S g.2, P] c} : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    _ ≤ #(𝒮 ×ˢ 𝒮') • ((C + 2 * D ^ 2) * (n : ℝ) ^ (15 / 8 + ε : ℝ)) := Finset.sum_le_card_nsmul _ _ _ hone
    _ ≤ _ := by
        rw [nsmul_eq_mul, Finset.card_product, mul_assoc (D * D : ℝ)]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        exact_mod_cast Nat.mul_le_mul hS1 hS1'

lemma unitCirclesThrough_spans {R S P : Finset Plane} {C : Set Plane} (hC : C ∈ unitCirclesThrough R S P) :
    ∃ c, C = Metric.sphere c 1 ∧ Spans ![emb R, emb S, emb P] (toC c) := by
  obtain ⟨⟨c, rfl⟩, r, hr, s, hs, p, hp, hrs, hrp, hsp, h1, h2, h3⟩ := hC
  refine ⟨c, rfl, fun i => toC (![r, s, p] i), toC_injective.comp (injective_three hrs hrp hsp), fun i => ?_⟩
  fin_cases i
  · exact ⟨Finset.mem_map.mpr ⟨r, hr, rfl⟩, (norm_toC _ _).trans h1⟩
  · exact ⟨Finset.mem_map.mpr ⟨s, hs, rfl⟩, (norm_toC _ _).trans h2⟩
  · exact ⟨Finset.mem_map.mpr ⟨p, hp, rfl⟩, (norm_toC _ _).trans h3⟩

/-- There are finitely many unit circles through points of three finite sets. -/
theorem unitCirclesThrough_finite (R S P : Finset Plane) : (unitCirclesThrough R S P).Finite :=
  (circles_bound (fun _ => unitCirclesThrough_spans) fun _ hT =>
    card_le_of_pairs fun c hc => (hT c hc).exists_pair (show (0 : Fin 3) ≠ 1 by decide)).1

/-- **Two supported sites and a free third site.** For each `D` and `ε > 0` there is a constant `K` such
that the following holds. Let `R`, `S` and `P` have at most `n` points each, let `R` and `S` lie on the zero
sets of nonzero real polynomials of degree at most `D`, and let `P` be arbitrary. Then at most
`K * n ^ (15 / 8 + ε)` unit circles contain pairwise different points of `R`, `S` and `P`. -/
theorem card_unitCirclesThrough_le (h₁ : SolymosiZahl) (h₂ : RazSharirDeZeeuw) (h₃ : SharirZahl) (D : ℕ) {ε : ℝ}
    (hε : 0 < ε) : ∃ K : ℝ, ∀ Q Q' : MvPolynomial (Fin 2) ℝ, Q ≠ 0 → Q' ≠ 0 →
      Q.totalDegree ≤ D → Q'.totalDegree ≤ D → ∀ (n : ℕ) (R S P : Finset Plane), #R ≤ n → #S ≤ n → #P ≤ n →
        (∀ r ∈ R, eval r Q = 0) → (∀ s ∈ S, eval s Q' = 0) →
          ((unitCirclesThrough R S P).ncard : ℝ) ≤ K * (n : ℝ) ^ (15 / 8 + ε : ℝ) := by
  obtain ⟨κ, hκ⟩ := h₁.admissible h₂
  obtain ⟨K, hK0, hK⟩ := card_le_two_supports h₃ hκ D hε
  refine ⟨K, fun Q Q' hQ hQ' hd hd' n R S P hR hS hP hRQ hSQ => ?_⟩
  have hon : ∀ {Q : MvPolynomial (Fin 2) ℝ} {A : Finset Plane}, (∀ a ∈ A, eval a Q = 0) →
      ∀ z ∈ emb A, aeval ![z, conj z] (iso Q) = 0 := by
    intro Q A hA z hz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
    exact (aeval_iso Q p).trans (by rw [hA p hp, Complex.ofReal_zero])
  refine (Nat.le_floor_iff (by positivity)).mp (circles_bound (fun _ => unitCirclesThrough_spans) fun T hT =>
    Nat.le_floor (hK (iso Q) (iso Q') (iso_ne_zero hQ) (iso_ne_zero hQ') ((totalDegree_iso Q).trans hd)
      ((totalDegree_iso Q').trans hd') (emb R) (emb S) (emb P) n ?_ ?_ ?_ (hon hRQ) (hon hSQ) T hT)).2
  all_goals rwa [Finset.card_map]

/-- **At least two points on a curve.** For each `D` and `ε > 0` there is a constant `K` such that for
every nonzero real polynomial `Q` of degree at most `D` and every finite set `P` of `n` points at most
`K * n ^ (15 / 8 + ε)` unit circles contain at least three points of `P` of which at least two are zeros
of `Q`. -/
theorem card_unitCircles_two_on_curve_le (h₁ : SolymosiZahl) (h₂ : RazSharirDeZeeuw) (h₃ : SharirZahl) (D : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∃ K : ℝ, ∀ Q : MvPolynomial (Fin 2) ℝ, Q ≠ 0 → Q.totalDegree ≤ D →
      ∀ P : Finset Plane, ({C ∈ unitCircles P | 2 ≤ ({p | p ∈ P ∧ eval p Q = 0} ∩ C).ncard}.ncard : ℝ)
        ≤ K * (#P : ℝ) ^ (15 / 8 + ε : ℝ) := by
  classical
  obtain ⟨K, hK⟩ := card_unitCirclesThrough_le h₁ h₂ h₃ D hε
  refine ⟨K, fun Q hQ hd P => ?_⟩
  let R : Finset Plane := {p ∈ P | eval p Q = 0}
  have hR : #R ≤ #P := Finset.card_filter_le _ _
  refine le_trans ?_ (hK Q Q hQ hQ hd hd #P R R P hR hR le_rfl (fun r hr => (Finset.mem_filter.mp hr).2)
    fun r hr => (Finset.mem_filter.mp hr).2)
  refine Nat.cast_le.mpr (Set.ncard_le_ncard ?_ (unitCirclesThrough_finite R R P))
  rintro C ⟨⟨hc, h3⟩, h2⟩
  have hfin : ({p | p ∈ P ∧ eval p Q = 0} ∩ C).Finite := (P.finite_toSet.subset fun p hp => hp.1).inter_of_left _
  obtain ⟨r, ⟨hr, hrC⟩, s, ⟨hs, hsC⟩, hrs⟩ := (Set.one_lt_ncard hfin).mp h2
  obtain ⟨p, ⟨hp, hpC⟩, hp'⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (s := {r, s}) (t := (P : Set Plane) ∩ C)
    (by have := Set.ncard_pair hrs; omega) (Set.toFinite _)
  exact ⟨hc, r, Finset.mem_filter.mpr hr, s, Finset.mem_filter.mpr hs, p, hp, hrs,
    fun h => hp' (h ▸ Set.mem_insert _ _), fun h => hp' (h ▸ Set.mem_insert_of_mem _ rfl), hrC, hsC, hpC⟩

end Erdos104UnitCircles
