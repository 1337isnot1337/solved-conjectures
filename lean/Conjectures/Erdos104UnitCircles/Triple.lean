import Conjectures.Erdos104UnitCircles.Elim
import Conjectures.Erdos104UnitCircles.Nonflat

/-!
# The polynomial relation between three sites on a common unit circle
-/

open Polynomial

namespace Erdos104UnitCircles

section config

variable {R : Type*} [CommRing R]

/-- For three sites that differ in both coordinates, this vanishes exactly when they have a common
center at unit distance. -/
def phi (a b : Fin 3 → R) : R :=
  (a 0 - a 1) * (b 0 - b 1) * ((a 0 - a 2) * (b 0 - b 2)) * ((a 1 - a 2) * (b 1 - b 2))
    + ((a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0)) ^ 2

lemma phi_eq_zero {a b : Fin 3 → R} {z w : R} (h : ∀ i, (z - a i) * (w - b i) = 1) : phi a b = 0 := by
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  obtain ⟨A, hA⟩ : ∃ A : Fin 3 → R, ∀ i, a i = z - A i := ⟨fun i => z - a i, fun i => by ring⟩
  obtain ⟨B, hB⟩ : ∃ B : Fin 3 → R, ∀ i, b i = w - B i := ⟨fun i => w - b i, fun i => by ring⟩
  rw [hA, hB, sub_sub_cancel, sub_sub_cancel] at h0 h1 h2
  simp only [phi, hA, hB]
  have key : ∀ A₀ A₁ A₂ B₀ B₁ B₂ : R, A₀ * B₀ = 1 → A₁ * B₁ = 1 → A₂ * B₂ = 1 →
      (A₁ - A₀) * (B₁ - B₀) * ((A₂ - A₀) * (B₂ - B₀)) * ((A₂ - A₁) * (B₂ - B₁))
        + ((A₀ - A₁) * (B₀ - B₂) - (A₀ - A₂) * (B₀ - B₁)) ^ 2 = 0 := by
    intro A₀ A₁ A₂ B₀ B₁ B₂ e0 e1 e2
    linear_combination (A₀*A₁*B₀*B₁ - A₀*A₁*B₀*B₂ - A₀*A₁*B₁^2 + A₀*A₁*B₂^2 - A₀*A₂*B₀*B₁
        + A₀*A₂*B₀*B₂ + A₀*A₂*B₁^2 - A₀*A₂*B₂^2 - A₁^2*B₀*B₁ + A₁^2*B₀*B₂ + A₁^2*B₁^2 - A₁^2*B₂^2
        - A₁*B₁ + A₁*B₂ + A₂^2*B₀*B₁ - A₂^2*B₀*B₂ - A₂^2*B₁^2 + A₂^2*B₂^2 + A₂*B₁ - A₂*B₂) * e0
      + (A₀^2*B₁*B₂ - A₀^2*B₂^2 - A₀*A₁*B₁*B₂ + A₀*A₁*B₂^2 - A₀*B₁ + A₀*B₂ + A₁*A₂*B₀^2
        - A₁*A₂*B₀*B₁ + A₁*A₂*B₁*B₂ - A₁*A₂*B₂^2 - A₁*B₀ + A₁*B₁ - A₂^2*B₀^2 + A₂^2*B₀*B₁
        - A₂^2*B₁*B₂ + A₂^2*B₂^2 + A₂*B₀ - A₂*B₂) * e1
      + (-A₀^2*B₁^2 + A₀^2*B₁*B₂ + A₀*A₂*B₁^2 - A₀*A₂*B₁*B₂ + A₀*B₁ - A₀*B₂ - A₁^2*B₀^2
        + A₁^2*B₀*B₂ + A₁*A₂*B₀^2 - A₁*A₂*B₀*B₂ + A₁*B₀ - A₁*B₂ - A₂*B₀ - A₂*B₁ + 2*A₂*B₂) * e2
  have := key (A 0) (A 1) (A 2) (B 0) (B 1) (B 2) h0 h1 h2
  rw [← this]; ring

lemma map_phi {S : Type*} [CommRing S] (g : R →+* S) (a b : Fin 3 → R) :
    g (phi a b) = phi (fun i => g (a i)) (fun i => g (b i)) := by
  simp only [phi, map_add, map_mul, map_sub, map_pow]

end config

lemma exists_center {L : Type*} [Field L] {a b : Fin 3 → L} (h : phi a b = 0)
    (ha : ∀ i i', i ≠ i' → a i ≠ a i' ∧ b i ≠ b i') : ∃ z w, ∀ i, (z - a i) * (w - b i) = 1 := by
  have d : ∀ i i', i ≠ i' → a i - a i' ≠ 0 ∧ b i - b i' ≠ 0 := fun i i' hne =>
    ⟨sub_ne_zero.mpr (ha i i' hne).1, sub_ne_zero.mpr (ha i i' hne).2⟩
  have hprod : (a 0 - a 1) * (b 0 - b 1) * ((a 0 - a 2) * (b 0 - b 2)) * ((a 1 - a 2) * (b 1 - b 2)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (d 0 1 (by decide)).1 (d 0 1 (by decide)).2)
      (mul_ne_zero (d 0 2 (by decide)).1 (d 0 2 (by decide)).2))
      (mul_ne_zero (d 1 2 (by decide)).1 (d 1 2 (by decide)).2)
  set Δ := (a 1 - a 0) * (b 2 - b 0) - (a 2 - a 0) * (b 1 - b 0) with hΔ
  have hΔ0 : Δ ≠ 0 := by
    intro h0
    apply hprod
    have := h
    rw [phi, ← hΔ, h0] at this
    simpa using this
  have h' : (a 0 - a 1) * (b 0 - b 1) * ((a 0 - a 2) * (b 0 - b 2)) * ((a 1 - a 2) * (b 1 - b 2)) = -Δ ^ 2 :=
    eq_neg_of_add_eq_zero_left h
  let Z := (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) / Δ
  let V := (b 1 - b 0) * (b 2 - b 0) * (a 1 - a 2) / Δ
  have hZ : Z * Δ = (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) := div_mul_cancel₀ _ hΔ0
  have hV : V * Δ = (b 1 - b 0) * (b 2 - b 0) * (a 1 - a 2) := div_mul_cancel₀ _ hΔ0
  have hΔ2 : Δ * Δ ≠ 0 := mul_ne_zero hΔ0 hΔ0
  have h0 : Z * V = 1 := by
    apply mul_right_cancel₀ hΔ2
    linear_combination V * Δ * hZ + (a 1 - a 0) * (a 2 - a 0) * (b 2 - b 1) * hV - h'
  have h1 : Z * (b 1 - b 0) + V * (a 1 - a 0) = (a 1 - a 0) * (b 1 - b 0) := by
    apply mul_right_cancel₀ hΔ0
    linear_combination (b 1 - b 0) * hZ + (a 1 - a 0) * hV - (a 1 - a 0) * (b 1 - b 0) * hΔ
  have h2 : Z * (b 2 - b 0) + V * (a 2 - a 0) = (a 2 - a 0) * (b 2 - b 0) := by
    apply mul_right_cancel₀ hΔ0
    linear_combination (b 2 - b 0) * hZ + (a 2 - a 0) * hV - (a 2 - a 0) * (b 2 - b 0) * hΔ
  refine ⟨a 0 + Z, b 0 + V, fun i => ?_⟩
  fin_cases i
  · change (a 0 + Z - a 0) * (b 0 + V - b 0) = 1; linear_combination h0
  · change (a 0 + Z - a 1) * (b 0 + V - b 1) = 1; linear_combination h0 - h1
  · change (a 0 + Z - a 2) * (b 0 + V - b 2) = 1; linear_combination h0 - h2

section degree

variable {σ 𝕜 : Type*} [Field 𝕜]

lemma td_sub {p q : MvPolynomial σ 𝕜} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d := (MvPolynomial.totalDegree_sub _ _).trans (max_le hp hq)

lemma td_mul {p q : MvPolynomial σ 𝕜} {d e : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ e) :
    (p * q).totalDegree ≤ d + e := (MvPolynomial.totalDegree_mul _ _).trans (add_le_add hp hq)

lemma totalDegree_phi {a b : Fin 3 → MvPolynomial σ 𝕜} (ha : ∀ i, (a i).totalDegree ≤ 1)
    (hb : ∀ i, (b i).totalDegree ≤ 1) : (phi a b).totalDegree ≤ 6 := by
  have A : ∀ i i', (a i - a i').totalDegree ≤ 1 := fun i i' => td_sub (ha i) (ha i')
  have B : ∀ i i', (b i - b i').totalDegree ≤ 1 := fun i i' => td_sub (hb i) (hb i')
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
  · exact td_mul (td_mul (td_mul (A 0 1) (B 0 1)) (td_mul (A 0 2) (B 0 2))) (td_mul (A 1 2) (B 1 2))
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have := td_sub (td_mul (A 1 0) (B 2 0)) (td_mul (A 2 0) (B 1 0))
    omega

end degree

section relation

variable {𝕜 : Type*} [Field 𝕜]

/-- The polynomial `h` is the equation of the curve `f` in the coordinates `lam * a + mu * b`
and `b`. -/
def Chart (lam mu : 𝕜) (f h : 𝕜[X][X]) : Prop :=
  ∀ {L : Type} [Field L] [Algebra 𝕜 L] (p q : L),
    ev (algebraMap 𝕜 L) p q f = 0 ↔ ev (algebraMap 𝕜 L) (lam • p + mu • q) q h = 0

/-- The condition for a common center as a polynomial in the second coordinates (the first three
variables) and the linear coordinates (the last three variables) of the sites. -/
noncomputable def phi6 (lam mu : 𝕜) : MvPolynomial (Fin 6) 𝕜 :=
  phi (fun i => MvPolynomial.C lam⁻¹ * (MvPolynomial.X (Fin.natAdd 3 i) - MvPolynomial.C mu
    * MvPolynomial.X (Fin.castAdd 3 i))) (fun i => MvPolynomial.X (Fin.castAdd 3 i))

lemma totalDegree_phi6 (lam mu : 𝕜) : (phi6 lam mu).totalDegree ≤ 6 := by
  have hX : ∀ i : Fin 6, (MvPolynomial.X i : MvPolynomial (Fin 6) 𝕜).totalDegree ≤ 1 := fun i =>
    (MvPolynomial.totalDegree_X i).le
  have hC : ∀ (r : 𝕜) (p : MvPolynomial (Fin 6) 𝕜), p.totalDegree ≤ 1 →
      (MvPolynomial.C r * p).totalDegree ≤ 1 := by
    intro r p hp
    have := td_mul (MvPolynomial.totalDegree_C (σ := Fin 6) r).le hp
    omega
  exact totalDegree_phi (fun i => hC _ _ (td_sub (hX _) (hC _ _ (hX _)))) (fun i => hX _)

/-- The relation between the linear coordinates of three sites with a common center. -/
noncomputable def relation (lam mu : 𝕜) (h : Fin 3 → 𝕜[X][X]) (d : Fin 3 → ℕ) : MvPolynomial (Fin 3) 𝕜 :=
  elim (h 2) (d 2) 2 (elim (h 1) (d 1) 2 (elim (h 0) (d 0) 2 (phi6 lam mu) 6) (d 0 * 6)) (d 1 * (d 0 * 6))

variable {lam mu : 𝕜} {h : Fin 3 → 𝕜[X][X]} {d : Fin 3 → ℕ}

lemma totalDegree_relation (hh : ∀ i, MonicCurve (h i) (d i)) :
    (relation lam mu h d).totalDegree ≤ d 2 * (d 1 * (d 0 * 6)) :=
  (hh 2).totalDegree_elim _ ((hh 1).totalDegree_elim _ ((hh 0).totalDegree_elim _ (totalDegree_phi6 _ _)))

/-- The relation holds exactly when suitable sites exist. -/
lemma relation_eq_zero_iff (hlam : lam ≠ 0) {f : Fin 3 → 𝕜[X][X]} (hh : ∀ i, MonicCurve (h i) (d i))
    (hc : ∀ i, Chart lam mu (f i) (h i)) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra 𝕜 Ω]
    (t : Fin 3 → Ω) :
    MvPolynomial.aeval t (relation lam mu h d) = 0 ↔
      ∃ p q : Fin 3 → Ω, (∀ i, lam • p i + mu • q i = t i ∧ ev (algebraMap 𝕜 Ω) (p i) (q i) (f i) = 0) ∧
        phi p q = 0 := by
  have hlam' : algebraMap 𝕜 Ω lam ≠ 0 := by simpa using hlam
  let P : (Fin 3 → Ω) → Fin 3 → Ω := fun s i => (algebraMap 𝕜 Ω lam)⁻¹ * (t i - algebraMap 𝕜 Ω mu * s i)
  have hP : ∀ s i, lam • P s i + mu • s i = t i := by
    intro s i
    simp only [P, Algebra.smul_def]
    field_simp
    ring
  have hPhi : ∀ s₀ s₁ s₂ : Ω, MvPolynomial.aeval
      (Fin.cons s₀ (Fin.cons s₁ (Fin.cons s₂ t : Fin 4 → Ω) : Fin 5 → Ω) : Fin 6 → Ω) (phi6 lam mu)
      = phi (P ![s₀, s₁, s₂]) ![s₀, s₁, s₂] := by
    intro s₀ s₁ s₂
    rw [phi6]
    refine (map_phi ((MvPolynomial.aeval (Fin.cons s₀ (Fin.cons s₁ (Fin.cons s₂ t : Fin 4 → Ω)
      : Fin 5 → Ω) : Fin 6 → Ω) : MvPolynomial (Fin 6) 𝕜 →ₐ[𝕜] Ω) : MvPolynomial (Fin 6) 𝕜 →+* Ω) _ _).trans ?_
    congr 1
    · funext i
      fin_cases i <;> simp [P] <;> exact Or.inl rfl
    · funext i
      fin_cases i
      all_goals simp
      rfl
  have e0 := totalDegree_phi6 lam mu
  have e1 := (hh 0).totalDegree_elim 2 e0
  have e2 := (hh 1).totalDegree_elim 2 e1
  rw [relation, (hh 2).elim_eq_zero_iff 2 e2]
  constructor
  · rintro ⟨s₂, k2, k⟩
    obtain ⟨s₁, k1, k⟩ := ((hh 1).elim_eq_zero_iff 2 e1 _).mp k
    obtain ⟨s₀, k0, k⟩ := ((hh 0).elim_eq_zero_iff 2 e0 _).mp k
    rw [hPhi] at k
    refine ⟨P ![s₀, s₁, s₂], ![s₀, s₁, s₂], fun i => ⟨hP _ i, ?_⟩, k⟩
    rw [hc i, hP]
    fin_cases i
    · exact k0
    · exact k1
    · exact k2
  · rintro ⟨p, q, hpq, hphi⟩
    have hp : p = P q := by
      funext i
      have := (hpq i).1
      simp only [Algebra.smul_def] at this
      simp only [P]
      rw [← this]; field_simp; ring
    have hq : ![q 0, q 1, q 2] = q := by funext i; fin_cases i <;> rfl
    have hev : ∀ i, ev (algebraMap 𝕜 Ω) (t i) (q i) (h i) = 0 := fun i => by
      rw [← (hpq i).1]; exact (hc i _ _).mp (hpq i).2
    refine ⟨q 2, hev 2, ((hh 1).elim_eq_zero_iff 2 e1 _).mpr ⟨q 1, hev 1,
      ((hh 0).elim_eq_zero_iff 2 e0 _).mpr ⟨q 0, hev 0, ?_⟩⟩⟩
    rw [hPhi, hq, ← hp]; exact hphi

end relation

/-- An irreducible factor of the relation that depends on all three variables is not locally
additive. -/
theorem factor_not_localAddition {f h : Fin 3 → ℂ[X][X]} {e d : Fin 3 → ℕ} {lam mu : ℂ}
    (hf : ∀ i, IsCurve (f i) (e i)) (hlam : lam ≠ 0) (hh : ∀ i, MonicCurve (h i) (d i))
    (hc : ∀ i, Chart lam mu (f i) (h i))
    (hcirc : ¬ ∃ z w : ℂ, ∀ i, f i ∣ circ z w 1)
    (hlin : (∀ i, e i = 1) → ∃ i₀, FreeSide f i₀)
    {F : MvPolynomial (Fin 3) ℂ} (hF : Irreducible F) (hd : ∀ i, MvPolynomial.pderiv i F ≠ 0)
    (hdvd : F ∣ relation lam mu h d) : ¬ LocalAddition F := by
  refine not_localAddition hf hcirc hlin lam mu hF hd ?_
  intro Ω _ _ _ t ht
  have h0 : MvPolynomial.aeval t (relation lam mu h d) = 0 := by
    obtain ⟨G, hG⟩ := hdvd
    rw [hG, map_mul, ht, zero_mul]
  obtain ⟨p, q, h1, h2⟩ := (relation_eq_zero_iff hlam hh hc t).mp h0
  exact ⟨p, q, h1, exists_center h2⟩

end Erdos104UnitCircles
