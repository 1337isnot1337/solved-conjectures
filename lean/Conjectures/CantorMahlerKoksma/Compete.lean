import Conjectures.CantorMahlerKoksma.Scheme

/-!
# Competing polynomials, and the existence of schemes

A lower bound for `|G(α)|` at the marked number of a stage passes to the constructed point when the
height of `G` is not too large. We also turn a sequence of scales into a scheme.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology Polynomial

noncomputable section

/-- **Transfer to the point.** -/
theorem compete {b : ℝ} (hb : 1 < b) (m g : ℕ) {E p Q R V κ : ℝ} (hp : 0 < p) (hE0 : 0 ≤ E)
    (hE : E < p * (V - g)) (hER : E + Q < R) :
    ∃ x0 : ℕ, ∀ x : ℕ, x0 ≤ x → ∀ ξ α : ℝ, 0 ≤ ξ → ξ ≤ 1 →
      |ξ - α| ≤ b ^ (-R * x + √x + κ) → ∀ G : ℤ[X], G ≠ 0 → G.natDegree = m →
      b ^ (-E * x - κ) ≤ (height G : ℝ) ^ g * |aeval α G| → b ^ (p * x) ≤ height G →
      (height G : ℝ) ^ (g + 1) ≤ b ^ (Q * x) →
      (height G : ℝ) ^ (-V) ≤ |aeval ξ G| ∧
        ∀ γ : ℝ, aeval γ G = 0 → (height G : ℝ) ^ (-V - 1) ≤ |ξ - γ| := by
  have hb0 : 0 < b := by linarith
  have mono : ∀ {r s : ℝ}, r ≤ s → b ^ r ≤ b ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb.le h
  have hVg : 0 < V - g := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos hp.le (not_lt.1 hcon)
    linarith
  have hV : 0 < V := by have : (0 : ℝ) ≤ g := by positivity
                        linarith
  set K : ℝ := (m + 1) * (m * 2 ^ m) + 1 with hK
  have hK1 : 1 ≤ K := by rw [hK]; linarith [(by positivity : (0 : ℝ) ≤ (m + 1) * (m * 2 ^ m))]
  obtain ⟨κ1, k1, hκ1⟩ := exists_rpow_ge hb K
  obtain ⟨κ2, k2, hκ2⟩ := exists_rpow_ge hb 2
  obtain ⟨n1, h1⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_sqrt (ε := R - E - Q) (by linarith) (2 * |κ| + κ1 + κ2)))
  obtain ⟨n2, h2⟩ := slope_ge (ε := p * (V - g) - E) (by linarith) (|κ| + κ1 + κ2)
  refine ⟨max n1 n2, fun x hx ξ α x0 x1 hd G hG0 hGm hGa hH1 hH2 => ?_⟩
  have e1 := h1 x (by omega)
  have e2 := h2 x (by omega)
  have hx0 : (0 : ℝ) ≤ x := by positivity
  have hκ := le_abs_self κ
  have hκ' := abs_nonneg κ
  have hH := one_le_height hG0
  set H : ℝ := (height G : ℝ) with hHd
  have hH0 : 0 < H := by linarith
  -- `α` is close
  have hQ0 : 0 ≤ Q * x := by
    have : (1 : ℝ) ≤ b ^ (Q * x) := (one_le_pow₀ hH).trans hH2
    by_contra hcon
    exact absurd this (not_le.2 (Real.rpow_lt_one_of_one_lt_of_neg hb (not_le.1 hcon)))
  have hd1 : |ξ - α| ≤ 1 := hd.trans (Real.rpow_le_one_of_one_le_of_nonpos hb.le (by nlinarith))
  have hξ2 : |ξ| ≤ 2 := by rw [abs_of_nonneg x0]; linarith
  have hα2 : |α| ≤ 2 := by
    have := abs_le.1 hd1; rw [abs_le]; constructor <;> linarith
  have hdiff := abs_aeval_sub_le G hGm.le (by norm_num : (1 : ℝ) ≤ 2) hα2 hξ2
  have hKH : (m + 1) * (m * 2 ^ m) * H ≤ K * H := by gcongr; linarith
  -- the value at `ξ`
  have hsmall : H ^ g * (K * H * |ξ - α|) ≤ b ^ (-E * x - κ) / 2 := by
    calc _ = K * H ^ (g + 1) * |ξ - α| := by ring
      _ ≤ b ^ κ1 * b ^ (Q * x) * b ^ (-R * x + √x + κ) := by gcongr
      _ = b ^ (κ1 + Q * x + (-R * x + √x + κ)) := by
          rw [Real.rpow_add hb0 (κ1 + Q * x), Real.rpow_add hb0 κ1]
      _ ≤ b ^ (-E * x - κ - κ2) := mono (by linarith)
      _ = b ^ (-E * x - κ) / b ^ κ2 := Real.rpow_sub hb0 _ _
      _ ≤ _ := by gcongr
  have hval : b ^ (-E * x - κ) / 2 ≤ H ^ g * |aeval ξ G| := by
    have h3 : |aeval α G| ≤ |aeval ξ G| + K * H * |ξ - α| := by
      have h4 := abs_sub_abs_le_abs_sub (aeval α G) (aeval ξ G)
      rw [abs_sub_comm ξ α]
      have h5 := mul_le_mul_of_nonneg_right hKH (abs_nonneg (α - ξ))
      linarith
    have h6 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ H ^ g)
    rw [mul_add] at h6
    linarith
  have hKV : K * H ^ (-V) ≤ |aeval ξ G| := by
    have h7 : K * H ^ (-(V - g)) ≤ b ^ (-E * x - κ) / 2 := by
      calc _ ≤ b ^ κ1 * (b ^ (p * x)) ^ (-(V - g)) := 
            mul_le_mul hκ1 (Real.rpow_le_rpow_of_nonpos (by positivity) hH1
              (by linarith : -(V - (g : ℝ)) ≤ 0)) (by positivity) (by positivity)
        _ = b ^ (κ1 + p * x * (-(V - g))) := by rw [← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
        _ ≤ b ^ (-E * x - κ - κ2) := mono (by nlinarith)
        _ = b ^ (-E * x - κ) / b ^ κ2 := Real.rpow_sub hb0 _ _
        _ ≤ _ := by gcongr
    have h8 : H ^ (-(V - g)) = H ^ g * H ^ (-V) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hH0]; congr 1; ring
    rw [h8, mul_left_comm] at h7
    exact le_of_mul_le_mul_left (h7.trans hval) (by positivity)
  have hHV : 0 < H ^ (-V) := by positivity
  refine ⟨(le_mul_of_one_le_left hHV.le hK1).trans hKV, fun γ hγ => ?_⟩
  rcases le_or_gt |ξ - γ| 1 with hle | hgt
  · have hγ2 : |γ| ≤ 2 := by have := abs_le.1 hle; rw [abs_le]; constructor <;> linarith
    have h9 := abs_aeval_sub_le G hGm.le (by norm_num : (1 : ℝ) ≤ 2) hξ2 hγ2
    rw [hγ, sub_zero] at h9
    have h10 : K * H ^ (-V) ≤ K * (H * |ξ - γ|) := by
      calc _ ≤ _ := hKV
        _ ≤ _ := h9
        _ ≤ K * H * |ξ - γ| := by gcongr
        _ = _ := by ring
    have h11 := le_of_mul_le_mul_left h10 (by linarith)
    rw [Real.rpow_sub_one hH0.ne', div_le_iff₀ hH0, mul_comm]
    exact h11
  · exact (Real.rpow_le_one_of_one_le_of_nonpos hH (by linarith)).trans hgt.le

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)}
  (h : DigitCondition b A c)
include h

/-- The conclusion for a competing polynomial. -/
def Beaten (V ξ : ℝ) (F : ℤ[X]) : Prop := (height F : ℝ) ^ (-V) ≤ |aeval ξ F| ∧
  ∀ γ : ℝ, aeval γ F = 0 → (height F : ℝ) ^ (-V - 1) ≤ |ξ - γ|

/-- Competitors of every degree, by the resultant. -/
theorem compete_res (k : ℕ+) {m : ℕ} (hm : m ≠ 0) {p Q V : ℝ} (hΛ : 0 ≤ Λ k) (hp : 0 < p)
    (hE : m * Λ k < p * (V - ((k : ℕ) - 1 : ℕ))) (hER : m * Λ k + Q < R k) :
    ∃ x0 : ℕ, ∀ P : Scheme b A c U Λ s R G, ∀ j, P.k j = k → x0 ≤ P.x j → ∀ ω : ℕ → A,
      ∀ F : ℤ[X], Irreducible F → F.natDegree = m → F ≠ P.polyS ω j → F ≠ -P.polyS ω j → (b : ℝ) ^ (p * P.x j) ≤ height F →
      (height F : ℝ) ^ (k : ℕ) ≤ (b : ℝ) ^ (Q * P.x j) → Beaten V (P.point ω) F := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hk0 : (k : ℕ) ≠ 0 := k.ne_zero
  obtain ⟨κ1, k1, x1, h1⟩ := dist_alpha (G := G) h k
  obtain ⟨κ2, k2, x2, h2⟩ := (G k).split
  obtain ⟨κ3, k3, h3⟩ := Split.resultant_bound hb1 hk0 κ2 hm
  obtain ⟨x3, h4⟩ := compete hb1 m ((k : ℕ) - 1) (κ := κ1 + κ3) hp (by positivity) hE hER
  refine ⟨max x1 (max x2 x3), fun P j hj hx ω F hF hFm n1 n2 hH1 hH2 => ?_⟩
  obtain ⟨-, d2, -⟩ := h1 P j hj (by omega) ω
  obtain ⟨Z, D, N, g, hsp⟩ := h2 (P.x j) (P.t j) (P.startDig ω j) (by omega)
    (by rw [← hj]; exact P.start h ω j)
  have hal : P.alphaS ω j = (G k).alpha (P.x j) (P.t j) (P.startDig ω j) := by
    unfold alphaS; rw [hj]
  rw [← hal] at hsp
  obtain ⟨p0, p1⟩ := P.point_mem h ω
  refine h4 (P.x j) (by omega) _ (P.alphaS ω j) p0 p1 (d2.trans (mono (by linarith))) F hF.ne_zero hFm
    ((mono (by linarith)).trans (h3 hsp F hF hFm n1 n2)) hH1 ?_
  rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]

/-- Competitors of lower degree, by the linear forms in powers of the radical. -/
theorem compete_low (k : ℕ+) {m : ℕ} (hm : 0 < m) (hmk : m < k) {p Q V : ℝ} (hp : 0 < p)
    (hE : 3 * m ^ 2 + 6 * m < p * (V - m)) (hER : 3 * m ^ 2 + 6 * m + Q < R k) :
    ∃ x0 : ℕ, ∀ P : Scheme b A c U Λ s R G, ∀ j, P.k j = k → x0 ≤ P.x j → ∀ ω : ℕ → A,
      ∀ F : ℤ[X], Irreducible F → F.natDegree = m → (b : ℝ) ^ (p * P.x j) ≤ height F →
      (height F : ℝ) ^ (m + 1) ≤ (b : ℝ) ^ (Q * P.x j) → Beaten V (P.point ω) F := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have mono : ∀ {r s : ℝ}, r ≤ s → (b : ℝ) ^ r ≤ (b : ℝ) ^ s := fun h =>
    Real.rpow_le_rpow_of_exponent_le hb1.le h
  have hk0 : (k : ℕ) ≠ 0 := k.ne_zero
  obtain ⟨κ1, k1, x1, h1⟩ := dist_alpha (G := G) h k
  obtain ⟨κ2, k2, x2, h2⟩ := (G k).split
  obtain ⟨κ3, k3, x3, h3⟩ := (G k).low m hm hmk Q
  obtain ⟨x4, h4⟩ := compete hb1 m m (κ := κ1 + κ3) hp (by positivity) hE hER
  refine ⟨max (max x1 x2) (max x3 x4), fun P j hj hx ω F hF hFm hH1 hH2 => ?_⟩
  obtain ⟨-, d2, -⟩ := h1 P j hj (by omega) ω
  have hS : Start b c (G k).L (G k).ρ (U k) (G k).bg (P.x j) (P.t j) (P.startDig ω j) := by
    rw [← hj]; exact P.start h ω j
  obtain ⟨Z, D, N, g, hsp⟩ := h2 (P.x j) (P.t j) (P.startDig ω j) (by omega) hS
  have hal : P.alphaS ω j = (G k).alpha (P.x j) (P.t j) (P.startDig ω j) := by
    unfold alphaS; rw [hj]
  have h5 := h3 (P.x j) (P.t j) (P.startDig ω j) (by omega) hS F hFm
  rw [← hal] at hsp h5
  obtain ⟨p0, p1⟩ := P.point_mem h ω
  have hne : aeval (P.alphaS ω j) F ≠ 0 := fun h0 => by
    have a1 := (of_root hF (by omega) h0).2.1
    have a2 := (of_root hsp.irr (by rw [hsp.deg]; exact hk0) hsp.root).2.1
    rw [hsp.deg] at a2
    omega
  have hH := one_le_height hF.ne_zero
  have h6 := h5 hne ((le_self_pow₀ hH (by omega)).trans hH2)
  exact h4 (P.x j) (by omega) _ (P.alphaS ω j) p0 p1 (d2.trans (mono (by linarith))) F hF.ne_zero hFm
    ((mono (by linarith)).trans h6) hH1 hH2

end Scheme

/-- **Existence of schemes.** For scales above thresholds depending on the degree only, and growing
fast enough, there is a scheme with the given degrees and scales. -/
theorem exists_scheme {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
    (G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)) (hU0 : ∀ k : ℕ+, 0 < U k)
    (hU : ∀ k : ℕ+, U k ≤ 1 / 2) (hR : ∀ k : ℕ+, 1 < R k) :
    ∃ T : ℕ+ → ℕ, ∀ (k : ℕ → ℕ+) (x : ℕ → ℕ), (∀ j, x j ≡ (G (k j)).ρ [MOD (G (k j)).L]) →
      (∀ j, T (k j) ≤ x j) → (∀ j, R (k j) * x j + (G (k j)).L + 2 + (G (k (j + 1))).L ≤
        U (k (j + 1)) * x (j + 1)) →
      ∃ P : Scheme b A c U Λ s R G, P.k = k ∧ P.x = x := by
  have key : ∀ k : ℕ+, ∃ T : ℕ, ∀ x : ℕ, T ≤ x → x ≡ (G k).ρ [MOD (G k).L] → ∀ t a : ℕ,
      |(t : ℝ) - U k * x| ≤ (G k).L → |(a : ℝ) - (R k * x - √x)| ≤ (G k).L →
      0 < t ∧ t < a ∧ (∀ i, (G k).dig x i ∈ A) ∧
        ∀ i, (G k).dig x i ≠ (G k).bg i → t < i ∧ i < a := by
    intro k
    obtain ⟨x0, h0⟩ := (G k).dig_mem
    obtain ⟨x1, h1⟩ := slope_ge (hU0 k) ((G k).L + 1)
    obtain ⟨x2, h2⟩ := slope_ge (ε := 1 / 4) (by norm_num) ((G k).L + 1)
    obtain ⟨n1, h3⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_sqrt (ε := R k - 1 / 2) (by linarith [hR k]) (2 * (G k).L + 1)))
    obtain ⟨n2, h4⟩ := eventually_atTop.1 ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_sqrt (ε := R k - (G k).R') (by linarith [(G k).R'_lt]) ((G k).L + 1)))
    refine ⟨max (max x0 x1) (max x2 (max n1 n2)), fun x hx hxm t a ht ha => ?_⟩
    have e1 := h1 x (by omega)
    have e2 := h2 x (by omega)
    have e3 := h3 x (by omega)
    have e4 := h4 x (by omega)
    have ht' := abs_le.1 ht
    have ha' := abs_le.1 ha
    have hUx : U k * x ≤ 1 / 2 * x := by gcongr; exact hU k
    refine ⟨?_, ?_, (h0 x (by omega) hxm).1, fun i hi => ?_⟩
    · have : (0 : ℝ) < t := by linarith
      exact_mod_cast this
    · have : (t : ℝ) < a := by linarith
      exact_mod_cast this
    · obtain ⟨i1, i2⟩ := (h0 x (by omega) hxm).2 i hi
      constructor
      · have : (t : ℝ) < i := by linarith
        exact_mod_cast this
      · have : (i : ℝ) < a := by linarith
        exact_mod_cast this
  choose T hT using key
  -- positivity of the target for `a`
  have hpos : ∀ k : ℕ+, ∀ x : ℕ, 1 ≤ x → 0 ≤ R k * x - √x := by
    intro k x hx
    have h1 : (1 : ℝ) ≤ x := by exact_mod_cast hx
    have h2 : √(x : ℝ) ≤ x := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    nlinarith [hR k]
  refine ⟨fun k => T k + 1, fun k x hxm hxT' hgrow => ?_⟩
  have hxT : ∀ j, T (k j) + 1 ≤ x j := hxT'
  choose t t1 t2 using fun j => exists_mod_near (G (k j)).L_pos 0 (w := U (k j) * x j)
    (mul_nonneg (hU0 _).le (by positivity))
  choose a a1 a2 using fun j => exists_mod_near (G (k j)).L_pos 0 (w := R (k j) * x j - √(x j))
    (hpos _ _ (by have := hxT j; omega))
  have hall := fun j => hT (k j) (x j) (by have := hxT j; omega) (hxm j) (t j) (a j) (t2 j) (a2 j)
  refine ⟨{
    k := k
    x := x
    t := t
    a := a
    xmod := hxm
    tdvd := fun j => Nat.modEq_zero_iff_dvd.1 (t1 j)
    tpos := fun j => (hall j).1
    tnear := t2
    anear := a2
    advd := fun j => Nat.modEq_zero_iff_dvd.1 (a1 j)
    ta := fun j => (hall j).2.1
    aT := fun j => by
      have e1 := (abs_le.1 (a2 j)).2
      have e2 := (abs_le.1 (t2 (j + 1))).1
      have e3 := hgrow j
      have e4 := Real.sqrt_nonneg (x j : ℝ)
      have : ((a j + 2 : ℕ) : ℝ) ≤ t (j + 1) := by push_cast; linarith
      exact_mod_cast this
    dig_mem := fun j => (hall j).2.2.1
    supp := fun j => (hall j).2.2.2 }, rfl, rfl⟩

end

end CantorMahlerKoksma
