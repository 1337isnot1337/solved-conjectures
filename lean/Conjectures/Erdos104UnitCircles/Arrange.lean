import Conjectures.Erdos104UnitCircles.Moving

/-!
# Arranging three sites over the moving center
-/

open Polynomial

namespace Erdos104UnitCircles

/-- The number `x` is the first coordinate of a site of the curve at unit distance from `(z, w)`. -/
def Site {𝕜 L : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] (f : 𝕜[X][X]) (z w x : L) : Prop :=
  ∃ y, ev (algebraMap 𝕜 L) x y f = 0 ∧ (z - x) * (w - y) = 1

lemma map_ev_alg {𝕜 L M : Type*} [Field 𝕜] [CommRing L] [Algebra 𝕜 L] [CommRing M] [Algebra 𝕜 M]
    (Ψ : L →ₐ[𝕜] M) (x y : L) (f : 𝕜[X][X]) :
    Ψ (ev (algebraMap 𝕜 L) x y f) = ev (algebraMap 𝕜 M) (Ψ x) (Ψ y) f := by
  have := map_ev (algebraMap 𝕜 L) (Ψ : L →+* M) x y f
  rw [AlgHom.comp_algebraMap] at this
  exact this

section basic

variable {𝕜 L M : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] [Field M] [Algebra 𝕜 M]

lemma Site.map {f : 𝕜[X][X]} {z w x : L} (h : Site f z w x) (Ψ : L →ₐ[𝕜] M) :
    Site f (Ψ z) (Ψ w) (Ψ x) := by
  obtain ⟨y, h1, h2⟩ := h
  refine ⟨Ψ y, by rw [← map_ev_alg, h1, map_zero], ?_⟩
  rw [← map_sub, ← map_sub, ← map_mul, h2, map_one]

lemma Site.root {f : 𝕜[X][X]} {z w x : L} (h : Site f z w x) : (sheetPoly f z w).eval x = 0 := by
  obtain ⟨y, h1, h2⟩ := h
  rw [eval_sheetPoly f h2, h1, mul_zero]

end basic

variable {𝕜 Ω : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field Ω] [Algebra 𝕜 Ω] [IsAlgClosed Ω]

/-- Moving a pair of sites, in terms of first coordinates. -/
lemma IsCurve.move_sites {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e) {z w x y x' y' : Ω}
    (hp : IsPlane 𝕜 z w) (hx : Site f z w x) (hy : Site f z w y) (hxy : x ≠ y)
    (hx' : Site f z w x') (hy' : Site f z w y') (hxy' : x' ≠ y') :
    ∃ Ψ : Ω →ₐ[𝕜] Ω, Ψ z = z ∧ Ψ w = w ∧ Ψ x = x' ∧ Ψ y = y' := by
  obtain ⟨_, h1, h2⟩ := hx
  obtain ⟨_, h3, h4⟩ := hy
  obtain ⟨_, h5, h6⟩ := hx'
  obtain ⟨_, h7, h8⟩ := hy'
  obtain ⟨Ψ, k1, k2, k3, k4⟩ := hf.move_pair he hp h1 h2 h3 h4 hxy h5 h6 h7 h8 hxy'
  exact ⟨Ψ, k3, k4, k1, k2⟩

/-- Three different sites can be moved, keeping the first, so that the other two avoid one
forbidden site. -/
lemma IsCurve.avoid {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) (he : 2 ≤ e) {z w x y y' : Ω}
    (hp : IsPlane 𝕜 z w) (hx : Site f z w x) (hy : Site f z w y) (hy' : Site f z w y')
    (hxy : x ≠ y) (hxy' : x ≠ y') (ok : Ω → Prop)
    (hok : ∀ u v, Site f z w u → Site f z w v → u ≠ x → v ≠ x → ¬ ok u → ¬ ok v → u = v)
    {c d : Ω} (hc : Site f z w c) (hd : Site f z w d) (hcx : c ≠ x) (hdx : d ≠ x) (hcd : c ≠ d)
    (okc : ok c) (okd : ok d) :
    ∃ Ψ : Ω →ₐ[𝕜] Ω, Ψ z = z ∧ Ψ w = w ∧ Ψ x = x ∧ ok (Ψ y) ∧ ok (Ψ y') := by
  obtain ⟨Ψ₁, a1, a2, a3, a4⟩ := hf.move_sites he hp hx hy hxy hx hc hcx.symm
  obtain ⟨Ψ₂, b1, b2, b3, b4⟩ := hf.move_sites he hp hx hy hxy hx hd hdx.symm
  by_cases h1 : ok (Ψ₁ y')
  · exact ⟨Ψ₁, a1, a2, a3, by rw [a4]; exact okc, h1⟩
  by_cases h2 : ok (Ψ₂ y')
  · exact ⟨Ψ₂, b1, b2, b3, by rw [b4]; exact okd, h2⟩
  have s1 : Site f z w (Ψ₁ y') := by have := hy'.map Ψ₁; rwa [a1, a2] at this
  have s2 : Site f z w (Ψ₂ y') := by have := hy'.map Ψ₂; rwa [b1, b2] at this
  have n1 : Ψ₁ y' ≠ x := fun h => hxy' (Ψ₁.injective (a3.trans h.symm))
  have n2 : Ψ₂ y' ≠ x := fun h => hxy' (Ψ₂.injective (b3.trans h.symm))
  have h3 := hok _ _ s1 s2 n1 n2 h1 h2
  obtain ⟨Ψ₃, c1, c2, c3, c4⟩ := hf.move_sites he hp hx s1 n1.symm hx hc hcx.symm
  by_cases h4 : ok (Ψ₃ c)
  · exact ⟨Ψ₃.comp Ψ₁, by simp [a1, c1], by simp [a2, c2], by simp [a3, c3], by simpa [a4] using h4,
      by simpa [c4] using okc⟩
  by_cases h5 : ok (Ψ₃ d)
  · exact ⟨Ψ₃.comp Ψ₂, by simp [b1, c1], by simp [b2, c2], by simp [b3, c3], by simpa [b4] using h5,
      by simpa [← h3, c4] using okc⟩
  exfalso
  have s3 : Site f z w (Ψ₃ c) := by have := hc.map Ψ₃; rwa [c1, c2] at this
  have s4 : Site f z w (Ψ₃ d) := by have := hd.map Ψ₃; rwa [c1, c2] at this
  exact hcd (Ψ₃.injective (hok _ _ s3 s4 (fun h => hcx (Ψ₃.injective (h.trans c3.symm)))
    (fun h => hdx (Ψ₃.injective (h.trans c3.symm))) h4 h5))

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- Two irreducible curves with a common generic point are the same. -/
lemma IsCurve.same {f g : 𝕜[X][X]} {e e' : ℕ} (hf : IsCurve f e) (hg : IsCurve g e') {L : Type*}
    [Field L] [Algebra 𝕜 L] {x y : L} (hx : x ∉ acl 𝕜 (∅ : Set L))
    (h : ev (algebraMap 𝕜 L) x y f = 0) (h' : ev (algebraMap 𝕜 L) x y g = 0) : Associated f g := by
  classical
  let _ : NormalizationMonoid 𝕜[X] := Classical.choice inferInstance
  let _ : NormalizedGCDMonoid 𝕜[X] := Classical.choice inferInstance
  have hinj : Function.Injective (eval₂RingHom (algebraMap 𝕜 L) x) :=
    (injective_iff_map_eq_zero _).mpr fun p hp => transc_pt hx p hp
  exact (hf.irr.dvd_irreducible_iff_associated hg.irr).mp
    (dvd_of_common_root _ hinj hf.irr (by rw [hf.degB]; exact hf.pos.ne') h h')

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
lemma ev_dvd {f g : 𝕜[X][X]} (h : f ∣ g) {L : Type*} [CommRing L] [Algebra 𝕜 L] {x y : L}
    (h0 : ev (algebraMap 𝕜 L) x y f = 0) : ev (algebraMap 𝕜 L) x y g = 0 := by
  obtain ⟨c, rfl⟩ := h
  rw [ev, eval₂_mul]; exact mul_eq_zero_of_left h0 _

omit [IsAlgClosed 𝕜] [CharZero 𝕜] in
/-- Roots of the image of the sheet polynomial come from sites. -/
lemma IsCurve.site_preimage {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {z w : Ω}
    (hp : IsPlane 𝕜 z w) {N : Type*} [Field N] [Algebra 𝕜 N] (Φ : Ω →ₐ[𝕜] N) {x : N}
    (hx : (sheetPoly f (Φ z) (Φ w)).eval x = 0) : ∃ y, Site f z w y ∧ Φ y = x := by
  have hw : w ∉ acl 𝕜 (∅ : Set Ω) := fun h => hp.snd (acl_le (Set.empty_subset _) h)
  have hP := (hf.sheetPoly_natDegree (z := z) hw).2
  have hP' : (sheetPoly f z w).map (Φ : Ω →+* N) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (Φ : Ω →+* N).injective).mpr hP
  have h1 : x ∈ ((sheetPoly f z w).map (Φ : Ω →+* N)).roots := by
    rw [mem_roots hP', sheetPoly_map]; exact hx
  rw [(IsAlgClosed.splits (sheetPoly f z w)).roots_map, Multiset.mem_map] at h1
  obtain ⟨y, hy, rfl⟩ := h1
  have h2 := hf.site_of_root hp.fst ((mem_roots hP).mp hy)
  exact ⟨y, ⟨_, h2.2.2, h2.2.1⟩, rfl⟩

variable {k N : Type*} [Field k] [IsAlgClosed k] [Algebra 𝕜 k] {δ : Derivation 𝕜 k k} {a b α β : k}
  [Field N] [IsAlgClosed N] [Algebra 𝕜 N]

/-- Three different sites over a generic center can be placed over the moving center so that the
last is the point of tangency and the other two are families. -/
theorem exists_arrangement {f : Fin 3 → 𝕜[X][X]} {e : Fin 3 → ℕ} (hf : ∀ i, IsCurve (f i) (e i))
    (hδ : ∀ x : k, δ x = 0 ↔ x ∈ acl 𝕜 (∅ : Set k)) (T : Tangency δ a b α β)
    (hcur : ev (algebraMap 𝕜 k) a b (f 2) = 0)
    (hout : ∀ i, ev (algebraMap 𝕜 k) (a + 2 * α) (b + 2 * β) (f i) ≠ 0)
    (hdich : 2 ≤ e 2 ∨ ∀ i, i ≠ 2 → ev (algebraMap 𝕜 k) a b (f i) ≠ 0)
    (j : PowerSeries k →ₐ[𝕜] N) (hj : Function.Injective j)
    (ha' : j (PowerSeries.C a) ∉ acl 𝕜 (∅ : Set N))
    (hz' : j (cenZ a α) ∉ acl 𝕜 {j (PowerSeries.C a)})
    {z w : Ω} (hp : IsPlane 𝕜 z w) {p : Fin 3 → Ω} (hs : ∀ i, Site (f i) z w (p i))
    (hne : ∀ i i', i ≠ i' → p i ≠ p i') :
    ∃ Θ : Ω →ₐ[𝕜] N, Θ z = j (cenZ a α) ∧ Θ w = j (cenW b β) ∧ Θ (p 2) = j (PowerSeries.C a) ∧
      ∀ i, i ≠ 2 → ∃ A B, GoodSite (f i) a b α β A B ∧ j A = Θ (p i) := by
  have ha : a ∉ acl 𝕜 (∅ : Set k) := fun h => T.moving ((hδ _).mpr h)
  -- the point of tangency is a site over the moving center
  have h1 : (cenZ a α - PowerSeries.C a) * (cenW b β - PowerSeries.C b) = 1 := by
    have h3 : (PowerSeries.C α : PowerSeries k) * PowerSeries.C β = 1 := by
      rw [← map_mul, T.unit, map_one]
    rw [cenZ, cenW]
    linear_combination (1 + PowerSeries.X) * (1 + PowerSeries.X : PowerSeries k)⁻¹ * h3
      + one_add_X_mul_inv (k := k)
  have h2 : (j (cenZ a α) - j (PowerSeries.C a)) * (j (cenW b β) - j (PowerSeries.C b)) = 1 := by
    rw [← map_sub, ← map_sub, ← map_mul, h1, map_one]
  let c : k →ₐ[𝕜] PowerSeries k := ⟨PowerSeries.C, fun r => (PowerSeries.algebraMap_apply).symm⟩
  have h3 : ev (algebraMap 𝕜 N) (j (PowerSeries.C a)) (j (PowerSeries.C b)) (f 2) = 0 := by
    have := map_ev_alg (j.comp c) a b (f 2)
    rw [hcur, map_zero] at this
    exact this.symm
  obtain ⟨y₂, g1, g2⟩ := hs 2
  obtain ⟨Φ, k1, -, k3, k4⟩ := (hf 2).move_sheet hp g1 g2 h3 h2 ha' hz'
  have s2 : Site (f 2) z w (p 2) := hs 2
  obtain ⟨-, hbad, G, hG, hGc⟩ := (hf 2).sites_good hδ T (hout 2) j hj
  obtain ⟨b', hb'⟩ := hbad hcur
  let ok : Ω → Prop := fun x => ∃ A B, GoodSite (f 2) a b α β A B ∧ j A = Φ x
  have hok : ∀ x, Site (f 2) z w x → x ≠ p 2 → Φ x ≠ b' → ok x := by
    intro x hx hxp hxb
    have h4 := (hx.map Φ).root
    rw [k3, k4] at h4
    obtain ⟨A, B, h5, h6⟩ := hb' _ h4 (by rw [← k1]; exact fun h => hxp (Φ.injective h)) hxb
    exact ⟨A, B, h5, h6⟩
  have hok' : ∀ u v, Site (f 2) z w u → Site (f 2) z w v → u ≠ p 2 → v ≠ p 2 → ¬ ok u → ¬ ok v →
      u = v := by
    intro u v hu hv hup hvp ou ov
    have e1 : Φ u = b' := by by_contra h; exact ou (hok u hu hup h)
    have e2 : Φ v = b' := by by_contra h; exact ov (hok v hv hvp h)
    exact Φ.injective (e1.trans e2.symm)
  -- a good placement in terms of an automorphism of the source
  have main : ∃ Ψ : Ω →ₐ[𝕜] Ω, Ψ z = z ∧ Ψ w = w ∧ Ψ (p 2) = p 2 ∧
      ∀ i, i ≠ 2 → ev (algebraMap 𝕜 k) a b (f i) = 0 → ok (Ψ (p i)) := by
    rcases hdich with he | hsingle
    swap
    · exact ⟨AlgHom.id 𝕜 Ω, rfl, rfl, rfl, fun i hi h => absurd h (hsingle i hi)⟩
    have hsite : ∀ i, ev (algebraMap 𝕜 k) a b (f i) = 0 → Site (f 2) z w (p i) := by
      intro i hi
      obtain ⟨y, h4, h5⟩ := hs i
      exact ⟨y, ev_dvd ((hf i).same (hf 2) ha hi hcur).dvd h4, h5⟩
    obtain ⟨c', hc', d', hd', hcd'⟩ := Finset.one_lt_card.mp (show 1 < G.card by omega)
    have pre : ∀ x ∈ G, ∃ y, Site (f 2) z w y ∧ Φ y = x ∧ y ≠ p 2 ∧ ok y := by
      intro x hx
      obtain ⟨A, B, h4, rfl⟩ := hG x hx
      have h5 : Site (f 2) (Φ z) (Φ w) (j A) := by
        refine ⟨j B, ?_, ?_⟩
        · rw [← map_ev_alg, h4.mem, map_zero]
        · rw [k3, k4, ← map_sub, ← map_sub, ← map_mul, h4.dist, map_one]
      obtain ⟨y, h6, h7⟩ := (hf 2).site_preimage hp Φ h5.root
      refine ⟨y, h6, h7, ?_, A, B, h4, h7.symm⟩
      rintro rfl
      rw [k1] at h7
      apply h4.away
      rw [← hj h7, PowerSeries.constantCoeff_C, add_sub_cancel_left]
    obtain ⟨c, hc, hcΦ, hcp, okc⟩ := pre c' hc'
    obtain ⟨d, hd, hdΦ, hdp, okd⟩ := pre d' hd'
    have hcd : c ≠ d := by rintro rfl; exact hcd' (hcΦ.symm.trans hdΦ)
    by_cases h0 : ev (algebraMap 𝕜 k) a b (f 0) = 0
    · by_cases h1 : ev (algebraMap 𝕜 k) a b (f 1) = 0
      · obtain ⟨Ψ, m1, m2, m3, m4, m5⟩ := (hf 2).avoid he hp s2 (hsite 0 h0) (hsite 1 h1)
          (hne 2 0 (by decide)) (hne 2 1 (by decide)) ok hok' hc hd hcp hdp hcd okc okd
        refine ⟨Ψ, m1, m2, m3, fun i hi _ => ?_⟩
        fin_cases i
        · exact m4
        · exact m5
        · exact absurd rfl hi
      · obtain ⟨Ψ, m1, m2, m3, m4⟩ := (hf 2).move_sites he hp s2 (hsite 0 h0) (hne 2 0 (by decide))
          s2 hc hcp.symm
        refine ⟨Ψ, m1, m2, m3, fun i hi hi' => ?_⟩
        fin_cases i
        · change ok (Ψ (p 0)); rw [m4]; exact okc
        · exact absurd hi' h1
        · exact absurd rfl hi
    · by_cases h1 : ev (algebraMap 𝕜 k) a b (f 1) = 0
      · obtain ⟨Ψ, m1, m2, m3, m4⟩ := (hf 2).move_sites he hp s2 (hsite 1 h1) (hne 2 1 (by decide))
          s2 hc hcp.symm
        refine ⟨Ψ, m1, m2, m3, fun i hi hi' => ?_⟩
        fin_cases i
        · exact absurd hi' h0
        · change ok (Ψ (p 1)); rw [m4]; exact okc
        · exact absurd rfl hi
      · refine ⟨AlgHom.id 𝕜 Ω, rfl, rfl, rfl, fun i hi hi' => ?_⟩
        fin_cases i
        · exact absurd hi' h0
        · exact absurd hi' h1
        · exact absurd rfl hi
  obtain ⟨Ψ, m1, m2, m3, m4⟩ := main
  refine ⟨Φ.comp Ψ, by rw [AlgHom.comp_apply, m1, k3], by rw [AlgHom.comp_apply, m2, k4],
    by rw [AlgHom.comp_apply, m3, k1], fun i hi => ?_⟩
  by_cases hi' : ev (algebraMap 𝕜 k) a b (f i) = 0
  · obtain ⟨A, B, h4, h5⟩ := m4 i hi hi'
    exact ⟨A, B, ⟨h4.dist, ev_dvd ((hf 2).same (hf i) ha hcur hi').dvd h4.mem, h4.away⟩, h5⟩
  · have h4 := ((hs i).map (Φ.comp Ψ)).root
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, m1, m2, k3, k4] at h4
    exact ((hf i).sites_good hδ T (hout i) j hj).1 hi' _ h4

end Erdos104UnitCircles
