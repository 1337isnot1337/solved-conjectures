import Conjectures.Erdos104UnitCircles.Row

/-!
# A trace determines its two free sites
-/

open Polynomial

namespace Erdos104UnitCircles

universe v

/-- Algebraic dependence is reflected by homomorphisms of fields. -/
lemma mem_acl_of_map {𝕜 L K : Type*} [Field 𝕜] [Field L] [Algebra 𝕜 L] [Field K] [Algebra 𝕜 K]
    (ι : L →ₐ[𝕜] K) {S : Set L} {u : L} (h : ι u ∈ acl 𝕜 (ι '' S)) : u ∈ acl 𝕜 S := by
  obtain ⟨p, hp, hpu⟩ := mem_acl.mp h
  have hmem : ∀ i, ∃ q ∈ IntermediateField.adjoin 𝕜 S, ι q = (p.coeff i : K) := by
    intro i
    have h1 := (p.coeff i).2
    have h2 : ∀ r ∈ IntermediateField.adjoin 𝕜 (ι '' S), ∃ q ∈ IntermediateField.adjoin 𝕜 S, ι q = r := by
      intro r hr
      rw [← IntermediateField.adjoin_map] at hr
      exact hr
    exact h2 _ h1
  have hlift : p.map (algebraMap (IntermediateField.adjoin 𝕜 (ι '' S)) K) ∈ Polynomial.lifts (ι : L →+* K) := by
    refine (Polynomial.lifts_iff_coeff_lifts _).mpr fun i => ?_
    obtain ⟨q, -, hq⟩ := hmem i
    rw [coeff_map]; exact ⟨q, hq⟩
  obtain ⟨Q, hQ⟩ := (Polynomial.mem_lifts _).mp hlift
  have hinj : Function.Injective (ι : L →+* K) := (ι : L →+* K).injective
  refine mem_acl_of_root Q ?_ (fun i => ?_) ?_
  · rintro rfl
    rw [Polynomial.map_zero] at hQ
    exact hp ((Polynomial.map_eq_zero_iff
      (algebraMap (IntermediateField.adjoin 𝕜 (ι '' S)) K).injective).mp hQ.symm)
  · obtain ⟨q, hq, hq'⟩ := hmem i
    have h1 : ι (Q.coeff i) = ι q := by
      have := congrArg (fun P => P.coeff i) hQ
      simp only [coeff_map] at this
      rw [hq']; exact this
    rw [hinj h1]
    exact mem_acl.mpr (isAlgebraic_algebraMap (⟨q, hq⟩ : IntermediateField.adjoin 𝕜 S))
  · apply hinj
    rw [map_zero]
    have h1 := (hom_eval₂ Q (RingHom.id L) (ι : L →+* K) u).symm
    rw [RingHom.comp_id, ← eval_map, hQ, eval_map] at h1
    exact h1.symm.trans hpu

section derivation

variable {𝕜 N : Type*} [Field 𝕜] [Field N] [Algebra 𝕜 N] (δ : Derivation 𝕜 N N)

lemma der_unit_site {z w a b : N} (h : (z - a) * (w - b) = 1) :
    δ z - δ a + (z - a) ^ 2 * (δ w - δ b) = 0 := by
  have h1 := congrArg δ h
  rw [Derivation.leibniz, map_sub, map_sub, Derivation.map_one_eq_zero, smul_eq_mul, smul_eq_mul] at h1
  linear_combination (z - a) * h1 - (δ z - δ a) * h

lemma der_center {z w a b c d : N} (h : (z - a) * (w - b) = 1) (h' : (z - c) * (w - d) = 1)
    (hc : δ c = 0) (hd : δ d = 0) :
    δ z * ((z - c) ^ 2 - (z - a) ^ 2) = (z - c) ^ 2 * (δ a + (z - a) ^ 2 * δ b) ∧
      δ w * (z - c) ^ 2 = -δ z := by
  have h1 := der_unit_site δ h
  have h2 := der_unit_site δ h'
  rw [hc, hd, sub_zero, sub_zero] at h2
  exact ⟨by linear_combination (z - c) ^ 2 * h1 - (z - a) ^ 2 * h2, by linear_combination h2⟩

end derivation

/-- The coordinate `lam * a + mu * b` is unramified at a generic point of a curve over which it is
finite. -/
lemma IsCurve.unramified {𝕜 K : Type*} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field K] [Algebra 𝕜 K]
    {f : 𝕜[X][X]} {e : ℕ} (hf : IsCurve f e) {lam mu : 𝕜} {A B v : K}
    (h : ev (algebraMap 𝕜 K) A B f = 0) (hA : A ∉ acl 𝕜 (∅ : Set K)) (hv : v ∉ acl 𝕜 {A})
    (hfin : A ∈ acl 𝕜 {lam • A + mu • B}) :
    lam • ev (algebraMap 𝕜 K) A B (derivative f)
      - mu • ev (algebraMap 𝕜 K) B A (derivative (Bivariate.swap f)) ≠ 0 := by
  intro h0
  obtain ⟨δ, -, -, hδ, -⟩ := exists_der (S := (∅ : Set K)) (T := {A}) (Set.empty_subset _)
    (mem_acl_self A) hA hv
  have h1 := congrArg δ h
  rw [der_ev, map_zero] at h1
  have h2 := hf.smooth hA h
  simp only [Algebra.smul_def] at h0
  have h3 : δ (lam • A + mu • B) = 0 := by
    rw [map_add, Derivation.map_smul, Derivation.map_smul, Algebra.smul_def, Algebra.smul_def]
    apply mul_right_cancel₀ h2
    linear_combination δ A * h0 + algebraMap 𝕜 K mu * h1
  exact hδ (der_acl δ (S := {lam • A + mu • B}) (fun s hs => by rw [hs]; exact h3) hfin)

/-- The four coordinates of two free sites are algebraically independent. -/
structure Free4 (𝕜 : Type*) {K : Type*} [Field 𝕜] [Field K] [Algebra 𝕜 K] (x y x' y' : K) : Prop where
  h1 : x ∉ acl 𝕜 (∅ : Set K)
  h2 : y ∉ acl 𝕜 {x}
  h3 : x' ∉ acl 𝕜 {x, y}
  h4 : y' ∉ acl 𝕜 (insert x' {x, y})

section trace

variable {𝕜 : Type*} {N : Type v} [Field 𝕜] [IsAlgClosed 𝕜] [CharZero 𝕜] [Field N]
  [IsAlgClosed N] [Algebra 𝕜 N] {f g : 𝕜[X][X]} {e e' : ℕ} {lam mu : 𝕜}
  {a b c d z w x y a' b' c' d' z' w' x' y' : N} {T : Set N}

omit [IsAlgClosed N] in
/-- At a place above an antipodal position, the motion of the first free site is orthogonal to the
direction to the second site. -/
theorem antipodal_motion (hf : IsCurve f e) (hg : IsCurve g e') (r : Row f g a b c d z w x y)
    (r' : Row f g a' b' c' d' z' w' x' y') (ht : lam • a + mu • b = lam • a' + mu • b')
    (hfin : ∀ (K : Type v) [Field K] [Algebra 𝕜 K] (A B : K), ev (algebraMap 𝕜 K) A B f = 0 →
      A ∈ acl 𝕜 {lam • A + mu • B})
    (hint : ∀ (κ : Type v) [Field κ] [Algebra 𝕜 κ] (θ : Place 𝕜 N κ) (A B : N) (τ : κ),
      ev (algebraMap 𝕜 N) A B f = 0 → θ.At (lam • A + mu • B) τ → ∃ A₁ B₁, θ.At A A₁ ∧ θ.At B B₁)
    (hx : x ∈ acl 𝕜 T) (hy : y ∈ acl 𝕜 T) (hx' : x' ∈ acl 𝕜 T) (hy' : y' ∈ acl 𝕜 T)
    (hgen : Free4 𝕜 x y x' y') (hc : c ∉ acl 𝕜 T) (δ : Derivation 𝕜 N N)
    (hT : ∀ ω ∈ acl 𝕜 T, δ ω ∈ acl 𝕜 T) (h1 : δ c = 0) (h2 : δ d = 0) (h3 : δ c' = 0) (h4 : δ d' = 0)
    {c₀ d₀ : N} (hc₀ : c₀ ∈ acl 𝕜 T) (hd₀ : d₀ ∈ acl 𝕜 T) (h₀ : ev (algebraMap 𝕜 N) c₀ d₀ g = 0)
    (h4' : (x - c₀) * (y - d₀) = 4) : δ x + ((x - c₀) / 2) ^ 2 * δ y = 0 := by
  let Λ := acl 𝕜 T
  have hcomp : (algebraMap Λ N).comp (algebraMap 𝕜 Λ) = algebraMap 𝕜 N := rfl
  obtain ⟨κ, _, _, _, ι, θ, hΛ, hcC, hdD⟩ := exists_place (Λ := Λ) (f := bmap (algebraMap 𝕜 Λ) g)
    (c₀ := ⟨c₀, hc₀⟩) (d₀ := ⟨d₀, hd₀⟩) (irreducible_bmap _ hg.irr) (fun h => hc (mem_acl_of_base h))
    (by rw [ev_bmap, hcomp]; exact r.onB) (by
      apply (algebraMap Λ N).injective
      rw [map_zero, map_ev, ev_bmap]
      exact h₀)
  have hat : ∀ (u : N) (hu : u ∈ acl 𝕜 T), θ.At u (ι ⟨u, hu⟩) := fun u hu => hΛ ⟨u, hu⟩
  -- independence passes to the residue field
  have hpull : ∀ (S : Set Λ) (u : N) (hu : u ∈ acl 𝕜 T), ι ⟨u, hu⟩ ∈ acl 𝕜 (ι '' S) →
      u ∈ acl 𝕜 ((↑) '' S : Set N) := by
    intro S u hu h
    have h5 := mem_acl_of_map ι h
    have h6 : ∀ v ∈ acl 𝕜 S, (v : N) ∈ acl 𝕜 ((↑) '' S : Set N) := by
      intro v hv
      obtain ⟨p, hp, hpv⟩ := mem_acl.mp hv
      refine mem_acl_of_root ((p.map (algebraMap _ Λ)).map (algebraMap Λ N)) ?_ (fun i => ?_) ?_
      · exact (Polynomial.map_ne_zero_iff (algebraMap Λ N).injective).mpr
          ((Polynomial.map_ne_zero_iff
            (algebraMap (IntermediateField.adjoin 𝕜 S) Λ).injective).mpr hp)
      · rw [coeff_map, coeff_map]
        have h7 : ∀ t ∈ IntermediateField.adjoin 𝕜 S, (t : N) ∈ acl 𝕜 ((↑) '' S : Set N) := by
          intro t ht
          induction ht using IntermediateField.adjoin_induction with
          | mem t ht => exact subset_acl _ ⟨t, ht, rfl⟩
          | algebraMap r => exact algebraMap_mem_acl _ r
          | add a b _ _ ha hb => exact add_mem ha hb
          | inv a _ ha => exact inv_mem ha
          | mul a b _ _ ha hb => exact mul_mem ha hb
        exact h7 _ (p.coeff i).2
      · have h8 : (p.map (algebraMap _ Λ)).eval v = 0 := by rw [eval_map]; exact hpv
        rw [eval_map]
        have h9 := (hom_eval₂ (p.map (algebraMap (IntermediateField.adjoin 𝕜 S) Λ)) (RingHom.id Λ)
          (algebraMap Λ N) v).symm
        rw [RingHom.comp_id] at h9
        exact h9.trans (by rw [show eval₂ (RingHom.id Λ) v _ = _ from h8, map_zero])
    exact h6 _ h5
  let xΛ : Λ := ⟨x, hx⟩
  let yΛ : Λ := ⟨y, hy⟩
  let xΛ' : Λ := ⟨x', hx'⟩
  have hX : ι xΛ ∉ acl 𝕜 (∅ : Set κ) := fun h => hgen.h1 (by
    have := hpull ∅ x hx (by rw [Set.image_empty]; exact h)
    rwa [Set.image_empty] at this)
  have hY : ι yΛ ∉ acl 𝕜 {ι xΛ} := fun h => hgen.h2 (by
    have := hpull {xΛ} y hy (by rw [Set.image_singleton]; exact h)
    rwa [Set.image_singleton] at this)
  have hX' : ι xΛ' ∉ acl 𝕜 {ι xΛ, ι yΛ} := fun h => hgen.h3 (by
    have := hpull {xΛ, yΛ} x' hx' (by rw [Set.image_pair]; exact h)
    rwa [Set.image_pair] at this)
  have hY' : ι ⟨y', hy'⟩ ∉ acl 𝕜 (insert (ι xΛ') {ι xΛ, ι yΛ}) := fun h => hgen.h4 (by
    have := hpull (insert xΛ' {xΛ, yΛ}) y' hy' (by rw [Set.image_insert_eq, Set.image_pair]; exact h)
    rwa [Set.image_insert_eq, Set.image_pair] at this)
  have hgD : ev (algebraMap 𝕜 κ) (ι ⟨c₀, hc₀⟩) (ι ⟨d₀, hd₀⟩) g = 0 := by
    rw [← map_ev_alg]
    have : ev (algebraMap 𝕜 Λ) ⟨c₀, hc₀⟩ ⟨d₀, hd₀⟩ g = 0 := by
      apply (algebraMap Λ N).injective
      rw [map_zero, map_ev]; exact h₀
    rw [this, map_zero]
  have h4κ : (ι xΛ - ι ⟨c₀, hc₀⟩) * (ι yΛ - ι ⟨d₀, hd₀⟩) = 4 := by
    rw [← map_sub, ← map_sub, ← map_mul, ← map_ofNat ι 4]
    congr 1; exact Subtype.ext h4'
  obtain ⟨A, B, hA, hB, hZ, hW, hfA, hA0, hAS, hne⟩ :=
    r.antipodal hf hg (hat x hx) (hat y hy) hcC hdD hX hY hgD h4κ
  have hlin : ∀ {u v : N} {U V : κ}, θ.At u U → θ.At v V →
      θ.At (lam • u + mu • v) (lam • U + mu • V) := fun hu hv => by
    simp only [Algebra.smul_def]
    exact ((Place.at_algebraMap θ lam).mul hu).add ((Place.at_algebraMap θ mu).mul hv)
  have htau := hlin hA hB
  obtain ⟨A', B', hA', hB'⟩ := hint κ θ a' b' _ r'.onA (by rw [← ht]; exact htau)
  have hfA' : ev (algebraMap 𝕜 κ) A' B' f = 0 := by
    have := hA'.ev hB' f
    rw [r'.onA] at this
    exact this.unique (Place.at_zero θ)
  have htt : lam • A + mu • B = lam • A' + mu • B' := by
    have := hlin hA' hB'
    rw [← ht] at this
    exact htau.unique this
  have hlinmem : ∀ (S : Set κ) (U V : κ), ev (algebraMap 𝕜 κ) U V f = 0 → U ∈ acl 𝕜 S →
      lam • U + mu • V ∈ acl 𝕜 S := by
    intro S U V h hU
    have hV : V ∈ acl 𝕜 S := acl_le (Set.singleton_subset_iff.mpr hU) (hf.mem_acl h)
    simp only [Algebra.smul_def]
    exact add_mem (mul_mem (algebraMap_mem_acl _ _) hU) (mul_mem (algebraMap_mem_acl _ _) hV)
  have hA'S : A' ∈ acl 𝕜 {ι xΛ, ι yΛ} := acl_le (Set.singleton_subset_iff.mpr (by
    rw [← htt]; exact hlinmem _ _ _ hfA hAS)) (hfin κ A' B' hfA')
  have hA'0 : A' ∉ acl 𝕜 (∅ : Set κ) := fun h => hA0 (acl_le (Set.singleton_subset_iff.mpr (by
    rw [htt]; exact hlinmem _ _ _ hfA' h)) (hfin κ A B hfA))
  have hvA : ∀ U ∈ acl 𝕜 {ι xΛ, ι yΛ}, ι xΛ' ∉ acl 𝕜 {U} := fun U hU h =>
    hX' (acl_le (Set.singleton_subset_iff.mpr hU) h)
  have hram := hf.unramified (lam := lam) (mu := mu) hfA hA0 (hvA A hAS) (hfin κ A B hfA)
  obtain ⟨Z', W', C', D', hz', hw', hcc', hdd', hα0, hγ0, hsq, htan⟩ :=
    r'.generic hf hg (hat x' hx') (hat y' hy') hA' hB' hfA' hA'0 hA'S hX' hY'
  -- the motion is finite along the second row
  have hsm' := hf.smooth hA'0 hfA'
  have hfb' := hA'.ev hB' (derivative f)
  have hfa' := hB'.ev hA' (derivative (Bivariate.swap f))
  have hcenter' := der_center δ r'.free r'.snd h3 h4
  have hγ2 : θ.At ((z' - c') ^ 2) ((Z' - C') ^ 2) := (hz'.sub hcc').pow 2
  have hξ2 : θ.At ((z' - x') ^ 2) ((Z' - ι xΛ') ^ 2) := (hz'.sub (hat x' hx')).pow 2
  have hα2 : θ.At ((z' - a') ^ 2) ((Z' - A') ^ 2) := (hz'.sub hA').pow 2
  have hne0 : ∀ {u : N} {U : κ}, θ.At u U → U ≠ 0 → u ≠ 0 := by
    rintro u U h hU rfl
    exact hU (h.unique (Place.at_zero θ))
  have hden := hγ2.sub hξ2
  have hden0 : (Z' - C') ^ 2 - (Z' - ι xΛ') ^ 2 ≠ 0 := sub_ne_zero.mpr hsq
  have hγ20 : (Z' - C') ^ 2 ≠ 0 := pow_ne_zero 2 hγ0
  have hdz' := ((hγ2.mul ((hat _ (hT _ hx')).add (hξ2.mul (hat _ (hT _ hy'))))).div hden hden0)
  rw [← hcenter'.1, mul_div_cancel_right₀ _ (hne0 hden hden0)] at hdz'
  have hdw' := ((Place.at_zero θ).sub hdz').div hγ2 hγ20
  rw [zero_sub, ← hcenter'.2, mul_div_cancel_right₀ _ (hne0 hγ2 hγ20)] at hdw'
  have hcur' : ev (algebraMap 𝕜 N) b' a' (derivative (Bivariate.swap f)) * δ a'
      + ev (algebraMap 𝕜 N) a' b' (derivative f) * δ b' = 0 := by rw [← der_ev, r'.onA, map_zero]
  have hun' := der_unit_site δ r'.fst
  have hden' := hfb'.sub (hα2.mul hfa')
  have hden0' := sub_ne_zero.mpr htan.symm
  have hda' : ∃ U, θ.At (δ a') U := by
    have e1 : δ a' * (ev (algebraMap 𝕜 N) a' b' (derivative f)
        - (z' - a') ^ 2 * ev (algebraMap 𝕜 N) b' a' (derivative (Bivariate.swap f)))
        = ev (algebraMap 𝕜 N) a' b' (derivative f) * (δ z' + (z' - a') ^ 2 * δ w') := by
      linear_combination -(ev (algebraMap 𝕜 N) a' b' (derivative f)) * hun' - (z' - a') ^ 2 * hcur'
    have h5 := (hfb'.mul (hdz'.add (hα2.mul hdw'))).div hden' hden0'
    rw [← e1, mul_div_cancel_right₀ _ (hne0 hden' hden0')] at h5
    exact ⟨_, h5⟩
  obtain ⟨U, hU⟩ := hda'
  have hdb' : ∃ V, θ.At (δ b') V := by
    have e1 : δ b' * ev (algebraMap 𝕜 N) a' b' (derivative f)
        = 0 - ev (algebraMap 𝕜 N) b' a' (derivative (Bivariate.swap f)) * δ a' := by
      linear_combination hcur'
    have h5 := ((Place.at_zero θ).sub (hfa'.mul hU)).div hfb' hsm'
    rw [← e1, mul_div_cancel_right₀ _ (hne0 hfb' hsm')] at h5
    exact ⟨_, h5⟩
  obtain ⟨V, hV⟩ := hdb'
  -- hence the first site moves with finite velocity
  have hdt := hlin hU hV
  have hdt' : lam • δ a' + mu • δ b' = lam • δ a + mu • δ b := by
    have := congrArg δ ht
    simp only [map_add, Derivation.map_smul] at this
    exact this.symm
  rw [hdt'] at hdt
  have hfb := hA.ev hB (derivative f)
  have hfa := hB.ev hA (derivative (Bivariate.swap f))
  have hcur : ev (algebraMap 𝕜 N) b a (derivative (Bivariate.swap f)) * δ a
      + ev (algebraMap 𝕜 N) a b (derivative f) * δ b = 0 := by rw [← der_ev, r.onA, map_zero]
  have hdet : θ.At (lam • ev (algebraMap 𝕜 N) a b (derivative f)
      - mu • ev (algebraMap 𝕜 N) b a (derivative (Bivariate.swap f)))
      (lam • ev (algebraMap 𝕜 κ) A B (derivative f)
      - mu • ev (algebraMap 𝕜 κ) B A (derivative (Bivariate.swap f))) := by
    simp only [Algebra.smul_def]
    exact ((Place.at_algebraMap θ lam).mul hfb).sub ((Place.at_algebraMap θ mu).mul hfa)
  have hda : ∃ U, θ.At (δ a) U := by
    have h5 := (hfb.mul hdt).div hdet hram
    have e1 : ev (algebraMap 𝕜 N) a b (derivative f) * (lam • δ a + mu • δ b)
        = δ a * (lam • ev (algebraMap 𝕜 N) a b (derivative f)
          - mu • ev (algebraMap 𝕜 N) b a (derivative (Bivariate.swap f))) := by
      simp only [Algebra.smul_def]
      linear_combination algebraMap 𝕜 N mu * hcur
    rw [e1, mul_div_cancel_right₀ _ (hne0 hdet hram)] at h5
    exact ⟨_, h5⟩
  have hdb : ∃ U, θ.At (δ b) U := by
    have h5 := ((Place.at_zero θ).sub (hfa.mul hdt)).div hdet hram
    have e1 : 0 - ev (algebraMap 𝕜 N) b a (derivative (Bivariate.swap f)) * (lam • δ a + mu • δ b)
        = δ b * (lam • ev (algebraMap 𝕜 N) a b (derivative f)
          - mu • ev (algebraMap 𝕜 N) b a (derivative (Bivariate.swap f))) := by
      simp only [Algebra.smul_def]
      linear_combination -algebraMap 𝕜 N lam * hcur
    rw [e1, mul_div_cancel_right₀ _ (hne0 hdet hram)] at h5
    exact ⟨_, h5⟩
  obtain ⟨U₁, hU₁⟩ := hda
  obtain ⟨V₁, hV₁⟩ := hdb
  -- comparison at the antipodal position
  set Z := (ι xΛ + ι ⟨c₀, hc₀⟩) / 2 with hZdef
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap 𝕜 κ).injective
  have two : (2 : κ) ≠ 0 := two_ne_zero
  have eC : Z - ι ⟨c₀, hc₀⟩ = (ι xΛ - ι ⟨c₀, hc₀⟩) / 2 := by rw [hZdef]; field_simp; ring
  have eX : Z - ι xΛ = -((ι xΛ - ι ⟨c₀, hc₀⟩) / 2) := by rw [hZdef]; field_simp; ring
  have hG : (ι xΛ - ι ⟨c₀, hc₀⟩) / 2 ≠ 0 := by
    refine div_ne_zero (left_ne_zero_of_mul (b := ι yΛ - ι ⟨d₀, hd₀⟩) ?_) two
    rw [h4κ]; exact_mod_cast (four_ne_zero : (4 : ℕ) ≠ 0)
  have hg2 := (hZ.sub hcC).pow 2
  have ha2 := (hZ.sub hA).pow 2
  have hx2 := (hZ.sub (hat x hx)).pow 2
  have hdd := hg2.sub ha2
  have hdd0 : (Z - ι ⟨c₀, hc₀⟩) ^ 2 - (Z - A) ^ 2 ≠ 0 := sub_ne_zero.mpr (by rw [eC]; exact hne.symm)
  have hdz := (hg2.mul (hU₁.add (ha2.mul hV₁))).div hdd hdd0
  rw [← (der_center δ r.fst r.snd h1 h2).1, mul_div_cancel_right₀ _ (hne0 hdd hdd0)] at hdz
  have hfinal := hdz.mul (hg2.sub hx2)
  rw [(der_center δ r.free r.snd h1 h2).1] at hfinal
  have hfinal' := hfinal.unique (hg2.mul ((hat _ (hT _ hx)).add (hx2.mul (hat _ (hT _ hy)))))
  rw [eC, eX, neg_sq, sub_self, mul_zero] at hfinal'
  have h5 := (mul_eq_zero.mp hfinal'.symm).resolve_left (pow_ne_zero 2 hG)
  have h6 : ι (⟨δ x, hT _ hx⟩ + ((xΛ - ⟨c₀, hc₀⟩) / 2) ^ 2 * ⟨δ y, hT _ hy⟩) = 0 := by
    rw [map_add, map_mul, map_pow, map_div₀, map_sub, map_ofNat]; exact h5
  have h7 := (map_eq_zero ι).mp h6
  exact congrArg (fun u : Λ => (u : N)) h7

end trace

end Erdos104UnitCircles
