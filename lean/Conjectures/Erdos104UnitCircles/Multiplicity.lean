import Conjectures.Erdos104UnitCircles.Descent

/-!
# Few pairs of free sites share many points of their traces
-/

open Filter

namespace Erdos104UnitCircles

/-- The diagonal substitution. -/
noncomputable def diagHom (R : Type*) [CommRing R] : MvPolynomial (Fin 4) R →+* MvPolynomial (Fin 3) R :=
  (MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] :
    MvPolynomial (Fin 4) R →ₐ[R] MvPolynomial (Fin 3) R)

lemma map_diagHom {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (P : MvPolynomial (Fin 4) R) :
    MvPolynomial.map φ (diagHom R P) = diagHom S (MvPolynomial.map φ P) := by
  have h : (MvPolynomial.map φ).comp (diagHom R) = (diagHom S).comp (MvPolynomial.map φ) := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [diagHom]
    · fin_cases i <;> simp [diagHom]
  exact congrArg (fun g : MvPolynomial (Fin 4) R →+* _ => g P) h

section transfer

variable {𝕜 : Type} [Field 𝕜] [Algebra 𝕜 Hyp] {F G : ℕ → MvPolynomial (Fin 2) ℂ} {lam mu : ℕ → ℂ}
  {H : ℕ → MvPolynomial (Fin 4) ℂ} {L : ℕ → MvPolynomial (Fin 3) ℂ}
  {F₀ G₀ : MvPolynomial (Fin 2) 𝕜} {lam₀ mu₀ : 𝕜} {H₀ : MvPolynomial (Fin 4) 𝕜} {L₀ : MvPolynomial (Fin 3) 𝕜}
  {F₁ G₁ : MvPolynomial (Fin 2) (ℕ → ℂ)} {H₁ : MvPolynomial (Fin 4) (ℕ → ℂ)} {L₁ : MvPolynomial (Fin 3) (ℕ → ℂ)}

lemma cls_vec2 (x y : ℕ → ℂ) : (![cls x, cls y] : Fin 2 → Hyp) = fun i => cls ((![x, y] : Fin 2 → ℕ → ℂ) i) := by
  funext i; fin_cases i <;> rfl

lemma cls_vec3 (x y z : ℕ → ℂ) : (![cls x, cls y, cls z] : Fin 3 → Hyp)
    = fun i => cls ((![x, y, z] : Fin 3 → ℕ → ℂ) i) := by
  funext i; fin_cases i <;> rfl

lemma cls_vec4 (x y z w : ℕ → ℂ) : (![cls x, cls y, cls z, cls w] : Fin 4 → Hyp)
    = fun i => cls ((![x, y, z, w] : Fin 4 → ℕ → ℂ) i) := by
  funext i; fin_cases i <;> rfl

lemma nth_vec2 (x y : ℕ → ℂ) (j : ℕ) :
    (fun i => (![x, y] : Fin 2 → ℕ → ℂ) i j) = ![x j, y j] := by
  funext i; fin_cases i <;> rfl

lemma nth_vec3 (x y z : ℕ → ℂ) (j : ℕ) :
    (fun i => (![x, y, z] : Fin 3 → ℕ → ℂ) i j) = ![x j, y j, z j] := by
  funext i; fin_cases i <;> rfl

lemma nth_vec4 (x y z w : ℕ → ℂ) (j : ℕ) :
    (fun i => (![x, y, z, w] : Fin 4 → ℕ → ℂ) i j) = ![x j, y j, z j, w j] := by
  funext i; fin_cases i <;> rfl

/-- The data of a sequence pass to the ultrapower. -/
lemma traceData_cls (D : ∀ j, TraceData ℂ (F j) (G j) (lam j) (mu j) (H j) (L j))
    (hF₁ : ∀ j, MvPolynomial.map (nth j) F₁ = F j) (hG₁ : ∀ j, MvPolynomial.map (nth j) G₁ = G j)
    (hH₁ : ∀ j, MvPolynomial.map (nth j) H₁ = H j) (hL₁ : ∀ j, MvPolynomial.map (nth j) L₁ = L j)
    (hF : Repr F₀ F₁) (hG : Repr G₀ G₁) (hH : Repr H₀ H₁) (hL : Repr L₀ L₁)
    (hlam : algebraMap 𝕜 Hyp lam₀ = cls lam) (hmu : algebraMap 𝕜 Hyp mu₀ = cls mu) :
    TraceData Hyp F₀ G₀ lam₀ mu₀ H₀ L₀ := by
  have hlam0 : lam₀ ≠ 0 := by
    have h : cls lam ≠ 0 := cls_ne_zero_iff.mpr (Eventually.of_forall fun j => (D j).lam_ne)
    rintro rfl
    exact h (by rw [← hlam, map_zero])
  have hs : algebraMap 𝕜 Hyp (-(lam₀⁻¹ * mu₀)) = cls fun j => -((lam j)⁻¹ * mu j) := by
    have h1 : cls (fun j => (lam j)⁻¹) * cls lam = 1 := by
      rw [← map_mul, ← map_one cls, cls_eq_iff]
      exact Eventually.of_forall fun j => inv_mul_cancel₀ (D j).lam_ne
    rw [map_neg, map_mul, map_inv₀, hlam, hmu, ← eq_inv_of_mul_eq_one_left h1, ← map_mul, ← map_neg]
    rfl
  refine ⟨hF.isCurve (Eventually.of_forall fun j => by rw [hF₁]; exact (D j).curveF),
    hG.isCurve (Eventually.of_forall fun j => by rw [hG₁]; exact (D j).curveG), hlam0,
    hF.topForm_ne_zero hs (Eventually.of_forall fun j => by rw [hF₁]; exact (D j).topF),
    hG.topForm_ne_zero hs (Eventually.of_forall fun j => by rw [hG₁]; exact (D j).topG), ?_, ?_, ?_⟩
  · have h : Repr (diagHom 𝕜 H₀) (diagHom _ H₁) := by
      rw [Repr, map_diagHom, map_diagHom, hH]
    refine h.ne_zero_iff.mpr (Eventually.of_forall fun j => ?_)
    rw [map_diagHom, hH₁]; exact (D j).diag
  · refine hL.ne_zero_iff.mpr (Eventually.of_forall fun j => ?_)
    rw [hL₁]; exact (D j).lead
  · intro t u x y h
    obtain ⟨t, rfl⟩ := cls_surjective t
    obtain ⟨u, rfl⟩ := cls_surjective u
    obtain ⟨x, rfl⟩ := cls_surjective x
    obtain ⟨y, rfl⟩ := cls_surjective y
    rw [cls_vec4, hH.aeval, cls_eq_zero_iff] at h
    simp only [nth_vec4, hH₁] at h
    have h1 : ∀ j, ∃ s : Fin 4 → ℂ, MvPolynomial.eval ![t j, u j, x j, y j] (H j) = 0 →
        MvPolynomial.eval ![s 0, s 1] (F j) = 0 ∧ MvPolynomial.eval ![s 2, s 3] (G j) = 0 ∧
          lam j • s 0 + mu j • s 1 = t j ∧ lam j • s 2 + mu j • s 3 = u j ∧
          phi ![s 0, s 2, x j] ![s 1, s 3, y j] = 0 := by
      intro j
      by_cases h0 : MvPolynomial.eval ![t j, u j, x j, y j] (H j) = 0
      · obtain ⟨a, b, c, d, h⟩ := (D j).sites _ _ _ _ h0
        exact ⟨![a, b, c, d], fun _ => h⟩
      · exact ⟨0, fun h => absurd h h0⟩
    choose s hs using h1
    refine ⟨cls fun j => s j 0, cls fun j => s j 1, cls fun j => s j 2, cls fun j => s j 3, ?_, ?_, ?_, ?_, ?_⟩
    · rw [cls_vec2, hF.aeval, cls_eq_zero_iff]
      filter_upwards [h] with j hj
      rw [nth_vec2, hF₁]; exact (hs j hj).1
    · rw [cls_vec2, hG.aeval, cls_eq_zero_iff]
      filter_upwards [h] with j hj
      rw [nth_vec2, hG₁]; exact (hs j hj).2.1
    · rw [Algebra.smul_def, Algebra.smul_def, hlam, hmu, ← map_mul, ← map_mul, ← map_add, cls_eq_iff]
      filter_upwards [h] with j hj
      exact (hs j hj).2.2.1
    · rw [Algebra.smul_def, Algebra.smul_def, hlam, hmu, ← map_mul, ← map_mul, ← map_add, cls_eq_iff]
      filter_upwards [h] with j hj
      exact (hs j hj).2.2.2.1
    · rw [cls_vec3, cls_vec3, ← map_phi, cls_eq_zero_iff]
      filter_upwards [h] with j hj
      have := map_phi (nth j) (![fun j => s j 0, fun j => s j 2, x] : Fin 3 → ℕ → ℂ)
        ![fun j => s j 1, fun j => s j 3, y]
      refine Eq.trans this ((congrArg₂ phi ?_ ?_).trans (hs j hj).2.2.2.2)
      · exact nth_vec3 _ _ _ j
      · exact nth_vec3 _ _ _ j

/-- Points on the traces pass to the ultrapower. -/
lemma onTrace_cls (hH₁ : ∀ j, MvPolynomial.map (nth j) H₁ = H j) (hL₁ : ∀ j, MvPolynomial.map (nth j) L₁ = L j)
    (hH : Repr H₀ H₁) (hL : Repr L₀ L₁) {v v' x y x' y' : ℕ → ℂ}
    (h : ∀ j, OnTrace (H j) (L j) (v j) (v' j) (x j) (y j) (x' j) (y' j)) :
    OnTrace H₀ L₀ (cls v) (cls v') (cls x) (cls y) (cls x') (cls y') := by
  intro h0
  rw [cls_vec3, cls_vec3, hL.aeval, hL.aeval, cls_ne_zero_iff, cls_ne_zero_iff] at h0
  simp only [nth_vec3, hL₁] at h0
  have h1 : ∀ᶠ j in hyperfilter ℕ, ∃ t : ℂ, MvPolynomial.eval ![t, v j, x j, y j] (H j) = 0 ∧
      MvPolynomial.eval ![t, v' j, x' j, y' j] (H j) = 0 := by
    rcases h0 with h0 | h0
    · filter_upwards [h0] with j hj using h j (Or.inl hj)
    · filter_upwards [h0] with j hj using h j (Or.inr hj)
  have h2 : ∀ j, ∃ t : ℂ, (∃ t : ℂ, MvPolynomial.eval ![t, v j, x j, y j] (H j) = 0 ∧
      MvPolynomial.eval ![t, v' j, x' j, y' j] (H j) = 0) →
      MvPolynomial.eval ![t, v j, x j, y j] (H j) = 0 ∧
      MvPolynomial.eval ![t, v' j, x' j, y' j] (H j) = 0 := by
    intro j
    by_cases h3 : ∃ t : ℂ, MvPolynomial.eval ![t, v j, x j, y j] (H j) = 0 ∧
      MvPolynomial.eval ![t, v' j, x' j, y' j] (H j) = 0
    · obtain ⟨t, ht⟩ := h3; exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => absurd h h3⟩
  choose t ht using h2
  refine ⟨cls t, ?_, ?_⟩
  · rw [cls_vec4, hH.aeval, cls_eq_zero_iff]
    filter_upwards [h1] with j hj
    rw [nth_vec4, hH₁]; exact (ht j hj).1
  · rw [cls_vec4, hH.aeval, cls_eq_zero_iff]
    filter_upwards [h1] with j hj
    rw [nth_vec4, hH₁]; exact (ht j hj).2

end transfer

/-- **Uniform multiplicity bound.** For curves and polynomials of bounded degree, outside the zeros of
boundedly many polynomials of bounded degree, only boundedly many pairs of free sites can have more than a
bounded number of common points on their traces. -/
theorem exists_multiplicity (e : ℕ) : ∃ M : ℕ, ∀ (F G : MvPolynomial (Fin 2) ℂ) (lam mu : ℂ)
    (H : MvPolynomial (Fin 4) ℂ) (L : MvPolynomial (Fin 3) ℂ), TraceData ℂ F G lam mu H L →
    F.totalDegree ≤ e → G.totalDegree ≤ e → H.totalDegree ≤ e → L.totalDegree ≤ e →
    ∃ Γ : Fin M → MvPolynomial (Fin 4) ℂ, (∀ i, Γ i ≠ 0 ∧ (Γ i).totalDegree ≤ M) ∧
      ∀ (Pts : Finset (Fin 4 → ℂ)) (Z : Finset (ℂ × ℂ)), M < Pts.card → M < Z.card →
        (∀ p ∈ Pts, ∀ i, MvPolynomial.eval p (Γ i) ≠ 0) →
        ∃ p ∈ Pts, ∃ v ∈ Z, ¬ OnTrace H L v.1 v.2 (p 0) (p 1) (p 2) (p 3) := by
  classical
  by_contra hcon
  push Not at hcon
  choose F G lam mu H L D hdF hdG hdH hdL hbad using hcon
  obtain ⟨F₁, hF₁⟩ := exists_family F hdF
  obtain ⟨G₁, hG₁⟩ := exists_family G hdG
  obtain ⟨H₁, hH₁⟩ := exists_family H hdH
  obtain ⟨L₁, hL₁⟩ := exists_family L hdL
  let S : Set Hyp := ((F₁.support.image fun m => cls (F₁.coeff m)) ∪ (G₁.support.image fun m => cls (G₁.coeff m))
    ∪ (H₁.support.image fun m => cls (H₁.coeff m)) ∪ (L₁.support.image fun m => cls (L₁.coeff m))
    ∪ {cls lam, cls mu} : Finset Hyp)
  have hS : S.Countable := Finset.countable_toSet _
  let 𝕜 := acl ℚ S
  have hmem : ∀ s ∈ S, s ∈ acl ℚ S := fun s hs => subset_acl _ hs
  obtain ⟨F₀, hF⟩ := exists_descent (𝕂 := 𝕜) (P := F₁) fun m hm => hmem _ (by
    simp only [S, Finset.coe_union, Set.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Finset.mem_image_of_mem _ hm)))))
  obtain ⟨G₀, hG⟩ := exists_descent (𝕂 := 𝕜) (P := G₁) fun m hm => hmem _ (by
    simp only [S, Finset.coe_union, Set.mem_union]
    exact Or.inl (Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hm)))))
  obtain ⟨H₀, hH⟩ := exists_descent (𝕂 := 𝕜) (P := H₁) fun m hm => hmem _ (by
    simp only [S, Finset.coe_union, Set.mem_union]
    exact Or.inl (Or.inl (Or.inr (Finset.mem_image_of_mem _ hm))))
  obtain ⟨L₀, hL⟩ := exists_descent (𝕂 := 𝕜) (P := L₁) fun m hm => hmem _ (by
    simp only [S, Finset.coe_union, Set.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image_of_mem _ hm)))
  let lam₀ : 𝕜 := ⟨cls lam, hmem _ (by simp [S])⟩
  let mu₀ : 𝕜 := ⟨cls mu, hmem _ (by simp [S])⟩
  have hD := traceData_cls D hF₁ hG₁ hH₁ hL₁ hF hG hH hL (lam₀ := lam₀) (mu₀ := mu₀) rfl rfl
  have hc : Countable 𝕜 := (countable_acl hS).to_subtype
  have hc4 : Countable (MvPolynomial (Fin 4) 𝕜) := countable_mvPolynomial _ _
  have hchar : CharZero 𝕜 := (algebraMap 𝕜 Hyp).charZero
  -- a list of all polynomials over the countable field
  obtain ⟨q, hq⟩ := exists_surjective_nat (MvPolynomial (Fin 4) 𝕜)
  choose Q hQ using fun i => exists_repr (q i)
  let Γ : ∀ j : ℕ, Fin j → MvPolynomial (Fin 4) ℂ := fun j i =>
    if MvPolynomial.map (nth j) (Q i) ≠ 0 ∧ (MvPolynomial.map (nth j) (Q i)).totalDegree ≤ j
      then MvPolynomial.map (nth j) (Q i) else 1
  have hΓ : ∀ j (i : Fin j), Γ j i ≠ 0 ∧ (Γ j i).totalDegree ≤ j := by
    intro j i
    by_cases h : MvPolynomial.map (nth j) (Q i) ≠ 0 ∧ (MvPolynomial.map (nth j) (Q i)).totalDegree ≤ j
    · have e1 : Γ j i = MvPolynomial.map (nth j) (Q i) := ite_eq_left h
      rw [e1]; exact h
    · have e1 : Γ j i = 1 := ite_eq_right h
      rw [e1]; simp
  choose Pts Z hPts hZ hgood hall using fun j => hbad j (Γ j) (hΓ j)
  have hind : ∀ p : ℕ → Fin 4 → ℂ, (∀ j, p j ∈ Pts j) →
      AlgebraicIndependent 𝕜 fun i => cls fun j => p j i := by
    intro p hp
    refine (injective_iff_map_eq_zero _).mpr fun P hP => ?_
    by_contra h0
    obtain ⟨i, rfl⟩ := hq P
    rw [(hQ i).aeval, cls_eq_zero_iff] at hP
    have h1 := (hQ i).ne_zero_iff.mp h0
    obtain ⟨j, ⟨⟨h2, h3⟩, h4⟩, h5⟩ := (((hP.and h1).and (eventually_hyper_ge (i + 1))).and
      (eventually_hyper_ge (Q i).totalDegree)).exists
    have h6 : Γ j ⟨i, h4⟩ = MvPolynomial.map (nth j) (Q i) :=
      ite_eq_left ⟨h3, (Finset.sup_mono (MvPolynomial.support_map_subset _ _)).trans h5⟩
    exact hgood j (p j) (hp j) ⟨i, h4⟩ (by rw [h6]; exact h2)
  have hfree := fun p hp => Free4.of_algebraicIndependent (hind p hp)
  obtain ⟨p₁, hp₁, -⟩ := exists_avoiding Pts hPts Set.countable_empty
  let E : Set Hyp := {cls fun j => p₁ j 0, cls fun j => p₁ j 1, cls fun j => p₁ j 2, cls fun j => p₁ j 3}
  have hrep : ∀ {A : Set Hyp}, A.Countable → ∃ B : Set (ℕ → ℂ), B.Countable ∧ ∀ u, cls u ∈ A →
      ∃ b ∈ B, cls u = cls b := by
    intro A hA
    choose r hr using cls_surjective
    exact ⟨r '' A, hA.image r, fun u hu => ⟨_, Set.mem_image_of_mem _ hu, (hr _).symm⟩⟩
  obtain ⟨B, hB, hB'⟩ := hrep (countable_acl (𝕜 := 𝕜) (S := E) (by simp [E]))
  have hB4 : ({b : Fin 4 → ℕ → ℂ | ∀ i, b i ∈ B}).Countable := Set.countable_pi fun _ => hB
  obtain ⟨p, hp, havoid⟩ := exists_avoiding Pts hPts (hB4.image fun b j i => b i j)
  let A : Set Hyp := E ∪ {cls fun j => p j 0, cls fun j => p j 1, cls fun j => p j 2, cls fun j => p j 3}
  obtain ⟨B₂, hB₂, hB₂'⟩ := hrep (countable_acl (𝕜 := 𝕜) (S := A) (by simp [A, E]))
  obtain ⟨v, hv, hvavoid⟩ := exists_avoiding Z hZ ((hB₂.prod hB₂).image fun b j => (b.1 j, b.2 j))
  have hv' : cls (fun j => (v j).1) ∉ acl 𝕜 A ∨ cls (fun j => (v j).2) ∉ acl 𝕜 A := by
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb, h1⟩ := hB₂' _ hcon.1
    obtain ⟨b', hb', h2⟩ := hB₂' _ hcon.2
    obtain ⟨j, ⟨h3, h4⟩, h5⟩ := (((cls_eq_iff.mp h1).and (cls_eq_iff.mp h2)).and
      (hvavoid _ ⟨(b, b'), ⟨hb, hb'⟩, rfl⟩)).exists
    exact h5 (Prod.ext h3 h4)
  have ht₁ := onTrace_cls hH₁ hL₁ hH hL fun j => hall j (p₁ j) (hp₁ j) (v j) (hv j)
  have ht := onTrace_cls hH₁ hL₁ hH hL fun j => hall j (p j) (hp j) (v j) (hv j)
  have hfinal : ∀ i, (cls fun j => p j i) ∈ acl 𝕜 E := by
    have h4 : (cls fun j => p j 0) ∈ acl 𝕜 E ∧ (cls fun j => p j 1) ∈ acl 𝕜 E ∧
        (cls fun j => p j 2) ∈ acl 𝕜 E ∧ (cls fun j => p j 3) ∈ acl 𝕜 E := by
      rcases hv' with h | h
      · exact hD.mem_acl rfl (hfree p₁ hp₁) (hfree p hp) h ht₁ ht
      · have e1 : ∀ a b c d : Hyp, ({a, b, c, d} : Set Hyp) = {c, d, a, b} := by
          intro a b c d; ext; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        have h5 := hD.mem_acl (by simp only [A, E]; rw [e1, e1 (cls fun j => p j 0)])
          (hfree p₁ hp₁).swap (hfree p hp).swap h ht₁.symm ht.symm
        rw [e1] at h5
        exact ⟨h5.2.2.1, h5.2.2.2, h5.1, h5.2.1⟩
    intro i
    fin_cases i
    exacts [h4.1, h4.2.1, h4.2.2.1, h4.2.2.2]
  choose b hb hb' using fun i => hB' _ (hfinal i)
  have h6 : ∀ᶠ j in hyperfilter ℕ, ∀ i, p j i = b i j := eventually_all.mpr fun i => cls_eq_iff.mp (hb' i)
  obtain ⟨j, h7, h8⟩ := (h6.and (havoid _ ⟨b, hb, rfl⟩)).exists
  exact h8 (funext h7)

end Erdos104UnitCircles
