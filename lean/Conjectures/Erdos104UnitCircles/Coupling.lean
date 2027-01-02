import Conjectures.Erdos104UnitCircles.Determine
import Conjectures.Erdos104UnitCircles.Charts

/-!
# Two traces with a common generic point
-/

open Polynomial

namespace Erdos104UnitCircles

/-- Three sites with a common zero of `phi` have a common center when one pair differs in both
coordinates and the third site differs from both. -/
lemma exists_center_of_pair {K : Type*} [Field K] {a b c d x y : K} (h : phi ![a, c, x] ![b, d, y] = 0)
    (h1 : c ≠ x) (h2 : d ≠ y) (h3 : ¬ (a = c ∧ b = d)) (h4 : ¬ (a = x ∧ b = y)) :
    (∃ z w, (z - a) * (w - b) = 1 ∧ (z - c) * (w - d) = 1 ∧ (z - x) * (w - y) = 1) ∧ a ≠ c := by
  have e : (a - c) * (b - d) * ((a - x) * (b - y)) * ((c - x) * (d - y))
      + ((c - a) * (y - b) - (x - a) * (d - b)) ^ 2 = 0 := h
  have hac : a ≠ c := by
    rintro rfl
    have : (x - a) * (d - b) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact h1 (sub_eq_zero.mp h).symm
    · exact h3 ⟨rfl, (sub_eq_zero.mp h).symm⟩
  have hbd : b ≠ d := by
    rintro rfl
    have : (c - a) * (y - b) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact hac (sub_eq_zero.mp h).symm
    · exact h2 (sub_eq_zero.mp h).symm
  have hax : a ≠ x := by
    rintro rfl
    have : (c - a) * (y - b) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact hac (sub_eq_zero.mp h).symm
    · exact h4 ⟨rfl, (sub_eq_zero.mp h).symm⟩
  have hby : b ≠ y := by
    rintro rfl
    have : (x - a) * (d - b) = 0 := by
      apply pow_eq_zero_iff two_ne_zero |>.mp; linear_combination e
    rcases mul_eq_zero.mp this with h | h
    · exact hax (sub_eq_zero.mp h).symm
    · exact hbd (sub_eq_zero.mp h).symm
  obtain ⟨z, w, hzw⟩ := exists_center h (by
    intro i i' hne
    fin_cases i <;> fin_cases i' <;> try exact absurd rfl hne
    exacts [⟨hac, hbd⟩, ⟨hax, hby⟩, ⟨hac.symm, hbd.symm⟩, ⟨h1, h2⟩, ⟨hax.symm, hby.symm⟩, ⟨h1.symm, h2.symm⟩])
  exact ⟨⟨z, w, hzw 0, hzw 1, hzw 2⟩, hac⟩

/-- Two curves in a common chart with a polynomial `H` in the chart coordinates of two sites and the
coordinates of a free site. Every zero of `H` comes from a zero of `phi`, and `H` does not vanish on the
diagonal. -/
structure TraceData {𝕜 : Type} (N : Type) [Field 𝕜] [Field N] [Algebra 𝕜 N] (F G : MvPolynomial (Fin 2) 𝕜)
    (lam mu : 𝕜) (H : MvPolynomial (Fin 4) 𝕜) (L : MvPolynomial (Fin 3) 𝕜) : Prop where
  curveF : ∃ e, IsCurve (toCurve F) e
  curveG : ∃ e, IsCurve (toCurve G) e
  lam_ne : lam ≠ 0
  topF : (topForm F).eval (-(lam⁻¹ * mu)) ≠ 0
  topG : (topForm G).eval (-(lam⁻¹ * mu)) ≠ 0
  diag : MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] H
    ≠ (0 : MvPolynomial (Fin 3) 𝕜)
  lead : L ≠ 0
  sites : ∀ t u x y : N, MvPolynomial.aeval ![t, u, x, y] H = 0 → ∃ a b c d : N,
    MvPolynomial.aeval ![a, b] F = 0 ∧ MvPolynomial.aeval ![c, d] G = 0 ∧
      lam • a + mu • b = t ∧ lam • c + mu • d = u ∧ phi ![a, c, x] ![b, d, y] = 0

/-- The pair `(v, v')` lies on the trace of the free sites `(x, y)` and `(x', y')`. -/
def OnTrace {𝕜 N : Type} [Field 𝕜] [Field N] [Algebra 𝕜 N] (H : MvPolynomial (Fin 4) 𝕜)
    (L : MvPolynomial (Fin 3) 𝕜) (v v' x y x' y' : N) : Prop :=
  (MvPolynomial.aeval ![v, x, y] L ≠ 0 ∨ MvPolynomial.aeval ![v', x', y'] L ≠ 0) →
    ∃ t, MvPolynomial.aeval ![t, v, x, y] H = 0 ∧ MvPolynomial.aeval ![t, v', x', y'] H = 0

lemma OnTrace.symm {𝕜 N : Type} [Field 𝕜] [Field N] [Algebra 𝕜 N] {H : MvPolynomial (Fin 4) 𝕜}
    {L : MvPolynomial (Fin 3) 𝕜} {v v' x y x' y' : N} (h : OnTrace H L v v' x y x' y') :
    OnTrace H L v' v x' y' x y := fun h0 => by
  obtain ⟨t, h1, h2⟩ := h h0.symm
  exact ⟨t, h2, h1⟩

section coupling

variable {𝕜 N : Type} [Field 𝕜] [Field N] [Algebra 𝕜 N]

/-- A nonzero polynomial does not vanish at three independent elements. -/
lemma aeval_ne_zero_of_generic {P : MvPolynomial (Fin 3) 𝕜} (hP : P ≠ 0) {u x y : N}
    (hx : x ∉ acl 𝕜 (∅ : Set N)) (hy : y ∉ acl 𝕜 {x}) (hu : u ∉ acl 𝕜 {x, y}) :
    MvPolynomial.aeval ![u, x, y] P ≠ 0 := by
  have step : ∀ (n : ℕ) (v : Fin n → N) (w : N), (∀ Q : MvPolynomial (Fin n) 𝕜, Q ≠ 0 →
      MvPolynomial.aeval v Q ≠ 0) → w ∉ acl 𝕜 (Set.range v) → ∀ Q : MvPolynomial (Fin (n + 1)) 𝕜,
      Q ≠ 0 → MvPolynomial.aeval (Fin.cons w v : Fin (n + 1) → N) Q ≠ 0 := by
    intro n v w hv hw Q hQ h
    let φ : MvPolynomial (Fin n) 𝕜 →+* N := (MvPolynomial.aeval v : _ →ₐ[𝕜] N)
    have hφ : Function.Injective φ := (injective_iff_map_eq_zero φ).mpr fun q hq => by
      by_contra h0; exact hv q h0 hq
    have h1 : (MvPolynomial.finSuccEquiv 𝕜 n Q).eval₂ φ w = 0 := by
      let g₂ : MvPolynomial (Fin (n + 1)) 𝕜 →ₐ[𝕜] (MvPolynomial (Fin n) 𝕜)[X] :=
        MvPolynomial.finSuccEquiv 𝕜 n
      have h3 : (eval₂RingHom φ w).comp
          (g₂ : MvPolynomial (Fin (n + 1)) 𝕜 →+* (MvPolynomial (Fin n) 𝕜)[X])
          = ((MvPolynomial.aeval (Fin.cons w v : Fin (n + 1) → N) : _ →ₐ[𝕜] N) :
            MvPolynomial (Fin (n + 1)) 𝕜 →+* N) := by
        refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
        · simp [φ, g₂, MvPolynomial.finSuccEquiv_apply]
        · refine Fin.cases ?_ (fun i => ?_) i
          · simp [g₂, MvPolynomial.finSuccEquiv_X_zero]
          · simp [g₂, MvPolynomial.finSuccEquiv_X_succ, φ]
      exact (congrArg (fun g : MvPolynomial (Fin (n + 1)) 𝕜 →+* N => g Q) h3).trans h
    refine hw (mem_acl_of_root ((MvPolynomial.finSuccEquiv 𝕜 n Q).map φ) ?_ (fun i => ?_)
      (by rw [eval_map]; exact h1))
    · rw [Polynomial.map_ne_zero_iff hφ]
      exact (map_ne_zero_iff _ (MvPolynomial.finSuccEquiv 𝕜 n).injective).mpr hQ
    · rw [coeff_map]
      change MvPolynomial.aeval v _ ∈ _
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
      exact sum_mem fun m _ => mul_mem (algebraMap_mem_acl _ _)
        (prod_mem fun i _ => pow_mem (subset_acl _ (Set.mem_range_self i)) _)
  have h0 : ∀ Q : MvPolynomial (Fin 0) 𝕜, Q ≠ 0 → MvPolynomial.aeval (![] : Fin 0 → N) Q ≠ 0 := by
    intro Q hQ h
    obtain ⟨r, rfl⟩ := MvPolynomial.C_surjective (Fin 0) Q
    rw [MvPolynomial.aeval_C] at h
    exact hQ (by rw [(map_eq_zero _).mp h, map_zero])
  have hy0 : y ∉ acl 𝕜 (∅ : Set N) := fun h => hy (acl_le (Set.empty_subset _) h)
  have hx1 : x ∉ acl 𝕜 {y} := fun h => hy (exchange_one h hx)
  have e0 : Set.range (![] : Fin 0 → N) = ∅ := Set.range_eq_empty _
  have e1 : Set.range ![y] = {y} := by ext; simp [eq_comm]
  have e2 : Set.range ![x, y] = {x, y} := by ext; simp [eq_comm, or_comm]
  have h1 := step 0 ![] y h0 (by rw [e0]; exact hy0)
  have h2 := step 1 ![y] x h1 (by rw [e1]; exact hx1)
  exact step 2 ![x, y] u h2 (by rw [e2]; exact hu) P hP

variable [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed N] {F G : MvPolynomial (Fin 2) 𝕜}
  {lam mu : 𝕜} {H : MvPolynomial (Fin 4) 𝕜} {L : MvPolynomial (Fin 3) 𝕜} {v v' x y x' y' : N} {A : Set N}

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed N] in
lemma smul_add_mem {S : Set N} {a b : N} (ha : a ∈ acl 𝕜 S) (hb : b ∈ acl 𝕜 S) :
    lam • a + mu • b ∈ acl 𝕜 S := add_mem ((acl 𝕜 S).smul_mem ha) ((acl 𝕜 S).smul_mem hb)

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed N] in
lemma TraceData.mem_of_chart (D : TraceData N F G lam mu H L) {S : Set N} {a b : N}
    (h : MvPolynomial.aeval ![a, b] F = 0) (ht : lam • a + mu • b ∈ acl 𝕜 S) : a ∈ acl 𝕜 S :=
  acl_le (Set.singleton_subset_iff.mpr ht) (Chart.mem_acl (chart_isChart D.lam_ne D.topF)
    D.lam_ne (monicCurve_chart D.topF) (by rw [ev_toCurve]; exact h))

omit [IsAlgClosed 𝕜] [CharZero 𝕜] [IsAlgClosed N] in
lemma TraceData.mem_of_chart₁ (D : TraceData N F G lam mu H L) {S : Set N} {a b : N}
    (h : MvPolynomial.aeval ![a, b] G = 0) (ht : lam • a + mu • b ∈ acl 𝕜 S) : a ∈ acl 𝕜 S :=
  acl_le (Set.singleton_subset_iff.mpr ht) (Chart.mem_acl (chart_isChart D.lam_ne D.topG)
    D.lam_ne (monicCurve_chart D.topG) (by rw [ev_toCurve]; exact h))

omit [CharZero 𝕜] in
/-- Both rows over a generic point of the trace. -/
lemma TraceData.rows (D : TraceData N F G lam mu H L) (hx : x ∈ acl 𝕜 A) (hy : y ∈ acl 𝕜 A)
    (hx' : x' ∈ acl 𝕜 A) (hy' : y' ∈ acl 𝕜 A) (hgen : Free4 𝕜 x y x' y') (hv : v ∉ acl 𝕜 A)
    (h : OnTrace H L v v' x y x' y') :
    ∃ a b c d z w a' b' c' d' z' w' : N, Row (toCurve F) (toCurve G) a b c d z w x y ∧
      Row (toCurve F) (toCurve G) a' b' c' d' z' w' x' y' ∧ lam • a + mu • b = lam • a' + mu • b' ∧
      lam • c + mu • d = v ∧ lam • c' + mu • d' = v' ∧ c ∉ acl 𝕜 A ∧ c' ∉ acl 𝕜 A := by
  obtain ⟨e, hf⟩ := D.curveF
  obtain ⟨e', hg⟩ := D.curveG
  have hgen' := hgen.swap
  have hsub : ∀ {x y : N}, x ∈ acl 𝕜 A → y ∈ acl 𝕜 A → ∀ {t}, t ∉ acl 𝕜 A → t ∉ acl 𝕜 {x, y} :=
    fun hx hy _ ht h => ht (acl_le (by
      rintro _ (rfl | rfl)
      · exact hx
      · exact hy) h)
  have hdiag : ∀ {t x y : N}, x ∉ acl 𝕜 (∅ : Set N) → y ∉ acl 𝕜 {x} → t ∉ acl 𝕜 {x, y} →
      MvPolynomial.aeval ![t, t, x, y] H ≠ 0 := by
    intro t x y h1 h2 h3 h0
    refine aeval_ne_zero_of_generic D.diag h1 h2 h3 ?_
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    convert h0 using 2
    congr 1
    funext i; fin_cases i <;> simp
  obtain ⟨t, h1, h2⟩ := h (Or.inl (aeval_ne_zero_of_generic D.lead hgen.h1 hgen.h2 (hsub hx hy hv)))
  obtain ⟨a, b, c, d, hF, hG, rfl, rfl, hphi⟩ := D.sites _ _ _ _ h1
  have hF' := (ev_toCurve a b F).trans hF
  have hG' := (ev_toCurve c d G).trans hG
  have hmem : ∀ {f : 𝕜[X][X]} {e : ℕ}, IsCurve f e → ∀ {p q : N}, ev (algebraMap 𝕜 N) p q f = 0 →
      (p ∈ acl 𝕜 A ∨ q ∈ acl 𝕜 A) → p ∈ acl 𝕜 A ∧ q ∈ acl 𝕜 A := by
    intro f e hf p q h0 h
    rcases h with h | h
    · exact ⟨h, acl_le (Set.singleton_subset_iff.mpr h) (hf.mem_acl h0)⟩
    · exact ⟨acl_le (Set.singleton_subset_iff.mpr h) (hf.swap.mem_acl (by rw [ev_swap]; exact h0)), h⟩
  have hcd : ¬ (c ∈ acl 𝕜 A ∨ d ∈ acl 𝕜 A) := fun h => hv (by
    obtain ⟨k1, k2⟩ := hmem hg hG' h
    exact smul_add_mem k1 k2)
  push Not at hcd
  obtain ⟨⟨z, w, k1, k2, k3⟩, hac⟩ := exists_center_of_pair hphi (fun h => hcd.1 (h ▸ hx))
    (fun h => hcd.2 (h ▸ hy)) (by
      rintro ⟨rfl, rfl⟩
      exact hdiag hgen.h1 hgen.h2 (hsub hx hy hv) h1) (by
      rintro ⟨rfl, rfl⟩
      exact hf.not_on hgen.h2 hF')
  have r : Row (toCurve F) (toCurve G) a b c d z w x y := ⟨hF', hG', k1, k2, k3, hac⟩
  have ha : a ∉ acl 𝕜 A := fun h => hcd.1 (r.symm.mem_acl hg hf hx hy hgen.h2 h)
  have ht : lam • a + mu • b ∉ acl 𝕜 A := fun h => ha (D.mem_of_chart hF h)
  obtain ⟨a', b', c', d', hF₂, hG₂, e1, rfl, hphi'⟩ := D.sites _ _ _ _ h2
  have hF₂' := (ev_toCurve a' b' F).trans hF₂
  have hG₂' := (ev_toCurve c' d' G).trans hG₂
  have hab : ¬ (a' ∈ acl 𝕜 A ∨ b' ∈ acl 𝕜 A) := fun h => ht (by
    obtain ⟨k1, k2⟩ := hmem hf hF₂' h
    rw [← e1]; exact smul_add_mem k1 k2)
  push Not at hab
  obtain ⟨⟨z', w', k1', k2', k3'⟩, hac'⟩ := exists_center_of_pair (a := c') (b := d') (c := a') (d := b')
    (x := x') (y := y') (by
      rw [← hphi']; simp only [phi, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring)
    (fun h => hab.1 (h ▸ hx')) (fun h => hab.2 (h ▸ hy')) (by
      rintro ⟨rfl, rfl⟩
      refine hdiag hgen'.h1 hgen'.h2 (hsub hx' hy' ht) ?_
      rw [← e1] at h2
      rw [← e1]; exact h2) (by
      rintro ⟨rfl, rfl⟩
      exact hg.not_on hgen'.h2 hG₂')
  have r' : Row (toCurve F) (toCurve G) a' b' c' d' z' w' x' y' := ⟨hF₂', hG₂', k2', k1', k3', hac'.symm⟩
  exact ⟨a, b, c, d, z, w, a', b', c', d', z', w', r, r', e1.symm, rfl, rfl, hcd.1,
    fun h => hab.1 (r'.mem_acl hf hg hx' hy' hgen'.h2 h)⟩

/-- Two traces through a common point that is generic over all free sites determine each other. -/
theorem TraceData.mem_acl (D : TraceData N F G lam mu H L) {x₁ y₁ x₁' y₁' : N}
    (hA : A = {x₁, y₁, x₁', y₁'} ∪ {x, y, x', y'}) (hgen₁ : Free4 𝕜 x₁ y₁ x₁' y₁')
    (hgen : Free4 𝕜 x y x' y') (hv : v ∉ acl 𝕜 A) (h₁ : OnTrace H L v v' x₁ y₁ x₁' y₁')
    (h : OnTrace H L v v' x y x' y') :
    x ∈ acl 𝕜 {x₁, y₁, x₁', y₁'} ∧ y ∈ acl 𝕜 {x₁, y₁, x₁', y₁'} ∧ x' ∈ acl 𝕜 {x₁, y₁, x₁', y₁'} ∧
      y' ∈ acl 𝕜 {x₁, y₁, x₁', y₁'} := by
  obtain ⟨e, hf⟩ := D.curveF
  obtain ⟨e', hg⟩ := D.curveG
  have hmem : ∀ u ∈ A, u ∈ acl 𝕜 A := fun u hu => subset_acl _ hu
  subst hA
  obtain ⟨a, b, c, d, z, w, a', b', c', d', z', w', r, r', ht, hc, hc', hcA, hcA'⟩ :=
    D.rows (hmem x (by simp)) (hmem y (by simp)) (hmem x' (by simp)) (hmem y' (by simp)) hgen hv h
  obtain ⟨a₁, b₁, c₁, d₁, z₁, w₁, a₁', b₁', c₁', d₁', z₁', w₁', r₁, r₁', ht₁, hc₁, hc₁', -, -⟩ :=
    D.rows (hmem x₁ (by simp)) (hmem y₁ (by simp)) (hmem x₁' (by simp)) (hmem y₁' (by simp)) hgen₁ hv h₁
  set E : Set N := {x₁, y₁, x₁', y₁'} with hE
  have hsnd : ∀ {f : 𝕜[X][X]} {e : ℕ}, IsCurve f e → ∀ {p q : N}, ev (algebraMap 𝕜 N) p q f = 0 →
      ∀ {S : Set N}, p ∈ acl 𝕜 S → q ∈ acl 𝕜 S := fun hf _ _ h0 _ hp =>
    acl_le (Set.singleton_subset_iff.mpr hp) (hf.mem_acl h0)
  have hEc : ∀ u ∈ E, u ∈ acl 𝕜 (insert c E) := fun u hu => subset_acl _ (Set.mem_insert_of_mem _ hu)
  have hcc : c ∈ acl 𝕜 (insert c E) := subset_acl _ (Set.mem_insert _ _)
  have m1 : c₁ ∈ acl 𝕜 (insert c E) := by
    refine D.mem_of_chart₁ (by rw [← ev_toCurve]; exact r₁.onB) ?_
    rw [hc₁, ← hc]; exact smul_add_mem hcc (hsnd hg r.onB hcc)
  have m2 : a₁ ∈ acl 𝕜 (insert c E) :=
    r₁.mem_acl hf hg (hEc _ (by simp [hE])) (hEc _ (by simp [hE])) hgen₁.h2 m1
  have m3 : a₁' ∈ acl 𝕜 (insert c E) := by
    refine D.mem_of_chart (by rw [← ev_toCurve]; exact r₁'.onA) ?_
    rw [← ht₁]; exact smul_add_mem m2 (hsnd hf r₁.onA m2)
  have m4 : c₁' ∈ acl 𝕜 (insert c E) :=
    r₁'.symm.mem_acl hg hf (hEc _ (by simp [hE])) (hEc _ (by simp [hE])) hgen₁.swap.h2 m3
  have m5 : c' ∈ acl 𝕜 (insert c E) := by
    refine D.mem_of_chart₁ (by rw [← ev_toCurve]; exact r'.onB) ?_
    rw [hc', ← hc₁']; exact smul_add_mem m4 (hsnd hg r₁'.onB m4)
  exact free_mem_acl hf hg D.lam_ne (monicCurve_chart D.topF) (chart_isChart D.lam_ne D.topF) r r' ht
    (hmem x (by simp)) (hmem y (by simp)) (hmem x' (by simp)) (hmem y' (by simp)) hgen
    (fun u hu => hmem u (Or.inl hu)) hcA hcA' m5

end coupling

end Erdos104UnitCircles
