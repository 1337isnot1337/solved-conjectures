import Conjectures.UnitriangularCliques.Factor
import Conjectures.AGYStepanov.PlaneCurveIntersection
import Conjectures.AsgarliGhiocaYipRootLabels
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.IntervalCases

/-!
# The component of odd multiplicity is a conic

Over the algebraic closure the interpolating curve is not a square, by the lemma of tangents.
A component of odd multiplicity is tangent to almost all the pencils at rational points. The
Stepanov bound for its points leaves only degree two.
-/

namespace UnitriangularCliques

open Finset Polynomial

open scoped Polynomial.Bivariate

open Conjectures.AsgarliGhiocaYip (planeEval planeMap card_twisted_frobenius_le
  weightedDegree_one_of_monic_divisor mem_base_of_pow_card)

section Local

variable {E : Type*} [Field E]

theorem planeEval_eq (x y : E) (P : E[X][Y]) : planeEval x y P = P.evalEval x y := by
  rw [← map_evalRingHom_eval]; rfl

theorem evalEval_eval (P : E[X][Y]) (l : E[X]) (x : E) :
    P.evalEval x (l.eval x) = (P.eval l).eval x := by
  rw [← map_evalRingHom_eval, eval_eval_pencil]

/-- Let `Q² = F^e G` with `e` odd, `Q` squarefree and split, and `F`, `G` without common zeros.
Then `e = 1` and all zeros of `F` are double. -/
theorem local_factor {Q F G : E[X]} {e d : ℕ} (he : Odd e) (T : Finset E) {a : E} (ha : a ≠ 0)
    (hQ : Q = C a * ∏ τ ∈ T, (X - C τ)) (h : Q ^ 2 = F ^ e * G)
    (hco : ∀ x, F.eval x = 0 → G.eval x ≠ 0) (hF : F.natDegree = d) (hd : 0 < d)
    [IsAlgClosed E] :
    e = 1 ∧ ∃ R ⊆ T, 2 * R.card = d ∧ ∃ c : E, F = C c * (∏ τ ∈ R, (X - C τ)) ^ 2 := by
  classical
  have hprod : (∏ τ ∈ T, (X - C τ) : E[X]) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => X_sub_C_ne_zero _
  have hQ0 : Q ≠ 0 := by rw [hQ]; exact mul_ne_zero (C_ne_zero.2 ha) hprod
  have hFG : F ^ e * G ≠ 0 := h ▸ pow_ne_zero 2 hQ0
  have hF0 : F ≠ 0 := by rintro rfl; simp at hF; omega
  have hQr : Q.roots = T.val := by
    rw [hQ, roots_C_mul _ ha]; exact roots_prod_X_sub_C T
  have hmult : ∀ x, F.eval x = 0 → x ∈ T ∧ e * rootMultiplicity x F = 2 := by
    intro x hx
    have h1 := congrArg (rootMultiplicity x) h
    have h2 : rootMultiplicity x G = 0 := rootMultiplicity_eq_zero (hco x hx)
    have h3 : 0 < rootMultiplicity x F := (rootMultiplicity_pos hF0).2 hx
    rw [rootMultiplicity_mul hFG, h2, add_zero, ← count_roots, ← count_roots, roots_pow, roots_pow,
      Multiset.count_nsmul, Multiset.count_nsmul, hQr, count_roots] at h1
    have h4 := Multiset.nodup_iff_count_le_one.1 T.nodup x
    have h5 : 0 < e * rootMultiplicity x F := Nat.mul_pos he.pos h3
    have h6 : Multiset.count x T.val = 1 := by omega
    refine ⟨?_, by omega⟩
    rw [← Finset.mem_val, ← Multiset.count_pos]; omega
  have hsplit : Splits F := IsAlgClosed.splits F
  have hcard : F.roots.card = d := by rw [← hF]; exact hsplit.natDegree_eq_card_roots.symm
  have hroot : ∀ x ∈ F.roots, F.eval x = 0 := fun x hx => (mem_roots'.1 hx).2
  obtain ⟨x₀, hx₀⟩ := Multiset.card_pos_iff_exists_mem.1 (hcard ▸ hd)
  have he1 : e = 1 := by
    have h1 := (hmult x₀ (hroot x₀ hx₀)).2
    have h2 : e ∣ 2 := ⟨_, h1.symm⟩
    rcases (Nat.dvd_prime Nat.prime_two).1 h2 with h3 | h3
    · exact h3
    · rw [h3] at he; exact absurd he (by decide)
  subst he1
  refine ⟨rfl, F.roots.toFinset, fun x hx => (hmult x (hroot x (Multiset.mem_toFinset.1 hx))).1,
    ?_, F.leadingCoeff, ?_⟩
  · rw [← hcard, ← Multiset.toFinset_sum_count_eq, sum_const_nat (m := 2), mul_comm]
    intro x hx
    have := (hmult x (hroot x (Multiset.mem_toFinset.1 hx))).2
    rw [count_roots]; omega
  · conv_lhs => rw [hsplit.eq_prod_roots]
    congr 1
    rw [prod_multiset_map_count, ← prod_pow]
    refine prod_congr rfl fun x hx => ?_
    have := (hmult x (hroot x (Multiset.mem_toFinset.1 hx))).2
    rw [count_roots]; congr 1; omega

/-- A monic polynomial of positive degree with zero derivative has few zeros. -/
theorem card_zeros_of_derivative_eq_zero {p : ℕ} [Fact p.Prime] [CharP E p] (hp : 3 ≤ p)
    {f : E[X]} (hf : f.Monic) (hd : f.derivative = 0) (Z : Finset E) (hZ : ∀ y ∈ Z, f.eval y = 0) :
    3 * Z.card ≤ f.natDegree := by
  classical
  have hp0 : p ≠ 0 := by omega
  have h1 := expand_contract p hd hp0
  have h2 : contract p f ≠ 0 := by
    intro h; rw [h, map_zero] at h1; exact hf.ne_zero h1.symm
  have h3 : Z.card ≤ (contract p f).natDegree := by
    have hinj : Set.InjOn (fun y : E => y ^ p) Z := fun x _ y _ h => frobenius_inj E p h
    rw [← card_image_of_injOn hinj]
    refine (card_le_card fun x hx => ?_).trans ((Multiset.toFinset_card_le _).trans
      (card_roots' (contract p f)))
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [Multiset.mem_toFinset, mem_roots h2, IsRoot, ← expand_eval, h1]
    exact hZ y hy
  have h4 := natDegree_expand p (contract p f)
  rw [h1] at h4
  rw [h4]
  nlinarith

end Local

section Global

variable {k : Type*} [Field k] [Fintype k] [DecidableEq k] {S A : Finset (k × k)} {t : ℕ}

/-- The algebraic closure. -/
local notation "𝔼" => AlgebraicClosure k

/-- The inclusion of a finite field in its algebraic closure. -/
local notation "ψ" => algebraMap k (AlgebraicClosure k)

/-- The image of a point over the algebraic closure. -/
noncomputable def up (b : k × k) : 𝔼 × 𝔼 := (ψ b.1, ψ b.2)

omit [Fintype k] [DecidableEq k] in
theorem pencil_up (b : k × k) : pencil (up b) = (pencil b).map ψ := by
  simp [pencil, up]

omit [Fintype k] [DecidableEq k] in
theorem eval_pencil_up (b : k × k) (x : k) :
    (pencil (up b)).eval (ψ x) = ψ (b.2 - b.1 * x) := by
  rw [eval_pencil, map_sub, map_mul]; rfl

omit [Fintype k] [DecidableEq k] in
/-- Two pencils meet at the slope of the joining line only. -/
theorem eq_slp_of_eval {b c : k × k} (h : b.1 ≠ c.1) {x : 𝔼}
    (hx : (pencil (up b)).eval x = (pencil (up c)).eval x) : x = ψ (slp b c) := by
  rw [eval_pencil, eval_pencil] at hx
  have h1 : ψ (b.1 - c.1) ≠ 0 := (_root_.map_ne_zero _).2 (sub_ne_zero.2 h)
  refine mul_left_cancel₀ h1 ?_
  rw [← map_mul, slp, mul_div_cancel₀ _ (sub_ne_zero.2 h), map_sub, map_sub]
  simp only [up] at hx
  linear_combination -hx

/-- **A tangent component.** A curve interpolating the squares of the tangent polynomials has an
irreducible component of positive even degree `d` meeting almost every pencil in `d / 2` rational
points, each counted twice. -/
theorem exists_component (hchar : (2 : k) ≠ 0) (h₁ : Set.InjOn Prod.fst (S : Set (k × k)))
    (h₂ : Set.InjOn Prod.snd (S : Set (k × k))) (ht : S.card + t = Fintype.card k) (hA : A ⊆ S)
    (hs : ∀ b ∈ A, Simple S b) (hAt : 2 * t < A.card) (hA3 : 3 ≤ A.card) :
    ∃ (F : 𝔼[X][Y]) (d : ℕ) (A' : Finset (k × k)) (R : k × k → Finset k), F.Monic ∧
      Irreducible F ∧ F.natDegree = d ∧ 0 < d ∧ d ≤ 2 * t ∧ Bivariate.WeightedDegreeLE 1 d F ∧
      A' ⊆ A ∧ A.card ≤ A'.card + 16 * t ^ 3 ∧ ∀ b ∈ A', R b ⊆ tang S b ∧ 2 * (R b).card = d ∧
        ∃ c : 𝔼, F.eval (pencil (up b)) = C c * (∏ τ ∈ R b, (X - C (ψ τ))) ^ 2 := by
  classical
  obtain ⟨h, hm, hdeg, hw, hB⟩ := exists_curve h₁ h₂ ht hA hs hAt
  set P : 𝔼[X][Y] := planeMap ψ h with hPd
  have hP : P.Monic := hm.map _
  have hPdeg : P.natDegree = 2 * t := by
    rw [hPd, planeMap, coe_mapRingHom, hm.natDegree_map, hdeg]
  have hPeval : ∀ b ∈ A, P.eval (pencil (up b)) = ((tangPoly S b).map ψ) ^ 2 := by
    intro b hb
    rw [← Polynomial.map_pow, ← hB b hb, pencil_up, hPd, planeMap, coe_mapRingHom,
      ← coe_mapRingHom ψ, eval_map, eval₂_at_apply]
  have hPc : ∀ j, (P.coeff j).natDegree ≤ P.natDegree - j := by
    intro j
    rw [hPdeg, hPd, planeMap, coe_mapRingHom, coeff_map, coe_mapRingHom]
    refine natDegree_map_le.trans ?_
    by_cases h0 : h.coeff j = 0
    · simp [h0]
    · have := hw j h0; omega
  have hne : ∀ b ∈ A, ∀ c ∈ A, c ≠ b → (tangPoly S b).eval (slp b c) ≠ 0 := fun b hb c hc hbc =>
    tangPoly_eval_ne_zero h₁ (hA hb) (slp_notMem_tang (hA hc) hbc)
  rcases exists_odd_factor _ P hP rfl with ⟨s, hsq⟩ | ⟨F, G, e, hF, hG, hFi, he, hPF, hFG⟩
  · -- a square contradicts the sign in the lemma of tangents
    exfalso
    have h3 : ∀ b ∈ A, ∃ ε : 𝔼, (ε = 1 ∨ ε = -1) ∧ ∀ x : k,
        (s.eval (pencil (up b))).eval (ψ x) = ε * ψ ((tangPoly S b).eval x) := by
      intro b hb
      have h4 := hPeval b hb
      rw [hsq, eval_pow, sq_eq_sq_iff_eq_or_eq_neg] at h4
      rcases h4 with h4 | h4
      · exact ⟨1, Or.inl rfl, fun x => by rw [h4, eval_map_algebraMap, aeval_algebraMap_apply]; simp⟩
      · exact ⟨-1, Or.inr rfl, fun x => by
          rw [h4, eval_neg, eval_map_algebraMap, aeval_algebraMap_apply]; simp⟩
    have h5 : ∀ b ∈ A, ∀ c ∈ A, c ≠ b → ∀ ε ε' : 𝔼,
        (∀ x : k, (s.eval (pencil (up b))).eval (ψ x) = ε * ψ ((tangPoly S b).eval x)) →
        (∀ x : k, (s.eval (pencil (up c))).eval (ψ x) = ε' * ψ ((tangPoly S c).eval x)) →
        ε = -ε' := by
      intro b hb c hc hbc ε ε' h6 h7
      have h8 := h6 (slp b c)
      have h9 := h7 (slp b c)
      have hbc1 : b.1 ≠ c.1 := fun e => hbc (h₁ (hA hc) (hA hb) e.symm)
      rw [← eval_eval_pencil] at h8 h9
      have h10 : (pencil (up b)).eval (ψ (slp b c)) = (pencil (up c)).eval (ψ (slp b c)) := by
        have h11 := eval_pencil_slp hbc1
        rw [eval_pencil, eval_pencil] at h11
        rw [eval_pencil_up, eval_pencil_up, h11]
      rw [h10, h9, tangPoly_eval_slp h₁ h₂ (hA hb) (hA hc) hbc (hs b hb) (hs c hc), map_neg] at h8
      have h12 : ψ ((tangPoly S c).eval (slp b c)) ≠ 0 := by
        rw [Ne, map_eq_zero, slp_comm]; exact hne c hc b hb hbc.symm
      refine mul_right_cancel₀ h12 ?_
      linear_combination h8
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 (show 2 < A.card by omega)
    obtain ⟨ε₁, h6, h7⟩ := h3 a ha
    obtain ⟨ε₂, -, h8⟩ := h3 b hb
    obtain ⟨ε₃, -, h9⟩ := h3 c hc
    have e1 := h5 a ha b hb hab.symm _ _ h7 h8
    have e2 := h5 b hb c hc hbc.symm _ _ h8 h9
    have e3 := h5 a ha c hc hac.symm _ _ h7 h9
    have e4 : ε₁ + ε₁ = 0 := by
      rw [e2, neg_neg] at e1
      linear_combination e1 + e3
    have h2 : (2 : 𝔼) ≠ 0 := by
      have := (_root_.map_ne_zero ψ).2 hchar
      rwa [map_ofNat] at this
    rw [← two_mul, mul_eq_zero, or_iff_right h2] at e4
    rcases h6 with h6 | h6 <;> rw [h6] at e4 <;> simp at e4
  · -- the component
    have hFP : F ∣ P := by rw [hPF]; exact (dvd_pow_self F he.pos.ne').mul_right G
    have hGP : G ∣ P := by rw [hPF]; exact dvd_mul_left _ _
    have hwF := weightedDegree_one_of_monic_divisor hP hF hFP hPc
    have hwG := weightedDegree_one_of_monic_divisor hP hG hGP hPc
    set d := F.natDegree with hd
    have hd0 : 0 < d := hF.natDegree_pos_of_not_isUnit hFi.not_isUnit
    have hsum : e * d + G.natDegree = 2 * t := by
      rw [← hPdeg, hPF, (hF.pow e).natDegree_mul hG, hF.natDegree_pow]
    have hdle : d ≤ 2 * t := by
      have := Nat.le_mul_of_pos_left d he.pos; omega
    let bad : k × k → Prop := fun b =>
      ∃ x, (F.eval (pencil (up b))).eval x = 0 ∧ (G.eval (pencil (up b))).eval x = 0
    have hbad : (A.filter bad).card ≤ 16 * t ^ 3 := by
      have hch : ∀ b : k × k, ∃ x, bad b → (F.eval (pencil (up b))).eval x = 0 ∧
          (G.eval (pencil (up b))).eval x = 0 := by
        intro b
        by_cases hb : bad b
        · obtain ⟨x, hx⟩ := hb; exact ⟨x, fun _ => hx⟩
        · exact ⟨0, fun h => absurd h hb⟩
      choose x hx using hch
      have hinj : Set.InjOn (fun b => (x b, (pencil (up b)).eval (x b))) (A.filter bad) := by
        intro b hb c hc hbc
        obtain ⟨hb, hb'⟩ := mem_filter.1 (mem_coe.1 hb)
        obtain ⟨hc, -⟩ := mem_filter.1 (mem_coe.1 hc)
        obtain ⟨e1, e2⟩ := Prod.mk.inj hbc
        by_contra hne'
        have hbc1 : b.1 ≠ c.1 := fun e => hne' (h₁ (hA hb) (hA hc) e)
        rw [← e1] at e2
        have h3 := eq_slp_of_eval hbc1 e2
        have h4 := congrArg (eval (x b)) (hPeval b hb)
        rw [hPF, eval_mul, eval_mul, (hx b hb').2, mul_zero, eval_pow, h3, eval_map_algebraMap,
          aeval_algebraMap_apply, coe_aeval_eq_eval, eq_comm, sq_eq_zero_iff, map_eq_zero] at h4
        exact hne b hb c hc (Ne.symm hne') h4
      rw [← card_image_of_injOn hinj]
      refine (Bivariate.card_le_of_evalEval_eq_zero_of_not_dvd hFi hFG (D := 2 * t) ?_ ?_ hdle (by omega) _
        ?_).trans (le_of_eq (by ring))
      · exact fun i => (hwF.coeff_natDegree_le i).trans hdle
      · exact fun i => (hwG.coeff_natDegree_le i).trans (by omega)
      · intro p hp
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hp
        obtain ⟨hb, hb'⟩ := mem_filter.1 hb
        rw [evalEval_eval, evalEval_eval]
        exact hx b hb'
    have hgood : ∀ b ∈ A.filter (fun b => ¬ bad b), ∃ R : Finset k, R ⊆ tang S b ∧
        2 * R.card = d ∧ ∃ c : 𝔼, F.eval (pencil (up b)) = C c * (∏ τ ∈ R, (X - C (ψ τ))) ^ 2 := by
      intro b hb
      obtain ⟨hb, hb'⟩ := mem_filter.1 hb
      have ha : ψ ((missPoly S).eval b.1) ≠ 0 := (_root_.map_ne_zero _).2 (missPoly_eval_ne_zero h₁ (hA hb))
      have hinj : Function.Injective ψ := (algebraMap k 𝔼).injective
      have hQ : (tangPoly S b).map ψ = C (ψ ((missPoly S).eval b.1)) *
          ∏ τ ∈ (tang S b).image ψ, (X - C τ) := by
        rw [tangPoly, Polynomial.map_mul, map_C, Polynomial.map_prod, prod_image hinj.injOn]
        simp
      have hQ2 : ((tangPoly S b).map ψ) ^ 2 =
          (F.eval (pencil (up b))) ^ e * G.eval (pencil (up b)) := by
        rw [← hPeval b hb, hPF, eval_mul, eval_pow]
      have hdF : (F.eval (pencil (up b))).natDegree = d := by
        have h3 := natDegree_eval_le hwF (natDegree_pencil_le (up b))
        have h4 := natDegree_eval_le hwG (natDegree_pencil_le (up b))
        have h5 := congrArg natDegree hQ2
        have h6 : (tangPoly S b).natDegree = t := by
          rw [tangPoly_eq, natDegree_C_mul (missPoly_eval_ne_zero h₁ (hA hb)), natDegree_tangProd]
          have := card_tang h₁ h₂ (hA hb) (hs b hb); omega
        rw [natDegree_pow, natDegree_map, h6] at h5
        have h7 := h5.trans_le natDegree_mul_le
        rw [natDegree_pow] at h7
        refine le_antisymm h3 ?_
        by_contra! h8
        have := Nat.mul_lt_mul_of_pos_left h8 he.pos
        omega
      obtain ⟨-, R, hR, hRc, c, hc⟩ := local_factor he _ ha hQ hQ2
        (fun x hx hx' => hb' ⟨x, hx, hx'⟩) hdF hd0
      obtain ⟨R', hR', rfl⟩ := subset_image_iff.1 hR
      rw [card_image_of_injective _ hinj] at hRc
      rw [prod_image hinj.injOn] at hc
      exact ⟨R', hR', hRc, c, hc⟩
    have hch : ∀ b, ∃ R : Finset k, b ∈ A.filter (fun b => ¬ bad b) → R ⊆ tang S b ∧
        2 * R.card = d ∧ ∃ c : 𝔼, F.eval (pencil (up b)) = C c * (∏ τ ∈ R, (X - C (ψ τ))) ^ 2 := by
      intro b
      by_cases hb : b ∈ A.filter (fun b => ¬ bad b)
      · obtain ⟨R, hR⟩ := hgood b hb; exact ⟨R, fun _ => hR⟩
      · exact ⟨∅, fun h => absurd h hb⟩
    choose R hR using hch
    refine ⟨F, d, A.filter (fun b => ¬ bad b), R, hF, hFi, rfl, hd0, hdle, hwF,
      filter_subset _ _, ?_, fun b hb => hR b hb⟩
    have := card_filter_add_card_filter_not (s := A) bad
    omega

end Global

end UnitriangularCliques
