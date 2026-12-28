import Conjectures.PolynomialJSets.Critical
import Conjectures.PolynomialJSets.Forms
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Persistent matches of polynomial values up to renaming

`no_match` combines the end of Section 3 and Section 4 of `SPLITTING.md`: the nonconstant parts of
`P(Y(H))` and `Q(Z(H))` cannot agree up to a permutation of the variables for all finite sums, when
the constant terms of the inputs are independent.
-/

namespace PolynomialJSets

open MvPolynomial

variable {κ : Type*}

/-- If all finite sums of a tail have at most `k` variables, then only finitely many variables occur
in the tail. -/
theorem bounded_support (Y : ℕ → MvPolynomial κ ℤ) (n₁ k : ℕ)
    (h : ∀ H : Finset ℕ, (∀ n ∈ H, n₁ ≤ n) → (∑ n ∈ H, Y n).vars.card ≤ k) :
    ∃ V : Finset κ, ∀ n, n₁ ≤ n → (Y n).vars ⊆ V := by
  classical
  have half : ∀ (I : Finset ℕ) (v : κ), v ∈ I.biUnion (fun n => (Y n).vars) →
      2 ^ I.card ≤ 2 * ∑ J ∈ I.powerset, if v ∈ (∑ n ∈ J, Y n).vars then 1 else 0 := by
    intro I v hv
    obtain ⟨n, hn, hvn⟩ := Finset.mem_biUnion.1 hv
    obtain ⟨I', hI', rfl⟩ : ∃ I', n ∉ I' ∧ I = insert n I' :=
      ⟨I.erase n, Finset.notMem_erase _ _, (Finset.insert_erase hn).symm⟩
    rw [Finset.sum_powerset_insert hI', ← Finset.sum_add_distrib, Finset.card_insert_of_notMem hI',
      pow_succ, mul_comm]
    refine Nat.mul_le_mul_left 2 ?_
    rw [← Finset.card_powerset, Finset.card_eq_sum_ones]
    refine Finset.sum_le_sum fun J hJ => ?_
    have hnJ : n ∉ J := fun hh => hI' (Finset.mem_powerset.1 hJ hh)
    by_contra hlt
    have h1 : v ∉ (∑ n ∈ J, Y n).vars := by
      intro hh; rw [ite_eq_left hh] at hlt; omega
    have h2 : v ∉ (∑ n ∈ insert n J, Y n).vars := by
      intro hh; rw [ite_eq_left hh] at hlt; omega
    have h3 : Y n = ∑ n ∈ insert n J, Y n - ∑ n ∈ J, Y n := by
      rw [Finset.sum_insert hnJ]; ring
    rw [h3] at hvn
    rcases Finset.mem_union.1 (vars_sub_subset _ hvn) with hh | hh
    exacts [h2 hh, h1 hh]
  have card_le : ∀ I : Finset ℕ, (∀ n ∈ I, n₁ ≤ n) →
      (I.biUnion fun n => (Y n).vars).card ≤ 2 * k := by
    intro I hI
    set U := I.biUnion fun n => (Y n).vars
    have h1 : U.card * 2 ^ I.card ≤ 2 * k * 2 ^ I.card := by
      calc U.card * 2 ^ I.card = ∑ _v ∈ U, 2 ^ I.card := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ ∑ v ∈ U, 2 * ∑ J ∈ I.powerset, if v ∈ (∑ n ∈ J, Y n).vars then 1 else 0 :=
          Finset.sum_le_sum fun v hv => half I v hv
        _ = 2 * ∑ J ∈ I.powerset, ∑ v ∈ U, if v ∈ (∑ n ∈ J, Y n).vars then 1 else 0 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ 2 * ∑ _J ∈ I.powerset, k := by
          refine Nat.mul_le_mul_left 2 (Finset.sum_le_sum fun J hJ => ?_)
          rw [← Finset.card_filter]
          refine le_trans (Finset.card_le_card fun v hv => (Finset.mem_filter.1 hv).2)
            (h J fun n hn => hI n (Finset.mem_powerset.1 hJ hn))
        _ = 2 * k * 2 ^ I.card := by
          rw [Finset.sum_const, Finset.card_powerset, smul_eq_mul]; ring
    exact Nat.le_of_mul_le_mul_right h1 (by positivity)
  have hfin : {v | ∃ n, n₁ ≤ n ∧ v ∈ (Y n).vars}.Finite := by
    by_contra hinf
    obtain ⟨T, hT, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (2 * k + 1)
    choose f hf using fun v : {v // v ∈ T} => hT v.2
    have h1 := card_le (Finset.univ.image f) (by
      intro n hn
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hn
      exact (hf v).1)
    have h2 : T ⊆ (Finset.univ.image f).biUnion fun n => (Y n).vars := fun v hv =>
      Finset.mem_biUnion.2 ⟨f ⟨v, hv⟩, Finset.mem_image_of_mem _ (Finset.mem_univ _), (hf ⟨v, hv⟩).2⟩
    have := Finset.card_le_card h2
    omega
  exact ⟨hfin.toFinset, fun n hn v hv => hfin.mem_toFinset.2 ⟨n, hn, hv⟩⟩

theorem hom_eval {R S : Type*} [CommRing R] [CommRing S] (θ : R →+* S) (P : Polynomial R) (y : R) :
    θ (P.eval y) = (P.map θ).eval (θ y) := by
  rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]

theorem vars_eval_subset (P : Polynomial (MvPolynomial κ ℤ)) (y : MvPolynomial κ ℤ) (V : Finset κ)
    (hP : ∀ i, (P.coeff i).vars ⊆ V) (hy : y.vars ⊆ V) : (P.eval y).vars ⊆ V := by
  classical
  rw [Polynomial.eval_eq_sum_range]
  refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun i _ => ?_)
  exact (vars_mul _ _).trans (Finset.union_subset (hP i) ((vars_pow _ _).trans hy))

/-- The substitution that maps the variables in `V` to variables in `V` or to zero, as prescribed by
`g`, and all other variables to zero. -/
noncomputable def substV [DecidableEq κ] (V : Finset κ) (g : {x // x ∈ V} → Option {x // x ∈ V}) :
    MvPolynomial κ ℤ →+* MvPolynomial κ ℤ :=
  eval₂Hom C fun i => if h : i ∈ V then (g ⟨i, h⟩).elim 0 fun j => X j.1 else 0

theorem constantCoeff_substV [DecidableEq κ] (V : Finset κ)
    (g : {x // x ∈ V} → Option {x // x ∈ V}) (q : MvPolynomial κ ℤ) :
    constantCoeff (substV V g q) = constantCoeff q := by
  have : (constantCoeff (R := ℤ)).comp (substV V g) = constantCoeff := by
    refine MvPolynomial.ringHom_ext' (RingHom.ext_int _ _) fun i => ?_
    simp only [substV, RingHom.comp_apply, coe_eval₂Hom, eval₂_X, constantCoeff_X]
    split_ifs with h
    · rcases g ⟨i, h⟩ with _ | j <;> simp
    · simp
  exact congrArg (fun f => f q) this

/-- An equality up to a permutation of the variables, between polynomials with variables in `V`, is
an equality after one of the finitely many substitutions `substV V g`. -/
theorem exists_substV [DecidableEq κ] (V : Finset κ) (e : κ ≃ κ) (p q : MvPolynomial κ ℤ) (c d : ℤ)
    (hp : p.vars ⊆ V) (hq : q.vars ⊆ V) (he : rename e (p - C c) = q - C d) :
    ∃ g, substV V g p - C c = q - C d := by
  let r : MvPolynomial κ ℤ →+* MvPolynomial κ ℤ := eval₂Hom C fun i => if i ∈ V then X i else 0
  refine ⟨fun i => if h : e i.1 ∈ V then some ⟨e i.1, h⟩ else none, ?_⟩
  have h1 := congrArg r he
  rw [map_sub, map_sub, map_sub, rename_C] at h1
  have h2 : ∀ z : ℤ, r (C z) = C z := fun z => by simp [r]
  have h3 : r q = q := by
    refine hom_congr_vars (f₁ := r) (f₂ := RingHom.id _) (RingHom.ext_int _ _) ?_ rfl
    intro i hi _
    simp [r, hq hi]
  rw [h2, h2, h3] at h1
  rw [← h1]
  congr 1
  refine hom_congr_vars (f₂ := r.comp (rename e).toRingHom) (RingHom.ext_int _ _) ?_ rfl
  intro i hi _
  have hiV := hp hi
  by_cases h : e i ∈ V <;> simp [substV, r, hiV, h]

/-- The nonconstant parts of `P(Y(H))` and `Q(Z(H))` do not agree up to a permutation of the
variables for all nonempty finite `H` in a tail, provided that the constant terms of the two inputs
are independent on every tail, the polynomials of constant terms have degree at least three, and the
constant terms of the values are far apart for large `H`. -/
theorem no_match (P Q : Polynomial (MvPolynomial κ ℤ)) (hP0 : P.eval 0 = 0)
    (hP3 : 3 ≤ (P.map constantCoeff).natDegree) (hQ3 : 3 ≤ (Q.map constantCoeff).natDegree)
    (Y Z : ℕ → MvPolynomial κ ℤ) (n₀ : ℕ)
    (hind : ∀ m, ∃ n n', m ≤ n ∧ m ≤ n' ∧
      constantCoeff (Y n) * constantCoeff (Z n') ≠ constantCoeff (Y n') * constantCoeff (Z n))
    (hgrow : ∀ b : ℕ, ∃ m : ℕ, ∀ H : Finset ℕ, (∀ h ∈ H, n₀ ≤ h) → m ≤ H.card →
      (b : ℤ) < |constantCoeff (P.eval (∑ h ∈ H, Y h)) - constantCoeff (Q.eval (∑ h ∈ H, Z h))|)
    (hmatch : ∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n₀ ≤ h) → ∃ e : κ ≃ κ,
      rename e (P.eval (∑ h ∈ H, Y h) - C (constantCoeff (P.eval (∑ h ∈ H, Y h)))) =
        Q.eval (∑ h ∈ H, Z h) - C (constantCoeff (Q.eval (∑ h ∈ H, Z h))))
    (hne : ∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n₀ ≤ h) →
      Q.eval (∑ h ∈ H, Z h) ≠ C (constantCoeff (Q.eval (∑ h ∈ H, Z h)))) : False := by
  classical
  let VP : Finset κ := P.support.biUnion fun i => (P.coeff i).vars
  let VQ : Finset κ := Q.support.biUnion fun i => (Q.coeff i).vars
  have hcoef : ∀ (P : Polynomial (MvPolynomial κ ℤ)) i,
      (P.coeff i).vars ⊆ P.support.biUnion fun i => (P.coeff i).vars := by
    intro P i
    by_cases hi : i ∈ P.support
    · exact Finset.subset_biUnion_of_mem (fun i => (P.coeff i).vars) hi
    · rw [Polynomial.notMem_support_iff.1 hi, vars_0]; exact Finset.empty_subset _
  have dP : 2 ≤ P.natDegree := by have := P.natDegree_map_le (f := constantCoeff); omega
  have dQ : 2 ≤ Q.natDegree := by have := Q.natDegree_map_le (f := constantCoeff); omega
  obtain ⟨b, hb⟩ := rename_bound P Q dP dQ VP VQ (hcoef P) (hcoef Q)
  obtain ⟨m, hm⟩ := hgrow b
  -- large index sets have few variables
  have few : ∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n₀ ≤ h) → m ≤ H.card →
      (∑ h ∈ H, Y h).vars.card ≤ VP.card + VQ.card ∧
      (∑ h ∈ H, Z h).vars.card ≤ VP.card + VQ.card := by
    intro H hH hHn hcard
    obtain ⟨e, he⟩ := hmatch H hH hHn
    obtain ⟨h1, h2⟩ := hb e _ _ _ (by
      rw [map_sub, rename_C] at he
      rw [C_sub]
      linear_combination he) (hm H hHn hcard)
    constructor
    · refine (Finset.card_le_card (t := VP ∪ VQ.image e.symm) fun x hx => ?_).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_left Finset.card_image_le _))
      rcases h1 x hx with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, by simp⟩)
    · refine (Finset.card_le_card (t := VQ ∪ VP.image e) fun x hx => ?_).trans
        ((Finset.card_union_le _ _).trans ?_)
      · rcases h2 x hx with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h, by simp⟩)
      · have := Finset.card_image_le (s := VP) (f := e)
        omega
  let H₀ : Finset ℕ := Finset.Ico n₀ (n₀ + m + 1)
  let n₁ := n₀ + m + 1
  have hH₀ : H₀.Nonempty := ⟨n₀, by simp [H₀]⟩
  have hH₀n : ∀ h ∈ H₀, n₀ ≤ h := fun h hh => (Finset.mem_Ico.1 hh).1
  have hH₀c : m ≤ H₀.card := by simp [H₀]; omega
  have supp : ∀ X : ℕ → MvPolynomial κ ℤ,
      (∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n₀ ≤ h) → m ≤ H.card →
        (∑ h ∈ H, X h).vars.card ≤ VP.card + VQ.card) →
      ∃ V : Finset κ, ∀ n, n₁ ≤ n → (X n).vars ⊆ V := by
    intro X hX
    refine bounded_support X n₁ (2 * (VP.card + VQ.card)) fun H hH => ?_
    have hdis : Disjoint H₀ H := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have := (Finset.mem_Ico.1 hx).2
      have := hH x hx'
      omega
    have e : ∑ h ∈ H, X h = ∑ h ∈ H₀ ∪ H, X h - ∑ h ∈ H₀, X h := by
      rw [Finset.sum_union hdis]; ring
    have c1 := hX (H₀ ∪ H) (hH₀.mono Finset.subset_union_left) (by
      intro h hh
      rcases Finset.mem_union.1 hh with hh | hh
      · exact hH₀n h hh
      · have := hH h hh; omega)
      (hH₀c.trans (Finset.card_le_card Finset.subset_union_left))
    have c2 := hX H₀ hH₀ hH₀n hH₀c
    rw [e]
    refine (Finset.card_le_card (vars_sub_subset _)).trans ((Finset.card_union_le _ _).trans ?_)
    omega
  obtain ⟨VY, hVY⟩ := supp Y fun H h1 h2 h3 => (few H h1 h2 h3).1
  obtain ⟨VZ, hVZ⟩ := supp Z fun H h1 h2 h3 => (few H h1 h2 h3).2
  let V : Finset κ := (VP ∪ VQ) ∪ (VY ∪ VZ)
  have tail : ∀ (X : ℕ → MvPolynomial κ ℤ), (∀ n, n₁ ≤ n → (X n).vars ⊆ V) →
      ∀ H : Finset ℕ, (∀ h ∈ H, n₁ ≤ h) → (∑ h ∈ H, X h).vars ⊆ V := fun X hX H hH =>
    (vars_sum_subset _ _).trans (Finset.biUnion_subset.2 fun n hn => hX n (hH n hn))
  have valP : ∀ H : Finset ℕ, (∀ h ∈ H, n₁ ≤ h) → (P.eval (∑ h ∈ H, Y h)).vars ⊆ V := fun H hH =>
    vars_eval_subset P _ V (fun i => (hcoef P i).trans
      (Finset.subset_union_left.trans Finset.subset_union_left))
      (tail Y (fun n hn => (hVY n hn).trans
        (Finset.subset_union_left.trans Finset.subset_union_right)) H hH)
  have valQ : ∀ H : Finset ℕ, (∀ h ∈ H, n₁ ≤ h) → (Q.eval (∑ h ∈ H, Z h)).vars ⊆ V := fun H hH =>
    vars_eval_subset Q _ V (fun i => (hcoef Q i).trans
      (Finset.subset_union_right.trans Finset.subset_union_left))
      (tail Z (fun n hn => (hVZ n hn).trans
        (Finset.subset_union_right.trans Finset.subset_union_right)) H hH)
  -- the finitely many substitutions that can come from a renaming
  let G := {x // x ∈ V} → Option {x // x ∈ V}
  let φ : G → MvPolynomial κ ℤ →+* MvPolynomial κ ℤ := fun g => substV V g
  have ccφ : ∀ g q, constantCoeff (φ g q) = constantCoeff q := constantCoeff_substV V
  have match' : ∀ H : Finset ℕ, H.Nonempty → (∀ h ∈ H, n₁ ≤ h) → ∃ g : G,
      φ g (P.eval (∑ h ∈ H, Y h)) - C (constantCoeff (P.eval (∑ h ∈ H, Y h))) =
        Q.eval (∑ h ∈ H, Z h) - C (constantCoeff (Q.eval (∑ h ∈ H, Z h))) := by
    intro H hH hHn
    obtain ⟨e, he⟩ := hmatch H hH fun h hh => by have := hHn h hh; omega
    exact exists_substV V e _ _ _ _ (valP H hHn) (valQ H hHn) he
  -- pass to the fraction field
  let K := FractionRing (MvPolynomial κ ℤ)
  let a : MvPolynomial κ ℤ →+* K := algebraMap _ _
  have ha : Function.Injective a := IsFractionRing.injective _ _
  have hac : Function.Injective (a.comp C) := ha.comp (C_injective _ _)
  have : CharZero K := charZero_of_injective_algebraMap ha
  let cc : MvPolynomial κ ℤ →+* K := (a.comp C).comp constantCoeff
  let v : ℕ → (G ⊕ Fin 3) → K := fun n =>
    Sum.elim (fun g => a (φ g (Y n))) ![a (Z n), cc (Y n), cc (Z n)]
  obtain ⟨W, N, hW, hF⟩ := persistence v
  let Pg : G → Polynomial K := fun g => (P.map (φ g)).map a
  let Pb : Polynomial K := P.map cc
  let Qk : Polynomial K := Q.map a
  let Qb : Polynomial K := Q.map cc
  let F : G → MvPolynomial (G ⊕ Fin 3) K := fun g =>
    Polynomial.aeval (X (Sum.inl g)) (Pg g) - Polynomial.aeval (X (Sum.inr 1)) Pb -
      Polynomial.aeval (X (Sum.inr 0)) Qk + Polynomial.aeval (X (Sum.inr 2)) Qb
  have evF : ∀ g w, eval w (F g) = (Pg g).eval (w (Sum.inl g)) - Pb.eval (w (Sum.inr 1)) -
      Qk.eval (w (Sum.inr 0)) + Qb.eval (w (Sum.inr 2)) := by
    intro g w
    simp only [F, map_sub, map_add, eval_uni]
  obtain ⟨g, hg⟩ : ∃ g, ∀ w ∈ W, eval w (F g) = 0 := by
    by_contra hno
    push Not at hno
    obtain ⟨w, hw, h1⟩ := exists_common_ne W F hno Finset.univ
    have h2 := hF (∏ g, F g) n₁ (by
      intro H hH hHn
      obtain ⟨g, hg⟩ := match' H hH hHn
      rw [map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ g) ?_
      have s1 : (∑ h ∈ H, v h) (Sum.inl g) = a (φ g (∑ h ∈ H, Y h)) := by
        simp [v, Finset.sum_apply]
      have s2 : (∑ h ∈ H, v h) (Sum.inr 0) = a (∑ h ∈ H, Z h) := by
        simp [v, Finset.sum_apply]
      have s3 : (∑ h ∈ H, v h) (Sum.inr 1) = cc (∑ h ∈ H, Y h) := by
        simp [v, Finset.sum_apply]
      have s4 : (∑ h ∈ H, v h) (Sum.inr 2) = cc (∑ h ∈ H, Z h) := by
        simp [v, Finset.sum_apply]
      rw [evF, s1, s2, s3, s4, ← hom_eval, ← hom_eval, ← hom_eval, ← hom_eval, ← hom_eval]
      have h3 := congrArg a hg
      rw [map_sub, map_sub] at h3
      simp only [cc, RingHom.comp_apply]
      linear_combination h3) w hw
    rw [map_prod, Finset.prod_eq_zero_iff] at h2
    obtain ⟨g, hg, h3⟩ := h2
    exact h1 g hg h3
  -- the constant terms are independent on `W`
  have hvW : ∀ n, N ≤ n → v n ∈ W := hW
  have cross : ∀ n n', constantCoeff (Y n) * constantCoeff (Z n') ≠
      constantCoeff (Y n') * constantCoeff (Z n) →
      cc (Y n) * cc (Z n') ≠ cc (Y n') * cc (Z n) := by
    intro n n' h h'
    apply h
    apply hac
    simpa [cc] using h'
  obtain ⟨u₁, hu₁, h11, h12⟩ : ∃ w ∈ W, w (Sum.inr 1) = 1 ∧ w (Sum.inr 2) = 0 := by
    rcases separated_or_proportional W (Sum.inr 1) (Sum.inr 2) with h | ⟨c, hc⟩
    · exact h
    · obtain ⟨n, n', hn, hn', h⟩ := hind N
      have e1 : cc (Y n) = c * cc (Z n) := hc _ (hvW n hn)
      have e2 : cc (Y n') = c * cc (Z n') := hc _ (hvW n' hn')
      exact absurd (by rw [e1, e2]; ring) (cross n n' h)
  obtain ⟨u₂, hu₂, h22, h21⟩ : ∃ w ∈ W, w (Sum.inr 2) = 1 ∧ w (Sum.inr 1) = 0 := by
    rcases separated_or_proportional W (Sum.inr 2) (Sum.inr 1) with h | ⟨c, hc⟩
    · exact h
    · obtain ⟨n, n', hn, hn', h⟩ := hind N
      have e1 : cc (Z n) = c * cc (Y n) := hc _ (hvW n hn)
      have e2 : cc (Z n') = c * cc (Y n') := hc _ (hvW n' hn')
      exact absurd (by rw [e1, e2]; ring) (cross n n' h)
  have dPb : 3 ≤ Pb.natDegree := by
    have : Pb = (P.map constantCoeff).map (a.comp C) := by rw [Polynomial.map_map]
    rwa [this, Polynomial.natDegree_map_eq_of_injective hac]
  have dQb : 3 ≤ Qb.natDegree := by
    have : Qb = (Q.map constantCoeff).map (a.comp C) := by rw [Polynomial.map_map]
    rwa [this, Polynomial.natDegree_map_eq_of_injective hac]
  have plane : ∀ u ∈ W, u (Sum.inr 1) = 1 → u (Sum.inr 2) = 0 →
      (u (Sum.inl g) ≠ 0 ∧ u₂ (Sum.inl g) = 0 ∧ u (Sum.inr 0) = 0 ∧ u₂ (Sum.inr 0) ≠ 0) ∨
      (u (Sum.inl g) = 0 ∧ u₂ (Sum.inl g) ≠ 0 ∧ u (Sum.inr 0) ≠ 0 ∧ u₂ (Sum.inr 0) = 0) := by
    intro u hu e1 e2
    refine plane_split (Pg g) Qk Pb Qb dPb dQb _ _ _ _ fun s t => ?_
    have := hg (s • u + t • u₂) (W.add_mem (W.smul_mem _ hu) (W.smul_mem _ hu₂))
    rw [evF] at this
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, e1, e2, h21, h22, mul_one, mul_zero,
      add_zero, zero_add] at this
    rw [mul_comm (u _) s, mul_comm (u₂ _) t, mul_comm (u _) s, mul_comm (u₂ _) t]
    linear_combination this
  -- the component of a vector outside the plane
  have rest : ∀ w ∈ W, (w - w (Sum.inr 1) • u₁ - w (Sum.inr 2) • u₂) ∈ W ∧
      (w - w (Sum.inr 1) • u₁ - w (Sum.inr 2) • u₂) (Sum.inr 1) = 0 ∧
      (w - w (Sum.inr 1) • u₁ - w (Sum.inr 2) • u₂) (Sum.inr 2) = 0 := by
    intro w hw
    refine ⟨W.sub_mem (W.sub_mem hw (W.smul_mem _ hu₁)) (W.smul_mem _ hu₂), ?_, ?_⟩ <;>
      simp [h11, h12, h21, h22]
  have Pz : ∀ θ : MvPolynomial κ ℤ →+* K, (P.map θ).eval 0 = 0 := fun θ => by
    rw [← map_zero θ, ← hom_eval, hP0]
  rcases plane u₁ hu₁ h11 h12 with ⟨-, c2, c3, c4⟩ | ⟨c1, c2, -, -⟩
  · -- the second input is a multiple of its constant term
    obtain ⟨n, hn⟩ : ∃ n, n = max N n₁ := ⟨_, rfl⟩
    have hw := hvW n (by omega)
    obtain ⟨r1, r2, r3⟩ := rest _ hw
    set d := v n - v n (Sum.inr 1) • u₁ - v n (Sum.inr 2) • u₂ with hd
    have hd0 : d (Sum.inr 0) = 0 := by
      rcases plane (u₁ + d) (W.add_mem hu₁ r1) (by simp [h11, r2]) (by simp [h12, r3]) with
        ⟨-, -, h, -⟩ | ⟨-, -, -, h⟩
      · rwa [Pi.add_apply, c3, zero_add] at h
      · exact absurd h c4
    have hz : v n (Sum.inr 0) = v n (Sum.inr 2) * u₂ (Sum.inr 0) := by
      have := hd0
      rw [hd] at this
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c3] at this
      linear_combination this
    have h1 := hg (v n (Sum.inr 2) • u₂) (W.smul_mem _ hu₂)
    rw [evF] at h1
    simp only [Pi.smul_apply, smul_eq_mul, c2, h21, h22, mul_zero, mul_one] at h1
    rw [← hz] at h1
    have h2 : (Pg g).eval 0 = 0 := by
      have := Pz (a.comp (φ g))
      rwa [← Polynomial.map_map] at this
    have h3 : Pb.eval 0 = 0 := Pz cc
    rw [h2, h3] at h1
    refine hne {n} (by simp) (by intro h hh; rw [Finset.mem_singleton] at hh; omega) ?_
    rw [Finset.sum_singleton]
    apply ha
    have e1 : a (Q.eval (Z n)) = Qk.eval (v n (Sum.inr 0)) := by
      rw [hom_eval]; simp [v, Qk]
    have e2 : a (C (constantCoeff (Q.eval (Z n)))) = Qb.eval (v n (Sum.inr 2)) := by
      change cc (Q.eval (Z n)) = _
      rw [hom_eval]; simp [v, Qb]
    rw [e1, e2]
    linear_combination -h1
  · -- the first input is a multiple of the constant term of the second
    obtain ⟨n, n', hn, hn', h⟩ := hind N
    have hy : ∀ n, N ≤ n → a (φ g (Y n)) = cc (Z n) * u₂ (Sum.inl g) := by
      intro n hn
      obtain ⟨r1, r2, r3⟩ := rest _ (hvW n hn)
      set d := v n - v n (Sum.inr 1) • u₁ - v n (Sum.inr 2) • u₂ with hd
      have hd0 : d (Sum.inl g) = 0 := by
        rcases plane (u₁ + d) (W.add_mem hu₁ r1) (by simp [h11, r2]) (by simp [h12, r3]) with
          ⟨-, h, -, -⟩ | ⟨h, -, -, -⟩
        · exact absurd h c2
        · rwa [Pi.add_apply, c1, zero_add] at h
      rw [hd] at hd0
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, c1] at hd0
      have e1 : v n (Sum.inl g) = a (φ g (Y n)) := rfl
      have e2 : v n (Sum.inr 2) = cc (Z n) := rfl
      rw [e1, e2] at hd0
      linear_combination hd0
    have h1 : a (φ g (Y n) * C (constantCoeff (Z n'))) =
        a (φ g (Y n') * C (constantCoeff (Z n))) := by
      rw [map_mul, map_mul, hy n hn, hy n' hn']
      simp only [cc, RingHom.comp_apply]
      ring
    have h2 := congrArg constantCoeff (ha h1)
    rw [map_mul, map_mul, ccφ, ccφ, constantCoeff_C, constantCoeff_C] at h2
    exact h h2

end PolynomialJSets
