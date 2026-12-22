module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Central
public import Mathlib.Tactic

/-! # Trifferent codes and the weighted fourth moment

This module formalizes `results/trifference/MOMENT.md`. A code of words over a three-letter
alphabet is trifferent if every three distinct words have a coordinate with three different
letters. The letters are identified with the nonzero vectors of `F₂²` by an arbitrary
bijection, and `S(v) = ∑_{x ∈ C} a_x (-1)^[x,v]`.

* `card_incident_le`: inequality (2), the size of the graph of a projected sum.
* `sum_norm_pairSum_sq_le`: inequality (3), the energy of the projected pair sums.
* `weighted_fourth_moment`: inequality (1), with the constant `9 (2+2t)^n`.
* `signed_triple_bound`: inequality (4), with the constant `5 M (9/2)^(n/4)`.
* `offDiagonal_bound`, `tilted_offDiagonal_bound`: inequalities (5) and (6).
* `incidence_matching_example`, `incidence_base_two_optimal`: the limitation of (2).

The signed triple sum and the polynomials are transcribed from the written note, which takes
them from Lemma 2 and equation (36) of Girardi, Della Fiore, Lami and Dalai. Coordinates are
indexed by an arbitrary finite type; words of length `n` are the case `Fin n`. The elementary
size bound `M ≤ 2 (3/2)^n` is proved here and no external theorem is assumed.

These are estimates for Fourier sums and signed sums. They give no new bound for the rate of
trifferent codes, and the trifference rate problem stays open.
-/

@[expose] public section

namespace TrifferenceFourthMoment

open Finset

/-! ### Definitions -/

/-- Words over a three-letter alphabet, with coordinates indexed by `ι`.
Words of length `n` are the case `ι = Fin n`. -/
abbrev Word (ι : Type*) := ι → ZMod 3

/-- The binary plane `F₂²`. -/
abbrev Plane := ZMod 2 × ZMod 2

/-- The group `G = (F₂²)^n`. -/
abbrev BinWord (ι : Type*) := ι → Plane

/-- An identification of the three letters with the three nonzero vectors of `F₂²`. -/
abbrev LetterEmbedding := ZMod 3 ≃ {v : Plane // v ≠ 0}

/-- Three letters are rainbow if they are pairwise distinct. -/
abbrev Rainbow (a b c : ZMod 3) : Prop := a ≠ b ∧ b ≠ c ∧ a ≠ c

/-- A code is trifferent if every three distinct words have a coordinate with three
different letters. -/
def IsTrifferent {ι : Type*} (C : Finset (Word ι)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, x ≠ y → y ≠ z → x ≠ z → ∃ i, Rainbow (x i) (y i) (z i)

/-- The number `r(x,y,z)` of rainbow coordinates. -/
def rainbowCount {ι : Type*} [Fintype ι] (x y z : Word ι) : ℕ :=
  #{i | Rainbow (x i) (y i) (z i)}

/-- The determinant pairing on `F₂²`. -/
def det (u v : Plane) : ZMod 2 := u.1 * v.2 - u.2 * v.1

/-- The pairing `[u,v]` on `(F₂²)^n`, the sum of the coordinate determinants. -/
def pairing {ι : Type*} [Fintype ι] (u v : BinWord ι) : ZMod 2 := ∑ i, det (u i) (v i)

/-- The coordinatewise embedding of a ternary word in `(F₂²)^n`. -/
def embed {ι : Type*} (e : LetterEmbedding) (x : Word ι) : BinWord ι := fun i => (e (x i)).1

/-- The Fourier sum `S(v) = ∑_{x ∈ C} a_x (-1)^[x,v]`. -/
noncomputable def fourierSum {ι : Type*} [Fintype ι] (e : LetterEmbedding) (C : Finset (Word ι))
    (a : Word ι → ℂ) (v : BinWord ι) : ℂ :=
  ∑ x ∈ C, a x * (-1) ^ (pairing (embed e x) v).val

/-- Projection onto the retained coordinates `I`, padded by zero on the deleted ones. -/
def proj {ι : Type*} [DecidableEq ι] (I : Finset ι) (u : BinWord ι) : BinWord ι :=
  fun i => if i ∈ I then u i else 0

/-- The nonisolated vertices `V_v` of the graph on `C` which joins distinct `x, y`
when `x_I + y_I = v`. -/
def incident {ι : Type*} [Fintype ι] [DecidableEq ι] (e : LetterEmbedding) (C : Finset (Word ι))
    (I : Finset ι) (v : BinWord ι) : Finset (Word ι) :=
  {x ∈ C | ∃ y ∈ C, y ≠ x ∧ proj I (embed e x + embed e y) = v}

/-! ### Facts about the plane and the letters -/

lemma plane_mem_pair : ∀ x y z w : Plane, x ≠ 0 → y ≠ 0 → z ≠ 0 → w ≠ 0 → x + y = z + w →
    x ≠ y → z = x ∨ z = y := by decide

lemma plane_add_eq_zero : ∀ x y : Plane, x + y = 0 ↔ x = y := by decide

lemma emb_inj (e : LetterEmbedding) {a b : ZMod 3} : (e a).1 = (e b).1 ↔ a = b := by
  rw [Subtype.val_inj, e.injective.eq_iff]

lemma emb_add_eq_zero (e : LetterEmbedding) {a b : ZMod 3} :
    (e a).1 + (e b).1 = 0 ↔ a = b := by
  rw [plane_add_eq_zero, emb_inj]

lemma emb_pair (e : LetterEmbedding) {a b c d : ZMod 3}
    (h : (e a).1 + (e b).1 = (e c).1 + (e d).1) (hab : a ≠ b) : c = a ∨ c = b := by
  have := plane_mem_pair _ _ _ _ (e a).2 (e b).2 (e c).2 (e d).2 h (by rwa [Ne, emb_inj])
  simpa only [emb_inj] using this

lemma exists_avoid : ∀ a b : ZMod 3, ∃ c, a ≠ c ∧ b ≠ c := by decide

lemma third_eq : ∀ a b c d : ZMod 3, Rainbow a b c → a ≠ d → b ≠ d → c = d := by decide

/-! ### Deleting coordinates: the rank bound -/

section Rank

/-- If a subspace of `F₂^V` contains a vector `δ_x + δ_{N x}` with `N x ≠ x` for every `x`,
its dimension is at least `|V| / 2`. This replaces the spanning forest of the written proof. -/
lemma card_le_two_mul_finrank {V : Type*} [Fintype V] [DecidableEq V]
    (W : Submodule (ZMod 2) (V → ZMod 2)) (N : V → V) (hN : ∀ x, N x ≠ x)
    (hW : ∀ x, (Pi.single x 1 + Pi.single (N x) 1 : V → ZMod 2) ∈ W) :
    Fintype.card V ≤ 2 * Module.finrank (ZMod 2) W := by
  classical
  set f : V → ((V → ZMod 2) ⧸ W) := fun x => W.mkQ (Pi.single x 1) with hf
  have hfN : ∀ x, f (N x) = f x := by
    intro x
    simp only [hf, Submodule.mkQ_apply]
    refine ((Submodule.Quotient.eq W).2 ?_).symm
    have h2 : ∀ a b : ZMod 2, a - b = a + b := by decide
    convert hW x using 1
    funext i
    simp [h2]
  obtain ⟨κ, j, hj, hspan, hli⟩ := exists_linearIndependent' (ZMod 2) f
  have hfin : Fintype κ := Fintype.ofInjective j hj
  have htop : Submodule.span (ZMod 2) (Set.range (f ∘ j)) = ⊤ := by
    rw [hspan]
    have : Set.range f = W.mkQ '' (Set.range fun x : V => (Pi.single x 1 : V → ZMod 2)) := by
      rw [← Set.range_comp]; rfl
    rw [this, Submodule.span_image]
    have h1 : Submodule.span (ZMod 2)
        (Set.range fun x : V => (Pi.single x 1 : V → ZMod 2)) = ⊤ := by
      have := (Pi.basisFun (ZMod 2) V).span_eq
      convert this using 3
      funext x
      simp
    rw [h1, Submodule.map_top, Submodule.range_mkQ]
  have hcard : Fintype.card κ = Module.finrank (ZMod 2) ((V → ZMod 2) ⧸ W) := by
    rw [← finrank_span_eq_card hli, htop, finrank_top]
  have hq := Submodule.finrank_quotient_add_finrank W
  rw [Module.finrank_fintype_fun_eq_card] at hq
  have hinj : Function.Injective (Sum.elim j (fun k => N (j k))) := by
    have hfj : Function.Injective (f ∘ j) := hli.injective
    have key : ∀ k l, j k ≠ N (j l) := by
      intro k l h
      have h1 : (f ∘ j) k = (f ∘ j) l := by
        simp only [Function.comp_apply]; rw [h, hfN]
      have := hfj h1
      subst this
      exact hN _ h.symm
    rintro (k | k) (l | l) h
    · exact congrArg _ (hj h)
    · exact absurd h (key _ _)
    · exact absurd h.symm (key _ _)
    · have h1 : (f ∘ j) k = (f ∘ j) l := by
        simp only [Function.comp_apply]
        rw [← hfN (j k), ← hfN (j l)]
        exact congrArg f h
      exact congrArg _ (hfj h1)
  have := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_sum] at this
  omega

lemma ne_indicator_span : ∀ a b : ZMod 3, (if a ≠ b then (1 : ZMod 2) else 0) =
    ∑ c : Fin 2, (if b = 2 then 1 else if b = (c : ℕ) then 1 else 0) *
      (if a ≠ ((c : ℕ) : ZMod 3) then 1 else 0) := by decide

/-- The tensor power of the inequality matrix has rank at most `2^k`. -/
lemma finrank_avoid_le {V K : Type*} [Fintype V] [Fintype K] [DecidableEq K]
    (x : V → K → ZMod 3) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2)
      (Set.range fun (b : K → ZMod 3) (v : V) =>
        ∏ i, (if x v i ≠ b i then (1 : ZMod 2) else 0))) ≤ 2 ^ Fintype.card K := by
  classical
  set g : (K → Fin 2) → V → ZMod 2 := fun c v =>
    ∏ i, (if x v i ≠ ((c i : ℕ) : ZMod 3) then (1 : ZMod 2) else 0) with hg
  have hle : Submodule.span (ZMod 2) (Set.range fun (b : K → ZMod 3) (v : V) =>
        ∏ i, (if x v i ≠ b i then (1 : ZMod 2) else 0)) ≤
      Submodule.span (ZMod 2) (Set.range g) := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    have : (fun (v : V) => ∏ i, (if x v i ≠ b i then (1 : ZMod 2) else 0)) =
        ∑ c : K → Fin 2, (∏ i, (if b i = 2 then (1 : ZMod 2) else
          if b i = ((c i : ℕ) : ZMod 3) then 1 else 0)) • g c := by
      funext v
      rw [Finset.prod_congr rfl fun i _ => ne_indicator_span (x v i) (b i), Finset.prod_univ_sum]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg]
      simp only [Fintype.piFinset_univ, Finset.prod_mul_distrib]
    change (fun (v : V) => ∏ i, (if x v i ≠ b i then (1 : ZMod 2) else 0)) ∈ _
    rw [this]
    exact Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)
  refine (Submodule.finrank_mono hle).trans ?_
  refine (finrank_range_le_card g).trans ?_
  simp

end Rank

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Inequality (2).** For retained coordinates `I`, at most `2^(k+1)` words of a
trifferent code meet an edge with a given projected sum, `k` being the number of deleted
coordinates. -/
theorem card_incident_le (e : LetterEmbedding) {C : Finset (Word ι)} (hC : IsTrifferent C)
    (I : Finset ι) (v : BinWord ι) : #(incident e C I v) ≤ 2 ^ (#Iᶜ + 1) := by
  classical
  have hex : ∀ x : incident e C I v, ∃ y : incident e C I v, y ≠ x ∧
      proj I (embed e x.1 + embed e y.1) = v := by
    rintro ⟨x, hx⟩
    obtain ⟨hxC, y, hyC, hyx, hv⟩ := Finset.mem_filter.1 hx
    refine ⟨⟨y, Finset.mem_filter.2 ⟨hyC, x, hxC, hyx.symm, ?_⟩⟩, ?_, hv⟩
    · rwa [add_comm]
    · simpa [Subtype.ext_iff] using hyx
  choose N hN hNv using hex
  have h := card_le_two_mul_finrank
    (Submodule.span (ZMod 2) (Set.range fun (b : {i // i ∈ Iᶜ} → ZMod 3)
      (x : incident e C I v) => ∏ i, (if x.1 i.1 ≠ b i then (1 : ZMod 2) else 0))) N hN ?_
  · have h2 := finrank_avoid_le (V := incident e C I v) (K := {i // i ∈ Iᶜ}) fun x i => x.1 i.1
    rw [Fintype.card_coe] at h
    rw [Fintype.card_coe] at h2
    rw [pow_succ]
    omega
  intro x
  choose b hb1 hb2 using fun i : {i // i ∈ Iᶜ} => exists_avoid (x.1 i.1) ((N x).1 i.1)
  refine Submodule.subset_span ⟨b, ?_⟩
  funext z
  simp only [Pi.add_apply, Pi.single_apply]
  by_cases hzx : z = x
  · subst hzx
    rw [ite_eq_left rfl, ite_eq_right (hN z).symm, add_zero]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (hb1 i)
  by_cases hzy : z = N x
  · subst hzy
    rw [ite_eq_left rfl, ite_eq_right hzx, zero_add]
    exact Finset.prod_eq_one fun i _ => ite_eq_left (hb2 i)
  rw [ite_eq_right hzx, ite_eq_right hzy, add_zero]
  obtain ⟨i, hi⟩ := hC x.1 (Finset.mem_filter.1 x.2).1 (N x).1 (Finset.mem_filter.1 (N x).2).1
    z.1 (Finset.mem_filter.1 z.2).1 (fun h => hN x (Subtype.ext h.symm))
    (fun h => hzy (Subtype.ext h.symm)) (fun h => hzx (Subtype.ext h.symm))
  have hiI : i ∈ Iᶜ := by
    rw [Finset.mem_compl]
    intro hiI
    have h1 := congrFun ((hNv x).trans (hNv z).symm) i
    simp only [proj, ite_eq_left hiI, Pi.add_apply, embed] at h1
    rcases emb_pair e h1 hi.1 with h | h
    · exact hi.2.2 h.symm
    · exact hi.2.1 h.symm
  refine Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiI⟩) ?_
  exact ite_eq_right (not_not.2 (third_eq _ _ _ _ hi (hb1 ⟨i, hiI⟩) (hb2 ⟨i, hiI⟩)))

/-! ### Finite averages over projections -/

/-- Expansion of a product over subsets, with one product per subset. -/
lemma sum_subsets {R : Type*} [CommSemiring R] (f g : ι → R) :
    ∑ I : Finset ι, ∏ i, (if i ∈ I then f i else g i) = ∏ i, (f i + g i) := by
  rw [Fintype.prod_add]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [Finset.prod_ite]
  congr 1
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl
  · exact Finset.prod_congr (by ext; simp) fun _ _ => rfl

lemma prod_ite_const {R : Type*} [CommSemiring R] (I : Finset ι) (a b : R) :
    ∏ i, (if i ∈ I then a else b) = a ^ #I * b ^ #Iᶜ := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 3
  · ext; simp
  · ext; simp

omit [DecidableEq ι] in
lemma prod_ite_filter {R : Type*} [CommSemiring R] (p : ι → Prop) [DecidablePred p] (a : R) :
    ∏ i, (if p i then a else 1) = a ^ #{i | p i} := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]

/-- The weight of the retained set `I` when every coordinate is kept with probability `t`. -/
noncomputable def keepWeight (t : ℝ) (I : Finset ι) : ℝ := t ^ #I * (1 - t) ^ #Iᶜ

omit [DecidableEq ι] in
lemma sum_fiber {α β R : Type*} [CommSemiring R] [Fintype β] [DecidableEq β] (P : Finset α)
    (f : α → β) (b c : α → R) :
    ∑ v, (∑ p ∈ P with f p = v, b p) * (∑ q ∈ P with f q = v, c q) =
      ∑ p ∈ P, ∑ q ∈ P, if f p = f q then b p * c q else 0 := by
  simp only [Finset.sum_filter, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single (f p)]
  · by_cases h : f p = f q
    · simp [h]
    · simp [h, Ne.symm h]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

/-! ### Characters and Parseval -/

lemma sign_add : ∀ a b : ZMod 2, (-1 : ℤ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  decide

lemma signC_add (a b : ZMod 2) : (-1 : ℂ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by
  exact_mod_cast congrArg (Int.cast : ℤ → ℂ) (sign_add a b)

lemma signC_sum {κ : Type*} (s : Finset κ) (f : κ → ZMod 2) :
    (-1 : ℂ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.prod_insert hi, signC_add, ih]

omit [DecidableEq ι] in
lemma pairing_add_left (u u' v : BinWord ι) :
    pairing (u + u') v = pairing u v + pairing u' v := by
  simp only [pairing, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [det, Pi.add_apply, Prod.fst_add, Prod.snd_add]
  ring

omit [DecidableEq ι] in
lemma conj_sign (a : ZMod 2) : (starRingEnd ℂ) ((-1) ^ a.val) = (-1) ^ a.val := by
  simp

lemma local_char_sum_int : ∀ u : Plane, (∑ w : Plane, if w = 0 then 0 else
    (-1 : ℤ) ^ (det u w).val) = if u = 0 then 3 else -1 := by decide

lemma local_char_sum (t : ℂ) (u : Plane) :
    ∑ w : Plane, (if w ≠ 0 then t else 1) * (-1 : ℂ) ^ (det u w).val =
      if u = 0 then 1 + 3 * t else 1 - t := by
  have h := congrArg (Int.cast : ℤ → ℂ) (local_char_sum_int u)
  have h1 : ∀ w : Plane, (if w ≠ 0 then t else 1) * (-1 : ℂ) ^ (det u w).val =
      (if w = 0 then 1 else 0) + t * (if w = 0 then 0 else (-1 : ℂ) ^ (det u w).val) := by
    intro w
    by_cases hw : w = 0
    · subst hw; simp [det]
    · simp [hw]
  rw [Finset.sum_congr rfl fun w _ => h1 w, Finset.sum_add_distrib, ← Finset.mul_sum]
  push_cast at h
  rw [h]
  by_cases hu : u = 0
  · simp [hu]; ring
  · simp [hu]; ring

/-- The weighted character sum over `G`. -/
lemma global_char_sum (t : ℂ) (u : BinWord ι) :
    ∑ w : BinWord ι, t ^ hammingNorm w * (-1 : ℂ) ^ (pairing u w).val =
      ∏ i, (if u i = 0 then 1 + 3 * t else 1 - t) := by
  simp_rw [← local_char_sum t]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [Finset.prod_mul_distrib, prod_ite_filter, pairing, signC_sum]
  rfl

omit [Fintype ι] in
lemma proj_eq_iff (I : Finset ι) (u v : BinWord ι) :
    proj I u = proj I v ↔ ∀ i, i ∈ I → u i = v i := by
  constructor
  · intro h i hi
    simpa [proj, hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ∈ I
    · simp [proj, hi, h i hi]
    · simp [proj, hi]

/-- A weighted sum over the projections that identify two points. -/
lemma keep_indicator {R : Type*} [CommSemiring R] (c d : R) (u u' : BinWord ι) :
    ∑ I : Finset ι, c ^ #I * d ^ #Iᶜ * (if proj I u = proj I u' then 1 else 0) =
      ∏ i, (if u i = u' i then c + d else d) := by
  have h : ∀ i, (if u i = u' i then c + d else d) = (if u i = u' i then c else 0) + d := by
    intro i
    split_ifs <;> simp
  rw [Finset.prod_congr rfl fun i _ => h i, ← sum_subsets]
  refine Finset.sum_congr rfl fun I _ => ?_
  by_cases hI : proj I u = proj I u'
  · rw [ite_eq_left hI, mul_one]
    have := (proj_eq_iff I u u').1 hI
    rw [← prod_ite_const]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ I
    · simp [hi, this i hi]
    · simp [hi]
  · rw [ite_eq_right hI, mul_zero]
    rw [proj_eq_iff] at hI
    push Not at hI
    obtain ⟨i, hi, hne⟩ := hI
    refine (Finset.prod_eq_zero (Finset.mem_univ i) ?_).symm
    simp [hi, hne]

/-- The average of `4^|I| 1[u_I = u'_I]` over projections. -/
lemma keep_average (t : ℂ) (u u' : BinWord ι) :
    ∑ I : Finset ι, t ^ #I * (1 - t) ^ #Iᶜ * 4 ^ #I * (if proj I u = proj I u' then 1 else 0) =
      ∏ i, (if (u + u') i = 0 then 1 + 3 * t else 1 - t) := by
  have h1 : ∀ I : Finset ι, t ^ #I * (1 - t) ^ #Iᶜ * 4 ^ #I = (4 * t) ^ #I * (1 - t) ^ #Iᶜ := by
    intro I; rw [mul_pow]; ring
  simp_rw [h1]
  rw [keep_indicator]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Pi.add_apply]
  by_cases h : u i = u' i
  · rw [ite_eq_left ((plane_add_eq_zero _ _).2 h), ite_eq_left h]; ring
  · rw [ite_eq_right (mt (plane_add_eq_zero _ _).1 h), ite_eq_right h]

/-- Parseval, averaged over projections. The left side is the weighted sum of `|F|²` for the
Fourier sum `F` of an arbitrary finite family of points of `G`. -/
theorem parseval_projections {α : Type*} (P : Finset α) (u : α → BinWord ι) (b : α → ℂ)
    (t : ℝ) :
    ∑ w : BinWord ι, t ^ hammingNorm w * ‖∑ p ∈ P, b p * (-1) ^ (pairing (u p) w).val‖ ^ 2 =
      ∑ I : Finset ι, keepWeight t I * 4 ^ #I *
        ∑ v : BinWord ι, ‖∑ p ∈ P with proj I (u p) = v, b p‖ ^ 2 := by
  have hns : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = z * (starRingEnd ℂ) z := by
    intro z
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  apply Complex.ofReal_injective
  push_cast [hns, keepWeight]
  have hL : ∀ w : BinWord ι, (t : ℂ) ^ hammingNorm w *
      ((∑ p ∈ P, b p * (-1) ^ (pairing (u p) w).val) *
        (starRingEnd ℂ) (∑ p ∈ P, b p * (-1) ^ (pairing (u p) w).val)) =
      ∑ p ∈ P, ∑ q ∈ P, b p * (starRingEnd ℂ) (b q) *
        ((t : ℂ) ^ hammingNorm w * (-1) ^ (pairing (u p + u q) w).val) := by
    intro w
    rw [map_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [map_mul, conj_sign, pairing_add_left, signC_add]
    ring
  have hR : ∀ I : Finset ι, (t : ℂ) ^ #I * (1 - (t : ℂ)) ^ #Iᶜ * 4 ^ #I *
      ∑ v : BinWord ι, ((∑ p ∈ P with proj I (u p) = v, b p) *
        (starRingEnd ℂ) (∑ p ∈ P with proj I (u p) = v, b p)) =
      ∑ p ∈ P, ∑ q ∈ P, b p * (starRingEnd ℂ) (b q) *
        ((t : ℂ) ^ #I * (1 - (t : ℂ)) ^ #Iᶜ * 4 ^ #I *
          (if proj I (u p) = proj I (u q) then 1 else 0)) := by
    intro I
    simp only [map_sum]
    rw [sum_fiber P (fun p => proj I (u p)) b fun p => (starRingEnd ℂ) (b p), Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun w _ => hL w, Finset.sum_congr rfl fun I _ => hR I,
    Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Finset ι))]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Finset ι))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, global_char_sum, keep_average]

/-! ### Random boxes -/

lemma shift_count : ∀ a b : ZMod 3,
    ∑ s : Bool, (if b ≠ a + (if s then 1 else 2) then (1 : ℕ) else 0) =
      if a = b then 2 else 1 := by decide

lemma forbid_count : ∀ a : ZMod 3, ∑ b : ZMod 3, (if a ≠ b then (1 : ℕ) else 0) = 2 := by decide

lemma rainbow_covers : ∀ a b c d : ZMod 3, Rainbow a b c → a ≠ d → b ≠ d → c ≠ d → False := by
  decide

omit [Fintype ι] [DecidableEq ι] in
/-- A binary box (one forbidden letter per coordinate) holds at most two words of a trifferent
code. -/
lemma box_no_three {C : Finset (Word ι)} (hC : IsTrifferent C) (b : Word ι) {x y z : Word ι}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C) (hxb : ∀ i, x i ≠ b i) (hyb : ∀ i, y i ≠ b i)
    (hzb : ∀ i, z i ≠ b i) (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) : False := by
  obtain ⟨i, hi⟩ := hC x hx y hy z hz hxy hyz hxz
  exact rainbow_covers _ _ _ _ hi (hxb i) (hyb i) (hzb i)

omit [DecidableEq ι] in
lemma prod_indicator {R : Type*} [CommSemiring R] (p : ι → Prop) [DecidablePred p] :
    ∏ i, (if p i then (1 : R) else 0) = if ∀ i, p i then 1 else 0 := by
  rw [Finset.prod_ite_zero]
  simp

/-- The pointwise box bound: `∑_{y ≠ x} 2^{-d(x,y)} ≤ 1` for every word `x` of the code. -/
theorem sum_half_pow_dist_le_one {C : Finset (Word ι)} (hC : IsTrifferent C) {x : Word ι}
    (hx : x ∈ C) : ∑ y ∈ C with y ≠ x, (1 / 2 : ℝ) ^ hammingDist x y ≤ 1 := by
  set b : (ι → Bool) → Word ι := fun s i => x i + (if s i then 1 else 2) with hb
  have hxb : ∀ s i, x i ≠ b s i := by
    intro s i
    have : ∀ (a : ZMod 3) (s : Bool), a ≠ a + (if s then 1 else 2) := by decide
    exact this _ _
  have h1 : ∀ y : Word ι, (∑ s : ι → Bool, if ∀ i, y i ≠ b s i then (1 : ℝ) else 0) =
      2 ^ Fintype.card ι * (1 / 2 : ℝ) ^ hammingDist x y := by
    intro y
    have hloc : ∀ i, (∑ s : Bool, (if y i ≠ x i + (if s then 1 else 2) then (1 : ℝ) else 0)) =
        2 * (if x i ≠ y i then 1 / 2 else 1) := by
      intro i
      have := congrArg (Nat.cast : ℕ → ℝ) (shift_count (x i) (y i))
      push_cast at this
      rw [this]
      by_cases h : x i = y i <;> simp [h]
    calc _ = ∑ s : ι → Bool, ∏ i, (if y i ≠ x i + (if s i then 1 else 2) then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [prod_indicator]
      _ = ∏ i, ∑ s : Bool, (if y i ≠ x i + (if s then 1 else 2) then (1 : ℝ) else 0) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := by
          rw [Finset.prod_congr rfl fun i _ => hloc i, Finset.prod_mul_distrib, prod_ite_filter]
          simp [hammingDist]
  have h2 : ∑ y ∈ C with y ≠ x, ∑ s : ι → Bool, (if ∀ i, y i ≠ b s i then (1 : ℝ) else 0) ≤
      2 ^ Fintype.card ι := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _s : ι → Bool, (1 : ℝ) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Finset.sum_boole]
          have : #{y ∈ {y ∈ C | y ≠ x} | ∀ i, y i ≠ b s i} ≤ 1 := by
            rw [Finset.card_le_one]
            intro y hy z hz
            simp only [Finset.mem_filter] at hy hz
            by_contra hyz
            exact box_no_three hC (b s) hx hy.1.1 hz.1.1 (hxb s) hy.2 hz.2 (Ne.symm hy.1.2) hyz
              (Ne.symm hz.1.2)
          exact_mod_cast this
      _ = _ := by simp
  simp_rw [h1] at h2
  rw [← Finset.mul_sum] at h2
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  exact le_of_mul_le_mul_left (by linarith) hpos

/-- The elementary size bound `M ≤ 2 (3/2)^n`. -/
theorem card_le_of_isTrifferent {C : Finset (Word ι)} (hC : IsTrifferent C) :
    (#C : ℝ) ≤ 2 * (3 / 2) ^ Fintype.card ι := by
  have h1 : ∀ x : Word ι, (∑ b : Word ι, if ∀ i, x i ≠ b i then (1 : ℝ) else 0) =
      2 ^ Fintype.card ι := by
    intro x
    calc _ = ∑ b : Word ι, ∏ i, (if x i ≠ b i then (1 : ℝ) else 0) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [prod_indicator]
      _ = ∏ i, ∑ b : ZMod 3, (if x i ≠ b then (1 : ℝ) else 0) := by
          rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := by
          have : ∀ i, ∑ b : ZMod 3, (if x i ≠ b then (1 : ℝ) else 0) = 2 := fun i => by
            exact_mod_cast forbid_count (x i)
          rw [Finset.prod_congr rfl fun i _ => this i]
          simp
  have h2 : ∑ x ∈ C, ∑ b : Word ι, (if ∀ i, x i ≠ b i then (1 : ℝ) else 0) ≤
      2 * 3 ^ Fintype.card ι := by
    rw [Finset.sum_comm]
    calc _ ≤ ∑ _b : Word ι, (2 : ℝ) := by
          refine Finset.sum_le_sum fun b _ => ?_
          rw [Finset.sum_boole]
          have : #{x ∈ C | ∀ i, x i ≠ b i} ≤ 2 := by
            by_contra hlt
            push Not at hlt
            obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hlt
            simp only [Finset.mem_filter] at hx hy hz
            exact box_no_three hC b hx.1 hy.1 hz.1 hx.2 hy.2 hz.2 hxy hyz hxz
          exact_mod_cast this
      _ = _ := by simp [mul_comm]
  simp_rw [h1] at h2
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
  exact h2

/-- The ordered-pair bound `∑_{y ≠ z} 2^{-d(y,z)} ≤ M`. -/
theorem sum_offDiag_half_pow_dist_le {C : Finset (Word ι)} (hC : IsTrifferent C) :
    ∑ p ∈ C.offDiag, (1 / 2 : ℝ) ^ hammingDist p.1 p.2 ≤ #C := by
  have : ∑ p ∈ C.offDiag, (1 / 2 : ℝ) ^ hammingDist p.1 p.2 =
      ∑ x ∈ C, ∑ y ∈ C with y ≠ x, (1 / 2 : ℝ) ^ hammingDist x y := by
    rw [Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.1, p.2⟩) (fun p _ => (p.1, p.2)) ?_ ?_ ?_ ?_ ?_ <;>
      simp +contextual [Finset.mem_offDiag, eq_comm]
  rw [this]
  calc _ ≤ ∑ _x ∈ C, (1 : ℝ) := Finset.sum_le_sum fun x hx => sum_half_pow_dist_le_one hC hx
    _ = _ := by simp

/-! ### Projected pair sums -/

/-- `R_v`: the sum of `a_x a_y` over ordered pairs of distinct words with `x_I + y_I = v`. -/
noncomputable def pairSum (e : LetterEmbedding) (C : Finset (Word ι)) (I : Finset ι)
    (a : Word ι → ℂ) (v : BinWord ι) : ℂ :=
  ∑ p ∈ C.offDiag with proj I (embed e p.1 + embed e p.2) = v, a p.1 * a p.2

/-- `X`: the sum of `|a_x a_y|` over ordered pairs of distinct words with `x_I = y_I`. -/
noncomputable def collisionSum (C : Finset (Word ι)) (I : Finset ι) (a : Word ι → ℂ) : ℝ :=
  ∑ p ∈ C.offDiag with ∀ i ∈ I, p.1 i = p.2 i, ‖a p.1 * a p.2‖

lemma sum_offDiag {R : Type*} [AddCommMonoid R] {α : Type*} [DecidableEq α] (C : Finset α)
    (f : α → α → R) :
    ∑ p ∈ C.offDiag, f p.1 p.2 = ∑ x ∈ C, ∑ y ∈ C, if x ≠ y then f x y else 0 := by
  rw [← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext p
  simp [Finset.mem_offDiag, and_assoc]

lemma sum_product_split {R : Type*} [AddCommMonoid R] {α : Type*} [DecidableEq α] (C : Finset α)
    (f : α → α → R) :
    ∑ x ∈ C, ∑ y ∈ C, f x y = ∑ x ∈ C, f x x + ∑ p ∈ C.offDiag, f p.1 p.2 := by
  rw [sum_offDiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_filter_add_sum_filter_not C (fun y => x = y)]
  congr 1
  · rw [Finset.sum_filter]; simp [hx]
  · rw [Finset.sum_filter]

omit [Fintype ι] in
lemma proj_embed_eq_iff (e : LetterEmbedding) (I : Finset ι) (x y : Word ι) :
    proj I (embed e x) = proj I (embed e y) ↔ ∀ i ∈ I, x i = y i := by
  rw [proj_eq_iff]
  simp only [embed, emb_inj]

/-- **Inequality (3).** The energy of the projected pair sums, multiplicities included. -/
theorem sum_norm_pairSum_sq_le (e : LetterEmbedding) {C : Finset (Word ι)} (hC : IsTrifferent C)
    (I : Finset ι) (a : Word ι → ℂ) :
    ∑ v, ‖pairSum e C I a v‖ ^ 2 ≤
      2 ^ (#Iᶜ + 1) * (∑ x ∈ C, ‖a x‖ ^ 2) * (∑ x ∈ C, ‖a x‖ ^ 2 + collisionSum C I a) := by
  set m : Word ι → BinWord ι → ℝ := fun x v =>
    ∑ y ∈ C with proj I (embed e x + embed e y) = v, ‖a y‖ with hm
  have hm0 : ∀ x v, 0 ≤ m x v := fun x v => Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hmsum : ∀ x, ∑ v, m x v ^ 2 = ∑ x ∈ C, ‖a x‖ ^ 2 + collisionSum C I a := by
    intro x
    simp only [hm, sq]
    rw [sum_fiber C (fun y => proj I (embed e x + embed e y)) (fun y => ‖a y‖) fun y => ‖a y‖,
      sum_product_split]
    congr 1
    · simp
    · rw [collisionSum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [norm_mul]
      refine if_congr ?_ rfl rfl
      rw [← proj_embed_eq_iff e, proj_eq_iff, proj_eq_iff]
      simp
  have hR : ∀ v, ‖pairSum e C I a v‖ ^ 2 ≤ 2 ^ (#Iᶜ + 1) * ∑ x ∈ C, ‖a x‖ ^ 2 * m x v ^ 2 := by
    intro v
    have h1 : pairSum e C I a v = ∑ x ∈ incident e C I v,
        ∑ y ∈ C, if x ≠ y ∧ proj I (embed e x + embed e y) = v then a x * a y else 0 := by
      rw [pairSum, Finset.sum_filter,
        sum_offDiag C fun x y => if proj I (embed e x + embed e y) = v then a x * a y else 0]
      rw [incident, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with h
      · refine Finset.sum_congr rfl fun y _ => ?_
        by_cases h1 : x = y <;> simp [h1]
      · refine Finset.sum_eq_zero fun y hy => ?_
        by_cases h1 : x = y
        · simp [h1]
        · have : ¬ proj I (embed e x + embed e y) = v := fun h2 => h ⟨y, hy, Ne.symm h1, h2⟩
          simp [this]
    have h2 : ‖pairSum e C I a v‖ ≤ ∑ x ∈ incident e C I v, ‖a x‖ * m x v := by
      rw [h1]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      refine (norm_sum_le _ _).trans ?_
      simp only [hm]
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h3 : proj I (embed e x + embed e y) = v
      · by_cases h4 : x = y
        · simp only [h4, ne_eq, not_true_eq_false, false_and, ite_false, norm_zero]
          split_ifs <;> positivity
        · simp [h3, h4]
      · simp [h3]
    calc _ ≤ (∑ x ∈ incident e C I v, ‖a x‖ * m x v) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h2 2
      _ ≤ #(incident e C I v) * ∑ x ∈ incident e C I v, (‖a x‖ * m x v) ^ 2 :=
          sq_sum_le_card_mul_sum_sq
      _ ≤ 2 ^ (#Iᶜ + 1) * ∑ x ∈ C, ‖a x‖ ^ 2 * m x v ^ 2 := by
          refine mul_le_mul ?_ ?_ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
          · exact_mod_cast card_incident_le e hC I v
          · simp_rw [mul_pow]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun _ _ _ => by positivity
  calc _ ≤ ∑ v, 2 ^ (#Iᶜ + 1) * ∑ x ∈ C, ‖a x‖ ^ 2 * m x v ^ 2 :=
        Finset.sum_le_sum fun v _ => hR v
    _ = 2 ^ (#Iᶜ + 1) * ∑ x ∈ C, ‖a x‖ ^ 2 * ∑ v, m x v ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ = _ := by
        simp_rw [hmsum]
        rw [← Finset.sum_mul, mul_assoc]

lemma keepWeight_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (I : Finset ι) :
    0 ≤ keepWeight t I := mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)

/-- `𝔼_I [4^|I| 2^k X] ≤ (2+2t)^n A`. -/
theorem average_collisionSum_le {C : Finset (Word ι)} (hC : IsTrifferent C) (a : Word ι → ℂ)
    {t : ℝ} (ht : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∑ I : Finset ι, keepWeight t I * (4 ^ #I * 2 ^ #Iᶜ * collisionSum C I a) ≤
      (2 + 2 * t) ^ Fintype.card ι * ∑ x ∈ C, ‖a x‖ ^ 2 := by
  obtain ⟨e⟩ : Nonempty LetterEmbedding :=
    ⟨Fintype.equivOfCardEq (by rw [ZMod.card]; decide)⟩
  have h1 : ∀ x y : Word ι, ∑ I : Finset ι, (4 * t) ^ #I * (2 * (1 - t)) ^ #Iᶜ *
      (if ∀ i ∈ I, x i = y i then 1 else 0) ≤
      (2 + 2 * t) ^ Fintype.card ι * (1 / 2) ^ hammingDist x y := by
    intro x y
    simp_rw [← proj_embed_eq_iff e]
    rw [keep_indicator]
    have : (2 + 2 * t) ^ Fintype.card ι * (1 / 2) ^ hammingDist x y =
        ∏ i, ((2 + 2 * t) * if x i ≠ y i then 1 / 2 else 1) := by
      rw [Finset.prod_mul_distrib, prod_ite_filter]
      simp [hammingDist]
    rw [this]
    refine Finset.prod_le_prod₀ (fun i _ => ?_) fun i _ => ?_
    · split_ifs <;> linarith
    · by_cases h : x i = y i
      · simp [h, embed]; linarith
      · simp [h, embed, emb_inj]; linarith
  have h2 : ∑ I : Finset ι, keepWeight t I * (4 ^ #I * 2 ^ #Iᶜ * collisionSum C I a) =
      ∑ p ∈ C.offDiag, ‖a p.1‖ * ‖a p.2‖ * ∑ I : Finset ι, (4 * t) ^ #I * (2 * (1 - t)) ^ #Iᶜ *
      (if ∀ i ∈ I, p.1 i = p.2 i then 1 else 0) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [collisionSum, Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [keepWeight, mul_pow, mul_pow, norm_mul]
    split_ifs <;> ring
  rw [h2]
  calc _ ≤ ∑ p ∈ C.offDiag, ((‖a p.1‖ ^ 2 + ‖a p.2‖ ^ 2) / 2) *
        ((2 + 2 * t) ^ Fintype.card ι * (1 / 2) ^ hammingDist p.1 p.2) := by
        refine Finset.sum_le_sum fun p _ => ?_
        refine (mul_le_mul_of_nonneg_left (h1 p.1 p.2) (by positivity)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (by have : 0 ≤ t := by linarith
                                                 positivity)
        nlinarith [sq_nonneg (‖a p.1‖ - ‖a p.2‖)]
    _ = (2 + 2 * t) ^ Fintype.card ι *
        ∑ p ∈ C.offDiag, ‖a p.1‖ ^ 2 * (1 / 2) ^ hammingDist p.1 p.2 := by
        have hsymm : ∑ p ∈ C.offDiag, ‖a p.2‖ ^ 2 * (1 / 2 : ℝ) ^ hammingDist p.1 p.2 =
            ∑ p ∈ C.offDiag, ‖a p.1‖ ^ 2 * (1 / 2 : ℝ) ^ hammingDist p.1 p.2 := by
          refine Finset.sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_ <;>
            simp +contextual [Finset.mem_offDiag, eq_comm, hammingDist_comm]
        have : ∀ p : Word ι × Word ι, ((‖a p.1‖ ^ 2 + ‖a p.2‖ ^ 2) / 2) *
            ((2 + 2 * t) ^ Fintype.card ι * (1 / 2) ^ hammingDist p.1 p.2) =
            (2 + 2 * t) ^ Fintype.card ι / 2 * (‖a p.1‖ ^ 2 * (1 / 2) ^ hammingDist p.1 p.2 +
              ‖a p.2‖ ^ 2 * (1 / 2) ^ hammingDist p.1 p.2) := fun p => by ring
        simp_rw [this]
        rw [← Finset.mul_sum, Finset.sum_add_distrib, hsymm]
        ring
    _ ≤ _ := by
        have ht0 : 0 ≤ t := by linarith
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [sum_offDiag C fun x y => ‖a x‖ ^ 2 * (1 / 2 : ℝ) ^ hammingDist x y]
        refine Finset.sum_le_sum fun x hx => ?_
        have := mul_le_mul_of_nonneg_left (sum_half_pow_dist_le_one hC hx) (sq_nonneg ‖a x‖)
        rw [mul_one, Finset.mul_sum, Finset.sum_filter] at this
        refine le_trans (le_of_eq ?_) this
        refine Finset.sum_congr rfl fun y _ => ?_
        exact if_congr ne_comm rfl rfl

/-! ### The weighted fourth moment -/

lemma sum_keepWeight (t : ℝ) (c d : ℝ) :
    ∑ I : Finset ι, keepWeight t I * (c ^ #I * d ^ #Iᶜ) =
      (c * t + d * (1 - t)) ^ Fintype.card ι := by
  have h : ∀ I : Finset ι, keepWeight t I * (c ^ #I * d ^ #Iᶜ) =
      ∏ i, (if i ∈ I then c * t else d * (1 - t)) := by
    intro I
    rw [prod_ite_const, keepWeight, mul_pow, mul_pow]; ring
  simp_rw [h]
  rw [sum_subsets]
  simp

/-- `𝔼_I [4^|I| ∑_v |R_v|²] ≤ 4 (2+2t)^n A²`. -/
theorem average_pairSum_energy_le (e : LetterEmbedding) {C : Finset (Word ι)}
    (hC : IsTrifferent C) (a : Word ι → ℂ) {t : ℝ} (ht : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∑ I : Finset ι, keepWeight t I * 4 ^ #I * ∑ v, ‖pairSum e C I a v‖ ^ 2 ≤
      4 * (2 + 2 * t) ^ Fintype.card ι * (∑ x ∈ C, ‖a x‖ ^ 2) ^ 2 := by
  set A := ∑ x ∈ C, ‖a x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw := keepWeight_nonneg (ι := ι) (by linarith : (0 : ℝ) ≤ t) ht1
  calc _ ≤ ∑ I : Finset ι, keepWeight t I * 4 ^ #I *
        (2 ^ (#Iᶜ + 1) * A * (A + collisionSum C I a)) :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left
          (sum_norm_pairSum_sq_le e hC I a) (mul_nonneg (hw I) (by positivity))
    _ = 2 * A ^ 2 * ∑ I : Finset ι, keepWeight t I * (4 ^ #I * 2 ^ #Iᶜ) +
        2 * A * ∑ I : Finset ι, keepWeight t I * (4 ^ #I * 2 ^ #Iᶜ * collisionSum C I a) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        ring
    _ ≤ 2 * A ^ 2 * (2 + 2 * t) ^ Fintype.card ι +
        2 * A * ((2 + 2 * t) ^ Fintype.card ι * A) := by
        rw [sum_keepWeight, show 4 * t + 2 * (1 - t) = 2 + 2 * t by ring]
        gcongr
        exact average_collisionSum_le hC a ht ht1
    _ = _ := by ring

/-- **The weighted fourth-moment theorem, inequality (1).** For every trifferent code `C`,
arbitrary complex coefficients and every `1/3 ≤ t ≤ 1`. -/
theorem weighted_fourth_moment (e : LetterEmbedding) {C : Finset (Word ι)}
    (hC : IsTrifferent C) (a : Word ι → ℂ) {t : ℝ} (ht : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∑ v : BinWord ι, t ^ hammingNorm v * ‖fourierSum e C a v‖ ^ 4 ≤
      9 * (2 + 2 * t) ^ Fintype.card ι * (∑ x ∈ C, ‖a x‖ ^ 2) ^ 2 := by
  set A := ∑ x ∈ C, ‖a x‖ ^ 2 with hA
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw := keepWeight_nonneg (ι := ι) (by linarith : (0 : ℝ) ≤ t) ht1
  set B : ℂ := ∑ x ∈ C, a x ^ 2 with hB
  have hBA : ‖B‖ ≤ A := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    simp [hA, norm_pow]
  have h1 : ∀ v : BinWord ι, ‖fourierSum e C a v‖ ^ 4 = ‖∑ p ∈ C ×ˢ C,
      a p.1 * a p.2 * (-1) ^ (pairing (embed e p.1 + embed e p.2) v).val‖ ^ 2 := by
    intro v
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← norm_pow]
    congr 2
    rw [sq, fourierSum, Finset.sum_mul_sum, Finset.sum_product]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [pairing_add_left, signC_add]
    ring
  simp_rw [h1]
  rw [parseval_projections (C ×ˢ C) (fun p => embed e p.1 + embed e p.2)
    (fun p => a p.1 * a p.2) t]
  have h2 : ∀ (I : Finset ι) (v : BinWord ι),
      ∑ p ∈ C ×ˢ C with proj I (embed e p.1 + embed e p.2) = v, a p.1 * a p.2 =
        pairSum e C I a v + if v = 0 then B else 0 := by
    intro I v
    rw [Finset.sum_filter, Finset.sum_product,
      sum_product_split C fun x y => if proj I (embed e x + embed e y) = v then a x * a y else 0,
      pairSum, Finset.sum_filter, add_comm]
    congr 1
    have h3 : ∀ x : Word ι, proj I (embed e x + embed e x) = 0 := by
      intro x
      have h : ∀ u : Plane, u + u = 0 := by decide
      funext i
      simp [proj, h]
    simp_rw [h3]
    by_cases hv : v = 0
    · simp [hv, hB, sq]
    · simp [hv, Ne.symm hv]
  simp_rw [h2]
  have h4 : ∀ I : Finset ι, ∑ v, ‖pairSum e C I a v + if v = 0 then B else 0‖ ^ 2 ≤
      3 / 2 * ∑ v, ‖pairSum e C I a v‖ ^ 2 + 3 * A ^ 2 := by
    intro I
    have h5 : ∀ v : BinWord ι, ‖pairSum e C I a v + if v = 0 then B else 0‖ ^ 2 ≤
        3 / 2 * ‖pairSum e C I a v‖ ^ 2 + if v = 0 then 3 * A ^ 2 else 0 := by
      intro v
      by_cases hv : v = 0
      · rw [ite_eq_left hv, ite_eq_left hv]
        have h6 := norm_add_le (pairSum e C I a v) B
        have h7 : ‖pairSum e C I a v + B‖ ^ 2 ≤ (‖pairSum e C I a v‖ + A) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
        nlinarith [sq_nonneg (‖pairSum e C I a v‖ - 2 * A)]
      · rw [ite_eq_right hv, ite_eq_right hv, add_zero, add_zero]
        nlinarith [sq_nonneg ‖pairSum e C I a v‖]
    refine (Finset.sum_le_sum fun v _ => h5 v).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    simp
  calc _ ≤ ∑ I : Finset ι, keepWeight t I * 4 ^ #I *
        (3 / 2 * ∑ v, ‖pairSum e C I a v‖ ^ 2 + 3 * A ^ 2) :=
        Finset.sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (h4 I)
          (mul_nonneg (hw I) (by positivity))
    _ = 3 / 2 * ∑ I : Finset ι, keepWeight t I * 4 ^ #I * ∑ v, ‖pairSum e C I a v‖ ^ 2 +
        3 * A ^ 2 * ∑ I : Finset ι, keepWeight t I * (4 ^ #I * 1 ^ #Iᶜ) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [one_pow]; ring
    _ ≤ 3 / 2 * (4 * (2 + 2 * t) ^ Fintype.card ι * A ^ 2) +
        3 * A ^ 2 * (2 + 2 * t) ^ Fintype.card ι := by
        rw [sum_keepWeight, show 4 * t + 1 * (1 - t) = 1 + 3 * t by ring]
        gcongr ?_ + 3 * A ^ 2 * ?_
        · linarith [average_pairSum_energy_le e hC a ht ht1]
        · exact pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = _ := by ring

/-! ### Signed triples -/

/-- Ordered triples of pairwise distinct elements. -/
def distinctTriples {α : Type*} [DecidableEq α] (C : Finset α) : Finset (α × α × α) :=
  {q ∈ C ×ˢ C ×ˢ C | q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2}

lemma mem_distinctTriples {α : Type*} [DecidableEq α] {C : Finset α} {q : α × α × α} :
    q ∈ distinctTriples C ↔ (q.1 ∈ C ∧ q.2.1 ∈ C ∧ q.2.2 ∈ C) ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2 ∧ q.1 ≠ q.2.2 := by
  simp [distinctTriples]

lemma sum_distinctTriples {α R : Type*} [DecidableEq α] [AddCommMonoid R] (C : Finset α)
    (f : α → α → α → R) :
    ∑ q ∈ distinctTriples C, f q.1 q.2.1 q.2.2 =
      ∑ p ∈ C.offDiag, ∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2, f x p.1 p.2 := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun q _ => ⟨(q.2.1, q.2.2), q.1⟩) (fun r _ => (r.2, r.1.1, r.1.2))
    ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [mem_distinctTriples, Finset.mem_offDiag]

lemma parity_local : ∀ u v w : Plane, u ≠ 0 → v ≠ 0 → w ≠ 0 →
    (if u ≠ v ∧ v ≠ w ∧ u ≠ w then (1 : ZMod 2) else 0) = det u (v + w) + det v w := by decide

omit [DecidableEq ι] in
/-- The parity identity `r(x,y,z) ≡ [x,y+z] + [y,z] (mod 2)`. -/
theorem rainbowCount_parity (e : LetterEmbedding) (x y z : Word ι) :
    (rainbowCount x y z : ZMod 2) =
      pairing (embed e x) (embed e y + embed e z) + pairing (embed e y) (embed e z) := by
  rw [rainbowCount, Finset.card_filter, pairing, pairing, ← Finset.sum_add_distrib]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  have := parity_local _ _ _ (e (x i)).2 (e (y i)).2 (e (z i)).2
  simp only [ne_eq, emb_inj] at this
  exact this

lemma neg_one_pow_natCast (n : ℕ) : (-1 : ℂ) ^ n = (-1) ^ ((n : ZMod 2)).val := by
  rw [ZMod.val_natCast]
  exact neg_one_pow_eq_pow_mod_two n

lemma norm_sign (n : ℕ) : ‖(-1 : ℂ) ^ n‖ = 1 := by simp

omit [Fintype ι] [DecidableEq ι] in
lemma embed_injective (e : LetterEmbedding) : Function.Injective (embed (ι := ι) e) := by
  intro x y h
  funext i
  exact (emb_inj e).1 (congrFun h i)

omit [DecidableEq ι] in
lemma hammingNorm_embed_add (e : LetterEmbedding) (x y : Word ι) :
    hammingNorm (embed e x + embed e y) = hammingDist x y := by
  simp only [hammingNorm, hammingDist, Pi.add_apply, embed, ne_eq, emb_add_eq_zero]

/-- Each point of `G` is the sum of at most two ordered pairs of distinct words. -/
theorem card_pairs_le_two (e : LetterEmbedding) {C : Finset (Word ι)} (hC : IsTrifferent C)
    (v : BinWord ι) : #{p ∈ C.offDiag | embed e p.1 + embed e p.2 = v} ≤ 2 := by
  have hproj : ∀ u : BinWord ι, proj Finset.univ u = u := by
    intro u; funext i; simp [proj]
  have h := card_incident_le e hC Finset.univ v
  rw [Finset.compl_univ, Finset.card_empty, zero_add, pow_one] at h
  refine le_trans (Finset.card_le_card_of_injOn Prod.fst ?_ ?_) h
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_offDiag, Set.mem_ofPred_eq] at hp
    simp only [incident, Finset.coe_filter, Set.mem_ofPred_eq, hproj]
    exact ⟨hp.1.1, p.2, hp.1.2.1, Ne.symm hp.1.2.2, hp.2⟩
  · intro p hp q hq hpq
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
    have h1 := hp.2.trans hq.2.symm
    rw [hpq] at h1
    exact Prod.ext hpq (embed_injective e (add_left_cancel h1))

/-- The weighted first moment of the Fourier sum over ordered pairs of distinct words,
to the fourth power. -/
theorem pair_moment_pow_four_le (e : LetterEmbedding) {C : Finset (Word ι)} (hC : IsTrifferent C)
    (a : Word ι → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1) :
    (∑ p ∈ C.offDiag, (1 / 2 : ℝ) ^ hammingDist p.1 p.2 *
      ‖fourierSum e C a (embed e p.1 + embed e p.2)‖) ^ 4 ≤
      18 * 3 ^ Fintype.card ι * (#C : ℝ) ^ 5 := by
  set μ : Word ι × Word ι → ℝ := fun p => (1 / 2 : ℝ) ^ hammingDist p.1 p.2 with hμ
  set s : Word ι × Word ι → ℝ := fun p => ‖fourierSum e C a (embed e p.1 + embed e p.2)‖ with hs
  have hμ0 : ∀ p, 0 ≤ μ p := fun p => by positivity
  have hs0 : ∀ p, 0 ≤ s p := fun p => norm_nonneg _
  have hM := sum_offDiag_half_pow_dist_le hC
  have hA : ∑ x ∈ C, ‖a x‖ ^ 2 ≤ #C := by
    calc _ ≤ ∑ _x ∈ C, (1 : ℝ) :=
          Finset.sum_le_sum fun x hx => pow_le_one₀ (norm_nonneg _) (ha x hx)
      _ = _ := by simp
  have h1 : (∑ p ∈ C.offDiag, μ p * s p) ^ 2 ≤
      (∑ p ∈ C.offDiag, μ p) * ∑ p ∈ C.offDiag, μ p * s p ^ 2 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hμ0 p)
      (fun p _ => mul_nonneg (hμ0 p) (sq_nonneg _)) fun p _ => le_of_eq (by ring)
  have h2 : (∑ p ∈ C.offDiag, μ p * s p ^ 2) ^ 2 ≤
      (∑ p ∈ C.offDiag, μ p) * ∑ p ∈ C.offDiag, μ p * s p ^ 4 :=
    Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun p _ => hμ0 p)
      (fun p _ => mul_nonneg (hμ0 p) (by positivity)) fun p _ => le_of_eq (by ring)
  have h3 : ∑ p ∈ C.offDiag, μ p * s p ^ 4 ≤ 18 * 3 ^ Fintype.card ι * (#C : ℝ) ^ 2 := by
    have h4 : ∑ p ∈ C.offDiag, μ p * s p ^ 4 = ∑ v : BinWord ι,
        ∑ p ∈ C.offDiag with embed e p.1 + embed e p.2 = v,
          (1 / 2 : ℝ) ^ hammingNorm v * ‖fourierSum e C a v‖ ^ 4 := by
      rw [← Finset.sum_fiberwise C.offDiag (fun p => embed e p.1 + embed e p.2)]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p hp => ?_
      rw [← (Finset.mem_filter.1 hp).2, hammingNorm_embed_add]
    rw [h4]
    calc _ ≤ ∑ v : BinWord ι, 2 * ((1 / 2 : ℝ) ^ hammingNorm v * ‖fourierSum e C a v‖ ^ 4) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_pairs_le_two e hC v)
            (by positivity)
      _ ≤ 2 * (9 * (2 + 2 * (1 / 2)) ^ Fintype.card ι * (∑ x ∈ C, ‖a x‖ ^ 2) ^ 2) := by
          rw [← Finset.mul_sum]
          have := weighted_fourth_moment e hC a (t := 1 / 2) (by norm_num) (by norm_num)
          linarith
      _ ≤ 2 * (9 * (2 + 2 * (1 / 2)) ^ Fintype.card ι * (#C : ℝ) ^ 2) := by
          have : 0 ≤ ∑ x ∈ C, ‖a x‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          gcongr
      _ = _ := by norm_num; ring
  have hQ2 : 0 ≤ ∑ p ∈ C.offDiag, μ p * s p ^ 2 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ0 p) (sq_nonneg _)
  have hQ4 : 0 ≤ ∑ p ∈ C.offDiag, μ p * s p ^ 4 :=
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ0 p) (by positivity)
  have hQm : 0 ≤ ∑ p ∈ C.offDiag, μ p := Finset.sum_nonneg fun p _ => hμ0 p
  calc (∑ p ∈ C.offDiag, μ p * s p) ^ 4 = ((∑ p ∈ C.offDiag, μ p * s p) ^ 2) ^ 2 := by ring
    _ ≤ ((∑ p ∈ C.offDiag, μ p) * ∑ p ∈ C.offDiag, μ p * s p ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) h1 2
    _ = (∑ p ∈ C.offDiag, μ p) ^ 2 * (∑ p ∈ C.offDiag, μ p * s p ^ 2) ^ 2 := by ring
    _ ≤ (#C : ℝ) ^ 2 * ((#C : ℝ) * (18 * 3 ^ Fintype.card ι * (#C : ℝ) ^ 2)) := by
        refine mul_le_mul (pow_le_pow_left₀ hQm hM 2) (h2.trans ?_) (sq_nonneg _) (by positivity)
        exact mul_le_mul hM h3 hQ4 (by positivity)
    _ = _ := by ring

lemma growth_pow_four (n : ℕ) : ((9 / 2 : ℝ) ^ ((n : ℝ) / 4)) ^ 4 = (9 / 2) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

lemma growth_eq_pow (n : ℕ) : (9 / 2 : ℝ) ^ ((n : ℝ) / 4) = ((9 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

lemma one_le_growth (n : ℕ) : 1 ≤ (9 / 2 : ℝ) ^ ((n : ℝ) / 4) :=
  Real.one_le_rpow (by norm_num) (by positivity)

/-- The bound `∑_{y ≠ z} 2^{-d(y,z)} |S(y+z)| ≤ 36^(1/4) M (9/2)^(n/4)`. -/
theorem pair_moment_le (e : LetterEmbedding) {C : Finset (Word ι)} (hC : IsTrifferent C)
    (a : Word ι → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1) :
    ∑ p ∈ C.offDiag, (1 / 2 : ℝ) ^ hammingDist p.1 p.2 *
      ‖fourierSum e C a (embed e p.1 + embed e p.2)‖ ≤
      36 ^ (1 / 4 : ℝ) * #C * (9 / 2) ^ ((Fintype.card ι : ℝ) / 4) := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by positivity) ?_
  refine (pair_moment_pow_four_le e hC a ha).trans ?_
  have h36 : ((36 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 36 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [mul_pow, mul_pow, h36, growth_pow_four]
  have h := card_le_of_isTrifferent hC
  have h2 : (9 / 2 : ℝ) ^ Fintype.card ι = 3 ^ Fintype.card ι * (3 / 2) ^ Fintype.card ι := by
    rw [← mul_pow]; norm_num
  calc _ = 18 * 3 ^ Fintype.card ι * (#C : ℝ) ^ 4 * #C := by ring
    _ ≤ 18 * 3 ^ Fintype.card ι * (#C : ℝ) ^ 4 * (2 * (3 / 2) ^ Fintype.card ι) := by gcongr
    _ = _ := by rw [h2]; ring

lemma root36_le : (36 : ℝ) ^ (1 / 4 : ℝ) ≤ 3 := by
  refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

/-- Homogeneous form of inequality (4), with `|c| ≤ m` on the code. -/
theorem signed_triple_bound_homogeneous {C : Finset (Word ι)} (hC : IsTrifferent C)
    (a : Word ι → ℂ) (c : Word ι → Word ι → ℂ) {m : ℝ} (hm : 0 ≤ m) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → ‖c y z‖ ≤ m) :
    ‖∑ q ∈ distinctTriples C, a q.1 * c q.2.1 q.2.2 * (1 / 2) ^ hammingDist q.2.1 q.2.2 *
        (-1) ^ rainbowCount q.1 q.2.1 q.2.2‖ ≤
      5 * m * #C * (9 / 2) ^ ((Fintype.card ι : ℝ) / 4) := by
  obtain ⟨e⟩ : Nonempty LetterEmbedding :=
    ⟨Fintype.equivOfCardEq (by rw [ZMod.card]; decide)⟩
  rw [sum_distinctTriples C fun x y z => a x * c y z * (1 / 2) ^ hammingDist y z *
        (-1) ^ rainbowCount x y z]
  have hin : ∀ p ∈ C.offDiag, ‖∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2,
      a x * c p.1 p.2 * (1 / 2) ^ hammingDist p.1 p.2 * (-1) ^ rainbowCount x p.1 p.2‖ ≤
      m * ((1 / 2 : ℝ) ^ hammingDist p.1 p.2 *
        ‖fourierSum e C a (embed e p.1 + embed e p.2)‖ +
        2 * (1 / 2 : ℝ) ^ hammingDist p.1 p.2) := by
    intro p hp
    rw [Finset.mem_offDiag] at hp
    set g : Word ι → ℂ := fun x =>
      a x * (-1) ^ (pairing (embed e x) (embed e p.1 + embed e p.2)).val with hg
    have h1 : ∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2,
        a x * c p.1 p.2 * (1 / 2) ^ hammingDist p.1 p.2 * (-1) ^ rainbowCount x p.1 p.2 =
        (c p.1 p.2 * (1 / 2) ^ hammingDist p.1 p.2 *
          (-1) ^ (pairing (embed e p.1) (embed e p.2)).val) *
          ∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2, g x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [neg_one_pow_natCast, rainbowCount_parity e, signC_add]
      ring
    have h2 : ∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2, g x =
        fourierSum e C a (embed e p.1 + embed e p.2) -
          ∑ x ∈ C with ¬ (x ≠ p.1 ∧ x ≠ p.2), g x := by
      rw [eq_sub_iff_add_eq, Finset.sum_filter_add_sum_filter_not]
      rfl
    have h3 : ‖∑ x ∈ C with ¬ (x ≠ p.1 ∧ x ≠ p.2), g x‖ ≤ 2 := by
      calc _ ≤ ∑ x ∈ C with ¬ (x ≠ p.1 ∧ x ≠ p.2), (1 : ℝ) := by
            refine norm_sum_le_of_le _ fun x hx => ?_
            rw [hg]
            simp only [norm_mul, norm_sign, mul_one]
            exact ha x (Finset.mem_filter.1 hx).1
        _ ≤ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_one]
            have : #{x ∈ C | ¬ (x ≠ p.1 ∧ x ≠ p.2)} ≤ #{p.1, p.2} := by
              refine Finset.card_le_card fun x hx => ?_
              have := (Finset.mem_filter.1 hx).2
              simp only [Finset.mem_insert, Finset.mem_singleton]
              tauto
            exact_mod_cast this.trans Finset.card_le_two
    rw [h1, norm_mul, norm_mul, norm_mul, norm_sign, mul_one, norm_pow]
    have h4 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h4]
    have h5 : ‖∑ x ∈ C with x ≠ p.1 ∧ x ≠ p.2, g x‖ ≤
        ‖fourierSum e C a (embed e p.1 + embed e p.2)‖ + 2 := by
      rw [h2]
      exact (norm_sub_le _ _).trans (by linarith)
    calc _ ≤ m * (1 / 2 : ℝ) ^ hammingDist p.1 p.2 *
          (‖fourierSum e C a (embed e p.1 + embed e p.2)‖ + 2) := by
          have := hc _ hp.1 _ hp.2.1 hp.2.2
          gcongr
      _ = _ := by ring
  refine (norm_sum_le_of_le _ hin).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
  have h6 := pair_moment_le e hC a ha
  have h7 := sum_offDiag_half_pow_dist_le hC
  have h8 := one_le_growth (Fintype.card ι)
  set L := (9 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4)
  have h9 : (36 : ℝ) ^ (1 / 4 : ℝ) * #C * L ≤ 3 * #C * L := by
    gcongr
    exact root36_le
  have h10 : (#C : ℝ) * 1 ≤ #C * L := by gcongr
  calc _ ≤ m * (3 * #C * L + 2 * (#C * L)) :=
        mul_le_mul_of_nonneg_left (by linarith) hm
    _ = _ := by ring

/-- **Inequality (4).** The signed triple sum of Girardi, Della Fiore, Lami and Dalai,
Lemma 2, in the normalization of the written note, is at most `5 M (9/2)^(n/4)`. -/
theorem signed_triple_bound {C : Finset (Word ι)} (hC : IsTrifferent C)
    (a : Word ι → ℂ) (c : Word ι → Word ι → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → ‖c y z‖ ≤ 1) :
    ‖∑ q ∈ distinctTriples C, a q.1 * c q.2.1 q.2.2 * (1 / 2) ^ hammingDist q.2.1 q.2.2 *
        (-1) ^ rainbowCount q.1 q.2.1 q.2.2‖ ≤
      5 * #C * (9 / 2) ^ ((Fintype.card ι : ℝ) / 4) := by
  simpa using signed_triple_bound_homogeneous hC a c zero_le_one ha hc

/-- At maximum box size the exponential base is `(3/2)(9/2)^(1/4)`. -/
theorem signed_triple_bound_uniform {C : Finset (Word ι)} (hC : IsTrifferent C)
    (a : Word ι → ℂ) (c : Word ι → Word ι → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → ‖c y z‖ ≤ 1) :
    ‖∑ q ∈ distinctTriples C, a q.1 * c q.2.1 q.2.2 * (1 / 2) ^ hammingDist q.2.1 q.2.2 *
        (-1) ^ rainbowCount q.1 q.2.1 q.2.2‖ ≤
      10 * (3 / 2 * (9 / 2) ^ (1 / 4 : ℝ)) ^ Fintype.card ι := by
  refine (signed_triple_bound hC a c ha hc).trans ?_
  have h := card_le_of_isTrifferent hC
  calc _ ≤ 5 * (2 * (3 / 2) ^ Fintype.card ι) * (9 / 2 : ℝ) ^ ((Fintype.card ι : ℝ) / 4) := by
        gcongr
    _ = _ := by rw [growth_eq_pow, mul_pow]; ring

/-- The base `(3/2)(9/2)^(1/4)` lies between `2.18471` and `2.18472`. -/
theorem uniform_base_bounds : 2.18471 < 3 / 2 * (9 / 2 : ℝ) ^ (1 / 4 : ℝ) ∧
    3 / 2 * (9 / 2 : ℝ) ^ (1 / 4 : ℝ) < 2.18472 := by
  have h : ((9 / 2 : ℝ) ^ (1 / 4 : ℝ)) ^ 4 = 9 / 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  constructor
  · refine lt_of_pow_lt_pow_left₀ 4 (by positivity) ?_
    rw [mul_pow, h]; norm_num
  · refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
    rw [mul_pow, h]; norm_num

/-! ### Projections of survivors -/

/-- Inequality (4) for a finite family of words obtained by a projection `π`. If every three
distinct members have a rainbow coordinate after projection, the bound holds with the
coefficients still depending on the original members. -/
theorem signed_triple_family {α κ : Type*} [DecidableEq α] [Fintype κ] [DecidableEq κ]
    (W : Finset α) (π : α → Word κ)
    (htri : ∀ x ∈ W, ∀ y ∈ W, ∀ z ∈ W, x ≠ y → y ≠ z → x ≠ z →
      ∃ i, Rainbow (π x i) (π y i) (π z i))
    (a : α → ℂ) (c : α → α → ℂ) {m : ℝ} (hm : 0 ≤ m) (ha : ∀ x ∈ W, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ W, ∀ z ∈ W, ‖c y z‖ ≤ m) :
    ‖∑ q ∈ distinctTriples W, a q.1 * c q.2.1 q.2.2 *
        (1 / 2) ^ hammingDist (π q.2.1) (π q.2.2) *
        (-1) ^ rainbowCount (π q.1) (π q.2.1) (π q.2.2)‖ ≤
      5 * m * #W * (9 / 2) ^ ((Fintype.card κ : ℝ) / 4) := by
  classical
  by_cases hcard : #W ≤ 2
  · have : distinctTriples W = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      rw [mem_distinctTriples] at hq
      have := Finset.two_lt_card.2 ⟨q.1, hq.1.1, q.2.1, hq.1.2.1, q.2.2, hq.1.2.2,
        hq.2.1, hq.2.2.2, hq.2.2.1⟩
      omega
    rw [this, Finset.sum_empty, norm_zero]
    positivity
  have hinj : Set.InjOn π W := by
    intro x hx y hy hxy
    by_contra hne
    obtain ⟨z, hz, hzx, hzy⟩ : ∃ z ∈ W, z ≠ x ∧ z ≠ y := by
      by_contra hno
      push Not at hno
      apply hcard
      refine (Finset.card_le_card (t := {x, y}) fun z hz => ?_).trans Finset.card_le_two
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h : z = x
      · exact Or.inl h
      · exact Or.inr (hno z hz h)
    obtain ⟨i, hi⟩ := htri x hx y hy z hz hne (Ne.symm hzy) (Ne.symm hzx)
    exact hi.1 (congrFun hxy i)
  rcases W.eq_empty_or_nonempty with rfl | ⟨x0, hx0⟩
  · simp at hcard
  have : Nonempty α := ⟨x0⟩
  set g := Function.invFunOn π W with hg
  have hgπ : ∀ x ∈ W, g (π x) = x := fun x hx => hinj.leftInvOn_invFunOn hx
  have hC : IsTrifferent (W.image π) := by
    intro u hu v hv w hw huv hvw huw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hw
    exact htri x hx y hy z hz (fun h => huv (h ▸ rfl)) (fun h => hvw (h ▸ rfl))
      (fun h => huw (h ▸ rfl))
  have h := signed_triple_bound_homogeneous hC (fun u => a (g u)) (fun u v => c (g u) (g v)) hm
    (by
      intro u hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      simpa [hgπ x hx] using ha x hx)
    (by
      intro u hu v hv _
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hu
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hv
      simpa [hgπ x hx, hgπ y hy] using hc x hx y hy)
  rw [Finset.card_image_of_injOn hinj] at h
  refine le_trans (le_of_eq (congrArg _ ?_)) h
  refine Finset.sum_bij' (fun q _ => (π q.1, π q.2.1, π q.2.2))
    (fun q _ => (g q.1, g q.2.1, g q.2.2)) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [mem_distinctTriples] at hq ⊢
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
    exact ⟨⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2,
      Finset.mem_image_of_mem _ h3⟩, fun h => h4 (hinj h1 h2 h), fun h => h5 (hinj h2 h3 h),
      fun h => h6 (hinj h1 h3 h)⟩
  · rintro ⟨u, v, w⟩ hq
    rw [mem_distinctTriples] at hq
    obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h3
    rw [mem_distinctTriples]
    simp only [hgπ x hx, hgπ y hy, hgπ z hz]
    exact ⟨⟨hx, hy, hz⟩, fun h => h4 (h ▸ rfl), fun h => h5 (h ▸ rfl), fun h => h6 (h ▸ rfl)⟩
  · intro q hq
    rw [mem_distinctTriples] at hq
    simp only [hgπ _ hq.1.1, hgπ _ hq.1.2.1, hgπ _ hq.1.2.2]
  · rintro ⟨u, v, w⟩ hq
    rw [mem_distinctTriples] at hq
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h2
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 h3
    simp only [hgπ x hx, hgπ y hy, hgπ z hz]
  · intro q hq
    rw [mem_distinctTriples] at hq
    simp only [hgπ _ hq.1.1, hgπ _ hq.1.2.1, hgπ _ hq.1.2.2]

/-! ### The polynomials -/

/-- The cyclic sign: zero for equal letters, one if `b` follows `a` in the three-cycle,
and minus one otherwise. -/
def cyc (a b : ZMod 3) : ℝ := if a = b then 0 else if b = a + 1 then 1 else -1

/-- The tilted weight `2^{-d(x,y)} exp(h (d(x,y) - n/2))`. -/
noncomputable def tiltWeight (h : ℝ) (x y : Word ι) : ℝ :=
  (1 / 2) ^ hammingDist x y * Real.exp (h * (hammingDist x y - (Fintype.card ι : ℝ) / 2))

/-- The polynomial `P_h(s)`. -/
noncomputable def tiltedPoly (h : ℝ) (C : Finset (Word ι)) (s : ℝ) : ℝ :=
  1 / #C * ∑ x ∈ C, ∑ T : Finset ι, s ^ #T *
    (∑ y ∈ C with y ≠ x, tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2

/-- The diagonal part `D_h(s)`: the terms with equal inner words after squaring. -/
noncomputable def tiltedDiag (h : ℝ) (C : Finset (Word ι)) (s : ℝ) : ℝ :=
  1 / #C * ∑ x ∈ C, ∑ T : Finset ι, s ^ #T *
    ∑ y ∈ C with y ≠ x, (tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2

/-- The untilted polynomial `P(s)`. -/
noncomputable def trifferencePoly (C : Finset (Word ι)) (s : ℝ) : ℝ :=
  1 / #C * ∑ x ∈ C, ∑ T : Finset ι, s ^ #T *
    (∑ y ∈ C with y ≠ x, (1 / 2) ^ hammingDist x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2

/-- The diagonal part `D(s)` of the untilted polynomial. -/
noncomputable def trifferenceDiag (C : Finset (Word ι)) (s : ℝ) : ℝ :=
  1 / #C * ∑ x ∈ C, ∑ T : Finset ι, s ^ #T *
    ∑ y ∈ C with y ≠ x, ((1 / 2) ^ hammingDist x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2

/-- The off-diagonal part as a sum over ordered triples of distinct words. -/
lemma poly_sub_diag (h : ℝ) (C : Finset (Word ι)) (s : ℝ) :
    tiltedPoly h C s - tiltedDiag h C s = 1 / #C * ∑ q ∈ distinctTriples C,
      tiltWeight h q.1 q.2.1 * tiltWeight h q.1 q.2.2 *
        ∏ i, (1 + s * (cyc (q.1 i) (q.2.1 i) * cyc (q.1 i) (q.2.2 i))) := by
  rw [tiltedPoly, tiltedDiag, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  have h1 : ∀ x : Word ι, (∑ T : Finset ι, s ^ #T *
      (∑ y ∈ C with y ≠ x, tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2) -
      (∑ T : Finset ι, s ^ #T *
        ∑ y ∈ C with y ≠ x, (tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2) =
      ∑ p ∈ ({y ∈ C | y ≠ x} : Finset (Word ι)).offDiag,
        tiltWeight h x p.1 * tiltWeight h x p.2 *
          ∏ i, (1 + s * (cyc (x i) (p.1 i) * cyc (x i) (p.2 i))) := by
    intro x
    rw [← Finset.sum_sub_distrib]
    have h2 : ∀ T : Finset ι, s ^ #T *
        (∑ y ∈ C with y ≠ x, tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2 -
        s ^ #T * ∑ y ∈ C with y ≠ x, (tiltWeight h x y * ∏ i ∈ T, cyc (x i) (y i)) ^ 2 =
        ∑ p ∈ ({y ∈ C | y ≠ x} : Finset (Word ι)).offDiag,
          tiltWeight h x p.1 * tiltWeight h x p.2 *
          ∏ i, (if i ∈ T then s * (cyc (x i) (p.1 i) * cyc (x i) (p.2 i)) else 1) := by
      intro T
      rw [sq (∑ y ∈ C with y ≠ x, _), Finset.sum_mul_sum, sum_product_split, ← mul_sub]
      simp_rw [← sq]
      rw [add_sub_cancel_left, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_mul_distrib,
        Finset.prod_mul_distrib, Finset.prod_const]
      ring
    simp_rw [h2]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.mul_sum, sum_subsets]
    congr 1
    exact Finset.prod_congr rfl fun i _ => add_comm _ _
  simp_rw [h1]
  rw [Finset.sum_sigma']
  refine Finset.sum_bij' (fun r _ => (r.1, r.2.1, r.2.2)) (fun q _ => ⟨q.1, (q.2.1, q.2.2)⟩)
    ?_ ?_ ?_ ?_ ?_ <;>
    simp +contextual [mem_distinctTriples, Finset.mem_offDiag, eq_comm]

/-! ### Random restrictions -/

/-- Probability weight of one coordinate: free with probability `p`; the weight of each
forbidden letter includes the normalization `3/2`. -/
noncomputable def restrWeight (p : ℝ) : Option (ZMod 3) → ℝ
  | none => p
  | some _ => (1 - p) / 2

/-- The local factor of a triple of letters under a restriction. -/
noncomputable def restrFactor : Option (ZMod 3) → ZMod 3 → ZMod 3 → ZMod 3 → ℝ
  | none, a, b, c => (if b ≠ c then 1 / 2 else 1) * (if Rainbow a b c then -1 else 1)
  | some d, a, b, c => if a ≠ d ∧ b ≠ d ∧ c ≠ d then 1 else 0

/-- The local tilt `E^{1[a≠b] + 1[a≠c] - 1}`. -/
noncomputable def tiltLocal (E : ℝ) (a b c : ZMod 3) : ℝ :=
  (if a ≠ b then E else 1) * (if a ≠ c then E else 1) * E⁻¹

/-- The four local factors `1, (1+p)/2, 1/2, -p/2` of the restriction identity. -/
lemma restriction_local (p : ℝ) (a b c : ZMod 3) :
    (if a ≠ b then 1 / 2 else 1) * (if a ≠ c then 1 / 2 else 1) *
      (1 + (1 + 2 * p) * (cyc a b * cyc a c)) =
      ∑ o : Option (ZMod 3), restrWeight p o * restrFactor o a b c := by
  have hs : ∀ f : ZMod 3 → ℝ, ∑ d, f d = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [Fintype.sum_option, hs]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  have h02 : (0 : ZMod 3) ≠ 2 := by decide
  have h12 : (1 : ZMod 3) ≠ 2 := by decide
  have h3 : ∀ a : ZMod 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
  have e1 : (0 : ZMod 3) + 1 = 1 := by decide
  have e2 : (1 : ZMod 3) + 1 = 2 := by decide
  have e3 : (2 : ZMod 3) + 1 = 0 := by decide
  rcases h3 a with rfl | rfl | rfl <;> rcases h3 b with rfl | rfl | rfl <;>
    rcases h3 c with rfl | rfl | rfl <;>
    simp [restrWeight, restrFactor, cyc, Rainbow, h01, h02, h12, h01.symm, h02.symm, h12.symm,
      e1, e2, e3] <;> ring

omit [DecidableEq ι] in
lemma tiltWeight_mul (h : ℝ) (x y z : Word ι) :
    tiltWeight h x y * tiltWeight h x z =
      (∏ i, ((if x i ≠ y i then 1 / 2 else 1) * (if x i ≠ z i then 1 / 2 else 1))) *
        ∏ i, tiltLocal (Real.exp h) (x i) (y i) (z i) := by
  simp only [tiltLocal, Finset.prod_mul_distrib, prod_ite_filter]
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_neg, ← Real.exp_nat_mul,
    ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
  simp only [tiltWeight, hammingDist]
  rw [mul_mul_mul_comm, ← Real.exp_add]
  congr 2
  ring

/-- The bound for the sum of the products of the supremum norms in one coordinate. -/
noncomputable def tiltCost (E : ℝ) : Option (ZMod 3) → ℝ
  | none => (4 * E - E⁻¹) / 3
  | some _ => E

lemma sum_zeta_char (u : ZMod 3) :
    ∑ j : ZMod 3, (ZMod.stdAddChar (j * u) : ℂ) = if u = 0 then 3 else 0 := by
  have := AddChar.sum_mulShift (R := ZMod 3) (R' := ℂ) u (ZMod.isPrimitive_stdAddChar 3)
  rw [this, ZMod.card]
  split_ifs <;> norm_num

/-- Expansion of the local tilt into products of functions of `a` and of `(b,c)`. In a
restricted coordinate the basis is constant and sign; in a free coordinate it consists of the
characters of the cyclic group of order three. -/
lemma tilt_expansion {E : ℝ} (hE : 1 ≤ E) (o : Option (ZMod 3)) :
    ∃ (f : ZMod 3 → ZMod 3 → ℂ) (g : ZMod 3 → ZMod 3 → ZMod 3 → ℂ) (m : ZMod 3 → ℝ),
      (∀ j, 0 ≤ m j) ∧ (∀ j a, ‖f j a‖ ≤ 1) ∧ (∀ j b c, ‖g j b c‖ ≤ m j) ∧
      ∑ j, m j = tiltCost E o ∧
      ∀ a b c, (∀ d, o = some d → a ≠ d ∧ b ≠ d ∧ c ≠ d) →
        (tiltLocal E a b c : ℂ) = ∑ j, f j a * g j b c := by
  have hE0 : 0 < E := by linarith
  have hEi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE
  have hEi0 : 0 < E⁻¹ := inv_pos.2 hE0
  have hEE : E * E⁻¹ = 1 := mul_inv_cancel₀ hE0.ne'
  have h2 : 2 ≤ E + E⁻¹ := by nlinarith [mul_nonneg (sub_nonneg.2 hE) (sub_nonneg.2 hEi)]
  have h10 : (1 : ZMod 3) ≠ 0 := by decide
  have h20 : (2 : ZMod 3) ≠ 0 := by decide
  have h21 : (2 : ZMod 3) ≠ 1 := by decide
  cases o with
  | none =>
    refine ⟨fun j a => ZMod.stdAddChar (j * a), fun j b c =>
      ((if j = 0 then (if b = c then E else 1) else 0) +
        (if b = c then -(E - E⁻¹) else E - 1) / 3 : ℝ) * ZMod.stdAddChar (j * (b + c)),
      fun j => if j = 0 then (2 * E + E⁻¹) / 3 else (E - E⁻¹) / 3, ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs <;> linarith
    · intro j a
      rw [AddChar.norm_apply]
    · intro j b c
      rw [norm_mul, AddChar.norm_apply, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_le]
      beta_reduce
      split_ifs <;> constructor <;> linarith
    · change ∑ j : Fin 3, _ = _
      rw [Fin.sum_univ_three]
      change (if (0 : ZMod 3) = 0 then _ else _) + (if (1 : ZMod 3) = 0 then _ else _) +
        (if (2 : ZMod 3) = 0 then _ else _) = _
      rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_right h20, tiltCost]
      ring
    · intro a b c _
      have h : ∀ j : ZMod 3, (ZMod.stdAddChar (j * a) : ℂ) *
          (((if j = 0 then (if b = c then E else 1) else 0) +
            (if b = c then -(E - E⁻¹) else E - 1) / 3 : ℝ) * ZMod.stdAddChar (j * (b + c))) =
          (if j = 0 then ((if b = c then E else 1 : ℝ) : ℂ) else 0) +
          (((if b = c then -(E - E⁻¹) else E - 1) / 3 : ℝ) : ℂ) *
            ZMod.stdAddChar (j * (a + b + c)) := by
        intro j
        rw [show j * (a + b + c) = j * a + j * (b + c) by ring, AddChar.map_add_eq_mul]
        by_cases hj : j = 0
        · subst hj
          simp
        · rw [ite_eq_right hj, ite_eq_right hj]
          push_cast
          ring
      rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ← Finset.mul_sum,
        sum_zeta_char]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hkey : ∀ a b c : ZMod 3, a + b + c = 0 ↔ (a = b ∧ b = c) ∨ Rainbow a b c := by decide
      have hr : tiltLocal E a b c = (if b = c then E else 1) +
          (if b = c then -(E - E⁻¹) else E - 1) / 3 * (if a + b + c = 0 then 3 else 0) := by
        simp only [hkey, tiltLocal, Rainbow]
        by_cases hbc : b = c
        · subst hbc
          by_cases hab : a = b
          · simp [hab]
          · simp [hab]
        · by_cases hab : a = b
          · subst hab
            simp [hbc, hE0.ne']
          · by_cases hac : a = c
            · subst hac
              simp [hab, hbc, hE0.ne']
            · simp [hab, hac, hbc]
      rw [hr]
      push_cast
      split_ifs <;> push_cast <;> ring
  | some d =>
    refine ⟨fun j a => if j = 0 then 1 else if a = d + 1 then 1 else -1, fun j b c =>
      ((if j = 0 then (if b = c then (E + E⁻¹) / 2 else 1) else if j = 1 then
        (if b = c then (if b = d + 1 then -((E - E⁻¹) / 2) else (E - E⁻¹) / 2) else 0) else 0
          : ℝ) : ℂ),
      fun j => if j = 0 then (E + E⁻¹) / 2 else if j = 1 then (E - E⁻¹) / 2 else 0,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro j
      dsimp only
      split_ifs <;> linarith
    · intro j a
      dsimp only
      split_ifs <;> simp
    · intro j b c
      rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
      beta_reduce
      split_ifs <;> constructor <;> linarith
    · change ∑ j : Fin 3, _ = _
      rw [Fin.sum_univ_three]
      change (if (0 : ZMod 3) = 0 then _ else if (0 : ZMod 3) = 1 then _ else _) +
        (if (1 : ZMod 3) = 0 then _ else if (1 : ZMod 3) = 1 then _ else _) +
        (if (2 : ZMod 3) = 0 then _ else if (2 : ZMod 3) = 1 then _ else _) = _
      rw [ite_eq_left rfl, ite_eq_right h10, ite_eq_left rfl, ite_eq_right h20,
        ite_eq_right h21, tiltCost]
      ring
    · intro a b c habc
      obtain ⟨ha, hb, hc⟩ := habc d rfl
      have hs : ∀ f : ZMod 3 → ℂ, ∑ d, f d = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
      rw [hs]
      have h3 : ∀ a d : ZMod 3, a ≠ d → a = d + 1 ∨ a = d + 2 := by decide
      have hd : ∀ d : ZMod 3, d + 2 ≠ d + 1 := by decide
      have hd := hd d
      have hEc : (E : ℂ) ≠ 0 := by exact_mod_cast hE0.ne'
      rcases h3 a d ha with rfl | rfl <;> rcases h3 b d hb with rfl | rfl <;>
        rcases h3 c d hc with rfl | rfl <;>
        simp [tiltLocal, h10, h20, h21, hd, hd.symm, hEc] <;> field_simp <;> ring

/-- The words which avoid every forbidden letter of the restriction `σ`. -/
def survivors (C : Finset (Word ι)) (σ : ι → Option (ZMod 3)) : Finset (Word ι) :=
  {x ∈ C | ∀ i, ∀ d, σ i = some d → x i ≠ d}

omit [DecidableEq ι] in
lemma prod_split_free {R : Type*} [CommSemiring R] (σ : ι → Option (ZMod 3)) (f : ι → R)
    (h : ∀ i, σ i ≠ none → f i = 1) :
    ∏ i, f i = ∏ i : {i // σ i = none}, f i.1 := by
  rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => σ i = none) f]
  rw [Finset.prod_eq_one (s := Finset.univ (α := {i // ¬ σ i = none})) fun i _ => h i.1 i.2,
    mul_one]

omit [DecidableEq ι] in
/-- The product of the local restriction factors is the signed weight of the free projection
for a triple of survivors, and zero otherwise. -/
lemma prod_restrFactor (σ : ι → Option (ZMod 3)) (x y z : Word ι) :
    ∏ i, restrFactor (σ i) (x i) (y i) (z i) =
      if ∀ i, ∀ d, σ i = some d → x i ≠ d ∧ y i ≠ d ∧ z i ≠ d then
        (1 / 2) ^ hammingDist (fun i : {i // σ i = none} => y i.1) (fun i => z i.1) *
          (-1) ^ rainbowCount (fun i : {i // σ i = none} => x i.1) (fun i => y i.1)
            (fun i => z i.1)
      else 0 := by
  split_ifs with h
  · rw [prod_split_free σ]
    · have h1 : ∀ i : {i // σ i = none}, restrFactor (σ i.1) (x i.1) (y i.1) (z i.1) =
          (if y i.1 ≠ z i.1 then 1 / 2 else 1) *
            (if Rainbow (x i.1) (y i.1) (z i.1) then -1 else 1) := by
        intro i
        rw [i.2, restrFactor]
      rw [Finset.prod_congr rfl fun i _ => h1 i, Finset.prod_mul_distrib, prod_ite_filter,
        prod_ite_filter]
      rfl
    · intro i hi
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hi
      rw [hd, restrFactor, ite_eq_left (h i d hd)]
  · push Not at h
    obtain ⟨i, d, hd, h⟩ := h
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [hd, restrFactor, ite_eq_right]
    rintro ⟨h1, h2, h3⟩
    exact h3 (h h1 h2)

/-- The signed triple sum under one restriction, with the tilt. -/
theorem restricted_sum_bound {C : Finset (Word ι)} (hC : IsTrifferent C) {E : ℝ} (hE : 1 ≤ E)
    (σ : ι → Option (ZMod 3)) :
    |∑ q ∈ distinctTriples C, (∏ i, restrFactor (σ i) (q.1 i) (q.2.1 i) (q.2.2 i)) *
        ∏ i, tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i)| ≤
      5 * (∏ i, tiltCost E (σ i)) * #(survivors C σ) *
        (9 / 2) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4) := by
  classical
  choose f g m hm0 hf hg hmsum hexp using fun i => tilt_expansion hE (σ i)
  set π : Word ι → Word {i // σ i = none} := fun x i => x i.1 with hπ
  have hdT : ∑ q ∈ distinctTriples C, (∏ i, restrFactor (σ i) (q.1 i) (q.2.1 i) (q.2.2 i)) *
        ∏ i, tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i) =
      ∑ q ∈ distinctTriples (survivors C σ),
        (1 / 2) ^ hammingDist (π q.2.1) (π q.2.2) *
          (-1) ^ rainbowCount (π q.1) (π q.2.1) (π q.2.2) *
          ∏ i, tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i) := by
    have hsub : distinctTriples (survivors C σ) = {q ∈ distinctTriples C |
        ∀ i, ∀ d, σ i = some d → q.1 i ≠ d ∧ q.2.1 i ≠ d ∧ q.2.2 i ≠ d} := by
      ext q
      simp only [mem_distinctTriples, survivors, Finset.mem_filter]
      constructor
      · rintro ⟨⟨h1, h2, h3⟩, h4⟩
        exact ⟨⟨⟨h1.1, h2.1, h3.1⟩, h4⟩, fun i d h => ⟨h1.2 i d h, h2.2 i d h, h3.2 i d h⟩⟩
      · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
        exact ⟨⟨⟨h1, fun i d h => (h5 i d h).1⟩, ⟨h2, fun i d h => (h5 i d h).2.1⟩,
          ⟨h3, fun i d h => (h5 i d h).2.2⟩⟩, h4⟩
    rw [hsub, Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [prod_restrFactor]
    split_ifs
    · rfl
    · rw [zero_mul]
  have hcast : ((∑ q ∈ distinctTriples (survivors C σ),
        (1 / 2) ^ hammingDist (π q.2.1) (π q.2.2) *
          (-1) ^ rainbowCount (π q.1) (π q.2.1) (π q.2.2) *
          ∏ i, tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i) : ℝ) : ℂ) =
      ∑ J : ι → ZMod 3, ∑ q ∈ distinctTriples (survivors C σ),
        (∏ i, f i (J i) (q.1 i)) * (∏ i, g i (J i) (q.2.1 i) (q.2.2 i)) *
          (1 / 2) ^ hammingDist (π q.2.1) (π q.2.2) *
          (-1) ^ rainbowCount (π q.1) (π q.2.1) (π q.2.2) := by
    rw [Finset.sum_comm]
    push_cast
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [mem_distinctTriples] at hq
    obtain ⟨⟨h1, h2, h3⟩, -⟩ := hq
    have hloc : ∀ i, (tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i) : ℂ) =
        ∑ j, f i j (q.1 i) * g i j (q.2.1 i) (q.2.2 i) := fun i =>
      hexp i _ _ _ fun d hd => ⟨(Finset.mem_filter.1 h1).2 i d hd,
        (Finset.mem_filter.1 h2).2 i d hd, (Finset.mem_filter.1 h3).2 i d hd⟩
    rw [Finset.prod_congr rfl fun i _ => hloc i, Finset.prod_univ_sum, Fintype.piFinset_univ,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ => ?_
    rw [Finset.prod_mul_distrib]
    ring
  have htri : ∀ x ∈ survivors C σ, ∀ y ∈ survivors C σ, ∀ z ∈ survivors C σ,
      x ≠ y → y ≠ z → x ≠ z → ∃ i, Rainbow (π x i) (π y i) (π z i) := by
    intro x hx y hy z hz hxy hyz hxz
    have hx := Finset.mem_filter.1 hx
    have hy := Finset.mem_filter.1 hy
    have hz := Finset.mem_filter.1 hz
    obtain ⟨i, hi⟩ := hC x hx.1 y hy.1 z hz.1 hxy hyz hxz
    have hfree : σ i = none := by
      by_contra hne
      obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.1 hne
      exact rainbow_covers _ _ _ _ hi (hx.2 i d hd) (hy.2 i d hd) (hz.2 i d hd)
    exact ⟨⟨i, hfree⟩, hi⟩
  rw [hdT, ← Real.norm_eq_abs, ← Complex.norm_real, hcast]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ J : ι → ZMod 3, 5 * (∏ i, m i (J i)) * #(survivors C σ) *
        (9 / 2 : ℝ) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4) := by
        refine Finset.sum_le_sum fun J _ => ?_
        refine signed_triple_family (survivors C σ) π htri (fun x => ∏ i, f i (J i) (x i))
          (fun y z => ∏ i, g i (J i) (y i) (z i))
          (Finset.prod_nonneg fun i _ => hm0 i _) ?_ ?_
        · intro x _
          rw [norm_prod]
          exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => hf i _ _
        · intro y _ z _
          rw [norm_prod]
          exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => hg i _ _ _
    _ = _ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
        congr 3
        rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum]
        rw [Finset.prod_congr rfl fun i _ => hmsum i]

/-- **Inequality (6).** The off-diagonal part of the tilted polynomial. -/
theorem tilted_offDiagonal_bound {C : Finset (Word ι)} (hC : IsTrifferent C) {h p : ℝ}
    (hh : 0 ≤ h) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |tiltedPoly h C (1 + 2 * p) - tiltedDiag h C (1 + 2 * p)| ≤
      5 * ((1 - p) * Real.exp h + p * (9 / 2) ^ (1 / 4 : ℝ) *
        ((4 * Real.exp h - Real.exp (-h)) / 3)) ^ Fintype.card ι := by
  classical
  set E := Real.exp h with hEdef
  have hE : 1 ≤ E := Real.one_le_exp hh
  have hE0 : 0 < E := by linarith
  have hEi : E⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hE
  rw [Real.exp_neg, ← hEdef]
  set L : ℝ := (9 / 2) ^ (1 / 4 : ℝ) with hL
  have hL0 : 0 < L := by positivity
  set Q : ℝ := (1 - p) * E + p * L * ((4 * E - E⁻¹) / 3) with hQ
  have hQ0 : 0 ≤ Q := by
    have h1 : 0 ≤ (1 - p) * E := mul_nonneg (by linarith) hE0.le
    have h2 : 0 ≤ p * L * ((4 * E - E⁻¹) / 3) := mul_nonneg (by positivity) (by linarith)
    linarith
  have hw0 : ∀ o, 0 ≤ restrWeight p o := by
    intro o
    cases o with
    | none => exact hp0
    | some d => simp only [restrWeight]; linarith
  have hsum : ∑ q ∈ distinctTriples C, tiltWeight h q.1 q.2.1 * tiltWeight h q.1 q.2.2 *
        ∏ i, (1 + (1 + 2 * p) * (cyc (q.1 i) (q.2.1 i) * cyc (q.1 i) (q.2.2 i))) =
      ∑ σ : ι → Option (ZMod 3), (∏ i, restrWeight p (σ i)) *
        ∑ q ∈ distinctTriples C, (∏ i, restrFactor (σ i) (q.1 i) (q.2.1 i) (q.2.2 i)) *
          ∏ i, tiltLocal E (q.1 i) (q.2.1 i) (q.2.2 i) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [tiltWeight_mul, mul_right_comm, ← Finset.prod_mul_distrib,
      Finset.prod_congr rfl fun i _ => restriction_local p (q.1 i) (q.2.1 i) (q.2.2 i),
      Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_mul_distrib, mul_assoc]
  have hword : ∀ x : Word ι, ∑ σ : ι → Option (ZMod 3), (∏ i, restrWeight p (σ i)) *
      ((∏ i, tiltCost E (σ i)) * (if ∀ i, ∀ d, σ i = some d → x i ≠ d then 1 else 0) *
        (9 / 2 : ℝ) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4)) = Q ^ Fintype.card ι := by
    intro x
    set F : ι → Option (ZMod 3) → ℝ := fun i o => match o with
      | none => p * ((4 * E - E⁻¹) / 3) * L
      | some d => (1 - p) / 2 * E * (if x i ≠ d then 1 else 0) with hF
    have h1 : ∀ σ : ι → Option (ZMod 3), (∏ i, restrWeight p (σ i)) *
      ((∏ i, tiltCost E (σ i)) * (if ∀ i, ∀ d, σ i = some d → x i ≠ d then 1 else 0) *
        (9 / 2 : ℝ) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4)) = ∏ i, F i (σ i) := by
      intro σ
      have h2 : (if ∀ i, ∀ d, σ i = some d → x i ≠ d then (1 : ℝ) else 0) =
          ∏ i, (if ∀ d, σ i = some d → x i ≠ d then (1 : ℝ) else 0) := by
        rw [prod_indicator]
      have h3 : (9 / 2 : ℝ) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4) =
          ∏ i, (if σ i = none then L else 1) := by
        rw [growth_eq_pow, prod_ite_filter, Fintype.card_subtype]
      rw [h2, h3, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rcases hσ : σ i with _ | d
      · simp [restrWeight, tiltCost, hF]
        ring
      · simp [restrWeight, tiltCost, hF]
    simp_rw [h1]
    have h4 : ∀ i, ∑ o, F i o = Q := by
      intro i
      rw [Fintype.sum_option]
      simp only [hF]
      rw [← Finset.mul_sum]
      have : ∑ b : ZMod 3, (if x i ≠ b then (1 : ℝ) else 0) = 2 := by
        exact_mod_cast forbid_count (x i)
      rw [this, hQ]
      ring
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum, Finset.prod_congr rfl fun i _ => h4 i]
    simp
  have hmain : |∑ q ∈ distinctTriples C, tiltWeight h q.1 q.2.1 * tiltWeight h q.1 q.2.2 *
        ∏ i, (1 + (1 + 2 * p) * (cyc (q.1 i) (q.2.1 i) * cyc (q.1 i) (q.2.2 i)))| ≤
      #C * (5 * Q ^ Fintype.card ι) := by
    rw [hsum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ σ : ι → Option (ZMod 3), (∏ i, restrWeight p (σ i)) *
          (5 * (∏ i, tiltCost E (σ i)) * #(survivors C σ) *
            (9 / 2) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4)) := by
          refine Finset.sum_le_sum fun σ _ => ?_
          have h0 : 0 ≤ ∏ i, restrWeight p (σ i) := Finset.prod_nonneg fun i _ => hw0 _
          rw [abs_mul, abs_of_nonneg h0]
          exact mul_le_mul_of_nonneg_left (restricted_sum_bound hC hE σ) h0
      _ = 5 * ∑ x ∈ C, ∑ σ : ι → Option (ZMod 3), (∏ i, restrWeight p (σ i)) *
          ((∏ i, tiltCost E (σ i)) * (if ∀ i, ∀ d, σ i = some d → x i ≠ d then 1 else 0) *
            (9 / 2 : ℝ) ^ ((Fintype.card {i // σ i = none} : ℝ) / 4)) := by
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [survivors, ← Finset.sum_boole, ← Finset.mul_sum, ← Finset.sum_mul,
            ← Finset.mul_sum]
          ring
      _ = _ := by
          simp_rw [hword]
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
  rw [poly_sub_diag, abs_mul, abs_of_nonneg (by positivity)]
  rcases Nat.eq_zero_or_pos #C with h0 | h0
  · rw [h0]
    simp only [Nat.cast_zero, div_zero, zero_mul]
    positivity
  · have h0 : (0 : ℝ) < #C := by exact_mod_cast h0
    calc _ ≤ 1 / (#C : ℝ) * (#C * (5 * Q ^ Fintype.card ι)) :=
          mul_le_mul_of_nonneg_left hmain (by positivity)
      _ = _ := by field_simp

omit [DecidableEq ι] in
lemma tiltWeight_zero (x y : Word ι) : tiltWeight 0 x y = (1 / 2) ^ hammingDist x y := by
  simp [tiltWeight]

/-- **Inequality (5).** The off-diagonal part of the untilted polynomial, uniformly in the
size of the code. -/
theorem offDiagonal_bound {C : Finset (Word ι)} (hC : IsTrifferent C) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |trifferencePoly C (1 + 2 * p) - trifferenceDiag C (1 + 2 * p)| ≤
      5 * (1 + ((9 / 2) ^ (1 / 4 : ℝ) - 1) * p) ^ Fintype.card ι := by
  have h := tilted_offDiagonal_bound hC le_rfl hp0 hp1
  simp only [tiltedPoly, tiltedDiag, tiltWeight_zero, neg_zero, Real.exp_zero] at h
  rw [show (1 - p) * 1 + p * (9 / 2 : ℝ) ^ (1 / 4 : ℝ) * ((4 * 1 - 1) / 3) =
    1 + ((9 / 2) ^ (1 / 4 : ℝ) - 1) * p by ring] at h
  exact h

/-! ### The exponential base two in inequality (2) cannot be lowered -/

section Sharpness

variable {k m : ℕ}

/-- Labels: subsets of the deleted coordinates of a fixed size `m`. -/
abbrev Label (k m : ℕ) := {l : Finset (Fin k) // #l = m}

/-- The label coordinates, one for every triple of labels. -/
def labelValue (l : Label k m) (q : Label k m × Label k m × Label k m) : ZMod 3 :=
  if l = q.1 then 0 else if l = q.2.1 then 1 else if l = q.2.2 then 2 else 0

/-- The word with label `l` and shift `s`. The retained coordinates are the label coordinates
and one coordinate for the shift; on the deleted coordinates the word is the binary string of
`l`, shifted cyclically by `s`. -/
def sharpWord (r : Label k m × Bool) :
    Word (Option (Label k m × Label k m × Label k m) ⊕ Fin k)
  | .inl none => if r.2 then 1 else 0
  | .inl (some q) => labelValue r.1 q
  | .inr i => (if i ∈ r.1.1 then 1 else 0) + (if r.2 then 1 else 0)

lemma label_eq_of_retained {r r' : Label k m × Bool}
    (h : ∀ q, sharpWord r (.inl (some q)) = sharpWord r' (.inl (some q))) : r.1 = r'.1 := by
  by_contra hne
  have := h (r.1, r'.1, r'.1)
  simp only [sharpWord, labelValue] at this
  rw [ite_true, ite_eq_right (Ne.symm hne), ite_true] at this
  exact absurd this (by decide)

lemma sharpWord_retained_injective {r r' : Label k m × Bool}
    (h : ∀ i, sharpWord r (.inl i) = sharpWord r' (.inl i)) : r = r' := by
  refine Prod.ext (label_eq_of_retained fun q => h (some q)) ?_
  have := h none
  simp only [sharpWord] at this
  have hb : ∀ s s' : Bool, (if s then (1 : ZMod 3) else 0) = (if s' then 1 else 0) → s = s' := by
    decide
  exact hb _ _ this

lemma sharp_pair_rainbow {l l' : Label k m} (hne : l ≠ l') (s : Bool) :
    ∃ i, Rainbow (sharpWord (l, false) i) (sharpWord (l, true) i) (sharpWord (l', s) i) := by
  have hex : ∀ a b : Label k m, a ≠ b → ∃ i, i ∈ a.1 ∧ i ∉ b.1 := by
    intro a b hab
    apply Finset.not_subset.1
    intro hsub
    exact hab (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [a.2, b.2])))
  cases s with
  | false =>
    obtain ⟨i, h1, h2⟩ := hex l l' hne
    refine ⟨.inr i, ?_⟩
    simp only [sharpWord, h1, h2, ite_true, ite_false, Bool.false_eq_true]
    decide
  | true =>
    obtain ⟨i, h1, h2⟩ := hex l' l hne.symm
    refine ⟨.inr i, ?_⟩
    simp only [sharpWord, h1, h2, ite_true, ite_false, Bool.false_eq_true]
    decide

lemma sharpWord_rainbow {r1 r2 r3 : Label k m × Bool} (h12 : r1 ≠ r2) (h23 : r2 ≠ r3)
    (h13 : r1 ≠ r3) : ∃ i, Rainbow (sharpWord r1 i) (sharpWord r2 i) (sharpWord r3 i) := by
  have swap : ∀ a b c : ZMod 3, Rainbow a b c → Rainbow b a c := by decide
  have rot : ∀ a b c : ZMod 3, Rainbow a b c → Rainbow b c a := by decide
  have key : ∀ r1 r2 r3 : Label k m × Bool, r1 ≠ r2 → r2 ≠ r3 → r1 ≠ r3 → r1.1 = r2.1 →
      ∃ i, Rainbow (sharpWord r1 i) (sharpWord r2 i) (sharpWord r3 i) := by
    rintro ⟨l1, s1⟩ ⟨l2, s2⟩ ⟨l3, s3⟩ h12 h23 h13 h
    dsimp only at h
    subst h
    have hl : l1 ≠ l3 := by
      rintro rfl
      revert h12 h23 h13
      cases s1 <;> cases s2 <;> cases s3 <;> simp
    obtain ⟨i, hi⟩ := sharp_pair_rainbow hl s3
    refine ⟨i, ?_⟩
    cases s1 <;> cases s2
    · exact absurd rfl h12
    · exact hi
    · exact swap _ _ _ hi
    · exact absurd rfl h12
  by_cases h1 : r1.1 = r2.1
  · exact key _ _ _ h12 h23 h13 h1
  by_cases h2 : r2.1 = r3.1
  · obtain ⟨i, hi⟩ := key _ _ _ h23 (Ne.symm h13) (Ne.symm h12) h2
    exact ⟨i, rot _ _ _ (rot _ _ _ hi)⟩
  by_cases h3 : r1.1 = r3.1
  · obtain ⟨i, hi⟩ := key _ _ _ h13 (Ne.symm h23) h12 h3
    exact ⟨i, swap _ _ _ (rot _ _ _ (rot _ _ _ hi))⟩
  refine ⟨.inl (some (r1.1, r2.1, r3.1)), ?_⟩
  simp only [sharpWord, labelValue]
  rw [ite_true, ite_eq_right (Ne.symm h1), ite_true, ite_eq_right (Ne.symm h3),
    ite_eq_right (Ne.symm h2), ite_true]
  decide

/-- The retained coordinates of the example. -/
def retained (κ : Type) [Fintype κ] (k : ℕ) : Finset (κ ⊕ Fin k) :=
  Finset.univ.map Function.Embedding.inl

lemma mem_retained {κ : Type} [Fintype κ] {k : ℕ} (i : κ ⊕ Fin k) :
    i ∈ retained κ k ↔ ∃ j, i = .inl j := by
  simp [retained, eq_comm]

lemma card_retained_compl {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ} :
    #(retained κ k)ᶜ = k := by
  rw [Finset.card_compl, retained, Finset.card_map, Fintype.card_sum, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- For every size `m` of the labels there is a trifferent code with injective retained
projections and one projected sum of weight one, whose graph is a matching on
`2 * choose k m` words, with `k` deleted coordinates. -/
theorem incidence_matching_example (e : LetterEmbedding) (k m : ℕ) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : Finset (Word (κ ⊕ Fin k)))
      (v : BinWord (κ ⊕ Fin k)),
      IsTrifferent C ∧
      (∀ x ∈ C, ∀ y ∈ C, (∀ i ∈ retained κ k, x i = y i) → x = y) ∧
      (∀ i ∉ retained κ k, v i = 0) ∧ hammingNorm v = 1 ∧
      #(retained κ k)ᶜ = k ∧
      #(incident e C (retained κ k) v) = 2 * k.choose m ∧
      ∀ x ∈ incident e C (retained κ k) v,
        ∃! y, y ∈ C ∧ y ≠ x ∧ proj (retained κ k) (embed e x + embed e y) = v := by
  let κ := Option (Label k m × Label k m × Label k m)
  let i1 : Fintype κ := inferInstanceAs (Fintype (Option (Label k m × Label k m × Label k m)))
  let i2 : DecidableEq κ :=
    inferInstanceAs (DecidableEq (Option (Label k m × Label k m × Label k m)))
  have hinj : Function.Injective (sharpWord (k := k) (m := m)) := fun r r' h =>
    sharpWord_retained_injective fun i => congrFun h _
  set C : Finset (Word (κ ⊕ Fin k)) := Finset.univ.image (sharpWord (k := k) (m := m)) with hC
  set v : BinWord (κ ⊕ Fin k) := fun i =>
    if i = .inl none then (e 0).1 + (e 1).1 else 0 with hv
  have hmem : ∀ x ∈ C, ∃ r, sharpWord r = x := by
    intro x hx
    simpa [hC] using hx
  have hmem' : ∀ r, sharpWord r ∈ C := fun r => Finset.mem_image_of_mem _ (Finset.mem_univ r)
  have he01 : (e 0).1 + (e 1).1 ≠ 0 := by
    rw [Ne, emb_add_eq_zero]
    decide
  have hedge : ∀ (l : Label k m) (s : Bool), proj (retained κ k)
      (embed e (sharpWord (l, s)) + embed e (sharpWord (l, !s))) = v := by
    intro l s
    funext i
    rcases i with (_ | q) | i
    · have h1 : (Sum.inl none : κ ⊕ Fin k) ∈ retained κ k := (mem_retained _).2 ⟨_, rfl⟩
      simp only [proj, h1, ite_true, Pi.add_apply, embed, sharpWord, hv]
      cases s
      · simp
      · simp [add_comm]
    · have h1 : (Sum.inl (some q) : κ ⊕ Fin k) ∈ retained κ k := (mem_retained _).2 ⟨_, rfl⟩
      simp only [proj, h1, ite_true, Pi.add_apply, embed, sharpWord, hv]
      rw [ite_eq_right (by simp), (emb_add_eq_zero e).2 rfl]
    · have h1 : (Sum.inr i : κ ⊕ Fin k) ∉ retained κ k := by simp [mem_retained]
      simp only [proj, h1, ite_false, hv]
      rw [ite_eq_right (by simp)]
  have hnotne : ∀ (l : Label k m) (s : Bool), sharpWord (l, !s) ≠ sharpWord (l, s) := by
    intro l s h
    have := congrArg Prod.snd (hinj h)
    cases s <;> simp at this
  have huniq : ∀ r r' : Label k m × Bool, sharpWord r' ≠ sharpWord r →
      proj (retained κ k) (embed e (sharpWord r) + embed e (sharpWord r')) = v →
      r' = (r.1, !r.2) := by
    intro r r' hne h
    have hl : r.1 = r'.1 := by
      refine label_eq_of_retained fun q => ?_
      have h1 : (Sum.inl (some q) : κ ⊕ Fin k) ∈ retained κ k := (mem_retained _).2 ⟨_, rfl⟩
      have h2 := congrFun h (.inl (some q))
      simp only [proj, h1, ite_true, Pi.add_apply, embed, hv] at h2
      rw [ite_eq_right (by simp)] at h2
      exact (emb_add_eq_zero e).1 h2
    obtain ⟨l, s⟩ := r
    obtain ⟨l', s'⟩ := r'
    dsimp only at hl
    subst hl
    have hs : s' ≠ s := fun h => hne (by rw [h])
    refine Prod.ext rfl ?_
    revert hs
    cases s <;> cases s' <;> simp
  have hinc : incident e C (retained κ k) v = C := by
    refine Finset.filter_true_of_mem fun x hx => ?_
    obtain ⟨⟨l, s⟩, rfl⟩ := hmem x hx
    exact ⟨sharpWord (l, !s), hmem' _, hnotne l s, hedge l s⟩
  refine ⟨κ, i1, i2, C, v, ?_, ?_, ?_, ?_, card_retained_compl, ?_, ?_⟩
  · intro x hx y hy z hz hxy hyz hxz
    obtain ⟨r1, rfl⟩ := hmem x hx
    obtain ⟨r2, rfl⟩ := hmem y hy
    obtain ⟨r3, rfl⟩ := hmem z hz
    exact sharpWord_rainbow (fun h => hxy (h ▸ rfl)) (fun h => hyz (h ▸ rfl))
      (fun h => hxz (h ▸ rfl))
  · intro x hx y hy h
    obtain ⟨r1, rfl⟩ := hmem x hx
    obtain ⟨r2, rfl⟩ := hmem y hy
    rw [sharpWord_retained_injective fun i => h _ ((mem_retained _).2 ⟨i, rfl⟩)]
  · intro i hi
    simp only [hv]
    refine ite_eq_right fun h => hi ((mem_retained _).2 ⟨_, h⟩)
  · rw [hammingNorm, Finset.card_eq_one]
    refine ⟨.inl none, ?_⟩
    ext i
    simp only [hv, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases h : i = .inl none
    · simp [h, he01]
    · simp [h]
  · rw [hinc, hC, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_bool, mul_comm]
    congr 1
    rw [Fintype.card_finset_len, Fintype.card_fin]
  · intro x hx
    rw [hinc] at hx
    obtain ⟨⟨l, s⟩, rfl⟩ := hmem x hx
    refine ⟨sharpWord (l, !s), ⟨hmem' _, hnotne l s, hedge l s⟩, ?_⟩
    rintro y ⟨hy, hne, h⟩
    obtain ⟨r', rfl⟩ := hmem y hy
    rw [huniq _ _ hne h]

/-- **The limitation of the graph estimate.** The base two in inequality (2) cannot be
decreased, even for injective retained projections and a nonzero projected sum of weight one. -/
theorem incidence_base_two_optimal (e : LetterEmbedding) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β < 2)
    (K : ℝ) :
    ∃ (k : ℕ) (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (C : Finset (Word (κ ⊕ Fin k)))
      (v : BinWord (κ ⊕ Fin k)),
      IsTrifferent C ∧
      (∀ x ∈ C, ∀ y ∈ C, (∀ i ∈ retained κ k, x i = y i) → x = y) ∧
      hammingNorm v = 1 ∧ #(retained κ k)ᶜ = k ∧
      K * β ^ k < #(incident e C (retained κ k) v) := by
  have hr0 : 0 ≤ β ^ 2 / 4 := by positivity
  have hr1 : β ^ 2 / 4 < 1 := by nlinarith
  have hlim := (tendsto_self_mul_const_pow_of_lt_one hr0 hr1).const_mul (K * β)
  rw [mul_zero] at hlim
  obtain ⟨m, hm1, hm0⟩ := ((hlim.eventually (gt_mem_nhds zero_lt_one)).and
    (Filter.eventually_gt_atTop 0)).exists
  obtain ⟨κ, i1, i2, C, v, h1, h2, -, h4, h5, h6, -⟩ :=
    incidence_matching_example e (2 * m + 1) m
  refine ⟨2 * m + 1, κ, i1, i2, C, v, h1, h2, h4, h5, ?_⟩
  rw [h6]
  have hc := Nat.four_pow_le_two_mul_self_mul_centralBinom m hm0
  have hc2 : Nat.centralBinom m ≤ (2 * m + 1).choose m :=
    Nat.choose_le_choose m (Nat.le_succ _)
  have hc3 : (4 : ℝ) ^ m ≤ 2 * m * (2 * m + 1).choose m := by
    exact_mod_cast hc.trans (Nat.mul_le_mul_left _ hc2)
  have hm0' : (0 : ℝ) < m := by exact_mod_cast hm0
  have h7 : K * β ^ (2 * m + 1) * m < 4 ^ m := by
    have h8 : K * β ^ (2 * m + 1) * m = K * β * (m * (β ^ 2 / 4) ^ m) * 4 ^ m := by
      rw [div_pow, pow_succ, pow_mul]
      field_simp
    rw [h8]
    calc _ < 1 * (4 : ℝ) ^ m := mul_lt_mul_of_pos_right hm1 (by positivity)
      _ = _ := one_mul _
  push_cast
  refine lt_of_mul_lt_mul_right (a := (m : ℝ)) ?_ hm0'.le
  calc _ < (4 : ℝ) ^ m := h7
    _ ≤ _ := hc3
    _ = _ := by ring

end Sharpness

/-! ### Codes of words of length `n` -/

/-- Inequality (1) for words of length `n`. -/
theorem weighted_fourth_moment_length (n : ℕ) (e : LetterEmbedding) (C : Finset (Word (Fin n)))
    (hC : IsTrifferent C) (a : Word (Fin n) → ℂ) (t : ℝ) (ht : 1 / 3 ≤ t) (ht1 : t ≤ 1) :
    ∑ v : BinWord (Fin n), t ^ hammingNorm v * ‖fourierSum e C a v‖ ^ 4 ≤
      9 * (2 + 2 * t) ^ n * (∑ x ∈ C, ‖a x‖ ^ 2) ^ 2 := by
  simpa using weighted_fourth_moment e hC a ht ht1

/-- Inequality (4) for words of length `n`. -/
theorem signed_triple_bound_length (n : ℕ) (C : Finset (Word (Fin n))) (hC : IsTrifferent C)
    (a : Word (Fin n) → ℂ) (c : Word (Fin n) → Word (Fin n) → ℂ) (ha : ∀ x ∈ C, ‖a x‖ ≤ 1)
    (hc : ∀ y ∈ C, ∀ z ∈ C, y ≠ z → ‖c y z‖ ≤ 1) :
    ‖∑ q ∈ distinctTriples C, a q.1 * c q.2.1 q.2.2 * (1 / 2) ^ hammingDist q.2.1 q.2.2 *
        (-1) ^ rainbowCount q.1 q.2.1 q.2.2‖ ≤ 5 * #C * (9 / 2) ^ ((n : ℝ) / 4) := by
  simpa only [Fintype.card_fin] using signed_triple_bound hC a c ha hc

/-- Inequality (5) for words of length `n`. -/
theorem offDiagonal_bound_length (n : ℕ) (C : Finset (Word (Fin n))) (hC : IsTrifferent C)
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    |trifferencePoly C (1 + 2 * p) - trifferenceDiag C (1 + 2 * p)| ≤
      5 * (1 + ((9 / 2) ^ (1 / 4 : ℝ) - 1) * p) ^ n := by
  simpa only [Fintype.card_fin] using offDiagonal_bound hC hp0 hp1

end TrifferenceFourthMoment
