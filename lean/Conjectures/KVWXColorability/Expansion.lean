import Conjectures.KVWXColorability.Rows
import Mathlib.Order.Sym2

/-!
# The signed expansion

The moment of the signed rows equals the sum over valid configurations `(S, 𝓑)`: `S` is the set
of test pairs with equal endpoint colours and `𝓑 i` the collection selected in row `i`.
-/

open Finset
open scoped BigOperators

namespace KVWXColorability

variable {n q : ℕ}

/-- A configuration: the monochromatic test pairs and one collection per row. -/
abbrev Config (n : ℕ) := Finset (Sym2 (Fin n)) × (Fin n → Finset (Finset (Sym2 (Fin n))))

/-- The edges used at a root. -/
def rootEdges (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) : Finset (Sym2 (Fin n)) :=
  univ.biUnion (fun i => (uni (𝓑 i)).filter (fun e => i ∈ e))

/-- The selected block occurrences. -/
noncomputable def occ (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) :
    Finset (Fin n × Finset (Sym2 (Fin n))) :=
  (univ ×ˢ univ).filter (fun p => p.2 ∈ 𝓑 p.1)

/-- The number of occurrences using the background sign of `e`. -/
noncomputable def occE (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) (e : Sym2 (Fin n)) : ℕ :=
  ((occ 𝓑).filter (fun p => e ∈ p.2 ∧ p.1 ∉ e)).card

/-- The test pairs tagged background. -/
def bg (F S : Finset (Sym2 (Fin n))) (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) :
    Finset (Sym2 (Fin n)) :=
  (F \ S) \ rootEdges 𝓑

/-- The exponent of the background sign of `e`. -/
noncomputable def parity (F : Finset (Sym2 (Fin n))) (κ : Config n) (e : Sym2 (Fin n)) : ℕ :=
  (if e ∈ bg F κ.1 κ.2 then 1 else 0) + occE κ.2 e

structure Valid (T : ℕ) (F : Finset (Sym2 (Fin n))) (κ : Config n) : Prop where
  S_sub : κ.1 ⊆ F
  coll : ∀ i, IsColl T i (κ.2 i)
  root_mem : ∀ i, ∀ e ∈ uni (κ.2 i), i ∈ e → e ∈ F ∧ e ∉ κ.1
  root_uniq : ∀ i j, i ≠ j → ∀ e ∈ uni (κ.2 i), e ∈ uni (κ.2 j) → i ∈ e → j ∈ e → False
  even : ∀ e, Even (parity F κ e)

noncomputable def valids (T : ℕ) (F : Finset (Sym2 (Fin n))) : Finset (Config n) := by
  classical exact univ.filter (Valid T F)

lemma mem_valids {T : ℕ} {F : Finset (Sym2 (Fin n))} {κ : Config n} :
    κ ∈ valids T F ↔ Valid T F κ := by
  classical simp [valids]

/-- The two endpoints of `e` have the same colour. -/
def Mono (L : Fin n → Fin q) (e : Sym2 (Fin n)) : Prop := (e.map L).IsDiag

instance (L : Fin n → Fin q) (e : Sym2 (Fin n)) : Decidable (Mono L e) :=
  inferInstanceAs (Decidable (e.map L).IsDiag)

lemma mono_mk (L : Fin n → Fin q) (a b : Fin n) : Mono L s(a, b) ↔ L a = L b := by
  simp [Mono]

/-- The probability that the monochromatic test pairs are exactly `S`. -/
noncomputable def prS (q : ℕ) (F S : Finset (Sym2 (Fin n))) : ℝ :=
  𝔼 L : Fin n → Fin q, if (∀ e ∈ F, Mono L e ↔ e ∈ S) then 1 else 0

lemma prS_nonneg (F S : Finset (Sym2 (Fin n))) : 0 ≤ prS q F S :=
  expect_nonneg fun _ _ => by split <;> positivity

/-- The weight of a configuration. -/
noncomputable def wt (q : ℕ) (F : Finset (Sym2 (Fin n))) (κ : Config n) : ℝ :=
  (-1) ^ κ.1.card * prS q F κ.1 * (1 / 3) ^ (F \ κ.1).card * ∏ p ∈ occ κ.2, coefB q p.2

/-- The test pairs directed out of `i`. -/
def outN (F : Finset (Sym2 (Fin n))) (L : Fin n → Fin q) (τ : Sym2 (Fin n) → Fin 3) (i : Fin n) :
    Finset (Fin n) :=
  univ.filter (fun j => s(i, j) ∈ F ∧ ¬ Mono L s(i, j) ∧ τ s(i, j) = if i < j then 1 else 2)

/-- The part of the sign of `e` which does not come from a row. -/
def baseSign (X : Sym2 (Fin n) → Bool) (L : Fin n → Fin q) (τ : Sym2 (Fin n) → Fin 3)
    (e : Sym2 (Fin n)) : ℝ :=
  if Mono L e then -1 else if τ e = 0 then sgn (X e) else 1

lemma occ_prod {M : Type*} [CommMonoid M] (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n))))
    (f : Fin n → Finset (Sym2 (Fin n)) → M) :
    ∏ p ∈ occ 𝓑, f p.1 p.2 = ∏ i, ∏ B ∈ 𝓑 i, f i B := by
  refine prod_finset_product _ _ _ fun p => ?_
  simp [occ]

/-- The product of the background signs not at the root is read off the occurrences. -/
lemma prod_rest_eq {T : ℕ} {𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))}
    (h : ∀ i, IsColl T i (𝓑 i)) (X : Sym2 (Fin n) → Bool) :
    ∏ i, mono (rest i (𝓑 i)) X = ∏ e, sgn (X e) ^ occE 𝓑 e := by
  have h1 : ∀ i, mono (rest i (𝓑 i)) X
      = ∏ B ∈ 𝓑 i, ∏ e, if e ∈ B ∧ i ∉ e then sgn (X e) else 1 := by
    intro i
    have h2 : rest i (𝓑 i) = (𝓑 i).biUnion (fun B => B.filter (fun e => i ∉ e)) := by
      ext e
      simp only [rest, uni, mem_filter, mem_biUnion, id]
      exact ⟨fun ⟨⟨B, hB, he⟩, hi⟩ => ⟨B, hB, he, hi⟩,
        fun ⟨B, hB, he, hi⟩ => ⟨⟨B, hB, he⟩, hi⟩⟩
    rw [mono, h2, prod_biUnion]
    · refine prod_congr rfl fun B _ => ?_
      rw [prod_ite, prod_const_one, mul_one]
      refine prod_congr ?_ (fun _ _ => rfl)
      ext e
      simp
    · intro B hB B' hB' hne
      exact Disjoint.mono (filter_subset _ _) (filter_subset _ _) ((h i).disjoint hB hB' hne)
  simp only [h1]
  rw [← occ_prod 𝓑 (fun i B => ∏ e, if e ∈ B ∧ i ∉ e then sgn (X e) else 1), prod_comm]
  refine prod_congr rfl fun e _ => ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const, occE]

lemma expect_signs (k : Sym2 (Fin n) → ℕ) :
    𝔼 X : Sym2 (Fin n) → Bool, ∏ e, sgn (X e) ^ k e = if ∀ e, Even (k e) then 1 else 0 := by
  rw [expect_pi_prod (fun e b => sgn b ^ k e)]
  have h : ∀ e, 𝔼 b, sgn b ^ k e = if Even (k e) then 1 else 0 := by
    intro e
    rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
    simp only [sgn, ite_true, Bool.false_eq_true, ite_false, one_pow]
    split
    · next h => rw [h.neg_one_pow]; norm_num
    · next h => rw [(Nat.not_even_iff_odd.1 h).neg_one_pow]; norm_num
  simp only [h]
  split
  · next h' => exact prod_eq_one fun e _ => ite_eq_left (h' e)
  · next h' =>
    obtain ⟨e, he⟩ := not_forall.1 h'
    exact prod_eq_zero (mem_univ e) (ite_eq_right he)

/-- Which configurations the tags allow. -/
def Good (F S : Finset (Sym2 (Fin n))) (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) : Prop :=
  (∀ i, ∀ e ∈ uni (𝓑 i), i ∈ e → e ∈ F ∧ e ∉ S) ∧
    ∀ i j, i ≠ j → ∀ e ∈ uni (𝓑 i), e ∈ uni (𝓑 j) → i ∈ e → j ∈ e → False

/-- The tags forced by a configuration. -/
def tagOf (𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))) (e : Sym2 (Fin n)) : Fin 3 :=
  if e ∈ rootEdges 𝓑 then (if e ∈ uni (𝓑 e.inf) then 1 else 2) else 0

lemma mem_rootEdges {𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))} {e : Sym2 (Fin n)} :
    e ∈ rootEdges 𝓑 ↔ ∃ i, e ∈ uni (𝓑 i) ∧ i ∈ e := by
  simp [rootEdges]

lemma roots_eq_outN_iff {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) {T : ℕ}
    {𝓑 : Fin n → Finset (Finset (Sym2 (Fin n)))} (h𝓑 : ∀ i, IsColl T i (𝓑 i))
    (L : Fin n → Fin q) (τ : Sym2 (Fin n) → Fin 3) :
    (∀ i, roots i (𝓑 i) = outN F L τ i) ↔
      Good F (F.filter (Mono L)) 𝓑 ∧ ∀ e ∈ F \ F.filter (Mono L), τ e = tagOf 𝓑 e := by
  have hnd : ∀ i, ∀ e ∈ uni (𝓑 i), ¬ e.IsDiag := by
    intro i e he
    obtain ⟨B, hB, heB⟩ := mem_biUnion.1 he
    exact ((h𝓑 i).block B hB).not_diag e heB
  have hiff : (∀ i, roots i (𝓑 i) = outN F L τ i) ↔ ∀ i j, s(i, j) ∈ uni (𝓑 i) ↔
      (s(i, j) ∈ F ∧ ¬ Mono L s(i, j) ∧ τ s(i, j) = if i < j then 1 else 2) := by
    refine forall_congr' fun i => ?_
    rw [Finset.ext_iff]
    simp [roots, outN]
  have hmem : ∀ e, e ∈ F \ F.filter (Mono L) ↔ e ∈ F ∧ ¬ Mono L e := by
    intro e
    rw [mem_sdiff, mem_filter]
    tauto
  rw [hiff]
  constructor
  · intro h
    have key : ∀ i, ∀ e ∈ uni (𝓑 i), i ∈ e → ∃ j, e = s(i, j) ∧ e ∈ F ∧ ¬ Mono L e ∧
        τ e = if i < j then 1 else 2 := by
      intro i e he hie
      obtain ⟨j, rfl⟩ := Sym2.mem_iff_exists.1 hie
      exact ⟨j, rfl, (h i j).1 he⟩
    refine ⟨⟨fun i e he hie => ?_, fun i j hij e he he' hie hje => ?_⟩, fun e he => ?_⟩
    · obtain ⟨j, _, h1, h2, _⟩ := key i e he hie
      exact ⟨h1, fun hc => h2 (mem_filter.1 hc).2⟩
    · have e1 : e = s(i, j) := (Sym2.mem_and_mem_iff hij).1 ⟨hie, hje⟩
      subst e1
      have h1 := ((h i j).1 he).2.2
      have h2 := ((h j i).1 (Sym2.eq_swap ▸ he')).2.2
      rw [Sym2.eq_swap, h1] at h2
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · rw [ite_eq_left hlt, ite_eq_right (not_lt_of_gt hlt)] at h2
        exact absurd h2 (by decide)
      · rw [ite_eq_right (not_lt_of_gt hlt), ite_eq_left hlt] at h2
        exact absurd h2 (by decide)
    · obtain ⟨heF, hm⟩ := (hmem e).1 he
      have hd := hF e heF
      induction e using Sym2.ind with
      | _ x y =>
        rw [Sym2.mk_isDiag_iff] at hd
        obtain ⟨a, b, hab, he'⟩ : ∃ a b : Fin n, a < b ∧ s(x, y) = s(a, b) := by
          rcases lt_or_gt_of_ne hd with h | h
          · exact ⟨x, y, h, rfl⟩
          · exact ⟨y, x, h, Sym2.eq_swap⟩
        rw [he'] at heF hm ⊢
        have h1 := h a b
        have h2 := h b a
        rw [Sym2.eq_swap (a := b)] at h2
        rw [ite_eq_left hab] at h1
        rw [ite_eq_right (not_lt_of_gt hab)] at h2
        have hr : s(a, b) ∈ rootEdges 𝓑 ↔ s(a, b) ∈ uni (𝓑 a) ∨ s(a, b) ∈ uni (𝓑 b) := by
          rw [mem_rootEdges]
          constructor
          · rintro ⟨i, hi, hie⟩
            rcases Sym2.mem_iff.1 hie with rfl | rfl
            exacts [Or.inl hi, Or.inr hi]
          · rintro (hi | hi)
            exacts [⟨a, hi, Sym2.mem_mk_left _ _⟩, ⟨b, hi, Sym2.mem_mk_right _ _⟩]
        have hinf : (s(a, b) : Sym2 (Fin n)).inf = a := by
          simp [inf_eq_left.2 hab.le]
        rw [tagOf, hinf]
        simp only [hr, h1, h2, heF, hm, not_false_eq_true, true_and]
        have : ∀ t : Fin 3, t = if t = 1 ∨ t = 2 then (if t = 1 then 1 else 2) else 0 := by decide
        exact this _
  · rintro ⟨⟨hrm, hru⟩, htag⟩ i j
    constructor
    · intro he
      have hij : i ≠ j := fun h => hnd i _ he (by rw [Sym2.mk_isDiag_iff, h])
      obtain ⟨heF, hS⟩ := hrm i _ he (Sym2.mem_mk_left _ _)
      have hm : ¬ Mono L s(i, j) := fun h => hS (mem_filter.2 ⟨heF, h⟩)
      refine ⟨heF, hm, ?_⟩
      rw [htag _ ((hmem _).2 ⟨heF, hm⟩), tagOf,
        ite_eq_left (mem_rootEdges.2 ⟨i, he, Sym2.mem_mk_left _ _⟩)]
      rcases lt_or_gt_of_ne hij with h | h
      · have hinf : (s(i, j) : Sym2 (Fin n)).inf = i := by simp [inf_eq_left.2 h.le]
        rw [hinf, ite_eq_left he, ite_eq_left h]
      · have hinf : (s(i, j) : Sym2 (Fin n)).inf = j := by simp [inf_eq_right.2 h.le]
        rw [hinf, ite_eq_right, ite_eq_right (not_lt_of_gt h)]
        exact fun hc => hru i j hij _ he hc (Sym2.mem_mk_left _ _) (Sym2.mem_mk_right _ _)
    · rintro ⟨heF, hm, ht⟩
      have hij : i ≠ j := fun h => hF _ heF (by rw [Sym2.mk_isDiag_iff, h])
      rw [htag _ ((hmem _).2 ⟨heF, hm⟩), tagOf] at ht
      by_cases hr : s(i, j) ∈ rootEdges 𝓑
      swap
      · rw [ite_eq_right hr] at ht
        split at ht <;> exact absurd ht (by decide)
      rw [ite_eq_left hr] at ht
      rcases lt_or_gt_of_ne hij with h | h
      · have hinf : (s(i, j) : Sym2 (Fin n)).inf = i := by simp [inf_eq_left.2 h.le]
        rw [hinf, ite_eq_left h] at ht
        by_contra hc
        rw [ite_eq_right hc] at ht
        exact absurd ht (by decide)
      · have hinf : (s(i, j) : Sym2 (Fin n)).inf = j := by simp [inf_eq_right.2 h.le]
        rw [hinf, ite_eq_right (not_lt_of_gt h)] at ht
        have hj : s(i, j) ∉ uni (𝓑 j) := fun hc => by
          rw [ite_eq_left hc] at ht
          exact absurd ht (by decide)
        obtain ⟨k, hk, hke⟩ := mem_rootEdges.1 hr
        rcases Sym2.mem_iff.1 hke with rfl | rfl
        exacts [hk, absurd hk hj]

lemma expect_tags (G : Finset (Sym2 (Fin n))) (t : Sym2 (Fin n) → Fin 3) :
    𝔼 τ : Sym2 (Fin n) → Fin 3, (if ∀ e ∈ G, τ e = t e then (1 : ℝ) else 0)
      = (1 / 3) ^ G.card := by
  have h : ∀ τ : Sym2 (Fin n) → Fin 3, (if ∀ e ∈ G, τ e = t e then (1 : ℝ) else 0)
      = ∏ e, if e ∈ G then (if τ e = t e then 1 else 0) else 1 := by
    intro τ
    rw [prod_ite_mem, univ_inter]
    split
    · next h => exact (prod_eq_one fun e he => ite_eq_left (h e he)).symm
    · next h =>
      push Not at h
      obtain ⟨e, he, hne⟩ := h
      exact (prod_eq_zero he (ite_eq_right hne)).symm
  simp only [h]
  rw [expect_pi_prod (fun e a => if e ∈ G then (if a = t e then (1 : ℝ) else 0) else 1)]
  have h2 : ∀ e, 𝔼 a : Fin 3, (if e ∈ G then (if a = t e then (1 : ℝ) else 0) else 1)
      = if e ∈ G then 1 / 3 else 1 := by
    intro e
    split
    · rw [Fintype.expect_eq_sum_div_card, sum_ite_eq' univ (t e), ite_eq_left (mem_univ _),
        Fintype.card_fin]
      norm_num
    · rw [Fintype.expect_const]
  simp only [h2]
  rw [prod_ite_mem, univ_inter, prod_const]

/-- Averaging a function of the monochromatic set. -/
lemma expect_filter_mono (F : Finset (Sym2 (Fin n))) (g : Finset (Sym2 (Fin n)) → ℝ) :
    𝔼 L : Fin n → Fin q, g (F.filter (Mono L)) = ∑ S ∈ F.powerset, prS q F S * g S := by
  have h : ∀ L : Fin n → Fin q, g (F.filter (Mono L))
      = ∑ S ∈ F.powerset, (if (∀ e ∈ F, Mono L e ↔ e ∈ S) then (1 : ℝ) else 0) * g S := by
    intro L
    rw [sum_eq_single (F.filter (Mono L))]
    · rw [ite_eq_left, one_mul]
      intro e he
      simp [he]
    · intro S hS hne
      rw [ite_eq_right, zero_mul]
      intro h
      refine hne (Finset.ext fun e => ?_)
      rw [mem_filter]
      exact ⟨fun he => ⟨mem_powerset.1 hS he, (h e (mem_powerset.1 hS he)).2 he⟩,
        fun ⟨he, hm⟩ => (h e he).1 hm⟩
    · exact fun h => absurd (mem_powerset.2 (filter_subset _ _)) h
  simp only [h]
  rw [expect_sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [prS, expect_mul]

/-- **The signed expansion.** -/
theorem signed_expansion (T : ℕ) {F : Finset (Sym2 (Fin n))} (hF : ∀ e ∈ F, ¬ e.IsDiag) :
    𝔼 X : Sym2 (Fin n) → Bool, 𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
      (∏ e ∈ F, baseSign X L τ e) *
        ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
      = ∑ κ ∈ valids T F, wt q F κ := by
  classical
  set D := Fintype.piFinset (fun i : Fin n => colls T i) with hD
  have hDm : ∀ 𝓑 ∈ D, ∀ i, IsColl T i (𝓑 i) := fun 𝓑 h i =>
    mem_colls.1 (Fintype.mem_piFinset.1 h i)
  set c : (Fin n → Finset (Finset (Sym2 (Fin n)))) → ℝ := fun 𝓑 => ∏ i, coefC q (𝓑 i) with hc
  set V : (Fin n → Finset (Finset (Sym2 (Fin n)))) → Finset (Sym2 (Fin n)) → Prop :=
    fun 𝓑 S => Good F S 𝓑 ∧ ∀ e, Even (parity F (S, 𝓑) e) with hV
  have hstep : ∀ (L : Fin n → Fin q) (τ : Sym2 (Fin n) → Fin 3),
      𝔼 X : Sym2 (Fin n) → Bool, (∏ e ∈ F, baseSign X L τ e) *
          ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
        = ∑ 𝓑 ∈ D, if V 𝓑 (F.filter (Mono L)) then
            (-1) ^ (F.filter (Mono L)).card * c 𝓑 *
              (if ∀ e ∈ F \ F.filter (Mono L), τ e = tagOf 𝓑 e then 1 else 0) else 0 := by
    intro L τ
    have h1 : ∀ X : Sym2 (Fin n) → Bool,
        ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
          = ∑ 𝓑 ∈ D, if (∀ i, roots i (𝓑 i) = outN F L τ i) then
              c 𝓑 * ∏ i, mono (rest i (𝓑 i)) X else 0 := by
      intro X
      simp only [expect_rho_mono]
      rw [prod_univ_sum]
      refine sum_congr rfl fun 𝓑 _ => ?_
      split
      · next h =>
        rw [hc]
        dsimp only
        rw [← prod_mul_distrib]
        exact prod_congr rfl fun i _ => ite_eq_left (h i)
      · next h =>
        obtain ⟨i, hi⟩ := not_forall.1 h
        exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
    simp only [h1, mul_sum]
    rw [expect_sum_comm]
    refine sum_congr rfl fun 𝓑 h𝓑 => ?_
    have hcoll := hDm 𝓑 h𝓑
    have hiff := roots_eq_outN_iff hF hcoll L τ
    by_cases hr : ∀ i, roots i (𝓑 i) = outN F L τ i
    swap
    · simp only [ite_eq_right hr, mul_zero, expect_const_zero]
      split
      · next hv =>
        rw [ite_eq_right (fun h => hr (hiff.2 ⟨hv.1, h⟩)), mul_zero]
      · rfl
    obtain ⟨hgood, htag⟩ := hiff.1 hr
    simp only [ite_eq_left hr, ite_eq_left htag, mul_one]
    set S := F.filter (Mono L) with hS
    have hbg : F.filter (fun e => ¬ Mono L e ∧ τ e = 0) = bg F S 𝓑 := by
      ext e
      rw [mem_filter, bg, mem_sdiff, mem_sdiff]
      have hSe : e ∈ S ↔ e ∈ F ∧ Mono L e := by rw [hS, mem_filter]
      have key : e ∈ F → ¬ Mono L e → (τ e = 0 ↔ e ∉ rootEdges 𝓑) := by
        intro he hm
        rw [htag e (mem_sdiff.2 ⟨he, fun h => hm (hSe.1 h).2⟩), tagOf]
        by_cases hre : e ∈ rootEdges 𝓑
        · rw [ite_eq_left hre]
          split <;> exact iff_of_false (by decide) (not_not.2 hre)
        · rw [ite_eq_right hre]
          exact iff_of_true rfl hre
      constructor
      · rintro ⟨he, hm, h0⟩
        exact ⟨⟨he, fun h => hm (hSe.1 h).2⟩, (key he hm).1 h0⟩
      · rintro ⟨⟨he, hns⟩, hre⟩
        have hm : ¬ Mono L e := fun h => hns (hSe.2 ⟨he, h⟩)
        exact ⟨he, hm, (key he hm).2 hre⟩
    have h2 : ∀ X : Sym2 (Fin n) → Bool, (∏ e ∈ F, baseSign X L τ e) *
          (c 𝓑 * ∏ i, mono (rest i (𝓑 i)) X)
        = (-1) ^ S.card * c 𝓑 * ∏ e, sgn (X e) ^ parity F (S, 𝓑) e := by
      intro X
      have h3 : ∏ e ∈ F, baseSign X L τ e
          = (-1) ^ S.card * ∏ e, sgn (X e) ^ (if e ∈ bg F S 𝓑 then 1 else 0) := by
        unfold baseSign
        rw [prod_ite, prod_const, ← hS, prod_ite, prod_const_one, mul_one, filter_filter, hbg]
        congr 1
        simp only [pow_ite, pow_one, pow_zero]
        rw [prod_ite_mem, univ_inter]
      rw [h3, prod_rest_eq hcoll]
      simp only [parity, pow_add, prod_mul_distrib]
      ring
    simp only [h2]
    rw [← mul_expect, expect_signs]
    by_cases hev : ∀ e, Even (parity F (S, 𝓑) e)
    · rw [ite_eq_left hev, mul_one, ite_eq_left (show V 𝓑 S from ⟨hgood, hev⟩)]
    · rw [ite_eq_right hev, mul_zero, ite_eq_right (show ¬ V 𝓑 S from fun h => hev h.2)]
  have h4 : ∀ L : Fin n → Fin q,
      𝔼 τ : Sym2 (Fin n) → Fin 3, 𝔼 X : Sym2 (Fin n) → Bool, (∏ e ∈ F, baseSign X L τ e) *
          ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
        = ∑ 𝓑 ∈ D, if V 𝓑 (F.filter (Mono L)) then
            (-1) ^ (F.filter (Mono L)).card * c 𝓑 *
              (1 / 3) ^ (F \ F.filter (Mono L)).card else 0 := by
    intro L
    simp only [hstep]
    rw [expect_sum_comm]
    refine sum_congr rfl fun 𝓑 _ => ?_
    split
    · rw [← mul_expect, expect_tags]
    · rw [expect_const_zero]
  have h5 : 𝔼 X : Sym2 (Fin n) → Bool, 𝔼 L : Fin n → Fin q, 𝔼 τ : Sym2 (Fin n) → Fin 3,
      (∏ e ∈ F, baseSign X L τ e) *
        ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
      = ∑ S ∈ F.powerset, ∑ 𝓑 ∈ D, if V 𝓑 S then wt q F (S, 𝓑) else 0 := by
    rw [expect_comm]
    have : ∀ L : Fin n → Fin q,
        𝔼 X : Sym2 (Fin n) → Bool, 𝔼 τ : Sym2 (Fin n) → Fin 3, (∏ e ∈ F, baseSign X L τ e) *
          ∏ i, 𝔼 z : Fin n → Bool, rho q T i X z * mono (outN F L τ i) z
        = ∑ 𝓑 ∈ D, if V 𝓑 (F.filter (Mono L)) then
            (-1) ^ (F.filter (Mono L)).card * c 𝓑 *
              (1 / 3) ^ (F \ F.filter (Mono L)).card else 0 := by
      intro L
      rw [expect_comm]
      exact h4 L
    simp only [this]
    rw [expect_filter_mono F (fun S => ∑ 𝓑 ∈ D, if V 𝓑 S then
      (-1) ^ S.card * c 𝓑 * (1 / 3) ^ (F \ S).card else 0)]
    refine sum_congr rfl fun S _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun 𝓑 _ => ?_
    split
    · have : c 𝓑 = ∏ p ∈ occ 𝓑, coefB q p.2 := (occ_prod 𝓑 (fun _ B => coefB q B)).symm
      rw [wt, this]
      ring
    · rw [mul_zero]
  rw [h5, ← sum_product', ← sum_filter]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext ⟨S, 𝓑⟩
  rw [mem_filter, mem_product, mem_powerset, mem_valids]
  constructor
  · rintro ⟨⟨hS, h𝓑⟩, hg, hev⟩
    exact ⟨hS, hDm 𝓑 h𝓑, hg.1, hg.2, hev⟩
  · intro h
    exact ⟨⟨h.S_sub, Fintype.mem_piFinset.2 fun i => mem_colls.2 (h.coll i)⟩,
      ⟨h.root_mem, h.root_uniq⟩, h.even⟩

end KVWXColorability
