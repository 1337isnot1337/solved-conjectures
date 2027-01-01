import Conjectures.CommonDecompositions.Stars
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# The two values and the lower bounds (Sections 2 and 5)

`T n` and `Q n` are the two maxima. `StrictCan F r` is a common decomposition of `F` into `r`
nonempty pieces. A spanning star forces stars, a second graph of maximum degree two forces
pieces with one or two edges, and isolated edges force single edges.
-/

namespace CommonDecompositions

open Finset

/-- The pair maximum of the theorem. -/
def T (n : ℕ) : ℕ := (2 * n - 1) / 3

/-- The family maximum of the theorem. -/
noncomputable def Q (n : ℕ) : ℕ := ⌊(3 * n - 1 - Real.sqrt (n - 1)) / 4⌋₊

lemma sqrt_pred_le {n : ℕ} (hn : 1 ≤ n) : Real.sqrt (n - 1) ≤ n := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

lemma Q_spec {n : ℕ} (hn : 1 ≤ n) :
    4 * (Q n : ℝ) ≤ 3 * n - 1 - Real.sqrt (n - 1) ∧
      3 * (n : ℝ) - 1 - Real.sqrt (n - 1) < 4 * Q n + 4 := by
  have h : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ (3 * n - 1 - Real.sqrt (n - 1)) / 4 := by
    have := sqrt_pred_le hn
    linarith
  have h1 := Nat.floor_le h0
  have h2 := Nat.lt_floor_add_one ((3 * n - 1 - Real.sqrt (n - 1)) / 4)
  change (Q n : ℝ) ≤ _ at h1
  change _ < (Q n : ℝ) + 1 at h2
  constructor <;> linarith

lemma four_Q_le {n : ℕ} (hn : 1 ≤ n) : 4 * Q n + 1 ≤ 3 * n := by
  have h := (Q_spec hn).1
  have h0 := Real.sqrt_nonneg ((n : ℝ) - 1)
  have : (4 * Q n + 1 : ℝ) ≤ 3 * n := by linarith
  exact_mod_cast this

/-- The capacity inequality for `h = 3n - 4Q`. -/
lemma capacity {n : ℕ} (hn : 1 ≤ n) :
    ((n : ℝ) - 1) ≤ (3 * n - 4 * Q n - 1) ^ 2 := by
  have h := (Q_spec hn).1
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : Real.sqrt (n - 1) ≤ 3 * n - 4 * Q n - 1 := by linarith
  have h3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
  rwa [Real.sq_sqrt (by linarith)] at h3

/-- `Q n` is at least `0.74 n` for large `n`. -/
lemma Q_large {n : ℕ} (hn : 10 ^ 6 ≤ n) : 74 * n ≤ 100 * Q n := by
  have h1 : (10 ^ 6 : ℝ) ≤ n := by exact_mod_cast hn
  have h := (Q_spec (n := n) (by omega)).2
  have h2 : Real.sqrt (n - 1) ≤ n / 1000 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have : (74 * n : ℝ) ≤ 100 * Q n := by nlinarith
  exact_mod_cast this

variable {V : Type*} [DecidableEq V]

set_option linter.unusedSectionVars false

/-- One list of `r` nonempty pieces serves every member of `F`. -/
def StrictCan (F : Set (Finset (Sym2 V))) (r : ℕ) : Prop :=
  ∃ H : Fin r → Finset (Sym2 V), (∀ i, (H i).Nonempty) ∧ ∀ G ∈ F,
    ∃ P : Fin r → Finset (Sym2 V), Splits G P ∧ ∀ i, Iso (H i) (P i)

lemma StrictCan.can {F : Set (Finset (Sym2 V))} {r : ℕ} (h : StrictCan F r) : Can F r :=
  let ⟨H, _, hH⟩ := h
  ⟨H, hH⟩

/-- Empty pieces can be omitted. -/
lemma Can.strict {F : Set (Finset (Sym2 V))} {r : ℕ} (h : Can F r) :
    ∃ r' ≤ r, StrictCan F r' := by
  obtain ⟨H, hH⟩ := h
  set s := univ.filter fun i => (H i).Nonempty with hs
  let e := s.equivFin
  refine ⟨s.card, (card_le_univ _).trans (by simp), fun j => H (e.symm j).1,
    fun j => (mem_filter.1 (e.symm j).2).2, fun G hG => ?_⟩
  obtain ⟨P, ⟨hd, hc⟩, hiso⟩ := hH G hG
  refine ⟨fun j => P (e.symm j).1, ⟨?_, fun x => ?_⟩, fun j => hiso _⟩
  · exact hd.comp_of_injective (Subtype.val_injective.comp e.symm.injective)
  · rw [hc]
    constructor
    · rintro ⟨i, hi⟩
      have hne : (H i).Nonempty := by
        rw [← card_pos, (hiso i).card_eq, card_pos]
        exact ⟨x, hi⟩
      exact ⟨e ⟨i, mem_filter.2 ⟨mem_univ _, hne⟩⟩, by simpa using hi⟩
    · rintro ⟨j, hj⟩
      exact ⟨_, hj⟩

lemma Splits.card_eq {ι : Type*} [Fintype ι] {G : Finset (Sym2 V)} {P : ι → Finset (Sym2 V)}
    (h : Splits G P) : G.card = ∑ i, (P i).card := by
  have : G = univ.biUnion P := by
    ext e
    simp [h.2]
  rw [this, card_biUnion fun i _ j _ hij => h.1 hij]

lemma Splits.subset {ι : Type*} {G : Finset (Sym2 V)} {P : ι → Finset (Sym2 V)}
    (h : Splits G P) (i : ι) : P i ⊆ G := fun e he => (h.2 e).2 ⟨i, he⟩

lemma exists_center_of_iso {P Q : Finset (Sym2 V)} (h : Iso P Q) {v : V} (hv : ∀ e ∈ P, v ∈ e) :
    ∃ w, ∀ e ∈ Q, w ∈ e := by
  obtain ⟨σ, rfl⟩ := h
  refine ⟨σ v, fun e he => ?_⟩
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  exact Sym2.mem_map.2 ⟨v, hv e' he', rfl⟩

/-- Section 2: a common decomposition of a star and `G` into `r` pieces gives a vertex cover of
`G` with at most `r` vertices. -/
lemma cover_of_star {F : Set (Finset (Sym2 V))} {r : ℕ} (h : Can F r)
    {S G : Finset (Sym2 V)} (hS : S ∈ F) (hG : G ∈ F) {v : V} (hv : ∀ e ∈ S, v ∈ e) :
    ∃ C : Finset V, C.card ≤ r ∧ ∀ e ∈ G, ∃ w ∈ C, w ∈ e := by
  obtain ⟨H, hH⟩ := h
  obtain ⟨P, hP, hPi⟩ := hH S hS
  obtain ⟨Q, hQ, hQi⟩ := hH G hG
  have : ∀ i, ∃ w, ∀ e ∈ Q i, w ∈ e := fun i =>
    exists_center_of_iso ((hPi i).symm.trans (hQi i)) fun e he => hv e (hP.subset i he)
  choose w hw using this
  refine ⟨univ.image w, card_image_le.trans (by simp), fun e he => ?_⟩
  obtain ⟨i, hi⟩ := (hQ.2 e).1 he
  exact ⟨w i, mem_image_of_mem _ (mem_univ _), hw i e hi⟩

/-- Sections 2 and 5: a spanning star, a graph of maximum degree two and a graph made of `k`
isolated edges plus an odd number of further edges need `r` pieces with `|G| + k + 1 ≤ 2r`. -/
lemma lower_triple {F : Set (Finset (Sym2 V))} {r : ℕ} (h : StrictCan F r)
    {S D I R : Finset (Sym2 V)} (hS : S ∈ F) (hD : D ∈ F) (hG : I ∪ R ∈ F)
    {v : V} (hv : ∀ e ∈ S, v ∈ e) (hD2 : ∀ w, deg D w ≤ 2)
    (hI : IsMatching I) (hIR : VDisj I R) (hR : Odd R.card) :
    (I ∪ R).card + I.card + 1 ≤ 2 * r := by
  obtain ⟨H, hne, hH⟩ := h
  obtain ⟨P, hP, hPi⟩ := hH S hS
  obtain ⟨P', hP', hPi'⟩ := hH D hD
  obtain ⟨Q, hQ, hQi⟩ := hH _ hG
  have hstarQ : ∀ i, ∃ w, ∀ e ∈ Q i, w ∈ e := fun i =>
    exists_center_of_iso ((hPi i).symm.trans (hQi i)) fun e he => hv e (hP.subset i he)
  have h2 : ∀ i, (Q i).card ≤ 2 := by
    intro i
    obtain ⟨w, hw⟩ := exists_center_of_iso (hPi i).symm fun e he => hv e (hP.subset i he)
    obtain ⟨w', hw'⟩ := exists_center_of_iso (hPi' i) hw
    rw [← (hQi i).card_eq, (hPi' i).card_eq]
    refine le_trans (card_le_card fun e he => ?_) (hD2 w')
    exact mem_filter.2 ⟨hP'.subset i he, hw' e he⟩
  have h1 : ∀ i, 1 ≤ (Q i).card := fun i => by
    rw [← (hQi i).card_eq]; exact card_pos.2 (hne i)
  have hmix : ∀ i, ∀ e ∈ Q i, e ∈ I → (Q i).card = 1 := by
    intro i e he heI
    refine le_antisymm (card_le_one.2 fun a ha b hb => ?_) (h1 i)
    have : ∀ f ∈ Q i, f = e := by
      intro f hf
      obtain ⟨w, hw⟩ := hstarQ i
      rcases mem_union.1 (hQ.subset i hf) with hfI | hfR
      · exact hI.2 f hfI e heI w (hw f hf) (hw e he)
      · exact absurd (hw f hf) (hIR e heI f hfR w (hw e he))
    rw [this a ha, this b hb]
  set one := univ.filter fun i => (Q i).card = 1 with hone
  have hsum : (I ∪ R).card + one.card = 2 * r := by
    have : ∀ i, (Q i).card + (if (Q i).card = 1 then 1 else 0) = 2 := by
      intro i
      have := h1 i
      have := h2 i
      split <;> omega
    have := Fintype.sum_congr _ _ this
    rw [sum_add_distrib, ← hQ.card_eq, ← card_filter] at this
    simpa [mul_comm] using this
  have hcount : I.card + 1 ≤ one.card := by
    set oneI := one.filter fun i => ∃ e ∈ Q i, e ∈ I with hoI
    have hIle : I.card ≤ oneI.card := by
      have : ∀ e ∈ I, ∃ i, e ∈ Q i := fun e he => (hQ.2 e).1 (mem_union_left _ he)
      have hsub : I ⊆ oneI.biUnion Q := by
        intro e he
        obtain ⟨i, hi⟩ := this e he
        refine mem_biUnion.2 ⟨i, ?_, hi⟩
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, hmix i e hi he⟩, e, hi, he⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      rw [card_eq_sum_ones oneI]
      exact sum_le_sum fun i hi => (mem_filter.1 (mem_filter.1 hi).1).2.le
    have hlt : oneI ≠ one := by
      intro heq
      set J := univ.filter fun i => ∃ e ∈ Q i, e ∈ R with hJ
      have hJ2 : ∀ i ∈ J, (Q i).card = 2 := by
        intro i hi
        obtain ⟨e, he, heR⟩ := (mem_filter.1 hi).2
        have hne1 : (Q i).card ≠ 1 := by
          intro hc
          have : i ∈ oneI := by
            rw [heq]; exact mem_filter.2 ⟨mem_univ _, hc⟩
          obtain ⟨f, hf, hfI⟩ := (mem_filter.1 this).2
          obtain ⟨a, ha⟩ := card_eq_one.1 hc
          rw [ha, mem_singleton] at he hf
          rw [he] at heR
          rw [hf] at hfI
          clear ha
          induction a with
          | _ x y => exact hIR _ hfI _ heR x (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
        have := h1 i
        have := h2 i
        omega
      have hRJ : R = J.biUnion Q := by
        ext e
        rw [mem_biUnion]
        constructor
        · intro he
          obtain ⟨i, hi⟩ := (hQ.2 e).1 (mem_union_right _ he)
          exact ⟨i, mem_filter.2 ⟨mem_univ _, e, hi, he⟩, hi⟩
        · rintro ⟨i, hi, hei⟩
          rcases mem_union.1 (hQ.subset i hei) with h | h
          · have := hJ2 i hi
            have := hmix i e hei h
            omega
          · exact h
      rw [hRJ, card_biUnion fun i _ j _ hij => hQ.1 hij, sum_congr rfl hJ2, sum_const,
        smul_eq_mul] at hR
      exact (Nat.not_even_iff_odd.2 hR) ⟨J.card, by omega⟩
    exact Nat.succ_le_of_lt (hIle.trans_lt
      (card_lt_card (lt_of_le_of_ne (filter_subset _ _) hlt)))
  omega

/-! ### The graphs -/

/-- An edge set on the natural numbers, viewed on `Fin n`. -/
def lift (n : ℕ) (S : Finset (Sym2 ℕ)) : Finset (Sym2 (Fin n)) :=
  univ.filter fun e => e.map Fin.val ∈ S

lemma lift_image {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : ∀ e ∈ S, ∀ v ∈ e, v < n) :
    (lift n S).image (Sym2.map Fin.val) = S := by
  ext e
  constructor
  · intro he
    obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    exact (mem_filter.1 hx).2
  · intro he
    induction e with
    | _ a b =>
      refine mem_image.2 ⟨s(⟨a, hS _ he a (Sym2.mem_mk_left _ _)⟩,
        ⟨b, hS _ he b (Sym2.mem_mk_right _ _)⟩), ?_, by simp⟩
      exact mem_filter.2 ⟨mem_univ _, by simpa using he⟩

lemma card_lift {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : ∀ e ∈ S, ∀ v ∈ e, v < n) :
    (lift n S).card = S.card := by
  conv_rhs => rw [← lift_image hS]
  exact (card_image_of_injective _ (Sym2.map.injective Fin.val_injective)).symm

lemma loopless_lift {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : Loopless S) : Loopless (lift n S) := by
  intro e he h
  exact hS _ (mem_filter.1 he).2 (h.map)

lemma mem_lift {n : ℕ} {S : Finset (Sym2 ℕ)} {a b : Fin n} :
    s(a, b) ∈ lift n S ↔ s((a : ℕ), (b : ℕ)) ∈ S := by
  simp [lift]

/-- The star with `n - 1` edges. -/
def starN (n : ℕ) : Finset (Sym2 ℕ) := (Ico 1 n).image fun v => s(0, v)

lemma starN_spec (n : ℕ) : (starN n).card = n - 1 ∧ Loopless (starN n) ∧
    (∀ e ∈ starN n, ∀ v ∈ e, v < n) ∧ ∀ e ∈ starN n, 0 ∈ e := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [starN, card_image_star, Nat.card_Ico]
  all_goals
    intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hv
  · rw [Sym2.mk_isDiag_iff]; omega
  · intro w hw
    rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega
  · exact Sym2.mem_mk_left _ _

/-- A cycle on the vertices `0, …, n - 2`. -/
def cycleN (n : ℕ) : Finset (Sym2 ℕ) :=
  (range (n - 1)).image fun v => if v + 2 = n then s(0, v) else s(v, v + 1)

lemma cycleN_spec {n : ℕ} (hn : 4 ≤ n) : (cycleN n).card = n - 1 ∧ Loopless (cycleN n) ∧
    (∀ e ∈ cycleN n, ∀ v ∈ e, v < n) ∧ ∀ v, deg (cycleN n) v ≤ 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cycleN, card_image_of_injOn, card_range]
    intro a ha b hb h
    rw [coe_range, Set.mem_Iio] at ha hb
    simp only at h
    split at h <;> split at h <;> rw [Sym2.eq_iff] at h <;> omega
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    split <;> rw [Sym2.mk_isDiag_iff] <;> omega
  · intro e he w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_range] at hv
    split at hw <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega
  · intro w
    have key : ∀ a b : ℕ, (cycleN n).filter (w ∈ ·) ⊆
        {if a + 2 = n then s(0, a) else s(a, a + 1),
          if b + 2 = n then s(0, b) else s(b, b + 1)} →
        deg (cycleN n) w ≤ 2 := fun a b h => (card_le_card h).trans card_le_two
    refine key w (if w = 0 then n - 2 else w - 1) fun e he => ?_
    rw [mem_filter] at he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he.1
    rw [mem_range] at hv
    have hw := he.2
    rw [mem_insert, mem_singleton]
    by_cases hv2 : v + 2 = n
    · rw [ite_eq_left hv2] at hw ⊢
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · right
        have : n - 2 = v := by omega
        rw [ite_eq_left rfl, this, ite_eq_left hv2]
      · left
        rw [ite_eq_left hv2]
    · rw [ite_eq_right hv2] at hw ⊢
      rcases Sym2.mem_iff.1 hw with rfl | rfl
      · left
        rw [ite_eq_right hv2]
      · right
        rw [ite_eq_right (Nat.succ_ne_zero v), Nat.add_sub_cancel, ite_eq_right hv2]

/-- Disjoint triangles, followed by a path with two edges, an isolated vertex or an edge. -/
def triN (n : ℕ) : Finset (Sym2 ℕ) :=
  (Ico 1 n).image fun v => if v % 3 = 0 then s(v - 3, v - 1) else s(v - 1, v)

lemma triN_spec (n : ℕ) : (triN n).card = n - 1 ∧ Loopless (triN n) ∧
    ∀ e ∈ triN n, ∀ v ∈ e, v < n := by
  refine ⟨?_, ?_, ?_⟩
  · rw [triN, card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb h
    rw [coe_Ico, Set.mem_Ico] at ha hb
    simp only at h
    split at h <;> split at h <;> rw [Sym2.eq_iff] at h <;> omega
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hv
    split <;> rw [Sym2.mk_isDiag_iff] <;> omega
  · intro e he w hw
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hv
    split at hw <;> rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega

/-- The vertex cover number of the triangle graph is at least `T n`. -/
lemma cover_triN {n : ℕ} (C : Finset (Fin n))
    (hC : ∀ e ∈ lift n (triN n), ∃ w ∈ C, w ∈ e) : T n ≤ C.card := by
  set D : Finset ℕ := C.image Fin.val with hD
  have hcov : ∀ v, 1 ≤ v → v < n → ∀ a b : ℕ,
      (if v % 3 = 0 then s(v - 3, v - 1) else s(v - 1, v)) = s(a, b) → a < n → b < n →
      a ∈ D ∨ b ∈ D := by
    intro v hv1 hv2 a b hab ha hb
    have : s((⟨a, ha⟩ : Fin n), ⟨b, hb⟩) ∈ lift n (triN n) := by
      rw [mem_lift]
      exact mem_image.2 ⟨v, mem_Ico.2 ⟨hv1, hv2⟩, hab⟩
    obtain ⟨w, hw, hwe⟩ := hC _ this
    rcases Sym2.mem_iff.1 hwe with rfl | rfl
    exacts [Or.inl (mem_image_of_mem _ hw), Or.inr (mem_image_of_mem _ hw)]
  set B : ℕ → Finset ℕ := fun i => D ∩ Ico (3 * i) (3 * i + 3) with hB
  have hfull : ∀ i < (n - 1) / 3, 2 ≤ (B i).card := by
    intro i hi
    have h1 := hcov (3 * i + 1) (by omega) (by omega) (3 * i) (3 * i + 1)
      (by rw [ite_eq_right (by omega)]; congr 1) (by omega) (by omega)
    have h2 := hcov (3 * i + 2) (by omega) (by omega) (3 * i + 1) (3 * i + 2)
      (by rw [ite_eq_right (by omega)]; congr 1) (by omega) (by omega)
    have h3 := hcov (3 * i + 3) (by omega) (by omega) (3 * i) (3 * i + 2)
      (by
        rw [ite_eq_left (by omega), show 3 * i + 3 - 3 = 3 * i by omega,
          show 3 * i + 3 - 1 = 3 * i + 2 by omega]) (by omega) (by omega)
    have two : ∀ x y, x ∈ D → y ∈ D → x ≠ y → 3 * i ≤ x → x < 3 * i + 3 → 3 * i ≤ y →
        y < 3 * i + 3 → 2 ≤ (B i).card := by
      intro x y hx hy hxy hx1 hx2 hy1 hy2
      refine one_lt_card.2 ⟨x, ?_, y, ?_, hxy⟩
      · exact mem_inter.2 ⟨hx, mem_Ico.2 ⟨hx1, hx2⟩⟩
      · exact mem_inter.2 ⟨hy, mem_Ico.2 ⟨hy1, hy2⟩⟩
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2 <;>
        exact two _ _ h1 h2 (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases h3 with h3 | h3 <;>
        exact two _ _ h1 h3 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlast : n % 3 ≠ 1 → 1 ≤ n → 1 ≤ (B ((n - 1) / 3)).card := by
    intro h3 hn
    set i := (n - 1) / 3 with hi
    have h1 := hcov (3 * i + 1) (by omega) (by omega) (3 * i) (3 * i + 1)
      (by rw [ite_eq_right (by omega)]; congr 1) (by omega) (by omega)
    refine card_pos.2 ?_
    rcases h1 with h1 | h1
    · exact ⟨_, mem_inter.2 ⟨h1, mem_Ico.2 ⟨le_rfl, by omega⟩⟩⟩
    · exact ⟨_, mem_inter.2 ⟨h1, mem_Ico.2 ⟨by omega, by omega⟩⟩⟩
  have hsum : ∀ k, ∑ i ∈ range k, (B i).card ≤ D.card := by
    intro k
    rw [← card_biUnion]
    · exact card_le_card (biUnion_subset.2 fun i _ => inter_subset_left)
    · intro i _ j _ hij
      rw [Function.onFun, disjoint_left]
      intro x hx hy
      rw [hB, mem_inter, mem_Ico] at hx hy
      omega
  have hDC : D.card ≤ C.card := card_image_le
  have htwo : 2 * ((n - 1) / 3) ≤ ∑ i ∈ range ((n - 1) / 3), (B i).card := by
    have := card_nsmul_le_sum (range ((n - 1) / 3)) (fun i => (B i).card) 2
      fun i hi => hfull i (mem_range.1 hi)
    simpa [mul_comm] using this
  unfold T
  rcases eq_or_ne (n % 3) 1 with h3 | h3
  · have := hsum ((n - 1) / 3)
    omega
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have h1 := hlast h3 hn
    have := hsum ((n - 1) / 3 + 1)
    rw [sum_range_succ] at this
    omega

/-- `k` isolated edges. -/
def isoN (k : ℕ) : Finset (Sym2 ℕ) := (range k).image fun i => s(2 * i, 2 * i + 1)

lemma isoN_spec (k : ℕ) : (isoN k).card = k ∧ IsMatching (isoN k) ∧
    ∀ e ∈ isoN k, ∀ v ∈ e, v < 2 * k := by
  refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
  · rw [isoN, card_image_of_injective, card_range]
    intro a b h
    rw [Sym2.eq_iff] at h
    omega
  · intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    rw [Sym2.mk_isDiag_iff]
    omega
  · intro e he f hf v hve hvf
    obtain ⟨i, _, rfl⟩ := mem_image.1 he
    obtain ⟨j, _, rfl⟩ := mem_image.1 hf
    have : i = j := by
      rcases Sym2.mem_iff.1 hve with rfl | rfl <;>
        rcases Sym2.mem_iff.1 hvf with h | h <;> omega
    rw [this]
  · intro e he v hv
    obtain ⟨i, hi, rfl⟩ := mem_image.1 he
    rw [mem_range] at hi
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> omega

/-- The third graph of Section 5: `2Q - n` isolated edges and `2n - 2Q - 1` edges elsewhere. -/
lemma exists_odd_graph {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    ∃ I R : Finset (Sym2 (Fin n)), IsMatching I ∧ VDisj I R ∧ Odd R.card ∧ Loopless R ∧
      I.card + n = 2 * Q n ∧ (I ∪ R).card = n - 1 := by
  have hQ1 := four_Q_le (n := n) (by omega)
  have hQ2 := Q_large hn
  set k := 2 * Q n - n with hk
  set h := 3 * n - 4 * Q n with hh
  obtain ⟨hIc, hIm, hIv⟩ := isoN_spec k
  have hIv' : ∀ e ∈ isoN k, ∀ v ∈ e, v < n := fun e he v hv => by
    have := hIv e he v hv
    omega
  set W : Finset (Fin n) := univ.filter fun v => 2 * k ≤ (v : ℕ) with hW
  have hWc : W.card = h := by
    have : W.card = (Ico (2 * k) n).card := by
      refine card_bij (fun v _ => (v : ℕ)) (fun v hv => ?_) (fun a _ b _ h => Fin.ext h)
        (fun b hb => ?_)
      · exact mem_Ico.2 ⟨(mem_filter.1 hv).2, v.2⟩
      · rw [mem_Ico] at hb
        exact ⟨⟨b, hb.2⟩, mem_filter.2 ⟨mem_univ _, hb.1⟩, rfl⟩
    rw [this, Nat.card_Ico]
    omega
  set K := W.offDiag.image fun p => s(p.1, p.2) with hK
  have hKc : K.card = h.choose 2 := by
    rw [hK, ← hWc]
    exact Sym2.card_image_offDiag W
  have hcap : 2 * n - 2 * Q n - 1 ≤ h.choose 2 := by
    have c := capacity (n := n) (by omega)
    have e : ((h : ℕ) : ℝ) = 3 * n - 4 * Q n := by
      rw [hh, Nat.cast_sub (by omega)]; push_cast; ring
    rw [← e] at c
    have h1 : 1 ≤ h := by omega
    have c' : n - 1 ≤ (h - 1) ^ 2 := by
      rw [← Nat.cast_le (α := ℝ)]
      push_cast [Nat.cast_sub h1, Nat.cast_sub (show 1 ≤ n by omega)]
      exact c
    rw [Nat.choose_two_right, Nat.le_div_iff_mul_le two_pos]
    have h2 : h * (h - 1) = (h - 1) ^ 2 + (h - 1) := by
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h1
      rw [hd, Nat.add_sub_cancel_left]
      ring
    omega
  obtain ⟨R, hRK, hRc⟩ := exists_subset_card_eq (hKc.symm ▸ hcap)
  have hRmem : ∀ e ∈ R, ¬ e.IsDiag ∧ ∀ v ∈ e, 2 * k ≤ (v : ℕ) := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 (hRK he)
    rw [mem_offDiag] at hp
    refine ⟨by simpa using hp.2.2, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [(mem_filter.1 hp.1).2, (mem_filter.1 hp.2.1).2]
  have hVD : VDisj (lift n (isoN k)) R := by
    intro e he f hf v hve hvf
    have h1 := (hRmem f hf).2 v hvf
    have h2 := hIv _ (mem_filter.1 he).2 v (Sym2.mem_map.2 ⟨v, hve, rfl⟩)
    omega
  have hImatch : IsMatching (lift n (isoN k)) := by
    refine ⟨loopless_lift hIm.1, fun e he f hf v hve hvf => ?_⟩
    refine Sym2.map.injective Fin.val_injective ?_
    exact hIm.2 _ (mem_filter.1 he).2 _ (mem_filter.1 hf).2 v
      (Sym2.mem_map.2 ⟨v, hve, rfl⟩) (Sym2.mem_map.2 ⟨v, hvf, rfl⟩)
  refine ⟨lift n (isoN k), R, hImatch, hVD, ?_, fun e he => (hRmem e he).1, ?_, ?_⟩
  · rw [hRc]
    exact ⟨n - Q n - 1, by omega⟩
  · rw [card_lift hIv', hIc]
    omega
  · rw [card_union_of_disjoint hVD.disjoint, card_lift hIv', hIc, hRc]
    omega

end CommonDecompositions
