import Conjectures.UnitriangularCliques.OddBound
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tallini's bound is strict for odd orders above three

`results/tallini-partial-ovoids/tallini-strict.md`: a partial ovoid of the symplectic quadrangle
`W(3,q)` has at most `q² - q` points when `q ≥ 5` is odd.
-/

namespace PartialOvoidStrictness

open Finset UnitriangularCliques Module
open scoped Classical

noncomputable section

variable {F : Type*} [Field F] [Fintype F]

/-! ### Three dependent vectors -/

section Plane

variable {V : Type*} [AddCommGroup V] [Module F V]

/-- A nontrivial linear relation between three vectors. -/
def Dep (F : Type*) [Field F] {V : Type*} [AddCommGroup V] [Module F V] (a b c : V) : Prop :=
  ∃ α β γ : F, α • a + β • b + γ • c = 0 ∧ (α ≠ 0 ∨ β ≠ 0 ∨ γ ≠ 0)

omit [Fintype F] in
theorem linearIndependent_of_not_dep {a b c : V} (h : ¬Dep F a b c) :
    LinearIndependent F ![a, b, c] := by
  refine Fintype.linearIndependent_iff.2 fun g hg i => ?_
  by_contra hi
  refine h ⟨g 0, g 1, g 2, by simpa [Fin.sum_univ_three] using hg, ?_⟩
  fin_cases i
  exacts [.inl hi, .inr (.inl hi), .inr (.inr hi)]

omit [Fintype F] in
theorem Dep.swap12 {a b c : V} (h : Dep F a b c) : Dep F b a c := by
  obtain ⟨α, β, γ, e, ne⟩ := h
  exact ⟨β, α, γ, by rw [← e]; abel, by tauto⟩

omit [Fintype F] in
theorem Dep.swap23 {a b c : V} (h : Dep F a b c) : Dep F a c b := by
  obtain ⟨α, β, γ, e, ne⟩ := h
  exact ⟨α, γ, β, by rw [← e]; abel, by tauto⟩

/-- **The nucleus lemma.** Among `q + 2` points of a plane of odd order, pairwise distinct, at most
two lie on no line through two further points. -/
theorem nucleus {ι : Type*} [Fintype ι] (odd : Odd (Fintype.card F))
    (card : Fintype.card ι = Fintype.card F + 2) (P : ι → V) (H : Submodule F V)
    (rank : finrank F H = 3) (mem : ∀ i, P i ∈ H) (a b c : ι) (ab : a ≠ b) (ac : a ≠ c)
    (bc : b ≠ c)
    (free : ∀ i ∈ ({a, b, c} : Finset ι), ∀ j k, i ≠ j → i ≠ k → j ≠ k → ¬Dep F (P i) (P j) (P k)) :
    False := by
  have ha : a ∈ ({a, b, c} : Finset ι) := by simp
  have hb : b ∈ ({a, b, c} : Finset ι) := by simp
  have hc : c ∈ ({a, b, c} : Finset ι) := by simp
  have indep : LinearIndependent F ![P a, P b, P c] :=
    linearIndependent_of_not_dep (free a ha b c ab ac bc)
  have inH : Submodule.span F (Set.range ![P a, P b, P c]) = H := by
    have : FiniteDimensional F H := FiniteDimensional.of_finrank_eq_succ rank
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      exacts [mem a, mem b, mem c]
    · rw [finrank_span_eq_card indep, rank, Fintype.card_fin]
  have coords : ∀ d : ι, ∃ g : Fin 3 → F, P d = g 0 • P a + g 1 • P b + g 2 • P c := by
    intro d
    obtain ⟨g, hg⟩ := (Submodule.mem_span_range_iff_exists_fun F).1 (inH ▸ mem d)
    exact ⟨g, by rw [← hg, Fin.sum_univ_three]; rfl⟩
  choose g hg using coords
  set D : Finset ι := univ \ {a, b, c} with hD
  have memD : ∀ d ∈ D, d ≠ a ∧ d ≠ b ∧ d ≠ c := by
    intro d hd
    simpa [hD, not_or] using (mem_sdiff.1 hd).2
  -- all three coordinates of another point are nonzero
  have nz : ∀ d ∈ D, g d 0 ≠ 0 ∧ g d 1 ≠ 0 ∧ g d 2 ≠ 0 := by
    intro d hd
    obtain ⟨da, db, dc⟩ := memD d hd
    refine ⟨fun h => free b hb c d bc db.symm dc.symm ?_,
      fun h => free a ha c d ac da.symm dc.symm ?_,
      fun h => free a ha b d ab da.symm db.symm ?_⟩
    · exact ⟨g d 1, g d 2, -1, by rw [hg d, h]; module, .inr (.inr (neg_ne_zero.2 one_ne_zero))⟩
    · exact ⟨g d 0, g d 2, -1, by rw [hg d, h]; module, .inr (.inr (neg_ne_zero.2 one_ne_zero))⟩
    · exact ⟨g d 0, g d 1, -1, by rw [hg d, h]; module, .inr (.inr (neg_ne_zero.2 one_ne_zero))⟩
  -- each ratio runs once through the units
  have size : D.card = Fintype.card Fˣ := by
    have three : ({a, b, c} : Finset ι).card = 3 := by
      rw [card_insert_of_notMem (by simp [ab, ac]), card_pair bc]
    rw [hD, card_sdiff_of_subset (subset_univ _), card_univ, card, three, Fintype.card_units]
    have := Fintype.one_lt_card (α := F)
    omega
  have product : ∀ r : ι → F, (∀ d ∈ D, r d ≠ 0) →
      (∀ d ∈ D, ∀ e ∈ D, r d = r e → d = e) → ∏ d ∈ D, r d = -1 := by
    intro r ne inj
    set u : D → Fˣ := fun d => Units.mk0 (r d.1) (ne d.1 d.2)
    have uinj : Function.Injective u := fun d e h =>
      Subtype.ext (inj d.1 d.2 e.1 e.2 (congrArg Units.val h))
    have bij : Function.Bijective u :=
      (Fintype.bijective_iff_injective_and_card u).2 ⟨uinj, by rw [Fintype.card_coe, size]⟩
    have units : ∏ d : D, u d = -1 := by
      rw [← FiniteField.prod_univ_units_id_eq_neg_one (K := F)]
      exact Fintype.prod_bijective u bij _ _ fun _ => rfl
    have := congrArg Units.val units
    rw [Units.coe_prod] at this
    rw [← prod_coe_sort D r]
    simpa [u] using this
  have r01 : ∏ d ∈ D, g d 0 / g d 1 = -1 := by
    refine product _ (fun d hd => div_ne_zero (nz d hd).1 (nz d hd).2.1) fun d hd e he h => ?_
    by_contra de
    refine free c hc d e (memD d hd).2.2.symm (memD e he).2.2.symm de
      ⟨g d 1 * g e 2 - g e 1 * g d 2, g e 1, -g d 1, ?_,
        .inr (.inl (nz e he).2.1)⟩
    rw [div_eq_div_iff (nz d hd).2.1 (nz e he).2.1] at h
    have h' : g e 1 * g d 0 = g d 1 * g e 0 := by linear_combination h
    rw [hg d, hg e]
    match_scalars <;> first | linear_combination h' | linear_combination -h' | ring
  have r12 : ∏ d ∈ D, g d 1 / g d 2 = -1 := by
    refine product _ (fun d hd => div_ne_zero (nz d hd).2.1 (nz d hd).2.2) fun d hd e he h => ?_
    by_contra de
    refine free a ha d e (memD d hd).1.symm (memD e he).1.symm de
      ⟨g d 2 * g e 0 - g e 2 * g d 0, g e 2, -g d 2, ?_,
        .inr (.inl (nz e he).2.2)⟩
    rw [div_eq_div_iff (nz d hd).2.2 (nz e he).2.2] at h
    have h' : g e 2 * g d 1 = g d 2 * g e 1 := by linear_combination h
    rw [hg d, hg e]
    match_scalars <;> first | linear_combination h' | linear_combination -h' | ring
  have r02 : ∏ d ∈ D, g d 0 / g d 2 = -1 := by
    refine product _ (fun d hd => div_ne_zero (nz d hd).1 (nz d hd).2.2) fun d hd e he h => ?_
    by_contra de
    refine free b hb d e (memD d hd).2.1.symm (memD e he).2.1.symm de
      ⟨g d 2 * g e 1 - g e 2 * g d 1, g e 2, -g d 2, ?_,
        .inr (.inl (nz e he).2.2)⟩
    rw [div_eq_div_iff (nz d hd).2.2 (nz e he).2.2] at h
    have h' : g e 2 * g d 0 = g d 2 * g e 0 := by linear_combination h
    rw [hg d, hg e]
    match_scalars <;> first | linear_combination h' | linear_combination -h' | ring
  have mul : ∏ d ∈ D, g d 0 / g d 2 = (∏ d ∈ D, g d 0 / g d 1) * ∏ d ∈ D, g d 1 / g d 2 := by
    rw [← prod_mul_distrib]
    exact prod_congr rfl fun d hd => (div_mul_div_cancel₀ (nz d hd).2.1).symm
  rw [r01, r12, r02, neg_one_mul, neg_neg] at mul
  have char : ringChar F ≠ 2 := fun h => by
    have := FiniteField.even_card_of_char_two h
    rw [Nat.odd_iff] at odd
    omega
  exact Ring.neg_one_ne_one_of_char_ne_two char mul

/-- The collinear triples among the points `K`. -/
def trisecants {ι : Type*} [Fintype ι] (F : Type*) [Field F] [Module F V] (K : ι → V) :
    Finset (Finset ι) :=
  (univ.powersetCard 3).filter fun s => ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
    Dep F (K a) (K b) (K c)

omit [Fintype F] in
theorem mem_trisecants {ι : Type*} [Fintype ι] (K : ι → V) (s : Finset ι) :
    s ∈ trisecants F K ↔ s.card = 3 ∧ ∀ a ∈ s, ∀ b ∈ s, ∀ c ∈ s, a ≠ b → a ≠ c → b ≠ c →
      Dep F (K a) (K b) (K c) := by
  unfold trisecants
  rw [mem_filter, mem_powersetCard]
  simp only [subset_univ, true_and]

/-- **Plane count.** `q + 1` points of a plane of odd order, seen from a further point `z` on
distinct lines, have at least `q / 3` collinear triples. -/
theorem plane_count {ι : Type*} [Fintype ι] (odd : Odd (Fintype.card F))
    (card : Fintype.card ι = Fintype.card F + 1) (K : ι → V) (z : V) (H : Submodule F V)
    (rank : finrank F H = 3) (mem : ∀ i, K i ∈ H) (zmem : z ∈ H)
    (seen : ∀ i j, i ≠ j → ¬Dep F z (K i) (K j)) :
    Fintype.card F ≤ 3 * (trisecants F K).card := by
  set good : Finset ι := (trisecants F K).biUnion id with hgood
  have most : (univ \ good).card ≤ 1 := by
    refine card_le_one.2 fun a ha b hb => ?_
    by_contra ab
    set P : Option ι → V := fun o => o.elim z K with hP
    refine nucleus odd (by rw [Fintype.card_option, card]) P H rank (fun o => ?_) none (some a)
      (some b) (by simp) (by simp) (by simpa using ab) fun i hi j k ij ik jk dep => ?_
    · cases o
      exacts [zmem, mem _]
    -- a point of `K` outside every collinear triple
    have lonely : ∀ x : ι, x ∈ univ \ good → ∀ j k : ι, x ≠ j → x ≠ k → j ≠ k →
        ¬Dep F (K x) (K j) (K k) := by
      intro x hx j k xj xk jk dep
      refine (mem_sdiff.1 hx).2 (mem_biUnion.2 ⟨{x, j, k}, ?_, by simp⟩)
      refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩
      · rw [card_insert_of_notMem (by simp [xj, xk]), card_pair jk]
      intro p hp q hq r hr pq pr qr
      simp only [mem_insert, mem_singleton] at hp hq hr
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        rcases hr with rfl | rfl | rfl <;>
        first
          | exact absurd rfl pq
          | exact absurd rfl pr
          | exact absurd rfl qr
          | exact dep
          | exact dep.swap23
          | exact dep.swap12
          | exact dep.swap12.swap23
          | exact dep.swap23.swap12
          | exact dep.swap12.swap23.swap12
    rcases j with _ | j <;> rcases k with _ | k
    · exact jk rfl
    · rcases i with _ | i
      · exact ij rfl
      exact seen i k (by simpa using ik) dep.swap12
    · rcases i with _ | i
      · exact ik rfl
      exact seen i j (by simpa using ij) dep.swap23.swap12
    · rcases i with _ | i
      · exact seen j k (by simpa using jk) dep
      have : i = a ∨ i = b := by simpa using hi
      have hi' : i ∈ univ \ good := by
        rcases this with rfl | rfl
        exacts [ha, hb]
      exact lonely i hi' j k (by simpa using ij) (by simpa using ik) (by simpa using jk) dep
  have cover : good.card ≤ 3 * (trisecants F K).card := by
    refine card_biUnion_le.trans ?_
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun s hs => (mem_powersetCard.1 (mem_filter.1 hs).1).2.le
  have := card_sdiff_add_card_eq_card (subset_univ good)
  rw [card_univ, card] at this
  omega

end Plane

/-! ### Directions on the line -/

/-- The alternating form on a plane. -/
def om (a b : F × F) : F := a.1 * b.2 - a.2 * b.1

/-- A representative of each of the `q + 1` directions. -/
def dir : Option F → F × F
  | none => (0, 1)
  | some a => (1, a)

omit [Fintype F] in
theorem om_self (a : F × F) : om a a = 0 := by unfold om; ring

omit [Fintype F] in
theorem om_swap (a b : F × F) : om a b = -om b a := by unfold om; ring

omit [Fintype F] in
theorem om_smul_left (c : F) (a b : F × F) : om (c • a) b = c * om a b := by
  simp only [om, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

omit [Fintype F] in
theorem om_smul_right (c : F) (a b : F × F) : om a (c • b) = c * om a b := by
  simp only [om, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

omit [Fintype F] in
theorem om_sub_left (a b c : F × F) : om (a - b) c = om a c - om b c := by
  simp only [om, Prod.fst_sub, Prod.snd_sub]; ring

omit [Fintype F] in
theorem om_eq_zero_iff {a b : F × F} (ha : a ≠ 0) : om a b = 0 ↔ ∃ c : F, b = c • a := by
  constructor
  swap
  · rintro ⟨c, rfl⟩
    rw [om_smul_right, om_self, mul_zero]
  intro h
  unfold om at h
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    have b1 : b.1 = 0 := by
      rw [h1, zero_mul, zero_sub, neg_eq_zero] at h
      exact (mul_eq_zero.1 h).resolve_left h2
    refine ⟨b.2 / a.2, Prod.ext ?_ ?_⟩
    · simp [b1, h1]
    · simp [h2]
  · refine ⟨b.1 / a.1, Prod.ext ?_ ?_⟩
    · simp [h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h1]
      linear_combination h

omit [Fintype F] in
theorem dir_ne_zero (i : Option F) : dir i ≠ 0 := by
  cases i <;> simp [dir, Prod.ext_iff]

omit [Fintype F] in
theorem om_dir {i j : Option F} : om (dir i) (dir j) = 0 ↔ i = j := by
  cases i <;> cases j <;> simp [om, dir, sub_eq_zero, eq_comm]

omit [Fintype F] in
theorem exists_dir {a : F × F} (ha : a ≠ 0) : ∃ c : F, c ≠ 0 ∧ ∃ i, a = c • dir i := by
  by_cases h1 : a.1 = 0
  · have h2 : a.2 ≠ 0 := fun h2 => ha (Prod.ext h1 h2)
    exact ⟨a.2, h2, none, Prod.ext (by simp [dir, h1]) (by simp [dir])⟩
  · refine ⟨a.1, h1, some (a.2 / a.1), Prod.ext (by simp [dir]) ?_⟩
    simp only [dir, Prod.smul_snd, smul_eq_mul]
    rw [mul_div_cancel₀ _ h1]

/-! ### The array -/

/-- The point `e a • dir a`. -/
def pt (e : Option F → F) (a : Option F) : F × F := e a • dir a

omit [Fintype F] in
theorem pt_ne_zero {e : Option F → F} {a : Option F} (h : e a ≠ 0) : pt e a ≠ 0 :=
  smul_ne_zero h (dir_ne_zero a)

omit [Fintype F] in
theorem pt_sub_ne_zero {e : Option F → F} {a b : Option F} (ha : e a ≠ 0) (ab : a ≠ b) :
    pt e a - pt e b ≠ 0 := by
  intro h
  have h1 : om (pt e a) (dir b) = om (pt e b) (dir b) := by rw [sub_eq_zero.1 h]
  rw [pt, pt, om_smul_left, om_smul_left, om_self, mul_zero] at h1
  exact ab (om_dir.1 ((mul_eq_zero.1 h1).resolve_left ha))

/-- All points of `p` take the same nonzero value against the direction `z`. -/
def Same (e : Option F → F) (z : Option F) (p : Finset (Option F)) : Prop :=
  ∃ l : F, l ≠ 0 ∧ ∀ a ∈ p, om (pt e a) (dir z) = l

/-- Counting equal values fibre by fibre. -/
theorem sum_choose {α : Type*} (A : Finset α) (f : α → F) (k : ℕ) (hk : 0 < k) :
    ∑ l ∈ univ.erase (0 : F), (A.filter fun a => f a = l).card.choose k =
      ((A.powersetCard k).filter fun p => ∃ l : F, l ≠ 0 ∧ ∀ a ∈ p, f a = l).card := by
  have split : ((A.powersetCard k).filter fun p => ∃ l : F, l ≠ 0 ∧ ∀ a ∈ p, f a = l) =
      (univ.erase (0 : F)).biUnion fun l => (A.filter fun a => f a = l).powersetCard k := by
    ext p
    simp only [mem_filter, mem_powersetCard, mem_biUnion, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨⟨pA, pk⟩, l, l0, h⟩
      exact ⟨l, l0, fun a ha => mem_filter.2 ⟨pA ha, h a ha⟩, pk⟩
    · rintro ⟨l, l0, sub, pk⟩
      exact ⟨⟨sub.trans (filter_subset _ _), pk⟩, l, l0, fun a ha => (mem_filter.1 (sub ha)).2⟩
  rw [split, card_biUnion]
  · simp only [card_powersetCard]
  intro l _ l' _ ne
  refine disjoint_left.2 fun p h h' => ne ?_
  obtain ⟨sub, pk⟩ := mem_powersetCard.1 h
  obtain ⟨sub', -⟩ := mem_powersetCard.1 h'
  obtain ⟨a, ha⟩ := card_pos.1 (pk ▸ hk)
  exact (mem_filter.1 (sub ha)).2.symm.trans (mem_filter.1 (sub' ha)).2

omit [Fintype F] in
/-- The direction of the difference of two points determines the unique `z` at which they agree. -/
theorem same_pair {e : Option F → F} {a b : Option F} (ha : e a ≠ 0) (hb : e b ≠ 0) (ab : a ≠ b) :
    ∃ z0, (∃ c : F, c ≠ 0 ∧ pt e a - pt e b = c • dir z0) ∧ ∀ z, Same e z {a, b} ↔ z = z0 := by
  obtain ⟨c, c0, z0, hz⟩ := exists_dir (pt_sub_ne_zero ha ab)
  have agree : ∀ z, om (pt e a) (dir z) = om (pt e b) (dir z) ↔ z = z0 := by
    intro z
    rw [← sub_eq_zero, ← om_sub_left, hz, om_smul_left, mul_eq_zero, om_dir]
    simp [c0, eq_comm]
  refine ⟨z0, ⟨c, c0, hz⟩, fun z => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨l, -, h⟩
    exact (agree z).1 ((h a (by simp)).trans (h b (by simp)).symm)
  refine ⟨om (pt e a) (dir z), fun h0 => ?_, fun x hx => ?_⟩
  · have h1 := (agree z).2 h
    have zb : om (pt e b) (dir z) = 0 := h1 ▸ h0
    rw [pt, om_smul_left, mul_eq_zero, om_dir] at h0 zb
    exact ab ((h0.resolve_left ha).trans (zb.resolve_left hb).symm)
  rcases mem_insert.1 hx with rfl | hx
  · rfl
  rw [mem_singleton.1 hx]
  exact ((agree z).2 h).symm

omit [Fintype F] in
/-- Two points in different directions are independent. -/
theorem indep : ∀ (e : Option F → F) (a b : Option F), e a ≠ 0 → e b ≠ 0 → a ≠ b →
      ∀ β γ : F, β • pt e a + γ • pt e b = 0 → β = 0 ∧ γ = 0 := by
  intro e a b ha hb ab β γ h
  have h1 := congrArg (fun v => om v (dir b)) h
  have zero : om (0 : F × F) (dir b) = 0 := by simp [om]
  have add : ∀ u v w : F × F, om (u + v) w = om u w + om v w := fun u v w => by
    simp only [om, Prod.fst_add, Prod.snd_add]; ring
  simp only [add, pt, om_smul_left, om_self, mul_zero, add_zero, zero] at h1
  have β0 : β = 0 := by
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact h1
    exact absurd (om_dir.1 ((mul_eq_zero.1 h1).resolve_left ha)) ab
  rw [β0, zero_smul, zero_add] at h
  exact ⟨β0, (smul_eq_zero.1 h).resolve_right (pt_ne_zero hb)⟩

omit [Fintype F] in
/-- Three collinear points take equal values against the direction of their line. -/
theorem collinear : ∀ (e : Option F → F) (a b d : Option F), e a ≠ 0 → e b ≠ 0 → e d ≠ 0 →
      a ≠ b → a ≠ d → b ≠ d → ∀ α β : F, α • (pt e a - pt e d) + β • (pt e b - pt e d) = 0 →
      (α ≠ 0 ∨ β ≠ 0) → ∃ z, Same e z {a, b, d} ∧
        ∃ k : F, k ≠ 0 ∧ pt e a - pt e d = k • dir z := by
  intro e a b d ha hb hd ab ad bd α β h ne
  have w1 := pt_sub_ne_zero ha ad
  have w2 := pt_sub_ne_zero hb bd
  have β0 : β ≠ 0 := by
    intro h0
    rw [h0, zero_smul, add_zero] at h
    exact (ne.resolve_right fun k => k h0) ((smul_eq_zero.1 h).resolve_right w1)
  obtain ⟨z, ⟨k, k0, hk⟩, hz⟩ := same_pair ha hd ad
  obtain ⟨l, l0, val⟩ := (hz z).2 rfl
  have flat : om (pt e a - pt e d) (dir z) = 0 := by
    rw [hk, om_smul_left, om_self, mul_zero]
  have add : ∀ u v w : F × F, om (u + v) w = om u w + om v w := fun u v w => by
    simp only [om, Prod.fst_add, Prod.snd_add]; ring
  have flat2 : om (pt e b - pt e d) (dir z) = 0 := by
    have := congrArg (fun v => om v (dir z)) h
    simp only [add, om_smul_left, flat, mul_zero, zero_add] at this
    have zero : om (0 : F × F) (dir z) = 0 := by simp [om]
    rw [zero] at this
    exact (mul_eq_zero.1 this).resolve_left β0
  refine ⟨z, ⟨l, l0, fun x hx => ?_⟩, k, k0, hk⟩
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact val _ (by simp)
  · rw [om_sub_left, sub_eq_zero] at flat2
    rw [flat2]
    exact val d (by simp)
  · exact val _ (by simp)

omit [Fintype F] in
/-- A nonzero functional has a three-dimensional kernel. -/
theorem rank : ∀ f : (F × F) × (F × F) →ₗ[F] F, f ≠ 0 → finrank F (LinearMap.ker f) = 3 := by
  intro f f0
  have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero f0
  have h2 : finrank F ((F × F) × (F × F)) = 4 := by
    simp [Module.finrank_prod, Module.finrank_self]
  omega

set_option maxHeartbeats 1600000 in
-- the incidence checks unfold many classical decidability instances
/-- The plane count in a row. -/
theorem row_trisecants (odd : Odd (Fintype.card F)) (i : Option F) (e : Option F → F)
    (e0 : ∀ a, e a ≠ 0) : Fintype.card F ≤
      3 * ∑ j, ((univ.powersetCard 3).filter fun p => Same e j p).card := by
  have dirs : Fintype.card (Option F) = Fintype.card F + 1 := Fintype.card_option
  set K : Option F → (F × F) × (F × F) := fun b => (dir i, pt e b) with hK
  set f : (F × F) × (F × F) →ₗ[F] F :=
    (dir i).2 • (LinearMap.fst F F F ∘ₗ LinearMap.fst F (F × F) (F × F)) -
      (dir i).1 • (LinearMap.snd F F F ∘ₗ LinearMap.fst F (F × F) (F × F)) with hf
  have fval : ∀ v, f v = om v.1 (dir i) := fun v => by
    simp only [hf, om, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  have f0 : f ≠ 0 := by
    intro h
    obtain ⟨j, ij⟩ := Fintype.exists_ne_of_one_lt_card (by rw [dirs]; have := Fintype.one_lt_card (α := F); omega) i
    have h1 := fval (dir j, 0)
    rw [h, LinearMap.zero_apply] at h1
    exact ij (om_dir.1 h1.symm)
  have count := plane_count (F := F) odd (by rw [dirs]) K (dir i, 0)
    (LinearMap.ker f) (rank f f0) (fun b => by rw [LinearMap.mem_ker, fval]; exact om_self _)
    (by rw [LinearMap.mem_ker, fval]; exact om_self _) (by
      rintro a b ab ⟨α, β, γ, h, ne⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [hK, Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
      simp only [hK, Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_zero, zero_add] at h2
      obtain ⟨β0, γ0⟩ := indep e a b (e0 a) (e0 b) ab β γ h2
      simp only [β0, γ0, zero_smul, add_zero] at h1
      have α0 := (smul_eq_zero.1 h1).resolve_right (dir_ne_zero i)
      tauto)
  have sub : trisecants F K ⊆
      univ.biUnion fun j => (univ.powersetCard 3).filter fun p => Same e j p := by
    intro p hp
    obtain ⟨p3, dep⟩ := (mem_trisecants K p).1 hp
    obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 p3
    obtain ⟨α, β, γ, h, ne⟩ := dep a (by simp) b (by simp) d (by simp) ab ad bd
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [hK, Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
    simp only [hK, Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h2
    have total : α + β + γ = 0 := by
      rw [← add_smul, ← add_smul] at h1
      exact (smul_eq_zero.1 h1).resolve_right (dir_ne_zero i)
    have γe : γ = -α - β := by linear_combination total
    have two : α ≠ 0 ∨ β ≠ 0 := by
      by_contra k
      push Not at k
      rw [k.1, k.2] at γe
      simp [k.1, k.2, γe] at ne
    obtain ⟨z, same, -⟩ := collinear e a b d (e0 a) (e0 b) (e0 d) ab ad bd
      α β (by rw [γe] at h2; rw [← h2]; module) two
    exact mem_biUnion.2 ⟨z, mem_univ _, mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, p3⟩, same⟩⟩
  have := (card_le_card sub).trans card_biUnion_le
  omega

set_option maxHeartbeats 1600000 in
-- the incidence checks unfold many classical decidability instances
/-- The plane count in a column, together with the trisecant. -/
theorem column_trisecants (odd : Odd (Fintype.card F)) (T : Finset (Option F)) (T3 : T.card = 3)
    (X : Finset (Option F)) (memX : ∀ i, i ∈ X ↔ i ∉ T) (j : Option F) (ec : Option F → F)
    (ec0 : ∀ a ∈ X, ec a ≠ 0)
    (colLine : ∀ a ∉ T, ∀ b ∉ T, ∀ d ∉ T, ∀ t ∈ T, [a, b, d].Nodup →
      Dep F (ec a • dir a, dir j) (ec b • dir b, dir j) (ec d • dir d, dir j) →
      Dep F (ec a • dir a, dir j) (ec b • dir b, dir j) (dir t, (0 : F × F)) → False)
    (bad : Finset (Finset (Option F)))
    (hbad : bad = (X.powersetCard 2).filter fun p => ∀ i ∈ X, ¬Same ec i p) :
    Fintype.card F ≤
      3 * (1 + (∑ i ∈ X, ((X.powersetCard 3).filter fun p => Same ec i p).card) + bad.card) := by
  have dirs : Fintype.card (Option F) = Fintype.card F + 1 := Fintype.card_option
  set e : Option F → F := fun a => if a ∈ T then 1 else ec a with he
  have e0 : ∀ a, e a ≠ 0 := fun a => by
    simp only [he]
    split_ifs with h
    exacts [one_ne_zero, ec0 a ((memX a).2 h)]
  set K : Option F → (F × F) × (F × F) := fun a => (pt e a, if a ∈ T then 0 else dir j) with hK
  have Kin : ∀ a ∈ T, K a = (dir a, 0) := fun a h => by
    simp only [hK, pt, he, ite_eq_left h, one_smul]
  have Kout : ∀ a ∉ T, K a = (pt ec a, dir j) := fun a h => by
    simp only [hK, pt, he, ite_eq_right h]
  set f : (F × F) × (F × F) →ₗ[F] F :=
    (dir j).2 • (LinearMap.fst F F F ∘ₗ LinearMap.snd F (F × F) (F × F)) -
      (dir j).1 • (LinearMap.snd F F F ∘ₗ LinearMap.snd F (F × F) (F × F)) with hf
  have fval : ∀ v, f v = om v.2 (dir j) := fun v => by
    simp only [hf, om, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, smul_eq_mul]
    ring
  have f0 : f ≠ 0 := by
    intro h
    obtain ⟨i, ij⟩ := Fintype.exists_ne_of_one_lt_card (by rw [dirs]; have := Fintype.one_lt_card (α := F); omega) j
    have h1 := fval (0, dir i)
    rw [h, LinearMap.zero_apply] at h1
    exact ij (om_dir.1 h1.symm)
  have zom : om (0 : F × F) (dir j) = 0 := by simp [om]
  have count := plane_count (F := F) odd (by rw [dirs]) K (0, dir j)
    (LinearMap.ker f) (rank f f0) (fun a => by
      rw [LinearMap.mem_ker, fval]
      simp only [hK]
      split_ifs
      exacts [zom, om_self _])
    (by rw [LinearMap.mem_ker, fval]; exact om_self _) (by
      rintro a b ab ⟨α, β, γ, h, ne⟩
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [hK, Prod.fst_add, Prod.smul_fst, Prod.fst_zero, smul_zero, zero_add] at h1
      obtain ⟨β0, γ0⟩ := indep e a b (e0 a) (e0 b) ab β γ h1
      rw [β0, γ0] at h2
      simp only [zero_smul, add_zero, Prod.smul_snd, Prod.snd_zero] at h2
      have α0 := (smul_eq_zero.1 h2).resolve_right (dir_ne_zero j)
      tauto)
  set aff : Finset (Finset (Option F)) :=
    X.biUnion fun i => (X.powersetCard 3).filter fun p => Same ec i p with haff
  set mix : Finset (Finset (Option F)) :=
    (trisecants F K).filter fun p => (p ∩ T).card = 1 with hmix
  have sub : trisecants F K ⊆ insert T (aff ∪ mix) := by
    intro p hp
    obtain ⟨card3, dep⟩ := (mem_trisecants K p).1 hp
    have le3 : (p ∩ T).card ≤ 3 := card3 ▸ card_le_card inter_subset_left
    rcases (show (p ∩ T).card = 0 ∨ (p ∩ T).card = 1 ∨ (p ∩ T).card = 2 ∨ (p ∩ T).card = 3 by
      omega) with h0 | h1 | h2 | h3
    · refine mem_insert_of_mem (mem_union_left _ ?_)
      have out : ∀ a ∈ p, a ∉ T := fun a ha h => by
        rw [card_eq_zero] at h0
        exact (notMem_empty a) (h0 ▸ mem_inter.2 ⟨ha, h⟩)
      have pX : p ⊆ X := fun a ha => (memX a).2 (out a ha)
      obtain ⟨a, b, d, ab, ad, bd, rfl⟩ := card_eq_three.1 card3
      have aT := out a (by simp)
      have bT := out b (by simp)
      have dT := out d (by simp)
      have D := dep a (by simp) b (by simp) d (by simp) ab ad bd
      rw [Kout a aT, Kout b bT, Kout d dT] at D
      obtain ⟨α, β, γ, h, ne⟩ := D
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero] at h2
      have total : α + β + γ = 0 := by
        rw [← add_smul, ← add_smul] at h2
        exact (smul_eq_zero.1 h2).resolve_right (dir_ne_zero j)
      have γe : γ = -α - β := by linear_combination total
      have two : α ≠ 0 ∨ β ≠ 0 := by
        by_contra k
        push Not at k
        rw [k.1, k.2] at γe
        simp [k.1, k.2, γe] at ne
      have a0 := ec0 a ((memX a).2 aT)
      have b0 := ec0 b ((memX b).2 bT)
      have d0 := ec0 d ((memX d).2 dT)
      have rel : α • (pt ec a - pt ec d) + β • (pt ec b - pt ec d) = 0 := by
        rw [γe] at h1
        rw [← h1]
        module
      obtain ⟨z, same, k, k0, hk⟩ := collinear ec a b d a0 b0 d0 ab ad bd α β rel two
      have zX : z ∈ X := by
        refine (memX z).2 fun zT => ?_
        -- otherwise the line of the three column points meets the trisecant
        refine colLine a aT b bT d dT z zT (by simp [ab, ad, bd]) ⟨α, β, γ, h, ne⟩ ?_
        have w1 := pt_sub_ne_zero a0 ad
        have w2 := pt_sub_ne_zero b0 bd
        have β0 : β ≠ 0 := by
          intro h0'
          rw [h0', zero_smul, add_zero] at rel
          exact (two.resolve_right fun q => q h0') ((smul_eq_zero.1 rel).resolve_right w1)
        have α0 : α ≠ 0 := by
          intro h0'
          rw [h0', zero_smul, zero_add] at rel
          exact β0 ((smul_eq_zero.1 rel).resolve_right w2)
        -- `pt a - pt b` is a nonzero multiple of `dir z`
        have ab' : pt ec a - pt ec b = (k * (α + β) / β) • dir z := by
          have h3 : β • (pt ec a - pt ec b) = (k * (α + β)) • dir z := by
            have : β • (pt ec a - pt ec b) =
                (α + β) • (pt ec a - pt ec d) -
                  (α • (pt ec a - pt ec d) + β • (pt ec b - pt ec d)) := by
              module
            rw [this, rel, sub_zero, hk, smul_smul, mul_comm]
          rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ β0]
        refine ⟨1, -1, -(k * (α + β) / β), Prod.ext ?_ ?_, .inl one_ne_zero⟩
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero]
          rw [sub_eq_iff_eq_add] at ab'
          rw [show ec a • dir a = pt ec a from rfl,
            show ec b • dir b = pt ec b from rfl, ab']
          module
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
          module
      exact mem_biUnion.2 ⟨z, zX, mem_filter.2 ⟨mem_powersetCard.2 ⟨pX, card3⟩, same⟩⟩
    · exact mem_insert_of_mem (mem_union_right _ (mem_filter.2 ⟨hp, h1⟩))
    · exfalso
      obtain ⟨a, b, ab, eq⟩ := card_eq_two.1 h2
      have aT : a ∈ p ∩ T := eq ▸ by simp
      have bT : b ∈ p ∩ T := eq ▸ by simp
      have : (p \ T).card = 1 := by
        have := card_sdiff_add_card_inter p T
        omega
      obtain ⟨d, hd⟩ := card_eq_one.1 this
      have dm : d ∈ p \ T := hd ▸ mem_singleton_self d
      obtain ⟨dp, dT⟩ := mem_sdiff.1 dm
      rw [mem_inter] at aT bT
      have D := dep a aT.1 b bT.1 d dp ab (fun h => dT (h ▸ aT.2)) (fun h => dT (h ▸ bT.2))
      rw [Kin a aT.2, Kin b bT.2, Kout d dT] at D
      obtain ⟨α, β, γ, h, ne⟩ := D
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_zero, zero_add] at h2
      have γ0 := (smul_eq_zero.1 h2).resolve_right (dir_ne_zero j)
      rw [γ0, zero_smul, add_zero] at h1
      have := indep (fun _ => 1) a b one_ne_zero one_ne_zero ab α β (by simpa [pt] using h1)
      tauto
    · have : p ∩ T = p := eq_of_subset_of_card_le inter_subset_left (by omega)
      have pT : p = T := eq_of_subset_of_card_le (this ▸ inter_subset_right) (by omega)
      exact pT ▸ mem_insert_self _ _
  -- a pair outside the trisecant has at most one third point on it
  have mixbad : mix.card ≤ bad.card := by
    have shape : ∀ p ∈ mix, ∃ a b z, a ≠ b ∧ a ∉ T ∧ b ∉ T ∧ z ∈ T ∧ p \ T = {a, b} ∧
        p = {z, a, b} ∧ ∃ k : F, pt ec a - pt ec b = k • dir z := by
      intro p hp
      obtain ⟨hp, one⟩ := mem_filter.1 hp
      obtain ⟨card3, dep⟩ := (mem_trisecants K p).1 hp
      have two : (p \ T).card = 2 := by
        have := card_sdiff_add_card_inter p T
        omega
      obtain ⟨a, b, ab, eq⟩ := card_eq_two.1 two
      obtain ⟨z, hz⟩ := card_eq_one.1 one
      have zm : z ∈ p ∩ T := hz ▸ mem_singleton_self z
      rw [mem_inter] at zm
      have am : a ∈ p \ T := eq ▸ by simp
      have bm : b ∈ p \ T := eq ▸ by simp
      rw [mem_sdiff] at am bm
      have za : z ≠ a := fun h => am.2 (h ▸ zm.2)
      have zb : z ≠ b := fun h => bm.2 (h ▸ zm.2)
      have whole : p = {z, a, b} := by
        rw [← sdiff_union_inter p T, eq, hz]
        ext x
        simp only [mem_union, mem_insert, mem_singleton]
        tauto
      have D := dep z zm.1 a am.1 b bm.1 za zb ab
      rw [Kin z zm.2, Kout a am.2, Kout b bm.2] at D
      obtain ⟨α, β, γ, h, ne⟩ := D
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero] at h1
      simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero, smul_zero, zero_add] at h2
      rw [← add_smul] at h2
      have γe : γ = -β := by
        have := (smul_eq_zero.1 h2).resolve_right (dir_ne_zero j)
        linear_combination this
      have β0 : β ≠ 0 := by
        intro h0
        rw [h0, neg_zero] at γe
        rw [h0, γe, zero_smul, zero_smul, add_zero, add_zero] at h1
        have α0 := (smul_eq_zero.1 h1).resolve_right (dir_ne_zero z)
        tauto
      refine ⟨a, b, z, ab, am.2, bm.2, zm.2, eq, whole, -α / β, ?_⟩
      have h3 : β • (pt ec a - pt ec b) = (-α) • dir z := by
        rw [γe] at h1
        rw [eq_comm, ← sub_eq_zero, ← neg_eq_zero, ← h1]
        module
      rw [div_eq_inv_mul, mul_smul, ← h3, inv_smul_smul₀ β0]
    rw [hbad]
    refine card_le_card_of_injOn (fun p => p \ T) (fun p hp => ?_) fun p hp p' hp' same => ?_
    · obtain ⟨a, b, z, ab, aT, bT, zT, eq, -, k, hk⟩ := shape p hp
      have aX := (memX a).2 aT
      have bX := (memX b).2 bT
      refine mem_coe.2 (mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, ?_⟩, fun i iX => ?_⟩)
      · change p \ T ⊆ X
        rw [eq]
        simp [insert_subset_iff, aX, bX]
      · change (p \ T).card = 2
        rw [eq, card_pair ab]
      change ¬Same ec i (p \ T)
      rw [eq]
      obtain ⟨z0, ⟨k', k'0, hk'⟩, hz⟩ := same_pair (ec0 a aX) (ec0 b bX) ab
      rw [hz]
      rintro rfl
      have h0 : om (pt ec a - pt ec b) (dir z) = 0 := by
        rw [hk, om_smul_left, om_self, mul_zero]
      rw [hk', om_smul_left, mul_eq_zero, om_dir] at h0
      exact (memX i).1 iX (h0.resolve_left k'0 ▸ zT)
    · obtain ⟨a, b, z, ab, aT, bT, zT, eq, whole, k, hk⟩ := shape p hp
      obtain ⟨a', b', z', ab', aT', bT', zT', eq', whole', k', hk'⟩ := shape p' hp'
      change p \ T = p' \ T at same
      have zz : z = z' := by
        have pair : ({a, b} : Finset (Option F)) = {a', b'} := by rw [← eq, ← eq', same]
        have h0 : om (pt ec a - pt ec b) (dir z') = 0 := by
          have h' : om (pt ec a' - pt ec b') (dir z') = 0 := by
            rw [hk', om_smul_left, om_self, mul_zero]
          have a'm : a' ∈ ({a, b} : Finset (Option F)) := pair ▸ by simp
          have b'm : b' ∈ ({a, b} : Finset (Option F)) := pair ▸ by simp
          simp only [mem_insert, mem_singleton] at a'm b'm
          rcases a'm with h1 | h1 <;> rcases b'm with h2 | h2
          · exact absurd (h1.trans h2.symm) ab'
          · rwa [h1, h2] at h'
          · rw [h1, h2, om_sub_left, sub_eq_zero] at h'
            rw [om_sub_left, h', sub_self]
          · exact absurd (h1.trans h2.symm) ab'
        have k0 : k ≠ 0 := fun h => pt_sub_ne_zero (ec0 a ((memX a).2 aT)) ab (by
          rw [hk, h, zero_smul])
        rw [hk, om_smul_left, mul_eq_zero, om_dir] at h0
        exact h0.resolve_left k0
      rw [whole, whole', zz]
      have pair : ({a, b} : Finset (Option F)) = {a', b'} := by rw [← eq, ← eq', same]
      rw [pair]
  have affcard : aff.card ≤ ∑ i ∈ X, (((X.powersetCard 3).filter fun p => Same ec i p).card) := by
    exact card_biUnion_le
  have := (card_le_card sub).trans (card_insert_le _ _)
  have := card_union_le aff mix
  omega

set_option maxHeartbeats 1200000 in
-- the counting argument is one long proof with many local abbreviations
/-- **The array bound.** A function `c` on `X × (all directions)`, with `X` the complement of
three directions, cannot make all the points `(dir i, c i j • dir j)` and the three points of the
trisecant behave like a partial ovoid. -/
theorem array {q : ℕ} (hq : Fintype.card F = q) (odd : Odd q) (five : 5 ≤ q)
    (T : Finset (Option F)) (T3 : T.card = 3) (c : Option F → Option F → F)
    (c0 : ∀ i ∉ T, ∀ j, c i j ≠ 0)
    (apart : ∀ i ∉ T, ∀ i' ∉ T, ∀ j j', (i, j) ≠ (i', j') →
      om (dir i) (dir i') + c i j * c i' j' * om (dir j) (dir j') ≠ 0)
    (rowLine : ∀ i ∉ T, ∀ a b d e : Option F, [a, b, d, e].Nodup →
      Dep F (dir i, c i a • dir a) (dir i, c i b • dir b) (dir i, c i d • dir d) →
      Dep F (dir i, c i a • dir a) (dir i, c i b • dir b) (dir i, c i e • dir e) → False)
    (colLine : ∀ j, ∀ a ∉ T, ∀ b ∉ T, ∀ d ∉ T, ∀ t ∈ T, [a, b, d].Nodup →
      Dep F ((c a j)⁻¹ • dir a, dir j) ((c b j)⁻¹ • dir b, dir j) ((c d j)⁻¹ • dir d, dir j) →
      Dep F ((c a j)⁻¹ • dir a, dir j) ((c b j)⁻¹ • dir b, dir j) (dir t, (0 : F × F)) → False)
    (colFour : ∀ j, ∀ a ∉ T, ∀ b ∉ T, ∀ d ∉ T, ∀ e ∉ T, [a, b, d, e].Nodup →
      Dep F ((c a j)⁻¹ • dir a, dir j) ((c b j)⁻¹ • dir b, dir j) ((c d j)⁻¹ • dir d, dir j) →
      Dep F ((c a j)⁻¹ • dir a, dir j) ((c b j)⁻¹ • dir b, dir j) ((c e j)⁻¹ • dir e, dir j) → False) :
    False := by
  have units : (univ.erase (0 : F)).card = q - 1 := by
    rw [card_erase_of_mem (mem_univ _), card_univ, hq]
  set X : Finset (Option F) := univ \ T with hX
  have dirs : Fintype.card (Option F) = q + 1 := by rw [Fintype.card_option, hq]
  have Xcard : X.card = q - 2 := by
    rw [hX, card_sdiff_of_subset (subset_univ _), card_univ, dirs, T3]
    omega
  have memX : ∀ i, i ∈ X ↔ i ∉ T := fun i => by simp [hX]
  set ec : Option F → Option F → F := fun j a => (c a j)⁻¹ with hec
  have ec0 : ∀ j, ∀ a ∈ X, ec j a ≠ 0 := fun j a ha => inv_ne_zero (c0 a ((memX a).1 ha) j)
  set t := (q + 2) / 3 with ht
  -- the two lists of projections
  set R : Option F → Option F → F → Finset (Option F) := fun i j l =>
    univ.filter fun b => om (pt (c i) b) (dir j) = l with hR
  set C : Option F → Option F → F → Finset (Option F) := fun i j l =>
    X.filter fun a => om (pt (ec j) a) (dir i) = l with hC
  set P : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), ((R i j l).card.choose 2 + (C i j l).card.choose 2) with hP
  set J : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), ((R i j l).card.choose 3 + (C i j l).card.choose 3) with hJ
  have lower : ∀ i ∈ X, ∀ j, q - 2 + J i j ≤ P i j := by
    intro i iX j
    have iT := (memX i).1 iX
    have disj : ∀ l ∈ univ.erase (0 : F), R i j l = ∅ ∨ C i j l = ∅ := by
      intro l hl
      have l0 := (mem_erase.1 hl).1
      by_contra h
      push Not at h
      obtain ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ := h
      have hb' := (mem_filter.1 hb).2
      obtain ⟨aX, ha'⟩ := mem_filter.1 ha
      have aT := (memX a).1 aX
      rw [pt, om_smul_left] at hb' ha'
      have bj : b ≠ j := fun h => l0 (by rw [← hb', h, om_self, mul_zero])
      refine apart i iT a aT b j (fun h => bj (congrArg Prod.snd h)) ?_
      have ne := c0 a aT j
      have : om (dir a) (dir i) = c a j * l := by
        rw [← ha']
        simp only [hec]
        rw [← mul_assoc, mul_inv_cancel₀ ne, one_mul]
      rw [om_swap (dir i), this, ← hb']
      ring
    have rowSum : ∑ l ∈ univ.erase (0 : F), (R i j l).card = q := by
      have h : ∑ l ∈ univ.erase (0 : F),
          ((univ.erase j).filter fun b => om (pt (c i) b) (dir j) = l).card.choose 1 =
          (((univ.erase j).powersetCard 1).filter fun p =>
            ∃ l : F, l ≠ 0 ∧ ∀ b ∈ p, om (pt (c i) b) (dir j) = l).card :=
        by convert sum_choose (univ.erase j) (fun b => om (pt (c i) b) (dir j)) 1 one_pos
      have eqR : ∀ l ∈ univ.erase (0 : F),
          (univ.erase j).filter (fun b => om (pt (c i) b) (dir j) = l) = R i j l := by
        intro l hl
        ext b
        simp only [hR, mem_filter, mem_erase, mem_univ, and_true, true_and]
        refine ⟨fun h => h.2, fun h => ⟨fun bj => (mem_erase.1 hl).1 ?_, h⟩⟩
        rw [← h, bj, pt, om_smul_left, om_self, mul_zero]
      rw [sum_congr rfl fun l hl => by rw [eqR l hl, Nat.choose_one_right]] at h
      have all : ((univ.erase j).powersetCard 1).filter
          (fun p => ∃ l : F, l ≠ 0 ∧ ∀ b ∈ p, om (pt (c i) b) (dir j) = l) =
          (univ.erase j).powersetCard 1 := by
        refine filter_true_of_mem fun p hp => ?_
        obtain ⟨sub, one⟩ := mem_powersetCard.1 hp
        obtain ⟨b, rfl⟩ := card_eq_one.1 one
        have bj := (mem_erase.1 (sub (mem_singleton_self b))).1
        refine ⟨_, ?_, fun x hx => by rw [mem_singleton.1 hx]⟩
        rw [pt, om_smul_left]
        exact mul_ne_zero (c0 i iT b) fun h => bj (om_dir.1 h)
      rw [all, card_powersetCard, Nat.choose_one_right, card_erase_of_mem (mem_univ _),
        card_univ, dirs] at h
      omega
    have colSum : ∑ l ∈ univ.erase (0 : F), (C i j l).card = q - 3 := by
      have h : ∑ l ∈ univ.erase (0 : F),
          ((X.erase i).filter fun a => om (pt (ec j) a) (dir i) = l).card.choose 1 =
          (((X.erase i).powersetCard 1).filter fun p =>
            ∃ l : F, l ≠ 0 ∧ ∀ a ∈ p, om (pt (ec j) a) (dir i) = l).card :=
        by convert sum_choose (X.erase i) (fun a => om (pt (ec j) a) (dir i)) 1 one_pos
      have eqC : ∀ l ∈ univ.erase (0 : F),
          (X.erase i).filter (fun a => om (pt (ec j) a) (dir i) = l) = C i j l := by
        intro l hl
        ext a
        simp only [hC, mem_filter, mem_erase]
        refine ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨fun ai => (mem_erase.1 hl).1 ?_, h.1⟩, h.2⟩⟩
        rw [← h.2, ai, pt, om_smul_left, om_self, mul_zero]
      rw [sum_congr rfl fun l hl => by rw [eqC l hl, Nat.choose_one_right]] at h
      have all : ((X.erase i).powersetCard 1).filter
          (fun p => ∃ l : F, l ≠ 0 ∧ ∀ a ∈ p, om (pt (ec j) a) (dir i) = l) =
          (X.erase i).powersetCard 1 := by
        refine filter_true_of_mem fun p hp => ?_
        obtain ⟨sub, one⟩ := mem_powersetCard.1 hp
        obtain ⟨a, rfl⟩ := card_eq_one.1 one
        obtain ⟨ai, aX⟩ := mem_erase.1 (sub (mem_singleton_self a))
        refine ⟨_, ?_, fun x hx => by rw [mem_singleton.1 hx]⟩
        rw [pt, om_smul_left]
        exact mul_ne_zero (ec0 j a aX) fun h => ai (om_dir.1 h)
      rw [all, card_powersetCard, Nat.choose_one_right, card_erase_of_mem iX, Xcard] at h
      omega
    have three : ∀ l ∈ univ.erase (0 : F), (R i j l).card ≤ 3 ∧ (C i j l).card ≤ 3 := by
      intro l hl
      have l0 := (mem_erase.1 hl).1
      constructor
      · by_contra big
        obtain ⟨s, sR, s4⟩ := exists_subset_card_eq (show 4 ≤ (R i j l).card by omega)
        obtain ⟨a, b, d, e, ab, ad, ae, bd, be, de, rfl⟩ := card_eq_four.1 s4
        have val : ∀ x ∈ ({a, b, d, e} : Finset (Option F)), om (pt (c i) x) (dir j) = l :=
          fun x hx => (mem_filter.1 (sR hx)).2
        have dep : ∀ x, om (pt (c i) x) (dir j) = l → a ≠ b →
            Dep F (dir i, pt (c i) a) (dir i, pt (c i) b) (dir i, pt (c i) x) := by
          intro x hx _
          have ha := val a (by simp)
          have hb := val b (by simp)
          have line : ∀ y, om (pt (c i) y) (dir j) = l →
              ∃ s : F, pt (c i) y - pt (c i) a = s • dir j := by
            intro y hy
            refine (om_eq_zero_iff (dir_ne_zero j)).1 ?_
            rw [om_swap, om_sub_left, hy, ha, sub_self, neg_zero]
          obtain ⟨sb, hsb⟩ := line b hb
          obtain ⟨sx, hsx⟩ := line x hx
          have sb0 : sb ≠ 0 := fun h => pt_sub_ne_zero (c0 i iT b) ab.symm (by rw [hsb, h, zero_smul])
          refine ⟨sx - sb, -sx, sb, Prod.ext ?_ ?_, .inr (.inr sb0)⟩
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero]
            module
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
            rw [sub_eq_iff_eq_add] at hsb hsx
            rw [hsb, hsx]
            module
        exact rowLine i iT a b d e (by simp [ab, ad, ae, bd, be, de]) (dep d (val d (by simp)) ab)
          (dep e (val e (by simp)) ab)
      · by_contra big
        obtain ⟨s, sC, s4⟩ := exists_subset_card_eq (show 4 ≤ (C i j l).card by omega)
        obtain ⟨a, b, d, e, ab, ad, ae, bd, be, de, rfl⟩ := card_eq_four.1 s4
        have val : ∀ x ∈ ({a, b, d, e} : Finset (Option F)),
            x ∉ T ∧ om (pt (ec j) x) (dir i) = l := by
          intro x hx
          obtain ⟨xX, h⟩ := mem_filter.1 (sC hx)
          exact ⟨(memX x).1 xX, h⟩
        -- four column points on an affine line, against any point of `T`
        have line : ∀ y ∈ ({a, b, d, e} : Finset (Option F)),
            ∃ s : F, pt (ec j) y - pt (ec j) a = s • dir i := by
          intro y hy
          refine (om_eq_zero_iff (dir_ne_zero i)).1 ?_
          rw [om_swap, om_sub_left, (val y hy).2, (val a (by simp)).2, sub_self, neg_zero]
        obtain ⟨sb, hsb⟩ := line b (by simp)
        have sb0 : sb ≠ 0 := fun h =>
          pt_sub_ne_zero (ec0 j b ((memX b).2 (val b (by simp)).1)) ab.symm (by
            rw [hsb, h, zero_smul])
        have dep : ∀ x ∈ ({a, b, d, e} : Finset (Option F)),
            Dep F (pt (ec j) a, dir j) (pt (ec j) b, dir j) (pt (ec j) x, dir j) := by
          intro x hx
          obtain ⟨sx, hsx⟩ := line x hx
          refine ⟨sx - sb, -sx, sb, Prod.ext ?_ ?_, .inr (.inr sb0)⟩
          · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_zero]
            rw [sub_eq_iff_eq_add] at hsb hsx
            rw [hsb, hsx]
            module
          · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_zero]
            module
        exact colFour j a (val a (by simp)).1 b (val b (by simp)).1 d (val d (by simp)).1 e
          (val e (by simp)).1 (by simp [ab, ad, ae, bd, be, de]) (dep d (by simp)) (dep e (by simp))
    have pairs : ∑ l ∈ univ.erase (0 : F), ((R i j l).card + (C i j l).card) = 2 * q - 3 := by
      rw [sum_add_distrib, rowSum, colSum]
      omega
    have each : ∀ l ∈ univ.erase (0 : F), (R i j l).card + (C i j l).card +
        ((R i j l).card.choose 3 + (C i j l).card.choose 3) ≤
        (R i j l).card.choose 2 + (C i j l).card.choose 2 + 1 := by
      intro l hl
      have small : ∀ m ≤ 3, m + m.choose 3 ≤ m.choose 2 + 1 := by decide
      obtain ⟨h1, h2⟩ := three l hl
      rcases disj l hl with h | h <;> rw [h] <;> simp [small _ h1, small _ h2]
    have total := sum_le_sum each
    rw [sum_add_distrib, pairs,
      sum_add_distrib (f := fun l => (R i j l).card.choose 2 + (C i j l).card.choose 2),
      sum_const, units, smul_eq_mul, mul_one] at total
    simp only [hP, hJ]
    omega
  -- pairs and triples of equal values, row by row and column by column
  set rowP : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), (R i j l).card.choose 2 with hrowP
  set colP : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), (C i j l).card.choose 2 with hcolP
  set rowJ : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), (R i j l).card.choose 3 with hrowJ
  set colJ : Option F → Option F → ℕ := fun i j =>
    ∑ l ∈ univ.erase (0 : F), (C i j l).card.choose 3 with hcolJ
  have rowP_eq : ∀ i j, rowP i j =
      ((univ.powersetCard 2).filter fun p => Same (c i) j p).card := fun i j => by
    have h := sum_choose univ (fun b => om (pt (c i) b) (dir j)) 2 two_pos
    refine h.trans (congrArg card ?_)
    ext p
    simp only [mem_filter]
    rfl
  have colP_eq : ∀ i j, colP i j =
      ((X.powersetCard 2).filter fun p => Same (ec j) i p).card := fun i j => by
    have h := sum_choose X (fun a => om (pt (ec j) a) (dir i)) 2 two_pos
    refine h.trans (congrArg card ?_)
    ext p
    simp only [mem_filter]
    rfl
  have rowJ_eq : ∀ i j, rowJ i j =
      ((univ.powersetCard 3).filter fun p => Same (c i) j p).card := fun i j => by
    have h := sum_choose univ (fun b => om (pt (c i) b) (dir j)) 3 three_pos
    refine h.trans (congrArg card ?_)
    ext p
    simp only [mem_filter]
    rfl
  have colJ_eq : ∀ i j, colJ i j =
      ((X.powersetCard 3).filter fun p => Same (ec j) i p).card := fun i j => by
    have h := sum_choose X (fun a => om (pt (ec j) a) (dir i)) 3 three_pos
    refine h.trans (congrArg card ?_)
    ext p
    simp only [mem_filter]
    rfl
  -- in a row every pair is counted exactly once
  have rowPairs : ∀ i ∈ X, ∑ j, rowP i j = (q + 1).choose 2 := by
    intro i iX
    have iT := (memX i).1 iX
    rw [sum_congr rfl fun j _ => (rowP_eq i j).trans (card_filter _ _), sum_comm]
    have one : ∀ p ∈ (univ : Finset (Option F)).powersetCard 2,
        (∑ j, if Same (c i) j p then 1 else 0) = 1 := by
      intro p hp
      obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 (mem_powersetCard.1 hp).2
      obtain ⟨z0, -, hz⟩ := same_pair (c0 i iT a) (c0 i iT b) ab
      simp only [hz, sum_ite_eq' univ z0 fun _ => 1, mem_univ, ite_true]
    rw [sum_congr rfl one, sum_const, smul_eq_mul, mul_one, card_powersetCard, card_univ, dirs]
  set bad : Option F → Finset (Finset (Option F)) := fun j =>
    (X.powersetCard 2).filter fun p => ∀ i ∈ X, ¬Same (ec j) i p with hbad
  have colPairs : ∀ j, (∑ i ∈ X, colP i j) + (bad j).card = (q - 2).choose 2 := by
    intro j
    rw [sum_congr rfl fun i _ => (colP_eq i j).trans (card_filter _ _), sum_comm]
    have one : ∀ p ∈ X.powersetCard 2, (∑ i ∈ X, if Same (ec j) i p then 1 else 0) +
        (if ∀ i ∈ X, ¬Same (ec j) i p then 1 else 0) = 1 := by
      intro p hp
      obtain ⟨sub, two⟩ := mem_powersetCard.1 hp
      obtain ⟨a, b, ab, rfl⟩ := card_eq_two.1 two
      obtain ⟨z0, -, hz⟩ := same_pair (ec0 j a (sub (by simp))) (ec0 j b (sub (by simp))) ab
      simp only [hz, sum_ite_eq' X z0 fun _ => 1]
      by_cases h : z0 ∈ X
      · rw [ite_eq_left h, ite_eq_right fun k => k z0 h rfl]
      · rw [ite_eq_right h, ite_eq_left (show ∀ i ∈ X, ¬i = z0 from fun i iX he => h (he ▸ iX))]
    rw [show (bad j).card = ∑ p ∈ X.powersetCard 2,
        (if ∀ i ∈ X, ¬Same (ec j) i p then 1 else 0) from card_filter _ _,
      ← sum_add_distrib, sum_congr rfl one, sum_const, smul_eq_mul, mul_one, card_powersetCard,
      Xcard]
  have rowTri : ∀ i ∈ X, t ≤ ∑ j, rowJ i j := by
    intro i iX
    have h := row_trisecants (hq ▸ odd) i (c i) (c0 i ((memX i).1 iX))
    rw [hq] at h
    rw [sum_congr rfl fun j _ => rowJ_eq i j]
    omega
  have colTri : ∀ j, t ≤ 1 + (∑ i ∈ X, colJ i j) + (bad j).card := by
    intro j
    have h := column_trisecants (hq ▸ odd) T T3 X memX j (ec j) (ec0 j) (colLine j) (bad j) rfl
    rw [hq] at h
    rw [sum_congr rfl fun i _ => colJ_eq i j]
    omega
  -- add up
  have total : ∑ i ∈ X, ∑ j, (q - 2 + J i j) ≤ ∑ i ∈ X, ∑ j, P i j :=
    sum_le_sum fun i iX => sum_le_sum fun j _ => lower i iX j
  have Jsplit : ∀ i j, J i j = rowJ i j + colJ i j := fun i j => sum_add_distrib
  have Psplit : ∀ i j, P i j = rowP i j + colP i j := fun i j => sum_add_distrib
  simp only [Jsplit, Psplit, sum_add_distrib, sum_const, card_univ, dirs, Xcard, smul_eq_mul]
    at total
  have rowPsum : ∑ i ∈ X, ∑ j, rowP i j = (q - 2) * (q + 1).choose 2 := by
    rw [sum_congr rfl rowPairs, sum_const, Xcard, smul_eq_mul]
  have rowJsum : (q - 2) * t ≤ ∑ i ∈ X, ∑ j, rowJ i j := by
    have := card_nsmul_le_sum X (fun i => ∑ j, rowJ i j) t rowTri
    rwa [Xcard, smul_eq_mul] at this
  have colsum : (∑ i ∈ X, ∑ j, colP i j) + (q + 1) * t ≤
      (∑ i ∈ X, ∑ j, colJ i j) + (q + 1) * (q - 2).choose 2 + (q + 1) := by
    rw [sum_comm (f := colP), sum_comm (f := colJ)]
    have each : ∀ j, (∑ i ∈ X, colP i j) + t ≤ (∑ i ∈ X, colJ i j) + (q - 2).choose 2 + 1 := by
      intro j
      have := colPairs j
      have := colTri j
      omega
    have := sum_le_sum fun j (_ : j ∈ (univ : Finset (Option F))) => each j
    simpa only [sum_add_distrib, sum_const, card_univ, dirs, smul_eq_mul, mul_one] using this
  have two : ∀ n : ℕ, 2 * (n + 1).choose 2 = (n + 1) * n := by
    intro n
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.mul_div_cancel' (by
      have := Nat.even_mul_succ_self n
      rw [mul_comm] at this
      exact this.two_dvd)
  have t3 : q ≤ 3 * t := by omega
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 5 := ⟨q - 5, by omega⟩
  have c1 := two (m + 5)
  have c2 := two (m + 2)
  have e1 : m + 5 - 2 = m + 2 + 1 := by omega
  rw [e1] at total rowPsum rowJsum colsum
  have key : (m + 3) * (m + 6) * (m + 3) + (m + 3) * t + (m + 6) * t ≤
      (m + 3) * (m + 5 + 1).choose 2 + (m + 6) * (m + 2 + 1).choose 2 + (m + 6) := by
    have expand : (m + 3) * ((m + 5 + 1) * (m + 2 + 1)) = (m + 3) * (m + 6) * (m + 3) := by ring
    rw [show m + 2 + 1 = m + 3 from rfl] at total rowPsum rowJsum colsum ⊢
    have expand' : (m + 3) * ((m + 5 + 1) * (m + 3)) = (m + 3) * (m + 6) * (m + 3) := by ring
    rw [expand'] at total
    linarith
  rcases m with _ | m
  · have : t = 2 := by omega
    rw [this] at key
    revert key
    decide
  · nlinarith

/-! ### From a partial ovoid to the array -/

/-- The symplectic form as the sum of two plane forms. -/
def form (x y : (F × F) × (F × F)) : F := om x.1 y.1 + om x.2 y.2

/-- Pairwise nonorthogonal nonzero vectors. -/
structure Partial (J : Finset ((F × F) × (F × F))) : Prop where
  nonzero : ∀ o ∈ J, o ≠ 0
  apart : ∀ o ∈ J, ∀ o' ∈ J, o ≠ o' → form o o' ≠ 0

omit [Fintype F] in
theorem form_self (x : (F × F) × (F × F)) : form x x = 0 := by unfold form om; ring

omit [Fintype F] in
theorem form_swap (x y : (F × F) × (F × F)) : form x y = -form y x := by
  unfold form om; ring

omit [Fintype F] in
theorem form_add_left (x y z : (F × F) × (F × F)) : form (x + y) z = form x z + form y z := by
  simp only [form, om, Prod.fst_add, Prod.snd_add]; ring

omit [Fintype F] in
theorem form_add_right (x y z : (F × F) × (F × F)) : form x (y + z) = form x y + form x z := by
  simp only [form, om, Prod.fst_add, Prod.snd_add]; ring

omit [Fintype F] in
theorem form_smul_left (c : F) (x y : (F × F) × (F × F)) : form (c • x) y = c * form x y := by
  simp only [form, om, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

omit [Fintype F] in
theorem form_smul_right (c : F) (x y : (F × F) × (F × F)) : form x (c • y) = c * form x y := by
  simp only [form, om, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

omit [Fintype F] in
theorem form_nondeg {x : (F × F) × (F × F)} (h : ∀ y, form x y = 0) : x = 0 := by
  have h1 := h ((0, 1), 0)
  have h2 := h ((1, 0), 0)
  have h3 := h (0, (0, 1))
  have h4 := h (0, (1, 0))
  simp [form, om] at h1 h2 h3 h4
  exact Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h4)

omit [Field F] in
theorem card_space : Fintype.card ((F × F) × (F × F)) = Fintype.card F ^ 4 := by
  simp only [Fintype.card_prod]; ring

/-- **A symplectic frame** through any two nonorthogonal vectors. -/
theorem frame (u1 u2 : (F × F) × (F × F)) (h : form u1 u2 = 1) :
    ∃ φ : ((F × F) × (F × F)) ≃ₗ[F] ((F × F) × (F × F)),
      φ ((1, 0), 0) = u1 ∧ φ ((0, 1), 0) = u2 ∧ ∀ x y, form (φ x) (φ y) = form x y := by
  have h21 : form u2 u1 = -1 := by rw [form_swap, h]
  set pr : (F × F) × (F × F) → (F × F) × (F × F) :=
    fun v => v + (-form v u2) • u1 + form v u1 • u2 with hpr
  have pr1 : ∀ v, form (pr v) u1 = 0 := fun v => by
    simp only [hpr, form_add_left, form_smul_left, form_self, h21]; ring
  have pr2 : ∀ v, form (pr v) u2 = 0 := fun v => by
    simp only [hpr, form_add_left, form_smul_left, form_self, h]; ring
  obtain ⟨e, he⟩ : ∃ e, pr e ≠ 0 := by
    by_contra all
    push Not at all
    have surj : Function.Surjective fun p : F × F => p.1 • u1 + p.2 • u2 := by
      intro v
      refine ⟨(form v u2, -form v u1), ?_⟩
      have := all v
      simp only [hpr] at this
      rw [eq_comm, ← sub_eq_zero]
      calc v - (form v u2 • u1 + (-form v u1) • u2)
          = v + (-form v u2) • u1 + form v u1 • u2 := by module
        _ = 0 := this
    have := Fintype.card_le_of_surjective _ surj
    rw [card_space, Fintype.card_prod, ← pow_two] at this
    exact absurd this (not_le.2 (Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)))
  set w1 := pr e with hw1
  obtain ⟨v, hv⟩ : ∃ v, form w1 v ≠ 0 := by
    by_contra k
    push Not at k
    exact he (form_nondeg k)
  have pv : form w1 (pr v) = form w1 v := by
    have b1 : form w1 u1 = 0 := pr1 e
    have b2 : form w1 u2 = 0 := pr2 e
    simp only [hpr, form_add_right, form_smul_right, b1, b2, mul_zero, add_zero]
  set w2 := (form w1 v)⁻¹ • pr v with hw2
  have a12 : form w1 w2 = 1 := by
    rw [hw2, form_smul_right, pv, inv_mul_cancel₀ hv]
  have a21 : form w2 w1 = -1 := by rw [form_swap, a12]
  have b11 : form w1 u1 = 0 := pr1 e
  have b12 : form w1 u2 = 0 := pr2 e
  have b21 : form w2 u1 = 0 := by rw [hw2, form_smul_left, pr1, mul_zero]
  have b22 : form w2 u2 = 0 := by rw [hw2, form_smul_left, pr2, mul_zero]
  have c11 : form u1 w1 = 0 := by rw [form_swap, b11, neg_zero]
  have c21 : form u2 w1 = 0 := by rw [form_swap, b12, neg_zero]
  have c12 : form u1 w2 = 0 := by rw [form_swap, b21, neg_zero]
  have c22 : form u2 w2 = 0 := by rw [form_swap, b22, neg_zero]
  set f : ((F × F) × (F × F)) →ₗ[F] ((F × F) × (F × F)) :=
    (LinearMap.fst F F F ∘ₗ LinearMap.fst F (F × F) (F × F)).smulRight u1 +
    (LinearMap.snd F F F ∘ₗ LinearMap.fst F (F × F) (F × F)).smulRight u2 +
    (LinearMap.fst F F F ∘ₗ LinearMap.snd F (F × F) (F × F)).smulRight w1 +
    (LinearMap.snd F F F ∘ₗ LinearMap.snd F (F × F) (F × F)).smulRight w2 with hf
  have fval : ∀ x, f x = x.1.1 • u1 + x.1.2 • u2 + x.2.1 • w1 + x.2.2 • w2 := fun x => by
    simp [hf]
  have pres : ∀ x y, form (f x) (f y) = form x y := by
    intro x y
    simp only [fval, form_add_left, form_add_right, form_smul_left, form_smul_right, form_self,
      h, h21, a12, a21, b11, b12, b21, b22, c11, c12, c21, c22]
    simp only [form, om]
    ring
  have inj : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => form_nondeg fun y => ?_
    rw [← pres, hx]
    simp [form, om]
  refine ⟨LinearEquiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩, ?_, ?_, pres⟩
  · change f ((1, 0), 0) = u1
    simp [fval]
  · change f ((0, 1), 0) = u2
    simp [fval]

omit [Fintype F] in
/-- Nonorthogonal vectors are independent. -/
theorem pair_indep {x y : (F × F) × (F × F)} (h : form x y ≠ 0) (α β : F)
    (e : α • x + β • y = 0) : α = 0 ∧ β = 0 := by
  have zl : ∀ z : (F × F) × (F × F), form 0 z = 0 := fun z => by simp [form, om]
  have zr : ∀ z : (F × F) × (F × F), form z 0 = 0 := fun z => by simp [form, om]
  have h1 := congrArg (fun v => form v y) e
  have h2 := congrArg (fun v => form x v) e
  simp only [form_add_left, form_smul_left, form_self, mul_zero, add_zero, zl] at h1
  simp only [form_add_right, form_smul_right, form_self, mul_zero, zero_add, zr] at h2
  exact ⟨(mul_eq_zero.1 h1).resolve_right h, (mul_eq_zero.1 h2).resolve_right h⟩

/-- The vectors orthogonal to a nonzero vector number `q³`. -/
theorem card_perp {z : (F × F) × (F × F)} (z0 : z ≠ 0) :
    (univ.filter fun v => form v z = 0).card = Fintype.card F ^ 3 := by
  set f : ((F × F) × (F × F)) →ₗ[F] F :=
    { toFun := fun v => form v z
      map_add' := fun a b => form_add_left a b z
      map_smul' := fun c a => form_smul_left c a z } with hf
  have f0 : f ≠ 0 := fun h => z0 <| form_nondeg fun y => by
    rw [form_swap, show form y z = 0 from LinearMap.congr_fun h y, neg_zero]
  have := Module.card_eq_pow_finrank (K := F) (V := LinearMap.ker f)
  rw [rank f f0] at this
  rw [← this, ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivRight fun v => by
    rw [mem_filter, LinearMap.mem_ker]; simp [hf])

/-- The vectors orthogonal to two nonorthogonal vectors number `q²`. -/
theorem card_perp_two {u v : (F × F) × (F × F)} (h : form u v ≠ 0) :
    (univ.filter fun z => form u z = 0 ∧ form v z = 0).card = Fintype.card F ^ 2 := by
  obtain ⟨φ, f1, f2, pres⟩ := frame u ((form u v)⁻¹ • v) (by
    rw [form_smul_right, inv_mul_cancel₀ h])
  have eq : (univ.filter fun z => form u z = 0 ∧ form v z = 0) =
      univ.image fun b : F × F => φ (0, b) := by
    ext z
    obtain ⟨x, rfl⟩ := φ.surjective z
    have e1 : form u (φ x) = x.1.2 := by
      rw [← f1, pres]; simp [form, om]
    have e2 : form v (φ x) = -(form u v) * x.1.1 := by
      have hv : v = form u v • φ ((0, 1), 0) := by rw [f2, smul_inv_smul₀ h]
      have e : form v (φ x) = form (form u v • φ ((0, 1), 0)) (φ x) :=
        congrArg (fun y => form y (φ x)) hv
      rw [e, form_smul_left, pres]
      simp [form, om]
      ring
    simp only [mem_filter, mem_univ, true_and, mem_image, e1, e2, neg_mul, neg_eq_zero,
      mul_eq_zero, h, false_or, φ.injective.eq_iff]
    constructor
    · rintro ⟨a, b⟩
      exact ⟨x.2, Prod.ext (Prod.ext b.symm a.symm) rfl⟩
    · rintro ⟨b, rfl⟩
      exact ⟨rfl, rfl⟩
  rw [eq, card_image_of_injective _ fun a b h => (Prod.ext_iff.1 (φ.injective h)).2,
    card_univ, Fintype.card_prod, pow_two]

/-- A vector off the lines of the members is orthogonal to at most `q + 1` of them. -/
theorem perp_le {J : Finset ((F × F) × (F × F))} (hJ : Partial J) {z : (F × F) × (F × F)}
    (z0 : z ≠ 0) (off : ∀ o ∈ J, ∀ c : F, o ≠ c • z) :
    (J.filter fun o => form o z = 0).card ≤ Fintype.card F + 1 := by
  set A := J.filter fun o => form o z = 0 with hA
  set L : Finset ((F × F) × (F × F)) := univ.image fun c : F => c • z with hL
  set P : Finset ((F × F) × (F × F)) := univ.filter fun v => form v z = 0 with hP
  have Lcard : L.card = Fintype.card F := by
    rw [hL, card_image_of_injective _ (smul_left_injective F z0), card_univ]
  have LP : L ⊆ P := by
    intro v hv
    obtain ⟨c, -, rfl⟩ := mem_image.1 hv
    exact mem_filter.2 ⟨mem_univ _, by rw [form_smul_left, form_self, mul_zero]⟩
  have count : (A ×ˢ (univ.erase (0 : F) ×ˢ (univ : Finset F))).card ≤ (P \ L).card := by
    refine card_le_card_of_injOn (fun t => t.2.1 • t.1 + t.2.2 • z) (fun t ht => ?_)
      fun t ht t' ht' e => ?_
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_erase, mem_univ, and_true] at ht
      obtain ⟨tA, c0⟩ := ht
      obtain ⟨oJ, oz⟩ := mem_filter.1 tA
      refine mem_coe.2 (mem_sdiff.2 ⟨mem_filter.2 ⟨mem_univ _, ?_⟩, fun h => ?_⟩)
      · rw [form_add_left, form_smul_left, form_smul_left, oz, form_self, mul_zero, mul_zero,
          add_zero]
      obtain ⟨d, -, hd⟩ := mem_image.1 h
      refine off _ oJ (t.2.1⁻¹ * (d - t.2.2)) ?_
      rw [mul_smul, sub_smul, hd, add_sub_cancel_right, inv_smul_smul₀ c0]
    · simp only [coe_product, Set.mem_prod, mem_coe, mem_erase, mem_univ, and_true] at ht ht'
      obtain ⟨tA, c0⟩ := ht
      obtain ⟨tA', c0'⟩ := ht'
      obtain ⟨oJ, oz⟩ := mem_filter.1 tA
      obtain ⟨oJ', oz'⟩ := mem_filter.1 tA'
      change t.2.1 • t.1 + t.2.2 • z = t'.2.1 • t'.1 + t'.2.2 • z at e
      have oo : t.1 = t'.1 := by
        by_contra ne
        have h1 := congrArg (fun v => form t.1 v) e
        simp only [form_add_right, form_smul_right, form_self, oz, mul_zero,
          add_zero] at h1
        exact (mul_eq_zero.1 h1.symm).elim c0' (hJ.apart _ oJ _ oJ' ne)
      rw [← oo] at e
      have ind : (t.2.1 - t'.2.1) • t.1 + (t.2.2 - t'.2.2) • z = 0 := by
        rw [← sub_eq_zero] at e
        rw [← e]
        module
      have first : t.2.1 = t'.2.1 := by
        by_contra ne
        have ne' := sub_ne_zero.2 ne
        refine off _ oJ ((t.2.1 - t'.2.1)⁻¹ * -(t.2.2 - t'.2.2)) ?_
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left ind, inv_smul_smul₀ ne']
      rw [first, sub_self, zero_smul, zero_add] at ind
      have second := sub_eq_zero.1 ((smul_eq_zero.1 ind).resolve_right z0)
      exact Prod.ext oo (Prod.ext first second)
  rw [card_product, card_product, card_erase_of_mem (mem_univ _), card_univ,
    card_sdiff_of_subset LP, Lcard, card_perp z0] at count
  have q1 := Fintype.one_lt_card (α := F)
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm] at count ⊢
  have e1 : (m + 2) ^ 3 - (m + 2) = (m + 3) * ((m + 2 - 1) * (m + 2)) := by
    rw [show m + 2 - 1 = m + 1 from rfl]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [e1] at count
  exact Nat.le_of_mul_le_mul_right count (Nat.mul_pos (by omega) (by omega))

/-- **A line carries few members**: `n + qk ≤ (q + 1)²` for a line with `k ≥ 2` of them. -/
theorem line_bound {J : Finset ((F × F) × (F × F))} (hJ : Partial J) {o1 o2 : (F × F) × (F × F)}
    (h1 : o1 ∈ J) (h2 : o2 ∈ J) (ne : o1 ≠ o2) (S : Finset ((F × F) × (F × F))) (SJ : S ⊆ J)
    (span : ∀ o ∈ S, ∃ α β : F, o = α • o1 + β • o2) :
    J.card + Fintype.card F * S.card ≤ (Fintype.card F + 1) ^ 2 := by
  have h12 := hJ.apart _ h1 _ h2 ne
  obtain ⟨φ, f1, f2, pres⟩ := frame o1 ((form o1 o2)⁻¹ • o2) (by
    rw [form_smul_right, inv_mul_cancel₀ h12])
  have o2e : o2 = form o1 o2 • φ ((0, 1), 0) := by rw [f2, smul_inv_smul₀ h12]
  set q := Fintype.card F with hq
  set Z : Finset (F × F) := univ.erase 0 with hZ
  have Zcard : Z.card = q ^ 2 - 1 := by
    rw [hZ, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_prod, pow_two]
  set w : F × F → (F × F) × (F × F) := fun b => φ (0, b) with hw
  have w0 : ∀ b ∈ Z, w b ≠ 0 := fun b hb h => (mem_erase.1 hb).1 (by
    have := φ.injective (h.trans φ.map_zero.symm)
    exact (Prod.ext_iff.1 this).2)
  have w1 : ∀ b, form o1 (w b) = 0 := fun b => by
    rw [← f1, pres]; simp [form, om]
  have w2 : ∀ b, form o2 (w b) = 0 := fun b => by
    rw [o2e, form_smul_left, pres]; simp [form, om]
  have off : ∀ b ∈ Z, ∀ o ∈ J, ∀ c : F, o ≠ c • w b := by
    intro b hb o oJ c e
    have key : ∀ x ∈ J, form x (w b) = 0 → x = o := by
      intro x xJ hx
      by_contra ne'
      refine hJ.apart x xJ o oJ ne' ?_
      rw [e, form_smul_right, hx, mul_zero]
    exact ne ((key o1 h1 (w1 b)).trans (key o2 h2 (w2 b)).symm)
  have upper : ∑ b ∈ Z, (J.filter fun o => form o (w b) = 0).card ≤ Z.card * (q + 1) := by
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun b hb => perp_le hJ (w0 b hb) (off b hb)
  have swap : ∑ b ∈ Z, (J.filter fun o => form o (w b) = 0).card =
      ∑ o ∈ J, (Z.filter fun b => form o (w b) = 0).card := by
    simp only [card_filter]
    exact sum_comm
  have inside : ∀ o ∈ S, (q ^ 2 - 1) = (Z.filter fun b => form o (w b) = 0).card := by
    intro o oS
    obtain ⟨α, β, rfl⟩ := span o oS
    rw [filter_true_of_mem fun b _ => by
      rw [form_add_left, form_smul_left, form_smul_left, w1, w2, mul_zero, mul_zero, add_zero],
      Zcard]
  have outside : ∀ o ∈ J, q - 1 ≤ (Z.filter fun b => form o (w b) = 0).card := by
    intro o _
    obtain ⟨x, rfl⟩ := φ.surjective o
    have val : ∀ b, form (φ x) (w b) = om x.2 b := fun b => by
      rw [hw, pres]; simp [form, om]
    obtain ⟨d, d0, dv⟩ : ∃ d : F × F, d ≠ 0 ∧ om x.2 d = 0 := by
      by_cases hx : x.2 = 0
      · exact ⟨(1, 0), by simp [Prod.ext_iff], by simp [hx, om]⟩
      · exact ⟨x.2, hx, om_self _⟩
    have sub : (univ.erase (0 : F)).image (fun c => c • d) ⊆
        Z.filter fun b => form (φ x) (w b) = 0 := by
      intro b hb
      obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
      refine mem_filter.2 ⟨mem_erase.2 ⟨smul_ne_zero (mem_erase.1 hc).1 d0, mem_univ _⟩, ?_⟩
      rw [val, om_smul_right, dv, mul_zero]
    have := card_le_card sub
    rwa [card_image_of_injective _ (smul_left_injective F d0), card_erase_of_mem (mem_univ _),
      card_univ] at this
  have lower : S.card * (q ^ 2 - 1) + (J.card - S.card) * (q - 1) ≤
      ∑ o ∈ J, (Z.filter fun b => form o (w b) = 0).card := by
    rw [← sum_sdiff SJ, add_comm]
    refine Nat.add_le_add ?_ ?_
    · rw [← card_sdiff_of_subset SJ, ← smul_eq_mul, ← sum_const]
      exact sum_le_sum fun o ho => outside o (mem_sdiff.1 ho).1
    · rw [← smul_eq_mul, ← sum_const]
      exact (sum_congr rfl inside).le
  have total := (lower.trans swap.ge).trans upper
  rw [Zcard] at total
  have q1 : 1 < q := Fintype.one_lt_card
  have SJc := card_le_card SJ
  obtain ⟨m, hm⟩ : ∃ m, q = m + 2 := ⟨q - 2, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, J.card = S.card + k := ⟨J.card - S.card, by omega⟩
  have e1 : (m + 2) ^ 2 - 1 = (m + 1) * (m + 3) := Nat.sub_eq_of_eq_add (by ring)
  rw [hm, hk, e1, Nat.add_sub_cancel_left, show m + 2 - 1 = m + 1 from rfl] at total
  rw [hm, hk]
  refine Nat.le_of_mul_le_mul_left (c := m + 1) ?_ (by omega)
  calc (m + 1) * (S.card + k + (m + 2) * S.card)
      = S.card * ((m + 1) * (m + 3)) + k * (m + 1) := by ring
    _ ≤ (m + 1) * (m + 3) * (m + 2 + 1) := total
    _ = (m + 1) * (m + 2 + 1) ^ 2 := by ring

/-- A maximum set of more than `q² - q` points has a line carrying three of them. -/
theorem exists_trisecant (odd : Odd (Fintype.card F)) (five : 5 ≤ Fintype.card F)
    {J : Finset ((F × F) × (F × F))} (hJ : Partial J)
    (maximal : ∀ z, z ≠ 0 → ∃ o ∈ J, form o z = 0)
    (big : Fintype.card F ^ 2 - Fintype.card F < J.card) :
    ∃ o1 ∈ J, ∃ o2 ∈ J, ∃ o3 ∈ J, o1 ≠ o2 ∧ o1 ≠ o3 ∧ o2 ≠ o3 ∧
      ∃ α β : F, o3 = α • o1 + β • o2 := by
  by_contra none
  set q := Fintype.card F with hq
  have q1 : 1 < q := Fintype.one_lt_card
  set L : Finset ((F × F) × (F × F)) :=
    J.biUnion fun o => (univ.erase (0 : F)).image fun c => c • o with hL
  set Z : Finset ((F × F) × (F × F)) := univ \ insert 0 L with hZ
  -- only the trivial multiple of one member is a multiple of another
  have lines : ∀ o ∈ J, ∀ o' ∈ J, ∀ c c' : F, c ≠ 0 → c • o = c' • o' → o = o' := by
    intro o ho o' ho' c c' c0 e
    by_contra ne
    have := pair_indep (hJ.apart _ ho _ ho' ne) c (-c') (by rw [e, neg_smul, add_neg_cancel])
    exact c0 this.1
  have Lcard : L.card = J.card * (q - 1) := by
    rw [hL, card_biUnion]
    · rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun o ho => ?_
      rw [card_image_of_injective _ (smul_left_injective F (hJ.nonzero o ho)),
        card_erase_of_mem (mem_univ _), card_univ]
    intro o ho o' ho' ne
    refine disjoint_left.2 fun v hv hv' => ne ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hv
    obtain ⟨c', -, e⟩ := mem_image.1 hv'
    exact lines o ho o' ho' c c' (mem_erase.1 hc).1 e.symm
  have zeroL : (0 : (F × F) × (F × F)) ∉ L := by
    intro h
    obtain ⟨o, ho, h⟩ := mem_biUnion.1 h
    obtain ⟨c, hc, e⟩ := mem_image.1 h
    exact smul_ne_zero (mem_erase.1 hc).1 (hJ.nonzero o ho) e
  have Zcard : Z.card + (J.card * (q - 1) + 1) = q ^ 4 := by
    rw [hZ, ← Lcard, ← card_insert_of_notMem zeroL, card_sdiff_add_card_eq_card (subset_univ _),
      card_univ, card_space]
  have memZ : ∀ z ∈ Z, z ≠ 0 ∧ ∀ o ∈ J, ∀ c : F, o ≠ c • z := by
    intro z hz
    have h := (mem_sdiff.1 hz).2
    rw [mem_insert, not_or] at h
    refine ⟨h.1, fun o ho c e => h.2 (mem_biUnion.2 ⟨o, ho, mem_image.2 ⟨c⁻¹, ?_, ?_⟩⟩)⟩
    · refine mem_erase.2 ⟨inv_ne_zero fun c0 => hJ.nonzero o ho ?_, mem_univ _⟩
      rw [e, c0, zero_smul]
    · have c0 : c ≠ 0 := fun c0 => hJ.nonzero o ho (by rw [e, c0, zero_smul])
      rw [e, inv_smul_smul₀ c0]
  set a : (F × F) × (F × F) → ℕ := fun z => (J.filter fun o => form o z = 0).card with ha
  have apos : ∀ z ∈ Z, 1 ≤ a z := fun z hz => by
    obtain ⟨o, ho, h⟩ := maximal z (memZ z hz).1
    exact card_pos.2 ⟨o, mem_filter.2 ⟨ho, h⟩⟩
  have ale : ∀ z ∈ Z, a z ≤ q := by
    intro z hz
    obtain ⟨z0, off⟩ := memZ z hz
    have le := perp_le hJ z0 off
    refine Nat.lt_succ_iff.1 (lt_of_le_of_ne le fun eq => ?_)
    set A := J.filter fun o => form o z = 0 with hA
    set f : ((F × F) × (F × F)) →ₗ[F] F :=
      { toFun := fun v => form v z
        map_add' := fun x y => form_add_left x y z
        map_smul' := fun c x => form_smul_left c x z } with hf
    have f0 : f ≠ 0 := fun h => z0 <| form_nondeg fun y => by
      rw [form_swap, show form y z = 0 from LinearMap.congr_fun h y, neg_zero]
    have count := plane_count (F := F) (ι := A) odd (by rw [Fintype.card_coe]; exact eq)
      (fun o => o.1) z (LinearMap.ker f) (rank f f0) (fun o => (mem_filter.1 o.2).2)
      (form_self z) (by
        rintro ⟨o, ho⟩ ⟨o', ho'⟩ ne ⟨α, β, γ, e, nz⟩
        obtain ⟨oJ, oz⟩ := mem_filter.1 ho
        obtain ⟨oJ', oz'⟩ := mem_filter.1 ho'
        have oo : o ≠ o' := fun h => ne (Subtype.ext h)
        change α • z + β • o + γ • o' = 0 at e
        by_cases α0 : α = 0
        · rw [α0, zero_smul, zero_add] at e
          have := pair_indep (hJ.apart _ oJ _ oJ' oo) β γ e
          tauto
        -- otherwise `z` is in the span, and `o` would be orthogonal to `o'`
        have h1 := congrArg (fun v => form o v) e
        have zr : form o (0 : (F × F) × (F × F)) = 0 := by simp [form, om]
        simp only [form_add_right, form_smul_right, oz, form_self, mul_zero, zero_add, zr] at h1
        have γ0 := (mul_eq_zero.1 h1).resolve_right (hJ.apart _ oJ _ oJ' oo)
        rw [γ0, zero_smul, add_zero] at e
        refine off o oJ (β⁻¹ * -α) ?_
        have β0 : β ≠ 0 := fun β0 => by
          rw [β0, zero_smul, add_zero] at e
          exact z0 ((smul_eq_zero.1 e).resolve_left α0)
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_right e, inv_smul_smul₀ β0])
    obtain ⟨s, hs⟩ := card_pos.1 (show 0 < (trisecants F fun o : A => o.1).card by
      change q ≤ 3 * _ at count
      omega)
    obtain ⟨s3, dep⟩ := (mem_trisecants _ s).1 hs
    obtain ⟨x, y, w, xy, xw, yw, rfl⟩ := card_eq_three.1 s3
    obtain ⟨α, β, γ, e, nz⟩ := dep x (by simp) y (by simp) w (by simp) xy xw yw
    have xJ := (mem_filter.1 x.2).1
    have yJ := (mem_filter.1 y.2).1
    have wJ := (mem_filter.1 w.2).1
    have xy' : x.1 ≠ y.1 := fun h => xy (Subtype.ext h)
    have γ0 : γ ≠ 0 := fun γ0 => by
      rw [γ0, zero_smul, add_zero] at e
      have := pair_indep (hJ.apart _ xJ _ yJ xy') α β e
      tauto
    refine none ⟨x.1, xJ, y.1, yJ, w.1, wJ, xy', fun h => xw (Subtype.ext h),
      fun h => yw (Subtype.ext h), γ⁻¹ * -α, γ⁻¹ * -β, ?_⟩
    have : γ • w.1 = (-α) • x.1 + (-β) • y.1 := by
      rw [eq_neg_of_add_eq_zero_right e]
      module
    rw [mul_smul, mul_smul, ← smul_add, ← this, inv_smul_smul₀ γ0]
  -- count the members orthogonal to the points off all the lines
  have one : ∑ z ∈ Z, a z + J.card * q = J.card * q ^ 3 := by
    have swap : ∑ z ∈ Z, a z = ∑ o ∈ J, (Z.filter fun z => form o z = 0).card := by
      simp only [ha, card_filter]
      exact sum_comm
    have each : ∀ o ∈ J, (Z.filter fun z => form o z = 0).card + q = q ^ 3 := by
      intro o ho
      set M : Finset ((F × F) × (F × F)) := univ.image fun c : F => c • o with hM
      set P : Finset ((F × F) × (F × F)) := univ.filter fun v => form v o = 0 with hP
      have MP : M ⊆ P := by
        intro v hv
        obtain ⟨c, -, rfl⟩ := mem_image.1 hv
        exact mem_filter.2 ⟨mem_univ _, by rw [form_smul_left, form_self, mul_zero]⟩
      have eq : (Z.filter fun z => form o z = 0) = P \ M := by
        ext z
        simp only [mem_filter, mem_sdiff, hP, mem_univ, true_and]
        have sym : form o z = 0 ↔ form z o = 0 := by rw [form_swap, neg_eq_zero]
        rw [sym, and_comm]
        refine and_congr_right fun hz => ?_
        simp only [hZ, mem_sdiff, mem_univ, true_and, mem_insert, not_or]
        constructor
        · rintro ⟨z0, zL⟩ h
          obtain ⟨c, -, rfl⟩ := mem_image.1 h
          exact zL (mem_biUnion.2 ⟨o, ho, mem_image.2 ⟨c, mem_erase.2
            ⟨fun c0 => z0 (by rw [c0, zero_smul]), mem_univ _⟩, rfl⟩⟩)
        · intro zM
          refine ⟨fun z0 => zM (mem_image.2 ⟨0, mem_univ _, by rw [z0, zero_smul]⟩), fun zL => ?_⟩
          obtain ⟨o', ho', h⟩ := mem_biUnion.1 zL
          obtain ⟨c, hc, rfl⟩ := mem_image.1 h
          have : o' = o := by
            by_contra ne
            rw [form_smul_left] at hz
            exact (mul_eq_zero.1 hz).elim (mem_erase.1 hc).1 (hJ.apart _ ho' _ ho ne)
          exact zM (mem_image.2 ⟨c, mem_univ _, by rw [this]⟩)
      have Mc : M.card = q := by
        rw [hM, card_image_of_injective _ (smul_left_injective F (hJ.nonzero o ho)), card_univ]
      rw [eq, ← card_perp (hJ.nonzero o ho), ← hP]
      have := card_sdiff_add_card_eq_card MP
      rwa [Mc] at this
    rw [swap, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, sum_congr rfl each, sum_const,
      smul_eq_mul]
  have two : ∑ z ∈ Z, a z * a z + J.card * (J.card - 1) =
      ∑ z ∈ Z, a z + J.card * (J.card - 1) * q ^ 2 := by
    have pairs : ∀ z, a z * a z = a z +
        (J.offDiag.filter fun p => form p.1 z = 0 ∧ form p.2 z = 0).card := by
      intro z
      have : (J.filter fun o => form o z = 0).offDiag =
          J.offDiag.filter fun p => form p.1 z = 0 ∧ form p.2 z = 0 := by
        ext p
        simp only [mem_offDiag, mem_filter]
        tauto
      rw [← this, offDiag_card]
      have := Nat.le_mul_self (a z)
      simp only [ha] at this ⊢
      omega
    have swap : ∑ z ∈ Z, (J.offDiag.filter fun p => form p.1 z = 0 ∧ form p.2 z = 0).card =
        ∑ p ∈ J.offDiag, (Z.filter fun z => form p.1 z = 0 ∧ form p.2 z = 0).card := by
      simp only [card_filter]
      exact sum_comm
    have each : ∀ p ∈ J.offDiag,
        (Z.filter fun z => form p.1 z = 0 ∧ form p.2 z = 0).card + 1 = q ^ 2 := by
      intro p hp
      obtain ⟨h1, h2, ne⟩ := mem_offDiag.1 hp
      have h12 := hJ.apart _ h1 _ h2 ne
      set P := univ.filter fun z => form p.1 z = 0 ∧ form p.2 z = 0 with hP
      have zP : (0 : (F × F) × (F × F)) ∈ P :=
        mem_filter.2 ⟨mem_univ _, by simp [form, om], by simp [form, om]⟩
      have eq : (Z.filter fun z => form p.1 z = 0 ∧ form p.2 z = 0) = P.erase 0 := by
        ext z
        simp only [mem_filter, mem_erase, hP, mem_univ, true_and]
        refine and_congr_left fun hz => ⟨fun h => (memZ z h).1, fun z0 => ?_⟩
        refine mem_sdiff.2 ⟨mem_univ _, fun h => ?_⟩
        rcases mem_insert.1 h with h | h
        · exact z0 h
        obtain ⟨o, ho, h⟩ := mem_biUnion.1 h
        obtain ⟨c, hc, rfl⟩ := mem_image.1 h
        have c0 := (mem_erase.1 hc).1
        have only : ∀ x ∈ J, form x (c • o) = 0 → x = o := by
          intro x xJ hx
          by_contra ne'
          rw [form_smul_right] at hx
          exact (mul_eq_zero.1 hx).elim c0 (hJ.apart _ xJ _ ho ne')
        exact ne ((only _ h1 hz.1).trans (only _ h2 hz.2).symm)
      rw [eq, card_erase_add_one zP, card_perp_two h12]
    have nn : J.card * (J.card - 1) = J.offDiag.card := by
      rw [offDiag_card, Nat.mul_sub_one]
    rw [sum_congr rfl fun z _ => pairs z, sum_add_distrib, swap, nn, add_assoc]
    congr 1
    rw [card_eq_sum_ones J.offDiag, ← sum_add_distrib, sum_congr rfl each, sum_const,
      smul_eq_mul, card_eq_sum_ones J.offDiag]
  have convex : ∑ z ∈ Z, a z * a z + ∑ z ∈ Z, a z * (q - a z) = q * ∑ z ∈ Z, a z := by
    rw [← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun z hz => ?_
    rw [← mul_add, Nat.add_sub_cancel' (ale z hz), mul_comm]
  set n := J.card with hn
  set S1 := ∑ z ∈ Z, a z with hS1
  set S2 := ∑ z ∈ Z, a z * a z with hS2
  set R := ∑ z ∈ Z, a z * (q - a z) with hR
  have nlow : q ^ 2 - q + 1 ≤ n := big
  have qq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have n1 : 1 ≤ n := by omega
  -- the same identities over the integers
  have i1 : (S1 : ℤ) + n * q = n * q ^ 3 := by exact_mod_cast one
  have i2 : (S2 : ℤ) + n * (n - 1) = S1 + n * (n - 1) * q ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ℤ) two
    push_cast [Nat.cast_sub n1] at this
    linear_combination this
  have i3 : (S2 : ℤ) + R = q * S1 := by exact_mod_cast convex
  have i4 : (R : ℤ) = n * ((q : ℤ) ^ 2 - 1) * ((q : ℤ) * (q - 1) - (n - 1)) := by
    linear_combination i3 - i2 + ((q : ℤ) - 1) * i1
  have qz : (5 : ℤ) ≤ q := by exact_mod_cast five
  have nz : (q : ℤ) * (q - 1) + 1 ≤ n := by
    have := (Int.ofNat_le.2 nlow)
    push_cast [Nat.cast_sub qq] at this
    linear_combination this
  have pos : (0 : ℤ) < n * ((q : ℤ) ^ 2 - 1) := by
    have : (0 : ℤ) < n := by exact_mod_cast n1
    exact mul_pos this (by nlinarith)
  have neq : (n : ℤ) = q * (q - 1) + 1 := by
    have : (0 : ℤ) ≤ (q : ℤ) * (q - 1) - (n - 1) :=
      nonneg_of_mul_nonneg_right (i4 ▸ Int.natCast_nonneg R) pos
    omega
  have R0 : R = 0 := by
    have : (R : ℤ) = 0 := by rw [i4, neq]; ring
    exact_mod_cast this
  have all : ∀ z ∈ Z, a z = q := by
    intro z hz
    have h := sum_eq_zero_iff.1 R0 z hz
    have := apos z hz
    have := ale z hz
    rcases mul_eq_zero.1 h with h | h <;> omega
  have S1q : S1 = Z.card * q := by
    rw [hS1, sum_congr rfl all, sum_const, smul_eq_mul]
  have Zz : (Z.card : ℤ) + (n * (q - 1) + 1) = q ^ 4 := by
    have := congrArg (Nat.cast : ℕ → ℤ) Zcard
    push_cast [Nat.cast_sub q1.le] at this
    exact this
  have S1z : (S1 : ℤ) = Z.card * q := by exact_mod_cast S1q
  have Zn : (Z.card : ℤ) = n * ((q : ℤ) ^ 2 - 1) := by
    refine mul_right_cancel₀ (show (q : ℤ) ≠ 0 by omega) ?_
    linear_combination i1 - S1z
  have bad : ((q : ℤ) - 1) * (2 * q - 1) = 0 := by
    rw [Zn, neq] at Zz
    linear_combination -Zz
  rcases mul_eq_zero.1 bad with h | h <;> omega

/-- **Tallini's bound is strict**: a partial ovoid of `W(3,q)`, `q ≥ 5` odd, has at most
`q² - q` points. -/
theorem ovoidNumber_le (odd : Odd (Fintype.card F)) (five : 5 ≤ Fintype.card F) :
    ovoidNumber F ≤ Fintype.card F ^ 2 - Fintype.card F := by
  by_contra big
  rw [not_le] at big
  obtain ⟨I, hI, hI0, hIc⟩ := exists_vectors F
  set ψ : (Fin 4 → F) → (F × F) × (F × F) := fun x => ((x 3, x 0), (x 1, x 2)) with hψ
  have ψform : ∀ x y, form (ψ x) (ψ y) = symp x y := fun x y => by
    simp only [hψ, form, om, symp]; ring
  have ψinj : Function.Injective ψ := by
    intro x y h
    simp only [hψ, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1.2, h.2.1, h.2.2, h.1.1]
  set J := I.image ψ with hJ
  have Jc : J.card = ovoidNumber F := by rw [hJ, card_image_of_injective _ ψinj, hIc]
  have part : Partial J := by
    refine ⟨fun o ho h => ?_, fun o ho o' ho' ne => ?_⟩
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
      refine hI0 x hx (ψinj (h.trans ?_))
      simp [hψ, Prod.ext_iff]
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
      obtain ⟨y, hy, rfl⟩ := mem_image.1 ho'
      rw [ψform]
      exact hI hx hy fun e => ne (by rw [e])
  have maximal : ∀ z, z ≠ 0 → ∃ o ∈ J, form o z = 0 := by
    intro z z0
    by_contra free
    push Not at free
    obtain ⟨w, rfl⟩ : ∃ w, ψ w = z := by
      refine ⟨![z.1.2, z.2.1, z.2.2, z.1.1], ?_⟩
      simp [hψ]
    have wI : w ∉ I := fun h =>
      free (ψ w) (mem_image_of_mem _ h) (form_self _)
    have larger : ((insert w I : Finset (Fin 4 → F)) : Set (Fin 4 → F)).Pairwise
        fun a b => symp a b ≠ 0 := by
      rw [coe_insert]
      refine Set.Pairwise.insert hI fun b hb _ => ?_
      have h := free (ψ b) (mem_image_of_mem _ hb)
      rw [ψform] at h
      exact ⟨by rw [symp_neg_swap]; exact neg_ne_zero.2 h, h⟩
    -- a larger pairwise nonorthogonal set of vectors gives a larger set of points
    have ne0 : ∀ v ∈ insert w I, v ≠ 0 := by
      intro v hv
      rcases mem_insert.1 hv with rfl | hv
      · intro h
        exact z0 (by simp [h, hψ, Prod.ext_iff])
      · exact hI0 v hv
    have le : (insert w I).card ≤ ovoidNumber F := by
      set M : Finset (Fin 4 → F) := insert w I with hM
      set pts : M → Projectivization F (Fin 4 → F) :=
        fun v => Projectivization.mk F v.1 (ne0 v.1 v.2) with hpts
      have rel : ∀ u v : M, u ≠ v → symp (pts u).rep (pts v).rep ≠ 0 := by
        intro u v uv
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F u.1 (ne0 u.1 u.2)
        obtain ⟨d, hd⟩ := Projectivization.exists_smul_eq_mk_rep F v.1 (ne0 v.1 v.2)
        simp only [hpts]
        rw [← hc, ← hd, Units.smul_def, Units.smul_def, symp_smul_left, symp_smul_right]
        exact mul_ne_zero c.ne_zero (mul_ne_zero d.ne_zero
          (larger u.2 v.2 fun e => uv (Subtype.ext e)))
      have inj : Function.Injective pts := by
        intro u v e
        by_contra uv
        exact rel u v uv (by rw [e, symp_self])
      have := card_le_pairMax (r := fun p p' : Projectivization F (Fin 4 → F) =>
        symp p.rep p'.rep ≠ 0) (I := univ.image pts) (by
          intro p hp p' hp' ne
          obtain ⟨u, -, rfl⟩ := mem_image.1 (mem_coe.1 hp)
          obtain ⟨v, -, rfl⟩ := mem_image.1 (mem_coe.1 hp')
          exact rel u v fun e => ne (by rw [e]))
      rwa [card_image_of_injective _ inj, card_univ, Fintype.card_coe] at this
    rw [card_insert_of_notMem wI, hIc] at le
    omega
  obtain ⟨o1, h1, o2, h2, o3, h3, n12, n13, n23, α, β, hspan⟩ :=
    exists_trisecant odd five part maximal (Jc ▸ big)
  set q := Fintype.card F with hq
  have qq : q ≤ q ^ 2 := Nat.le_self_pow two_ne_zero q
  have nlow : q ^ 2 - q + 1 ≤ J.card := Jc ▸ big
  -- no line carries four members
  have nofour : ∀ x ∈ J, ∀ y ∈ J, x ≠ y → ∀ S ⊆ J,
      (∀ o ∈ S, ∃ α β : F, o = α • x + β • y) → S.card ≤ 3 := by
    intro x hx y hy ne S SJ span
    have h := line_bound part hx hy ne S SJ span
    by_contra k
    have h4 : q * 4 ≤ q * S.card := Nat.mul_le_mul_left q (by omega)
    have : q ^ 2 - q + q = q ^ 2 := Nat.sub_add_cancel qq
    have e : (q + 1) ^ 2 = q ^ 2 + 2 * q + 1 := by ring
    rw [← hq] at h
    omega
  -- the frame of the trisecant
  have h12 := part.apart _ h1 _ h2 n12
  obtain ⟨φ, f1, f2, pres⟩ := frame o1 ((form o1 o2)⁻¹ • o2) (by
    rw [form_smul_right, inv_mul_cancel₀ h12])
  set K := J.image φ.symm with hK
  have Kc : K.card = J.card := by rw [hK, card_image_of_injective _ φ.symm.injective]
  have memK : ∀ x, x ∈ K ↔ φ x ∈ J := by
    intro x
    rw [hK, mem_image]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rwa [φ.apply_symm_apply]
    · exact fun h => ⟨φ x, h, φ.symm_apply_apply x⟩
  have Kpart : Partial K := by
    refine ⟨fun o ho h => part.nonzero _ ((memK o).1 ho) (by rw [h, map_zero]),
      fun o ho o' ho' ne => ?_⟩
    rw [← pres]
    exact part.apart _ ((memK o).1 ho) _ ((memK o').1 ho') fun e => ne (φ.injective e)
  set U := K.filter fun x => x.2 = 0 with hU
  have p1 : φ.symm o1 = ((1, 0), 0) := by rw [← f1, φ.symm_apply_apply]
  have p2 : φ.symm o2 = ((0, form o1 o2), 0) := by
    have e : φ ((0, form o1 o2), 0) = o2 := by
      have : (((0 : F), form o1 o2), (0 : F × F)) = form o1 o2 • (((0 : F), (1 : F)), (0 : F × F)) := by
        simp []
      rw [this, map_smul, f2, smul_inv_smul₀ h12]
    exact (congrArg φ.symm e).symm.trans (φ.symm_apply_apply _)
  -- the trisecant has exactly three members
  have U3 : U.card = 3 := by
    have le : U.card ≤ 3 := by
      have := nofour o1 h1 o2 h2 n12 (U.image φ) (fun o ho => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
        exact (memK x).1 (mem_filter.1 hx).1) (fun o ho => by
        obtain ⟨x, hx, rfl⟩ := mem_image.1 ho
        refine ⟨x.1.1, x.1.2 * (form o1 o2)⁻¹, ?_⟩
        have e : x = x.1.1 • ((1, 0), 0) + x.1.2 • ((0, 1), 0) := by
          have h0 := (mem_filter.1 hx).2
          refine Prod.ext (Prod.ext ?_ ?_) ?_
          · simp
          · simp
          · simp [h0]
        conv_lhs => rw [e]
        rw [map_add, map_smul, map_smul, f1, f2, mul_smul])
      rwa [card_image_of_injective _ φ.injective] at this
    have ge : ({φ.symm o1, φ.symm o2, φ.symm o3} : Finset _) ⊆ U := by
      have m : ∀ o ∈ J, (φ.symm o).2 = 0 → φ.symm o ∈ U := fun o ho h =>
        mem_filter.2 ⟨mem_image_of_mem _ ho, h⟩
      simp only [insert_subset_iff, singleton_subset_iff]
      refine ⟨m _ h1 (by rw [p1]), m _ h2 (by rw [p2]), m _ h3 ?_⟩
      rw [hspan, map_add, map_smul, map_smul, p1, p2]
      simp
    have three : ({φ.symm o1, φ.symm o2, φ.symm o3} : Finset _).card = 3 := by
      rw [card_insert_of_notMem, card_pair]
      · exact fun h => n23 (φ.symm.injective h)
      · simp only [mem_insert, mem_singleton, not_or]
        exact ⟨fun h => n12 (φ.symm.injective h), fun h => n13 (φ.symm.injective h)⟩
    have := card_le_card ge
    omega
  have UK : U ⊆ K := filter_subset _ _
  have Udir : ∀ u ∈ U, ∃ c : F, c ≠ 0 ∧ ∃ τ, u = c • (dir τ, (0 : F × F)) := by
    intro u hu
    obtain ⟨uK, u2⟩ := mem_filter.1 hu
    have u1 : u.1 ≠ 0 := fun h => Kpart.nonzero u uK (Prod.ext h u2)
    obtain ⟨c, c0, τ, h⟩ := exists_dir u1
    exact ⟨c, c0, τ, Prod.ext (by simpa using h) (by simpa using u2)⟩
  set T : Finset (Option F) := univ.filter fun τ => ∃ u ∈ U, ∃ c : F, u = c • (dir τ, (0 : F × F))
    with hT
  have Tmem : ∀ τ ∈ T, ∃ u ∈ U, ∃ c : F, c ≠ 0 ∧ u = c • (dir τ, (0 : F × F)) := by
    intro τ hτ
    obtain ⟨u, hu, c, e⟩ := (mem_filter.1 hτ).2
    refine ⟨u, hu, c, fun c0 => Kpart.nonzero u (UK hu) ?_, e⟩
    rw [e, c0, zero_smul]
  have T3 : T.card = 3 := by
    have pick : ∀ u : U, ∃ τ, ∃ c : F, c ≠ 0 ∧ u.1 = c • (dir τ, (0 : F × F)) := fun u => by
      obtain ⟨c, c0, τ, h⟩ := Udir u.1 u.2
      exact ⟨τ, c, c0, h⟩
    choose τ c c0 hc using pick
    have inj : Function.Injective τ := by
      intro u v e
      by_contra uv
      refine Kpart.apart _ (UK u.2) _ (UK v.2) (fun h => uv (Subtype.ext h)) ?_
      rw [hc u, hc v, e, form_smul_left, form_smul_right, form_self, mul_zero, mul_zero]
    have img : T = univ.image τ := by
      ext t
      simp only [hT, mem_filter, mem_univ, true_and, mem_image]
      constructor
      · rintro ⟨u, hu, d, e⟩
        refine ⟨⟨u, hu⟩, ?_⟩
        by_contra ne
        have d0 : d ≠ 0 := fun d0 => Kpart.nonzero u (UK hu) (by rw [e, d0, zero_smul])
        have h := (hc ⟨u, hu⟩).symm.trans e
        have h1' := congrArg (fun v => om v.1 (dir t)) h
        simp only [Prod.smul_fst, om_smul_left, om_self, mul_zero] at h1'
        exact ne (om_dir.1 ((mul_eq_zero.1 h1').resolve_left (c0 _)))
      · rintro ⟨u, rfl⟩
        exact ⟨u.1, u.2, c u, hc u⟩
    rw [img, card_image_of_injective _ inj, card_univ, Fintype.card_coe, U3]
  -- the other members are indexed by a direction off the trisecant and any direction
  have shape : ∀ x ∈ K \ U, ∃ i ∈ univ \ T, ∃ j, ∃ α c : F, α ≠ 0 ∧ c ≠ 0 ∧
      x = α • (dir i, c • dir j) := by
    intro x hx
    obtain ⟨xK, xU⟩ := mem_sdiff.1 hx
    have x2 : x.2 ≠ 0 := fun h => xU (mem_filter.2 ⟨xK, h⟩)
    have x1 : x.1 ≠ 0 := by
      intro h
      have u1 : φ.symm o1 ∈ U := mem_filter.2 ⟨mem_image_of_mem _ h1, by rw [p1]⟩
      refine Kpart.apart x xK _ (UK u1) (fun e => xU (e ▸ u1)) ?_
      rw [p1]
      simp [form, om, h]
    obtain ⟨a, a0, i, hi⟩ := exists_dir x1
    obtain ⟨b, b0, j, hj⟩ := exists_dir x2
    refine ⟨i, mem_sdiff.2 ⟨mem_univ _, fun iT => ?_⟩, j, a, a⁻¹ * b, a0,
      mul_ne_zero (inv_ne_zero a0) b0, Prod.ext (by simpa using hi) ?_⟩
    · obtain ⟨u, hu, c, -, e⟩ := Tmem i iT
      refine Kpart.apart x xK u (UK hu) (fun h => xU (h ▸ hu)) ?_
      rw [e, form_smul_right]
      simp [form, om, hi, dir]
      cases i <;> simp []
    · rw [hj, Prod.smul_snd, smul_smul, mul_inv_cancel_left₀ a0]
  have full : ∀ i ∉ T, ∀ j, ∃ c : F, c ≠ 0 ∧ ∃ x ∈ K \ U, ∃ α : F, α ≠ 0 ∧
      x = α • (dir i, c • dir j) := by
    have pick : ∀ x : (K \ U : Finset _), ∃ p : Option F × Option F, p.1 ∈ univ \ T ∧
        ∃ α c : F, α ≠ 0 ∧ c ≠ 0 ∧ x.1 = α • (dir p.1, c • dir p.2) := by
      intro x
      obtain ⟨i, hi, j, α, c, h⟩ := shape x.1 x.2
      exact ⟨(i, j), hi, α, c, h⟩
    choose p pT α c α0 c0 hp using pick
    have inj : Function.Injective p := by
      intro x y e
      by_contra xy
      refine Kpart.apart _ (mem_sdiff.1 x.2).1 _ (mem_sdiff.1 y.2).1 (fun h => xy (Subtype.ext h)) ?_
      rw [hp x, hp y, e, form_smul_left, form_smul_right]
      simp [form, om_self, om_smul_left, om_smul_right]
    have img : univ.image p = (univ \ T) ×ˢ univ := by
      refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
      · obtain ⟨x, -, rfl⟩ := mem_image.1 ht
        exact mem_product.2 ⟨pT x, mem_univ _⟩
      rw [card_product, card_image_of_injective _ inj]
      simp only [card_univ, Fintype.card_coe, card_sdiff_of_subset UK,
        card_sdiff_of_subset (subset_univ T), Fintype.card_option, T3, U3, Kc, ← hq]
      obtain ⟨m, hm⟩ : ∃ m, q = m + 5 := ⟨q - 5, by omega⟩
      have e1 : (m + 5) ^ 2 - (m + 5) = (m + 5) * (m + 4) := Nat.sub_eq_of_eq_add (by ring)
      have e2 : (m + 5 + 1 - 3) * (m + 5 + 1) + 2 = (m + 5) * (m + 4) - 0 := by
        rw [show m + 5 + 1 - 3 = m + 3 from rfl, Nat.sub_zero]; ring
      rw [hm] at nlow ⊢
      rw [e1] at nlow
      omega
    intro i iT j
    have : (i, j) ∈ univ.image p := by
      rw [img]
      exact mem_product.2 ⟨mem_sdiff.2 ⟨mem_univ _, iT⟩, mem_univ _⟩
    obtain ⟨x, -, e⟩ := mem_image.1 this
    refine ⟨c x, c0 x, x.1, x.2, α x, α0 x, ?_⟩
    have := hp x
    rwa [e] at this
  have full' : ∀ i j, ∃ c : F, i ∉ T → c ≠ 0 ∧ ∃ x ∈ K \ U, ∃ α : F, α ≠ 0 ∧
      x = α • (dir i, c • dir j) := by
    intro i j
    by_cases h : i ∈ T
    · exact ⟨0, fun k => absurd h k⟩
    obtain ⟨c, hc⟩ := full i h j
    exact ⟨c, fun _ => hc⟩
  choose c hc using full'
  -- every point of the array is a multiple of a member, and four members are never on a line
  set Mem : (F × F) × (F × F) → (F × F) × (F × F) → Prop :=
    fun m x => x ∈ K ∧ ∃ α : F, α ≠ 0 ∧ x = α • m with hMem
  have four : ∀ m1 m2 m3 m4 x1 x2 x3 x4, Mem m1 x1 → Mem m2 x2 → Mem m3 x3 → Mem m4 x4 →
      [x1, x2, x3, x4].Nodup → Dep F m1 m2 m3 → Dep F m1 m2 m4 → False := by
    intro m1 m2 m3 m4 x1 x2 x3 x4 ⟨k1, a1, a10, e1⟩ ⟨k2, a2, a20, e2⟩ ⟨k3, a3, a30, e3⟩
      ⟨k4, a4, a40, e4⟩ nd d3 d4
    have n12' : x1 ≠ x2 := by
      intro h
      rw [h] at nd
      simp at nd
    have h12' := Kpart.apart _ k1 _ k2 n12'
    have inspan : ∀ m3 x3 : (F × F) × (F × F), ∀ a3 : F, x3 = a3 • m3 → Dep F m1 m2 m3 →
        ∃ α β : F, x3 = α • x1 + β • x2 := by
      intro m3 x3 a3 e3 ⟨α, β, γ, e, nz⟩
      have γ0 : γ ≠ 0 := fun γ0 => by
        rw [γ0, zero_smul, add_zero] at e
        have := pair_indep h12' (α * a1⁻¹) (β * a2⁻¹) (by
          rw [e1, e2, mul_smul, mul_smul, inv_smul_smul₀ a10, inv_smul_smul₀ a20]; exact e)
        have α0 := (mul_eq_zero.1 this.1).resolve_right (inv_ne_zero a10)
        have β0 := (mul_eq_zero.1 this.2).resolve_right (inv_ne_zero a20)
        tauto
      refine ⟨a3 * γ⁻¹ * -α * a1⁻¹, a3 * γ⁻¹ * -β * a2⁻¹, ?_⟩
      have : m3 = (γ⁻¹ * -α) • m1 + (γ⁻¹ * -β) • m2 := by
        have h : γ • m3 = (-α) • m1 + (-β) • m2 := by
          rw [eq_neg_of_add_eq_zero_right e]
          module
        rw [mul_smul, mul_smul, ← smul_add, ← h, inv_smul_smul₀ γ0]
      rw [e3, this, e1, e2]
      match_scalars <;> field_simp
    have mapped : ∀ x, x ∈ K → (∃ α β : F, x = α • x1 + β • x2) →
        φ x ∈ J ∧ ∃ α β : F, φ x = α • φ x1 + β • φ x2 := by
      rintro x xK ⟨α, β, h⟩
      exact ⟨(memK x).1 xK, α, β, by rw [h, map_add, map_smul, map_smul]⟩
    have m1' := mapped x1 k1 ⟨1, 0, by simp⟩
    have m2' := mapped x2 k2 ⟨0, 1, by simp⟩
    have m3' := mapped x3 k3 (inspan m3 x3 a3 e3 d3)
    have m4' := mapped x4 k4 (inspan m4 x4 a4 e4 d4)
    have := nofour (φ x1) m1'.1 (φ x2) m2'.1 (fun h => n12' (φ.injective h))
      ([x1, x2, x3, x4].map φ).toFinset (fun o ho => by
        simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        exacts [m1'.1, m2'.1, m3'.1, m4'.1]) (fun o ho => by
        simp only [List.map_cons, List.map_nil, List.mem_toFinset, List.mem_cons,
          List.not_mem_nil, or_false] at ho
        rcases ho with rfl | rfl | rfl | rfl
        exacts [m1'.2, m2'.2, m3'.2, m4'.2])
    rw [List.toFinset_card_of_nodup (nd.map φ.injective)] at this
    simp at this
  have rowMem : ∀ i ∉ T, ∀ j, ∃ x, Mem (dir i, c i j • dir j) x ∧ x ∈ K \ U := by
    intro i iT j
    obtain ⟨-, x, hx, α, α0, e⟩ := hc i j iT
    exact ⟨x, ⟨(mem_sdiff.1 hx).1, α, α0, e⟩, hx⟩
  have colMem : ∀ i ∉ T, ∀ j, ∃ x, Mem ((c i j)⁻¹ • dir i, dir j) x ∧ x ∈ K \ U ∧
      Mem (dir i, c i j • dir j) x := by
    intro i iT j
    have c0 := (hc i j iT).1
    obtain ⟨x, ⟨xK, α, α0, e⟩, hx⟩ := rowMem i iT j
    refine ⟨x, ⟨xK, α * c i j, mul_ne_zero α0 c0, ?_⟩, hx, xK, α, α0, e⟩
    rw [e, mul_smul]
    congr 1
    exact Prod.ext (by simp [smul_inv_smul₀ c0]) (by simp)
  -- different directions give different members
  have distinct : ∀ i ∉ T, ∀ i' ∉ T, ∀ j j', (i, j) ≠ (i', j') → ∀ x x',
      Mem (dir i, c i j • dir j) x → Mem (dir i', c i' j' • dir j') x' →
      om (dir i) (dir i') + c i j * c i' j' * om (dir j) (dir j') ≠ 0 → x ≠ x' := by
    intro i iT i' iT' j j' _ x x' ⟨_, α, α0, e⟩ ⟨_, α', α0', e'⟩ h k
    have h0 := form_self x
    conv_lhs at h0 => arg 2; rw [k]
    rw [e, e', form_smul_left, form_smul_right] at h0
    refine h ?_
    have := (mul_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left α0)).resolve_left α0'
    simp only [form, om_smul_left, om_smul_right] at this
    linear_combination this
  have apart : ∀ i ∉ T, ∀ i' ∉ T, ∀ j j', (i, j) ≠ (i', j') →
      om (dir i) (dir i') + c i j * c i' j' * om (dir j) (dir j') ≠ 0 := by
    intro i iT i' iT' j j' ne h
    obtain ⟨x, ⟨xK, α, α0, e⟩, -⟩ := rowMem i iT j
    obtain ⟨x', ⟨xK', α', α0', e'⟩, -⟩ := rowMem i' iT' j'
    by_cases k : x = x'
    swap
    · refine Kpart.apart x xK x' xK' k ?_
      rw [e, e', form_smul_left, form_smul_right]
      have : form (dir i, c i j • dir j) (dir i', c i' j' • dir j') = 0 := by
        simp only [form, om_smul_left, om_smul_right]
        linear_combination h
      rw [this, mul_zero, mul_zero]
    -- one member cannot carry two index pairs
    rw [← k, e] at e'
    have first := congrArg (fun v => om v.1 (dir i')) e'
    simp only [Prod.smul_fst, om_smul_left, om_self, mul_zero] at first
    have ii : i = i' := om_dir.1 ((mul_eq_zero.1 first).resolve_left α0)
    subst ii
    have αα : α = α' := smul_left_injective F (dir_ne_zero i) (congrArg Prod.fst e')
    have second := congrArg Prod.snd e'
    simp only [Prod.smul_snd] at second
    rw [αα] at second
    have s2 := smul_right_injective (F × F) α0' second
    have third := congrArg (fun v => om v (dir j')) s2
    simp only [om_smul_left, om_self, mul_zero] at third
    have jj := om_dir.1 ((mul_eq_zero.1 third).resolve_left (hc i j iT).1)
    exact ne (by rw [jj])
  have member_ne : ∀ i ∉ T, ∀ i' ∉ T, ∀ j j', (i, j) ≠ (i', j') → ∀ x x',
      Mem (dir i, c i j • dir j) x → Mem (dir i', c i' j' • dir j') x' → x ≠ x' :=
    fun i iT i' iT' j j' ne x x' h h' =>
      distinct i iT i' iT' j j' ne x x' h h' (apart i iT i' iT' j j' ne)
  refine array (q := q) hq.symm odd five T T3 c (fun i iT j => (hc i j iT).1) apart ?_ ?_ ?_
  · intro i iT a b d e nd d1 d2
    obtain ⟨xa, ha, -⟩ := rowMem i iT a
    obtain ⟨xb, hb, -⟩ := rowMem i iT b
    obtain ⟨xd, hd, -⟩ := rowMem i iT d
    obtain ⟨xe, he, -⟩ := rowMem i iT e
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd
    obtain ⟨⟨ab, ad, ae⟩, ⟨bd, be⟩, de⟩ := nd
    have ne : ∀ a b : Option F, a ≠ b → ∀ x y, Mem (dir i, c i a • dir a) x →
        Mem (dir i, c i b • dir b) y → x ≠ y := fun a b ab =>
      member_ne i iT i iT a b fun h => ab (congrArg Prod.snd h)
    refine four _ _ _ _ xa xb xd xe ha hb hd he ?_ d1 d2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne a b ab _ _ ha hb, ne a d ad _ _ ha hd, ne a e ae _ _ ha he⟩,
      ⟨ne b d bd _ _ hb hd, ne b e be _ _ hb he⟩, ne d e de _ _ hd he⟩
  · intro j a aT b bT d dT t tT nd d1 d2
    obtain ⟨xa, ha, -, ra⟩ := colMem a aT j
    obtain ⟨xb, hb, -, rb⟩ := colMem b bT j
    obtain ⟨xd, hd, dU, rd⟩ := colMem d dT j
    obtain ⟨u, hu, k, k0, eu⟩ := Tmem t tT
    have hu' : Mem (dir t, (0 : F × F)) u := ⟨UK hu, k, k0, eu⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd
    obtain ⟨⟨ab, ad⟩, bd⟩ := nd
    have ne : ∀ a b : Option F, a ∉ T → b ∉ T → a ≠ b → ∀ x y, Mem (dir a, c a j • dir j) x →
        Mem (dir b, c b j • dir j) y → x ≠ y := fun a b aT bT ab =>
      member_ne a aT b bT j j fun h => ab (congrArg Prod.fst h)
    have nu : ∀ x, x ∈ K \ U → x ≠ u := fun x hx h => (mem_sdiff.1 hx).2 (h ▸ hu)
    obtain ⟨ya, -, aU, ra'⟩ := colMem a aT j
    have xaU : xa ∈ K \ U := by
      obtain ⟨-, α, α0, e⟩ := ha
      refine mem_sdiff.2 ⟨ra.1, fun h => ?_⟩
      have h0 := (mem_filter.1 h).2
      rw [e] at h0
      exact smul_ne_zero α0 (dir_ne_zero j) h0
    have xbU : xb ∈ K \ U := by
      obtain ⟨-, α, α0, e⟩ := hb
      refine mem_sdiff.2 ⟨rb.1, fun h => ?_⟩
      have h0 := (mem_filter.1 h).2
      rw [e] at h0
      exact smul_ne_zero α0 (dir_ne_zero j) h0
    have xdU : xd ∈ K \ U := by
      obtain ⟨-, α, α0, e⟩ := hd
      refine mem_sdiff.2 ⟨rd.1, fun h => ?_⟩
      have h0 := (mem_filter.1 h).2
      rw [e] at h0
      exact smul_ne_zero α0 (dir_ne_zero j) h0
    refine four _ _ _ _ xa xb xd u ha hb hd hu' ?_ d1 d2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne a b aT bT ab _ _ ra rb, ne a d aT dT ad _ _ ra rd, nu _ xaU⟩,
      ⟨ne b d bT dT bd _ _ rb rd, nu _ xbU⟩, nu _ xdU⟩
  · intro j a aT b bT d dT e eT nd d1 d2
    obtain ⟨xa, ha, -, ra⟩ := colMem a aT j
    obtain ⟨xb, hb, -, rb⟩ := colMem b bT j
    obtain ⟨xd, hd, -, rd⟩ := colMem d dT j
    obtain ⟨xe, he, -, re⟩ := colMem e eT j
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at nd
    obtain ⟨⟨ab, ad, ae⟩, ⟨bd, be⟩, de⟩ := nd
    have ne : ∀ a b : Option F, a ∉ T → b ∉ T → a ≠ b → ∀ x y, Mem (dir a, c a j • dir j) x →
        Mem (dir b, c b j • dir j) y → x ≠ y := fun a b aT bT ab =>
      member_ne a aT b bT j j fun h => ab (congrArg Prod.fst h)
    refine four _ _ _ _ xa xb xd xe ha hb hd he ?_ d1 d2
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true]
    exact ⟨⟨ne a b aT bT ab _ _ ra rb, ne a d aT dT ad _ _ ra rd, ne a e aT eT ae _ _ ra re⟩,
      ⟨ne b d bT dT bd _ _ rb rd, ne b e bT eT be _ _ rb re⟩, ne d e dT eT de _ _ rd re⟩

end

end PartialOvoidStrictness
