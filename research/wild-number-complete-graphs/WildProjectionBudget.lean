import WildProjectionPrice
import Mathlib.Tactic.FinCases
import WildProjectionRegular
import WildProjectionCount
import WildProjectionNonhome
import WildProjectionSides
import WildProjectionFormula
import WildProjectionWords

namespace WildFour.Factorization
open Finset

lemma budget_inter_sum {L P : Type*} [DecidableEq P]
    (W : Finset L) (sets : L → Finset P) (J : Finset P) :
    (∑ i ∈ W, (sets i ∩ J).card) = ∑ p ∈ J, budgetInc W sets p := by
  simp only [budgetInc]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.inter_comm, Finset.card_eq_sum_ones, ← Finset.filter_mem_eq_inter, Finset.sum_filter]

lemma budget_inter_bound {L P : Type*} [DecidableEq P]
    (W : Finset L) (sets : L → Finset P) (J : Finset P) (K : ℕ)
    (bound : ∀ p ∈ J, budgetInc W sets p ≤ K) :
    (∑ i ∈ W, (sets i ∩ J).card) ≤ J.card * K := by
  rw [budget_inter_sum]
  calc
    _ ≤ ∑ _p ∈ J, K := Finset.sum_le_sum bound
    _ = _ := by simp

/-- An injective labelling counts exactly the labels present in its image. -/
lemma budget_sum_indicator_image {C P : Type*} [DecidableEq P]
    (A : Finset C) (f : C → P) (X : Finset P)
    (inj : Set.InjOn f A) :
    (∑ c ∈ A, if f c ∈ X then 1 else 0) = (A.image f ∩ X).card := by
  rw [Finset.card_eq_sum_ones, ← Finset.filter_mem_eq_inter, Finset.sum_filter, Finset.sum_image inj]

/-- Exhausting all labels except the special one gives the exact membership total. -/
lemma budget_sum_indicator_complement {C P : Type*} [DecidableEq P] [Fintype P]
    (A : Finset C) (f : C → P) (X : Finset P) (p : P)
    (inj : Set.InjOn f A) (image : A.image f = univ.erase p) :
    (∑ c ∈ A, if f c ∈ X then 1 else 0) + (if p ∈ X then 1 else 0) = X.card := by
  rw [budget_sum_indicator_image A f X inj, image]
  have eq : univ.erase p ∩ X = X.erase p := by
    ext x
    simp only [mem_inter, mem_erase, mem_univ, and_true]
  rw [eq]
  by_cases h : p ∈ X
  · simp only [h, ite_true, card_erase_of_mem h]
    have := Finset.card_pos.mpr ⟨p,h⟩
    omega
  · simp [h]

/-- The five unweighted regular colours contribute the common membership term. -/
lemma budget_membership_base {C P : Type*} [DecidableEq P] [Fintype P]
    (A : Finset C) (d e : C → P) (X : Finset P) (special exposed : P)
    (size : X.card = 2)
    (di : Set.InjOn d A) (ei : Set.InjOn e A)
    (dm : A.image d = univ.erase special) (em : A.image e = univ.erase exposed) :
    (∑ c ∈ A, ((if d c ∈ X then 1 else 0) + 2 * (if e c ∈ X then 1 else 0))) =
      6 - (if special ∈ X then 1 else 0) - 2 * (if exposed ∈ X then 1 else 0) := by
  have hd := budget_sum_indicator_complement A d X special di dm
  have he := budget_sum_indicator_complement A e X exposed ei em
  rw [sum_add_distrib, ← mul_sum]
  omega

/-- The two additional membership terms cost at most 240 times the incidence cap. -/
lemma budget_extra_membership {L P : Type*} [DecidableEq P]
    (W : Finset L) (sets : L → Finset P) (d e : P) (H : ℕ)
    (hd : budgetInc W sets d ≤ H) (he : budgetInc W sets e ≤ H) :
    (∑ i ∈ W, 80 * (2 * (if d ∈ sets i then 1 else 0) +
      (if e ∈ sets i then 1 else 0))) ≤ 240 * H := by
  simp only [mul_add, sum_add_distrib, ← mul_sum, budgetInc] at *
  omega

/-- Five active colours and one extra copy of the distinguished colour have
at most twelve endpoint incidences under a uniform degree cap. -/
lemma budget_extra_splits {L P C : Type*} [DecidableEq P]
    (W : Finset L) (sets : L → Finset P) (A : Finset C) (J : C → Finset P)
    (star : C) (K : ℕ) (size : A.card = 5)
    (pair : ∀ c, (J c).card = 2)
    (degree : ∀ p, budgetInc W sets p ≤ K) :
    (∑ i ∈ W, 180 * ((∑ c ∈ A, (sets i ∩ J c).card) +
      (sets i ∩ J star).card)) ≤ 2160 * K := by
  have bound (c : C) : (∑ i ∈ W, (sets i ∩ J c).card) ≤ 2 * K := by
    simpa only [pair c] using budget_inter_bound W sets (J c) K (fun p _ => degree p)
  have all : (∑ c ∈ A, ∑ i ∈ W, (sets i ∩ J c).card) ≤ 10 * K := by
    calc
      _ ≤ ∑ _c ∈ A, 2 * K := sum_le_sum (fun c _ => bound c)
      _ = _ := by simp [size]; omega
  have distinguished := bound star
  simp only [mul_add, sum_add_distrib, ← mul_sum]
  rw [Finset.sum_comm]
  omega

/-- Total regular cost over selected layouts, in units of 1/3600. -/
theorem budget_regular_sum {L P S C : Type*} [DecidableEq P] [DecidableEq S]
    (W : Finset L) (singles : L → Finset P) (splits : L → Finset S)
    (A : Finset C) (J : C → Finset S) (star : C) (d e : P)
    (base cost : L → ℕ) (H K : ℕ)
    (size : A.card = 5) (pair : ∀ c, (J c).card = 2)
    (point : ∀ p, budgetInc W singles p ≤ H)
    (degree : ∀ s, budgetInc W splits s ≤ K)
    (local_bound : ∀ i ∈ W, cost i ≤ 12 * 152 + base i +
      80 * (2 * (if d ∈ singles i then 1 else 0) + (if e ∈ singles i then 1 else 0)) +
      180 * ((∑ c ∈ A, (splits i ∩ J c).card) + (splits i ∩ J star).card)) :
    (∑ i ∈ W, cost i) ≤ (∑ i ∈ W, (12 * 152 + base i)) + 240 * H + 2160 * K := by
  have membership := budget_extra_membership W singles d e H (point d) (point e)
  have split_cost := budget_extra_splits W splits A J star K size pair degree
  calc
    _ ≤ ∑ i ∈ W, (12 * 152 + base i +
      80 * (2 * (if d ∈ singles i then 1 else 0) + (if e ∈ singles i then 1 else 0)) +
      180 * ((∑ c ∈ A, (splits i ∩ J c).card) + (splits i ∩ J star).card)) :=
        sum_le_sum local_bound
    _ = (∑ i ∈ W, (12 * 152 + base i)) +
      (∑ i ∈ W, 80 * (2 * (if d ∈ singles i then 1 else 0) +
        (if e ∈ singles i then 1 else 0))) +
      (∑ i ∈ W, 180 * ((∑ c ∈ A, (splits i ∩ J c).card) +
        (splits i ∩ J star).card)) := by simp only [sum_add_distrib]
    _ ≤ _ := by omega

/-- Expand the single distinguished colour in the five-colour charge. -/
lemma budget_active_expansion {C : Type*} [DecidableEq C]
    (A : Finset C) (star : C) (hs : star ∈ A) (d e overlap : C → ℕ) :
    (∑ c ∈ A, (80 * (1 + 2 * (if c = star then 1 else 0)) * d c +
      80 * (2 + (if c = star then 1 else 0)) * e c +
      180 * (1 + (if c = star then 1 else 0)) * overlap c)) =
    80 * (∑ c ∈ A, (d c + 2 * e c)) + 80 * (2 * d star + e star) +
      180 * ((∑ c ∈ A, overlap c) + overlap star) := by
  have per (c : C) :
      80 * (1 + 2 * (if c = star then 1 else 0)) * d c +
        80 * (2 + (if c = star then 1 else 0)) * e c +
        180 * (1 + (if c = star then 1 else 0)) * overlap c =
      80 * (d c + 2 * e c) + 180 * overlap c +
        (if c = star then 80 * (2 * d c + e c) + 180 * overlap c else 0) := by
    by_cases eq : c = star <;> simp only [eq, ite_true, ite_false] <;> omega
  simp_rw [per]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  simp only [sum_ite_eq', hs, ite_true]
  omega

/-- The complete regular budget from the five home charges and the invariant
cost of the other two homes. -/
theorem budget_regular_cost {L P S C : Type*} [DecidableEq P] [Fintype P]
    [DecidableEq S] [DecidableEq C]
    (W : Finset L) (singles : L → Finset P) (splits : L → Finset S)
    (A : Finset C) (J : C → Finset S) (star : C) (d e : C → P)
    (special exposed : P) (H K : ℕ)
    (size : A.card = 5) (pair : ∀ c, (J c).card = 2) (hs : star ∈ A)
    (single_size : ∀ i, (singles i).card = 2)
    (di : Set.InjOn d A) (ei : Set.InjOn e A)
    (dm : A.image d = univ.erase special) (em : A.image e = univ.erase exposed)
    (point : ∀ p, budgetInc W singles p ≤ H)
    (degree : ∀ s, budgetInc W splits s ≤ K) :
    (∑ i ∈ W, (12 * 152 + ∑ c ∈ A,
      (80 * (1 + 2 * (if c = star then 1 else 0)) * (if d c ∈ singles i then 1 else 0) +
       80 * (2 + (if c = star then 1 else 0)) * (if e c ∈ singles i then 1 else 0) +
       180 * (1 + (if c = star then 1 else 0)) * (splits i ∩ J c).card))) ≤
    (∑ i ∈ W, (12 * 152 + 80 * (6 - (if special ∈ singles i then 1 else 0) -
      2 * (if exposed ∈ singles i then 1 else 0)))) + 240 * H + 2160 * K := by
  apply budget_regular_sum W singles splits A J star (d star) (e star)
    (fun i => 80 * (6 - (if special ∈ singles i then 1 else 0) -
      2 * (if exposed ∈ singles i then 1 else 0))) _ H K size pair point degree
  intro i _
  rw [budget_active_expansion A star hs,
    budget_membership_base A d e (singles i) special exposed (single_size i) di ei dm em]
  omega

section ActualColours
variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
variable (F : Factorization V C)

/-- The five active regular colours of the first home. -/
def projActive (z a : V) (A : Finset V) (e : C) : Finset C :=
  univ.filter (fun c => F.mate c z ∈ A.erase a ∧ c ≠ e)

variable {F} {z a : V} {A : Finset V} {e : C}

theorem projActive_root_image (hz : z ∉ A) :
    (F.projActive z a A e).image (fun c => F.mate c z) =
      (A.erase a).erase (F.mate e z) := by
  ext y
  constructor
  · intro hy
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hy
    obtain ⟨_,hc,hce⟩ := mem_filter.mp hc
    exact mem_erase.mpr ⟨fun eq => hce (F.colour_mate_inj z eq), hc⟩
  · intro hy
    obtain ⟨hne,hy⟩ := mem_erase.mp hy
    have hzy : z ≠ y := fun eq => hz (eq.symm ▸ mem_of_mem_erase hy)
    have hm : F.mate (F.colour z y) z = y := (F.edge _ _ _ hzy).mp rfl
    refine mem_image.mpr ⟨F.colour z y, mem_filter.mpr ⟨mem_univ _, ?_⟩, hm⟩
    constructor
    · rwa [hm]
    · intro eq
      exact hne (by rw [← hm,eq])

theorem projActive_card (hz : z ∉ A) (size : A.card = 7) (ha : a ∈ A)
    (he : F.mate e z ∈ A) (ordinary : F.mate e z ≠ a) :
    (F.projActive z a A e).card = 5 := by
  have eq := congrArg Finset.card (F.projActive_root_image (a := a) (e := e) hz)
  rw [card_image_iff.mpr (F.colour_mate_inj z).injOn,
    card_erase_of_mem (mem_erase.mpr ⟨ordinary,he⟩), card_erase_of_mem ha, size] at eq
  exact eq

variable {M : Fin 3 → Finset V} {E : Fin 3 → C} {a₃ : Fin 3 → V}

theorem projActive_not_exception (homes : F.ThreeHomes z M E)
    {c : C} (hc : c ∈ F.projActive z (a₃ 0) (M 0) (E 0)) (j : Fin 3) : c ≠ E j := by
  have mem := (mem_filter.mp hc).2.1
  have ne := (mem_filter.mp hc).2.2
  have ma := mem_of_mem_erase mem
  fin_cases j
  · exact ne
  · intro eq
    exact disjoint_left.mp homes.teams.ab ma (eq.symm ▸ homes.home 1)
  · intro eq
    exact disjoint_left.mp homes.teams.ad ma (eq.symm ▸ homes.home 2)

theorem projActive_seed_mem (homes : F.ThreeHomes z M E) (ha : a₃ 0 ∈ M 0)
    {c : C} (hc : c ∈ F.projActive z (a₃ 0) (M 0) (E 0)) :
    F.mate c (a₃ 0) ∈ (M 0).erase (a₃ 0) := by
  have root := (mem_filter.mp hc).2.1
  have reg := (homes.reg c (projActive_not_exception homes hc 0)
    (projActive_not_exception homes hc 1) (projActive_not_exception homes hc 2)).1
    (mem_of_mem_erase root)
  have ma := reg.1 (a₃ 0) (mem_insert_of_mem ha)
  refine mem_erase.mpr ⟨F.ne _ _, (mem_insert.mp ma).resolve_left ?_⟩
  intro eq
  exact (mem_erase.mp root).1 ((congrArg (F.mate c) eq).symm.trans (F.invol c (a₃ 0)))

theorem projActive_seed_image (homes : F.ThreeHomes z M E) (ha : a₃ 0 ∈ M 0)
    (ordinary : F.mate (E 0) z ≠ a₃ 0) {j : Fin 3}
    (exposed : F.mate (E j) (a₃ 0) ∈ (M 0).erase (a₃ 0)) :
    (F.projActive z (a₃ 0) (M 0) (E 0)).image (fun c => F.mate c (a₃ 0)) =
      ((M 0).erase (a₃ 0)).erase (F.mate (E j) (a₃ 0)) := by
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
    refine mem_erase.mpr ⟨?_, projActive_seed_mem homes ha hc⟩
    intro eq
    exact projActive_not_exception homes hc j (F.colour_mate_inj (a₃ 0) eq)
  · rw [card_image_iff.mpr (F.colour_mate_inj (a₃ 0)).injOn,
      projActive_card homes.teams.rootA homes.teams.sizeA ha (homes.home 0) ordinary,
      card_erase_of_mem exposed, card_erase_of_mem ha, homes.teams.sizeA]

/-- Labelling the actual missing and exposed vertices gives exactly the two
complements required by the membership identity. -/
theorem projActive_labels (homes : F.ThreeHomes z M E) (ha : a₃ 0 ∈ M 0)
    (ordinary : F.mate (E 0) z ≠ a₃ 0)
    {ix : ↥(projErase M a₃ 0) ≃ Fin 6} {q : ProjPlacement}
    (roles : F.ProjRoles z M E a₃ ix q) (d e : C → Fin 6)
    (dmatch : ∀ c ∈ F.projActive z (a₃ 0) (M 0) (E 0), projLabel ix (d c) = F.mate c z)
    (ematch : ∀ c ∈ F.projActive z (a₃ 0) (M 0) (E 0), projLabel ix (e c) = F.mate c (a₃ 0)) :
    Set.InjOn d (F.projActive z (a₃ 0) (M 0) (E 0)) ∧
    Set.InjOn e (F.projActive z (a₃ 0) (M 0) (E 0)) ∧
    (F.projActive z (a₃ 0) (M 0) (E 0)).image d = univ.erase 4 ∧
    (F.projActive z (a₃ 0) (M 0) (E 0)).image e = univ.erase 5 := by
  let active := F.projActive z (a₃ 0) (M 0) (E 0)
  have size : active.card = 5 :=
    projActive_card homes.teams.rootA homes.teams.sizeA ha (homes.home 0) ordinary
  have di : Set.InjOn d active := by
    intro c hc b hb eq
    exact F.colour_mate_inj z ((dmatch c hc).symm.trans
      ((congrArg (projLabel ix) eq).trans (dmatch b hb)))
  have ei : Set.InjOn e active := by
    intro c hc b hb eq
    exact F.colour_mate_inj (a₃ 0) ((ematch c hc).symm.trans
      ((congrArg (projLabel ix) eq).trans (ematch b hb)))
  have image_complement (f : C → Fin 6) (p : Fin 6)
      (inj : Set.InjOn f active) (avoid : ∀ c ∈ active, f c ≠ p) :
      active.image f = univ.erase p := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨c,hc,rfl⟩ := mem_image.mp hx
      exact mem_erase.mpr ⟨avoid c hc, mem_univ _⟩
    · rw [card_image_iff.mpr inj, size, card_erase_of_mem (mem_univ _)]
      decide
  refine ⟨di,ei,image_complement d 4 di ?_,image_complement e 5 ei ?_⟩
  · intro c hc eq
    have mates : F.mate c z = F.mate (E 0) z :=
      (dmatch c hc).symm.trans ((congrArg (projLabel ix) eq).trans roles.special.symm)
    exact projActive_not_exception homes hc 0 (F.colour_mate_inj z mates)
  · intro c hc eq
    have mates : F.mate c (a₃ 0) = F.mate (E q.contact) (a₃ 0) :=
      (ematch c hc).symm.trans ((congrArg (projLabel ix) eq).trans roles.exposed.symm)
    exact projActive_not_exception homes hc q.contact (F.colour_mate_inj (a₃ 0) mates)

/-- Separate active first-home colours from the other two homes; the one
first-home colour missing the selected point contributes zero. -/
theorem projRegular_sum (homes : F.ThreeHomes z M E) (f : C → ℕ)
    (zero : ∀ c, F.mate c z = a₃ 0 → f c = 0) :
    (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2), f c) =
      (∑ c ∈ F.projActive z (a₃ 0) (M 0) (E 0), f c) +
      (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2 ∧
        F.mate c z ∉ M 0), f c) := by
  let R := univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2)
  let A := F.projActive z (a₃ 0) (M 0) (E 0)
  let N := univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2 ∧ F.mate c z ∉ M 0)
  have asub : A ⊆ R := by
    intro c hc
    exact mem_filter.mpr ⟨mem_univ _,projActive_not_exception homes hc 0,
      projActive_not_exception homes hc 1,projActive_not_exception homes hc 2⟩
  have nsub : N ⊆ R := by
    intro c hc
    obtain ⟨_,h0,h1,h2,_⟩ := mem_filter.mp hc
    exact mem_filter.mpr ⟨mem_univ _,h0,h1,h2⟩
  have dis : Disjoint A N := by
    apply disjoint_left.mpr
    intro c ha hn
    exact (mem_filter.mp hn).2.2.2.2 (mem_of_mem_erase (mem_filter.mp ha).2.1)
  change (∑ c ∈ R, f c) = (∑ c ∈ A, f c) + ∑ c ∈ N, f c
  rw [← sum_union dis]
  symm
  apply sum_subset (union_subset asub nsub)
  intro c hc hn
  obtain ⟨_,h0,h1,h2⟩ := mem_filter.mp hc
  by_cases hm : F.mate c z ∈ M 0
  · by_cases eq : F.mate c z = a₃ 0
    · exact zero c eq
    · exact False.elim (hn (mem_union_left N
        (mem_filter.mpr ⟨mem_univ _,mem_erase.mpr ⟨eq,hm⟩,h0⟩)))
  · exact False.elim (hn (mem_union_right A
      (mem_filter.mpr ⟨mem_univ _,h0,h1,h2,hm⟩)))

/-- Assemble per-colour bounds into the semantic regular budget. -/
theorem ThreeHomes.regular_bound_of_charges (homes : F.ThreeHomes z M E)
    {s : ProjSigs} (seed : F.ProjSeed z M E a₃ s)
    {ix : ↥(projErase M a₃ 0) ≃ Fin 6} {q : ProjPlacement}
    (roles : F.ProjRoles z M E a₃ ix q)
    (W : Finset ProjMove) (H K : ℕ)
    (point : ∀ p, budgetInc W projSingles p ≤ H)
    (degree : ∀ t, budgetInc W projSplits t ≤ K)
    (star : C) (d e : C → Fin 6) (j : C → Fin 45)
    (hs : star ∈ F.projActive z (a₃ 0) (M 0) (E 0))
    (dmatch : ∀ c ∈ F.projActive z (a₃ 0) (M 0) (E 0), projLabel ix (d c) = F.mate c z)
    (ematch : ∀ c ∈ F.projActive z (a₃ 0) (M 0) (E 0), projLabel ix (e c) = F.mate c (a₃ 0))
    (active_bound : ∀ i ∈ W, ∀ c ∈ F.projActive z (a₃ 0) (M 0) (E 0),
      F.projFailures z (projErase M a₃) ix i c ≤ 144 *
        (80 * (1 + 2 * (if c = star then 1 else 0)) * (if d c ∈ projSingles i then 1 else 0) +
         80 * (2 + (if c = star then 1 else 0)) * (if e c ∈ projSingles i then 1 else 0) +
         180 * (1 + (if c = star then 1 else 0)) *
           (projSplits i ∩ chargeSplits (chargeLayout (j c))).card))
    (nonhome_bound : ∀ i ∈ W,
      (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2 ∧ F.mate c z ∉ M 0),
        F.projFailures z (projErase M a₃) ix i c) ≤ 144 * (12 * 152))
    (zero : ∀ i ∈ W, ∀ c, F.mate c z = a₃ 0 → F.projFailures z (projErase M a₃) ix i c = 0) :
    ∃ cost : ProjMove → ℕ,
      (∀ i ∈ W, (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2),
        F.projFailures z (projErase M a₃) ix i c) ≤ 144 * cost i) ∧
      (∑ i ∈ W, cost i) ≤ (∑ i ∈ W, projBase i) + 240 * H + 2160 * K := by
  let A := F.projActive z (a₃ 0) (M 0) (E 0)
  let charge (i : ProjMove) (c : C) :=
    80 * (1 + 2 * (if c = star then 1 else 0)) * (if d c ∈ projSingles i then 1 else 0) +
    80 * (2 + (if c = star then 1 else 0)) * (if e c ∈ projSingles i then 1 else 0) +
    180 * (1 + (if c = star then 1 else 0)) *
      (projSplits i ∩ chargeSplits (chargeLayout (j c))).card
  let cost (i : ProjMove) := 12 * 152 + ∑ c ∈ A, charge i c
  obtain ⟨di,ei,dm,em⟩ := projActive_labels homes (seed.mem 0) (seed.ordinary 0 0)
    roles d e dmatch ematch
  refine ⟨cost,?_,?_⟩
  · intro i hi
    rw [projRegular_sum homes _ (zero i hi)]
    have active : (∑ c ∈ A, F.projFailures z (projErase M a₃) ix i c) ≤
        144 * ∑ c ∈ A, charge i c := by
      rw [mul_sum]
      exact sum_le_sum (active_bound i hi)
    have other := nonhome_bound i hi
    change (∑ c ∈ A, F.projFailures z (projErase M a₃) ix i c) + _ ≤
      144 * (12 * 152 + ∑ c ∈ A, charge i c)
    omega
  · exact budget_regular_cost W projSingles projSplits A
      (fun c => chargeSplits (chargeLayout (j c))) star d e 4 5 H K
      (projActive_card homes.teams.rootA homes.teams.sizeA (seed.mem 0)
        (homes.home 0) (seed.ordinary 0 0))
      (fun c => chargeSplits_card (j c)) hs
      (fun i => chargeSingles_card i.1) di ei dm em point degree

end ActualColours

end WildFour.Factorization

namespace WildFour.Factorization
open Finset
section ActualColours
variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]
variable {F : Factorization V C} {z : V}
variable {M : Fin 3 → Finset V} {E : Fin 3 → C} {a₃ : Fin 3 → V}

/-- Each active colour has one labelled layout-edge charge, uniformly over
all orientations of the completion layout. -/
theorem ThreeHomes.active_charge (homes : F.ThreeHomes z M E)
    {s : ProjSigs} (seed : F.ProjSeed z M E a₃ s)
    (ix : ↥(projErase M a₃ 0) ≃ Fin 6) {c : C}
    (hc : c ∈ F.projActive z (a₃ 0) (M 0) (E 0)) :
    ∃ (d e : Fin 6) (j : Fin 45),
      projLabel ix d = F.mate c z ∧ projLabel ix e = F.mate c (a₃ 0) ∧
      ∀ i : ProjMove, F.projFailures z (projErase M a₃) ix i c ≤ 144 *
        (80 * (1 + 2 * (if c = F.colour (a₃ 1) (a₃ 2) then 1 else 0)) *
           (if d ∈ projSingles i then 1 else 0) +
         80 * (2 + (if c = F.colour (a₃ 1) (a₃ 2) then 1 else 0)) *
           (if e ∈ projSingles i then 1 else 0) +
         180 * (1 + (if c = F.colour (a₃ 1) (a₃ 2) then 1 else 0)) *
           (projSplits i ∩ chargeSplits (chargeLayout j)).card) := by
  have root := (mem_filter.mp hc).2.1
  have ne := (mem_filter.mp hc).2.2
  have reg := homes.reg c (projActive_not_exception homes hc 0)
    (projActive_not_exception homes hc 1) (projActive_not_exception homes hc 2)
  obtain ⟨v,σ,hv,hd,he,words⟩ := regularHome_seed_words homes.teams
    (seed.mem 0) (seed.mem 1) (seed.mem 2) seed.clean
    (reg.1 (mem_of_mem_erase root)) (mem_of_mem_erase root) (mem_erase.mp root).1 ix
  obtain ⟨j,o,nd,ne',normal⟩ := charge_normal_words σ v
  refine ⟨chargeD j o,chargeE j o,j,?_,?_,?_⟩
  · change (ix.symm (chargeD j o)).val = _
    rw [← nd]
    exact hd
  · change (ix.symm (chargeE j o)).val = _
    rw [← ne']
    exact he
  intro i
  have normalized :
      (F.residual z c (projErase M a₃ 0 ∪ projErase M a₃ 1 ∪ projErase M a₃ 2)).val.map
        (projectedSize (projectionMask ix) (projErase M a₃ 1) (projErase M a₃ 2)) =
        (chargeHomeWordsAt j o v : Multiset _) :=
    words.trans (Multiset.coe_eq_coe.mpr normal)
  have bound := homes.failure_bound seed ix c i (chargeHomeWordsAt j o v) normalized
  rw [chargeHome_cost] at bound
  have value := hv.trans (projActive_weights homes seed root ne).2
  dsimp only [chargeHomeFormulaAt] at bound
  rw [value] at bound
  exact bound


/-- The other two homes contribute at most twelve regular-colour units. -/
theorem ThreeHomes.nonhome_charge (homes : F.ThreeHomes z M E)
    {s : ProjSigs} (seed : F.ProjSeed z M E a₃ s)
    (ix : ↥(projErase M a₃ 0) ≃ Fin 6) (i : ProjMove) :
    (∑ c ∈ F.projNonhome z M E, F.projFailures z (projErase M a₃) ix i c) ≤
      144 * (12 * 152) := by
  have per (c : C) (hc : c ∈ F.projNonhome z M E) :
      F.projFailures z (projErase M a₃) ix i c ≤
        144 * (152 * (1 - F.rootWeight z (a₃ 0) (a₃ 1) (a₃ 2) c +
          F.edgeWeight (a₃ 0) (a₃ 1) (a₃ 2) c)) := by
    obtain ⟨_,h0,h1,h2,away⟩ := mem_filter.mp hc
    obtain ⟨e,t,swap,words,cost⟩ := regular_nonhome_paidWords homes.teams
      (seed.mem 0) (seed.mem 1) (seed.mem 2) seed.clean (homes.reg c h0 h1 h2) away ix
    have bound := homes.failure_bound seed ix c i (chargeNonhomeWords e t swap) words
    rwa [chargeNonhome_cost,cost] at bound
  calc
    _ ≤ ∑ c ∈ F.projNonhome z M E,
        144 * (152 * (1 - F.rootWeight z (a₃ 0) (a₃ 1) (a₃ 2) c +
          F.edgeWeight (a₃ 0) (a₃ 1) (a₃ 2) c)) := sum_le_sum per
    _ = _ := by
      rw [← mul_sum,← mul_sum,projNonhome_weight_sum homes seed]
      omega

/-- Semantic regular-colour budget for any selected family of oriented layouts. -/
theorem ThreeHomes.regular_bound (homes : F.ThreeHomes z M E)
    {s : ProjSigs} (seed : F.ProjSeed z M E a₃ s)
    {ix : ↥(projErase M a₃ 0) ≃ Fin 6} {q : ProjPlacement}
    (roles : F.ProjRoles z M E a₃ ix q)
    (W : Finset ProjMove) (H K : ℕ)
    (point : ∀ p, budgetInc W projSingles p ≤ H)
    (degree : ∀ t, budgetInc W projSplits t ≤ K) :
    ∃ cost : ProjMove → ℕ,
      (∀ i ∈ W, (∑ c ∈ univ.filter (fun c => c ≠ E 0 ∧ c ≠ E 1 ∧ c ≠ E 2),
        F.projFailures z (projErase M a₃) ix i c) ≤ 144 * cost i) ∧
      (∑ i ∈ W, cost i) ≤ (∑ i ∈ W, projBase i) + 240 * H + 2160 * K := by
  classical
  let A := F.projActive z (a₃ 0) (M 0) (E 0)
  choose d₀ e₀ j₀ witness using (fun c : ↥A => homes.active_charge seed ix c.property)
  let d (c : C) := if hc : c ∈ A then d₀ ⟨c,hc⟩ else 0
  let e (c : C) := if hc : c ∈ A then e₀ ⟨c,hc⟩ else 0
  let j (c : C) := if hc : c ∈ A then j₀ ⟨c,hc⟩ else 0
  apply homes.regular_bound_of_charges seed roles W H K point degree
    (F.colour (a₃ 1) (a₃ 2)) d e j
  · exact mem_filter.mpr ⟨mem_univ _,projDistinguished_active homes seed⟩
  · intro c hc
    change c ∈ A at hc
    simpa only [d, dite_eq_left hc] using (witness ⟨c,hc⟩).1
  · intro c hc
    change c ∈ A at hc
    simpa only [e, dite_eq_left hc] using (witness ⟨c,hc⟩).2.1
  · intro i _ c hc
    change c ∈ A at hc
    simpa only [d,e,j,dite_eq_left hc] using (witness ⟨c,hc⟩).2.2 i
  · intro i _
    exact homes.nonhome_charge seed ix i
  · intro i _ c miss
    exact homes.inactive_zero seed ix i miss

end ActualColours
end WildFour.Factorization
