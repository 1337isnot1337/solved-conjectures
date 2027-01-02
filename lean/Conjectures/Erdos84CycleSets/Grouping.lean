import Conjectures.Erdos84CycleSets.Incidence
import Mathlib.Algebra.Order.Chebyshev

/-!
# Grouping rows by the spread of their middle entries

Section 3 of `ENDPOINTS.md`, for an abstract finite set of pairs `(z, u)`. A row is the set
`colOf F z` of all `u` with `(z, u) ∈ F`.
-/

set_option linter.style.header false

open Finset

namespace Erdos84CycleSets

/-- The list `U(A)` of (5) for a base `A` in the row `z₀`: all `u` with a pair `(z, u)` whose
distance in `u` exceeds the distance in `z` for at least a tenth of `A`. -/
def farList (F : Finset (ℤ × ℤ)) (z₀ : ℤ) (A : Finset ℤ) : Finset ℤ :=
  (F.filter fun p => #A ≤ 10 * #{a ∈ A | |z₀ - p.1| < |p.2 - a|}).image Prod.snd

/-- Drop the first and the last quarter of a finite set of integers. -/
def trim (A : Finset ℤ) : Finset ℤ :=
  A.filter fun a => #A / 4 ≤ #{x ∈ A | x < a} ∧ #A / 4 ≤ #{x ∈ A | a < x}

lemma trim_subset (A : Finset ℤ) : trim A ⊆ A := filter_subset _ _

lemma card_trim (A : Finset ℤ) : #A ≤ #(trim A) + 2 * (#A / 4) := by
  have h1 := card_few_above A (#A / 4)
  have h2 := card_few_below A (#A / 4)
  have h3 : A ⊆ trim A ∪ {s ∈ A | #{x ∈ A | s < x} < #A / 4} ∪
      {s ∈ A | #{x ∈ A | x < s} < #A / 4} := by
    intro a ha
    simp only [trim, mem_union, mem_filter, ha, true_and]
    omega
  have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  omega

/-- The configuration excluded in Section 3.3: a base of `b` entries of one row with spread below
`2 T`, and `K + 1` pairs in far apart lower rows, each strictly dominated by every base entry. -/
def Dominated (F : Finset (ℤ × ℤ)) (b K : ℕ) : Prop :=
  ∃ (T z₀ : ℤ) (A : Finset ℤ) (P : Finset (ℤ × ℤ)) (r : ℤ × ℤ), 0 < T ∧ #A = b ∧
    (∀ a ∈ A, (z₀, a) ∈ F) ∧ (∀ a ∈ A, ∀ a' ∈ A, a - a' < 2 * T) ∧ P ⊆ F ∧ #P = K + 1 ∧
    (∀ p ∈ P, ∀ a ∈ A, |p.2 - a| < z₀ - p.1) ∧ Set.InjOn Prod.fst (P : Set (ℤ × ℤ)) ∧
    (∀ p ∈ P, ∀ p' ∈ P, p.1 < p'.1 →
      20 * T < p'.1 - p.1 ∧ |p'.2 - p.2| ≤ p'.1 - p.1 + 4 * T) ∧
    r ∈ P ∧ (∀ p ∈ P, p.1 ≤ r.1) ∧ ∀ p ∈ P, p ≠ r → |r.2 - p.2| ≠ r.1 - p.1

/-- Greedy choice of pivots from the top. -/
lemma exists_pivots (R : Finset ℤ) (Cov : ℤ → ℤ → Prop) (hrefl : ∀ z ∈ R, Cov z z) :
    ∃ P ⊆ R, (∀ z ∈ R, ∃ p ∈ P, Cov p z) ∧ ∀ p ∈ P, ∀ p' ∈ P, p' < p → ¬ Cov p p' := by
  classical
  induction hn : #R using Nat.strong_induction_on generalizing R with
  | _ n ih =>
    rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, subset_rfl, by simp, by simp⟩
    have hm := R.max'_mem hne
    set m := R.max' hne with hmdef
    set R' := R.filter fun z => ¬ Cov m z
    have hlt : #R' < n := by
      rw [← hn]
      exact card_lt_card ⟨filter_subset _ _, fun h => (mem_filter.1 (h hm)).2 (hrefl m hm)⟩
    obtain ⟨P, h1, h2, h3⟩ := ih _ hlt R' (fun z hz => hrefl z (mem_filter.1 hz).1) rfl
    refine ⟨insert m P, insert_subset hm (h1.trans (filter_subset _ _)), fun z hz => ?_, ?_⟩
    · by_cases hc : Cov m z
      · exact ⟨m, mem_insert_self _ _, hc⟩
      · obtain ⟨p, hp, h⟩ := h2 z (mem_filter.2 ⟨hz, hc⟩)
        exact ⟨p, mem_insert_of_mem hp, h⟩
    · intro p hp p' hp' hlt
      have hmax : ∀ x ∈ P, x ≤ m := fun x hx => R.le_max' _ (mem_filter.1 (h1 hx)).1
      rcases mem_insert.1 hp with rfl | hp1
      · rcases mem_insert.1 hp' with rfl | hp2
        · exact absurd hlt (lt_irrefl _)
        · exact (mem_filter.1 (h1 hp2)).2
      · rcases mem_insert.1 hp' with rfl | hp2
        · exact absurd hlt (not_lt.2 (hmax p hp1))
        · exact h3 p hp1 p' hp2 hlt

/-- A set with gaps above `T / 4` has a large subset with gaps above `20 T`. -/
lemma exists_spread {T : ℤ} (hT : 0 < T) (N : ℕ) (P : Finset ℤ)
    (hP : ∀ p ∈ P, ∀ p' ∈ P, p < p' → T < 4 * (p' - p)) (hN : 81 * N ≤ #P) :
    ∃ P₀ ⊆ P, #P₀ = N ∧ ∀ p ∈ P₀, ∀ p' ∈ P₀, p < p' → 20 * T < p' - p := by
  induction N generalizing P with
  | zero => exact ⟨∅, empty_subset _, rfl, by simp⟩
  | succ N ih =>
    have hne : P.Nonempty := card_pos.1 (by omega)
    have hm := P.max'_mem hne
    set m := P.max' hne with hmdef
    set P' := P.filter fun p => 20 * T < m - p with hP'
    have h1 : #(P.filter fun p => ¬ 20 * T < m - p) ≤ 81 := by
      have h2 : #(Icc (0 : ℤ) 80) = 81 := by simp
      rw [← h2]
      refine card_le_card_of_injOn (fun p => 4 * (m - p) / T) (fun p hp => ?_) ?_
      · obtain ⟨hp, h3⟩ := mem_filter.1 hp
        have h4 := P.le_max' p hp
        refine mem_Icc.2 ⟨Int.ediv_nonneg (by omega) hT.le, ?_⟩
        refine Int.ediv_le_of_le_mul hT (by linarith)
      · have key : ∀ p ∈ P, ∀ p' ∈ P, p < p' → 4 * (m - p') / T ≠ 4 * (m - p) / T := by
          intro p hp p' hp' hlt he
          have h5 := hP p hp p' hp' hlt
          have h6 := Int.mul_ediv_add_emod (4 * (m - p)) T
          have h7 := Int.mul_ediv_add_emod (4 * (m - p')) T
          have h8 := Int.emod_nonneg (4 * (m - p')) hT.ne'
          have h9 := Int.emod_lt_of_pos (4 * (m - p)) hT
          rw [he] at h7
          linarith
        intro p hp p' hp' he
        have hp1 := (mem_filter.1 hp).1
        have hp2 := (mem_filter.1 hp').1
        rcases lt_trichotomy p p' with h3 | h3 | h3
        · exact absurd he.symm (key p hp1 p' hp2 h3)
        · exact h3
        · exact absurd he (key p' hp2 p hp1 h3)
    have h2 : #P' + #(P.filter fun p => ¬ 20 * T < m - p) = #P := by
      rw [hP']
      convert card_filter_add_card_filter_not (s := P) fun p => 20 * T < m - p
    obtain ⟨P₀, h3, h4, h5⟩ := ih P' (fun p hp p' hp' => hP p (mem_filter.1 hp).1 p'
      (mem_filter.1 hp').1) (by omega)
    have hmP : m ∉ P₀ := fun h => by
      have := (mem_filter.1 (h3 h)).2; omega
    refine ⟨insert m P₀, insert_subset hm (h3.trans (filter_subset _ _)), by
      rw [card_insert_of_notMem hmP, h4], ?_⟩
    intro p hp p' hp' hlt
    rcases mem_insert.1 hp with rfl | hp1
    · rcases mem_insert.1 hp' with rfl | hp2
      · omega
      · have := (mem_filter.1 (h3 hp2)).2; omega
    · rcases mem_insert.1 hp' with rfl | hp2
      · exact (mem_filter.1 (h3 hp1)).2
      · exact h5 p hp1 p' hp2 hlt

section

variable {F : Finset (ℤ × ℤ)} {b K : ℕ}

/-- The middle of a row. -/
def mid (F : Finset (ℤ × ℤ)) (z : ℤ) : Finset ℤ := trim (colOf F z)

lemma mid_mem {z u : ℤ} (h : u ∈ mid F z) : (z, u) ∈ F := mem_colOf.1 (trim_subset _ h)

lemma card_mid {z : ℤ} (h : 16 * b ≤ #(colOf F z)) :
    #(colOf F z) ≤ 2 * #(mid F z) ∧ 8 * b ≤ #(mid F z) := by
  have := card_trim (colOf F z)
  unfold mid
  omega

/-- The rows of one dyadic class. -/
def InClass (F : Finset (ℤ × ℤ)) (b : ℕ) (T z : ℤ) : Prop :=
  16 * b ≤ #(colOf F z) ∧ (∃ u ∈ mid F z, ∃ u' ∈ mid F z, T ≤ u' - u) ∧
    ∀ u ∈ mid F z, ∀ u' ∈ mid F z, u' - u < 2 * T

/-- The list of a pivot. -/
def pivList (F : Finset (ℤ × ℤ)) (z : ℤ) : Finset ℤ :=
  farList F z (colOf F z) ∪ farList F z (mid F z)

/-- A row at distance at most `T / 4` from the pivot lies on its list. -/
lemma near_covered {T z z' u : ℤ} (hb : 1 ≤ b) (hT : 0 < T) (hz : InClass F b T z)
    (h : 4 * |z - z'| ≤ T) (hu : (z', u) ∈ F) : u ∈ farList F z (colOf F z) := by
  obtain ⟨h1, ⟨u₁, hu₁, u₂, hu₂, h2⟩, -⟩ := hz
  obtain ⟨h3, -, h4⟩ := mem_filter.1 hu₂
  obtain ⟨h5, h6, -⟩ := mem_filter.1 hu₁
  refine mem_image.2 ⟨_, mem_filter.2 ⟨hu, ?_⟩, rfl⟩
  have key : #(colOf F z) / 4 ≤ #{a ∈ colOf F z | |z - z'| < |u - a|} := by
    rcases le_or_gt (2 * u) (u₁ + u₂) with h7 | h7
    · refine h4.trans (card_le_card fun x hx => ?_)
      obtain ⟨h8, h9⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h8, ?_⟩
      rw [lt_abs]; right; linarith
    · refine h6.trans (card_le_card fun x hx => ?_)
      obtain ⟨h8, h9⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h8, ?_⟩
      rw [lt_abs]; left; linarith
  simp only
  omega

/-- An entry outside the list of the middle is strictly dominated over the trimmed middle. -/
lemma dominated_of_notMem {z z' u : ℤ} (hc : 8 ≤ #(mid F z)) (hzz : z' ≤ z) (hu : (z', u) ∈ F)
    (h : u ∉ farList F z (mid F z)) : ∀ a ∈ trim (mid F z), |u - a| < z - z' := by
  have h1 : 10 * #{a ∈ mid F z | |z - z'| < |u - a|} < #(mid F z) := by
    by_contra h2
    exact h (mem_image.2 ⟨_, mem_filter.2 ⟨hu, not_lt.1 h2⟩, rfl⟩)
  rw [abs_of_nonneg (by omega)] at h1
  intro a ha
  obtain ⟨h3, h4, h5⟩ := mem_filter.1 ha
  rw [abs_lt]
  constructor
  · by_contra h6
    have : #{x ∈ mid F z | a < x} ≤ #{a ∈ mid F z | z - z' < |u - a|} := by
      refine card_le_card fun x hx => ?_
      obtain ⟨h8, h9⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h8, ?_⟩
      rw [lt_abs]; right; linarith
    omega
  · by_contra h6
    have : #{x ∈ mid F z | x < a} ≤ #{a ∈ mid F z | z - z' < |u - a|} := by
      refine card_le_card fun x hx => ?_
      obtain ⟨h8, h9⟩ := mem_filter.1 hx
      refine mem_filter.2 ⟨h8, ?_⟩
      rw [lt_abs]; left; linarith
    omega

/-- The pivots of one class are few (Section 3.3). -/
lemma card_pivots {T : ℤ} (hb : 1 ≤ b) (hT : 0 < T) (hno : ¬ Dominated F b K) {P : Finset ℤ}
    (hP : ∀ p ∈ P, InClass F b T p)
    (hcov : ∀ p ∈ P, ∀ p' ∈ P, p' < p → ¬ #(mid F p') ≤ 2 * #(mid F p' ∩ pivList F p)) :
    #P ≤ 81 * (K + 1) := by
  classical
  by_contra hcon
  push Not at hcon
  have hgap : ∀ p ∈ P, ∀ p' ∈ P, p < p' → T < 4 * (p' - p) := by
    intro p hp p' hp' hlt
    by_contra h1
    refine hcov p' hp' p hp hlt ?_
    rw [inter_eq_left.2 fun u hu => ?_]
    · omega
    · exact mem_union_left _ (near_covered hb hT (hP p' hp')
        (by rw [abs_of_nonneg (by omega)]; omega) (mid_mem hu))
  have hne : P.Nonempty := card_pos.1 (by omega)
  have hm := P.max'_mem hne
  set m := P.max' hne with hmdef
  obtain ⟨P₀, h1, h2, h3⟩ := exists_spread hT (K + 1) (P.erase m)
    (fun p hp p' hp' => hgap p (mem_of_mem_erase hp) p' (mem_of_mem_erase hp'))
    (by rw [card_erase_of_mem hm]; omega)
  have h1' : P₀ ⊆ P := h1.trans (erase_subset _ _)
  have hlt : ∀ p ∈ P₀, p < m := fun p hp =>
    lt_of_le_of_ne (P.le_max' p (h1' hp)) (ne_of_mem_erase (h1 hp))
  have hcm : ∀ p ∈ P, 8 * b ≤ #(mid F p) := fun p hp => (card_mid (hP p hp).1).2
  -- many entries avoid the list of an earlier pivot
  have hmany : ∀ p ∈ P, ∀ p' ∈ P, p' < p →
      4 * b < #{u ∈ mid F p' | u ∉ farList F p (mid F p)} := by
    intro p hp p' hp' hpp
    have k1 := hcov p hp p' hp' hpp
    have k2 : #{u ∈ mid F p' | ¬ u ∉ farList F p (mid F p)} ≤ #(mid F p' ∩ pivList F p) :=
      card_le_card fun u hu => by
        obtain ⟨k3, k4⟩ := mem_filter.1 hu
        exact mem_inter.2 ⟨k3, mem_union_right _ (not_not.1 k4)⟩
    have k3 := card_filter_add_card_filter_not (s := mid F p') fun u => u ∉ farList F p (mid F p)
    have k4 := hcm p' hp'
    omega
  have hne0 : P₀.Nonempty := card_pos.1 (by omega)
  have hr := P₀.max'_mem hne0
  set r := P₀.max' hne0 with hrdef
  have hr' := h1' hr
  obtain ⟨v, hv⟩ : ∃ v, v ∈ ({u ∈ mid F r | u ∉ farList F m (mid F m)} : Finset ℤ) :=
    card_pos.1 (by have := hmany m hm r hr' (hlt r hr); omega)
  have hsel : ∀ p, ∃ u, p ∈ P₀ → (u ∈ mid F p ∧ u ∉ farList F m (mid F m)) ∧
      (p = r → u = v) ∧ (p ≠ r → |v - u| ≠ r - p) := by
    intro p
    by_cases hp : p ∈ P₀
    swap
    · exact ⟨0, fun h => absurd h hp⟩
    by_cases hpr : p = r
    · subst hpr
      exact ⟨v, fun _ => ⟨mem_filter.1 hv, fun _ => rfl, fun h => absurd rfl h⟩⟩
    have k1 := hmany m hm p (h1' hp) (hlt p hp)
    obtain ⟨u, hu, hu'⟩ : ∃ u ∈ ({u ∈ mid F p | u ∉ farList F m (mid F m)} : Finset ℤ),
        u ∉ ({v - (r - p), v + (r - p)} : Finset ℤ) := by
      by_contra hc
      push Not at hc
      have := (card_le_card hc).trans card_le_two
      omega
    refine ⟨u, fun _ => ⟨mem_filter.1 hu, fun h => absurd h hpr, fun _ he => hu' ?_⟩⟩
    have hrp : 0 ≤ r - p := by have := P₀.le_max' p hp; omega
    rw [abs_eq hrp] at he
    simp only [mem_insert, mem_singleton]
    omega
  choose g hg using hsel
  obtain ⟨A, hA1, hA2⟩ := exists_subset_card_eq (s := trim (mid F m)) (n := b) (by
    have := card_trim (mid F m)
    have := hcm m hm
    omega)
  have hmidA : ∀ a ∈ A, a ∈ mid F m := fun a ha => trim_subset _ (hA1 ha)
  refine hno ⟨T, m, A, P₀.image fun p => (p, g p), (r, g r), hT, hA2, fun a ha => mid_mem (hmidA a ha),
    fun a ha a' ha' => (hP m hm).2.2 a' (hmidA a' ha') a (hmidA a ha), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact mid_mem (hg p hp).1.1
  · rw [card_image_of_injective _ fun p p' h => congrArg Prod.fst h, h2]
  · intro q hq a ha
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact dominated_of_notMem (by have := hcm m hm; omega) (hlt p hp).le
      (mid_mem (hg p hp).1.1) (hg p hp).1.2 a (hA1 ha)
  · intro q hq q' hq' he
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    simp only at he
    rw [he]
  · intro q hq q' hq' hlt'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    obtain ⟨p', hp', rfl⟩ := mem_image.1 hq'
    simp only at hlt' ⊢
    refine ⟨h3 p hp p' hp' hlt', ?_⟩
    obtain ⟨u, hu⟩ : ∃ u, u ∈ ({u ∈ mid F p | u ∉ farList F p' (mid F p')} : Finset ℤ) :=
      card_pos.1 (by have := hmany p' (h1' hp') p (h1' hp) hlt'; omega)
    obtain ⟨hu1, hu2⟩ := mem_filter.1 hu
    have k0 := hcm p' (h1' hp')
    obtain ⟨a, ha⟩ : (trim (mid F p')).Nonempty := card_pos.1 (by
      have := card_trim (mid F p'); omega)
    have k1 := dominated_of_notMem (by omega) hlt'.le (mid_mem hu1) hu2 a ha
    have k2 := (hP p (h1' hp)).2.2
    have k3 := (hP p' (h1' hp')).2.2
    have a1 := k2 _ hu1 _ (hg p hp).1.1
    have a2 := k2 _ (hg p hp).1.1 _ hu1
    have a3 := k3 _ (trim_subset _ ha) _ (hg p' hp').1.1
    have a4 := k3 _ (hg p' hp').1.1 _ (trim_subset _ ha)
    rw [abs_lt] at k1
    rw [abs_le]
    constructor <;> linarith
  · exact mem_image_of_mem _ hr
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact P₀.le_max' p hp
  · intro q hq hne'
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    have hpr : p ≠ r := fun h => hne' (by rw [h])
    have := (hg p hp).2.2 hpr
    rw [(hg r hr).2.1 rfl]
    exact this

/-- **Lists for the large rows.** If all lists of bases of at least `b` entries have at most `Q₂`
entries and the configuration `Dominated` is absent, then a few lists of at most `2 Q₂` entries
serve all rows with at least `16 b` entries. Each such row has a quarter of its entries on its
list. -/
theorem exists_lists {Q₂ Λ : ℕ} (hb : 1 ≤ b)
    (hlist : ∀ z, ∀ A ⊆ colOf F z, b ≤ #A → #(farList F z A) ≤ Q₂)
    (hno : ¬ Dominated F b K) (hΛ : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) :
    ∃ I : Finset (Finset ℤ), #I ≤ Λ * (81 * (K + 1)) ∧ (∀ A ∈ I, #A ≤ 2 * Q₂) ∧
      ∀ z, 16 * b ≤ #(colOf F z) → ∃ A ∈ I, #(colOf F z) ≤ 4 * #(colOf F z ∩ A) := by
  classical
  set big : ℤ → Prop := fun z => 16 * b ≤ #(colOf F z) with hbig
  set Z := (F.image Prod.fst).filter big with hZ
  -- classes and pivots
  have hcls : ∀ z ∈ Z, ∃ i ∈ range Λ, InClass F b (2 ^ i) z := by
    intro z hz
    have hz' := (mem_filter.1 hz).2
    have h1 := (card_mid hz').2
    have hne : (mid F z).Nonempty := card_pos.1 (by omega)
    have hm1 := (mid F z).min'_mem hne
    have hm2 := (mid F z).max'_mem hne
    obtain ⟨B, hB⟩ : ∃ B : ℕ, (B : ℤ) = (mid F z).max' hne - (mid F z).min' hne :=
      ⟨((mid F z).max' hne - (mid F z).min' hne).toNat, by
        have := (mid F z).min'_le _ hm2; omega⟩
    have hlt := (mid F z).min'_lt_max'_of_card (by omega)
    have hB0 : B ≠ 0 := by omega
    refine ⟨Nat.log 2 B, mem_range.2 (Nat.log_lt_of_lt_pow hB0 ?_), hz', ⟨_, hm1, _, hm2, ?_⟩, ?_⟩
    · have := hΛ _ (mid_mem hm2) _ (mid_mem hm1)
      simp only at this
      rw [← hB] at this
      exact_mod_cast this
    · rw [← hB]; exact_mod_cast Nat.pow_log_le_self 2 hB0
    · intro u hu u' hu'
      have h2 := (mid F z).min'_le _ hu
      have h3 := (mid F z).le_max' _ hu'
      have h4 : (B : ℤ) < 2 ^ (Nat.log 2 B + 1) := by
        exact_mod_cast Nat.lt_pow_succ_log_self (b := 2) (by norm_num) B
      rw [pow_succ] at h4
      linarith
  have hpiv : ∀ i : ℕ, ∃ P : Finset ℤ, (∀ p ∈ P, InClass F b (2 ^ i) p) ∧ #P ≤ 81 * (K + 1) ∧
      ∀ z ∈ Z, InClass F b (2 ^ i) z → ∃ p ∈ P, #(mid F z) ≤ 2 * #(mid F z ∩ pivList F p) := by
    intro i
    obtain ⟨P, h1, h2, h3⟩ := exists_pivots (Z.filter (InClass F b (2 ^ i)))
      (fun p z => #(mid F z) ≤ 2 * #(mid F z ∩ pivList F p)) (fun z hz => by
        rw [inter_eq_left.2 fun u hu => ?_]
        · omega
        · exact mem_union_left _ (near_covered hb (T := 2 ^ i) (by positivity)
            (mem_filter.1 hz).2 (by simp) (mid_mem hu)))
    have h4 : ∀ p ∈ P, InClass F b (2 ^ i) p := fun p hp => (mem_filter.1 (h1 hp)).2
    exact ⟨P, h4, card_pivots hb (by positivity) hno h4 h3, fun z hz hz' =>
      h2 z (mem_filter.2 ⟨hz, hz'⟩)⟩
  choose P hP1 hP2 hP3 using hpiv
  refine ⟨(range Λ).biUnion fun i => (P i).image (pivList F), ?_, fun A hA => ?_, fun z hz => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc ∑ i ∈ range Λ, #((P i).image (pivList F)) ≤ ∑ _i ∈ range Λ, 81 * (K + 1) :=
          sum_le_sum fun i _ => card_image_le.trans (hP2 i)
      _ = _ := by simp
  · obtain ⟨i, -, hA⟩ := mem_biUnion.1 hA
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hA
    have hcl := hP1 i p hp
    have k2 := hlist p _ subset_rfl (by have := hcl.1; omega)
    have k3 := hlist p (mid F p) (trim_subset _) (by have := (card_mid hcl.1).2; omega)
    have k4 := card_union_le (farList F p (colOf F p)) (farList F p (mid F p))
    unfold pivList
    omega
  · have hzZ : z ∈ Z := by
      refine mem_filter.2 ⟨?_, hz⟩
      obtain ⟨u, hu⟩ := card_pos.1 (show 0 < #(colOf F z) by omega)
      exact mem_image.2 ⟨_, mem_colOf.1 hu, rfl⟩
    obtain ⟨i, hi, h1⟩ := hcls z hzZ
    obtain ⟨p, hp, h2⟩ := hP3 i z hzZ h1
    refine ⟨pivList F p, mem_biUnion.2 ⟨i, hi, mem_image_of_mem _ hp⟩, ?_⟩
    have h3 := (card_mid hz).1
    have h4 : #(mid F z ∩ pivList F p) ≤ #(colOf F z ∩ pivList F p) :=
      card_le_card (inter_subset_inter_right (trim_subset _))
    omega

/-- **Grouping.** If rows are few, all lists of large bases have at most `Q₂` entries, subfamilies
satisfy the incidence bound with constant `E`, and the configuration `Dominated` is absent, then
the family is small. -/
theorem grouping {Q₁ Q₂ E Λ : ℕ} (hb : 1 ≤ b) (hrows : #(F.image Prod.fst) ≤ Q₁)
    (hlist : ∀ z, ∀ A ⊆ colOf F z, b ≤ #A → #(farList F z A) ≤ Q₂)
    (hE : ∀ F' ⊆ F, #(F'.image Prod.snd) ≤ 2 * Q₂ →
      #F' ^ 2 ≤ E * (#(F'.image Prod.snd) * #(F'.image Prod.fst)))
    (hno : ¬ Dominated F b K) (hΛ : ∀ p ∈ F, ∀ q ∈ F, p.2 - q.2 < 2 ^ Λ) :
    ∃ m, #F ≤ 16 * b * Q₁ + m ∧ m ^ 2 ≤ 2592 * (Λ * (K + 1)) * (Q₁ * Q₂ * E) := by
  classical
  set big : ℤ → Prop := fun z => 16 * b ≤ #(colOf F z) with hbig
  set Z := (F.image Prod.fst).filter big with hZ
  have hcol : ∀ z, #{p ∈ F | p.1 = z} = #(colOf F z) := fun z => by
    refine (card_image_of_injOn fun p hp q hq h => ?_).symm
    exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
  have hsmall : #(F.filter fun p => ¬ big p.1) ≤ 16 * b * Q₁ := by
    refine (card_le_mul_card_image (f := Prod.fst) _ (16 * b) fun z hz => ?_).trans
      (Nat.mul_le_mul_left _ ((card_le_card (image_subset_image (filter_subset _ _))).trans hrows))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    have h1 := (mem_filter.1 hp).2
    refine le_trans (card_le_card (filter_subset_filter _ (filter_subset _ _))) ?_
    rw [hcol]
    exact (not_le.1 h1).le
  have hsplit := card_filter_add_card_filter_not (s := F) fun p => big p.1
  refine ⟨#(F.filter fun p => big p.1), by omega, ?_⟩
  obtain ⟨I, hIcard, hIQ, hIz⟩ := exists_lists hb hlist hno hΛ
  have hJ : ∀ z, ∃ J, z ∈ Z → J ∈ I ∧ #(colOf F z) ≤ 4 * #(colOf F z ∩ J) := by
    intro z
    by_cases hz : z ∈ Z
    · obtain ⟨A, hA, h1⟩ := hIz z (mem_filter.1 hz).2
      exact ⟨A, fun _ => ⟨hA, h1⟩⟩
    · exact ⟨∅, fun h => absurd h hz⟩
  choose J hJ1 using hJ
  have hbigZ : ∀ p ∈ F, big p.1 → p.1 ∈ Z := fun p hp h =>
    mem_filter.2 ⟨mem_image_of_mem _ hp, h⟩
  set F₁ := F.filter fun p => big p.1 ∧ p.2 ∈ J p.1 with hF₁
  have h1 : #(F.filter fun p => big p.1) ≤ 4 * #F₁ := by
    have e1 : #(F.filter fun p => big p.1) = ∑ z ∈ Z, #(colOf F z) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Z) fun p hp =>
        hbigZ p (mem_filter.1 hp).1 (mem_filter.1 hp).2]
      refine sum_congr rfl fun z hz => ?_
      rw [filter_filter, ← hcol]
      refine congrArg card (filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩)
      rw [h]; exact (mem_filter.1 hz).2
    have e2 : #F₁ = ∑ z ∈ Z, #(colOf F z ∩ J z) := by
      rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := Z) fun p hp =>
        hbigZ p (mem_filter.1 hp).1 (mem_filter.1 hp).2.1]
      refine sum_congr rfl fun z hz => ?_
      refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp q hq h => ?_) fun u hu => ?_
      · obtain ⟨h1, rfl⟩ := mem_filter.1 hp
        obtain ⟨h2, h3, h4⟩ := mem_filter.1 h1
        exact mem_inter.2 ⟨mem_colOf.2 h2, h4⟩
      · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hq).2.symm) h
      · obtain ⟨h2, h3⟩ := mem_inter.1 hu
        exact ⟨(z, u), mem_filter.2 ⟨mem_filter.2 ⟨mem_colOf.1 h2, (mem_filter.1 hz).2, h3⟩, rfl⟩,
          rfl⟩
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun z hz => ?_
    exact (hJ1 z hz).2
  have h2 : #F₁ = ∑ j ∈ I, #{p ∈ F₁ | J p.1 = j} :=
    card_eq_sum_card_fiberwise fun p hp =>
      (hJ1 _ (hbigZ p (mem_filter.1 hp).1 (mem_filter.1 hp).2.1)).1
  have h3 : ∀ j ∈ I, #{p ∈ F₁ | J p.1 = j} ^ 2 ≤ E * (2 * Q₂) * #{z ∈ Z | J z = j} := by
    intro j hj
    have hsub : ({p ∈ F₁ | J p.1 = j} : Finset (ℤ × ℤ)) ⊆ F :=
      (filter_subset _ _).trans (filter_subset _ _)
    have hu : #(({p ∈ F₁ | J p.1 = j} : Finset (ℤ × ℤ)).image Prod.snd) ≤ 2 * Q₂ := by
      refine (card_le_card fun u hu => ?_).trans (hIQ j hj)
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hu
      obtain ⟨k2, rfl⟩ := mem_filter.1 hp
      exact (mem_filter.1 k2).2.2
    refine (hE _ hsub hu).trans ?_
    rw [mul_assoc]
    refine Nat.mul_le_mul_left _ (Nat.mul_le_mul hu (card_le_card fun z hz => ?_))
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hz
    obtain ⟨k2, k3⟩ := mem_filter.1 hp
    exact mem_filter.2 ⟨hbigZ p (mem_filter.1 k2).1 (mem_filter.1 k2).2.1, k3⟩
  have h4 : ∑ j ∈ I, #{z ∈ Z | J z = j} ≤ Q₁ := by
    rw [← card_eq_sum_card_fiberwise fun z hz => (hJ1 z hz).1]
    exact (card_le_card (filter_subset _ _)).trans hrows
  calc #(F.filter fun p => big p.1) ^ 2 ≤ (4 * #F₁) ^ 2 := Nat.pow_le_pow_left h1 2
    _ = 16 * (∑ j ∈ I, #{p ∈ F₁ | J p.1 = j}) ^ 2 := by rw [← h2]; ring
    _ ≤ 16 * (#I * ∑ j ∈ I, #{p ∈ F₁ | J p.1 = j} ^ 2) :=
        Nat.mul_le_mul_left _ sq_sum_le_card_mul_sum_sq
    _ ≤ 16 * (#I * ∑ j ∈ I, E * (2 * Q₂) * #{z ∈ Z | J z = j}) := by
        gcongr with j hj; exact h3 j hj
    _ = 16 * #I * (E * (2 * Q₂)) * ∑ j ∈ I, #{z ∈ Z | J z = j} := by rw [← mul_sum]; ring
    _ ≤ 16 * (Λ * (81 * (K + 1))) * (E * (2 * Q₂)) * Q₁ := by gcongr
    _ = _ := by ring

end

end Erdos84CycleSets
