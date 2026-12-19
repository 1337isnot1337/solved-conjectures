import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity
import Mathlib.Data.Int.Interval
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic

/-!
# Typical deletion orders in infinite abelian groups

Formalization of `results/grekos-group-orders`.  See `FORMALIZATION.md` there.
-/

open Pointwise

set_option linter.unusedSectionVars false

namespace GrekosGroupOrders

section Defs

variable {G : Type*} [AddCommGroup G]

/-- `X` is cofinite in `G`. -/
def Cof (X : Set G) : Prop := Xᶜ.Finite

/-- Sums of exactly `k` elements of `A` (repetitions allowed), as multisets. -/
def Sums (A : Set G) (k : ℕ) : Set G :=
  {n | ∃ s : Multiset G, Multiset.card s = k ∧ (∀ x ∈ s, x ∈ A) ∧ s.sum = n}

lemma nsmul_eq_sums (A : Set G) (k : ℕ) : k • A = Sums A k := by
  induction k with
  | zero =>
    ext n
    simp only [zero_nsmul, Set.mem_zero, Sums, Set.mem_ofPred_eq]
    constructor
    · rintro rfl; exact ⟨0, by simp⟩
    · rintro ⟨s, hs, -, rfl⟩
      rw [Multiset.card_eq_zero] at hs; simp [hs]
  | succ k ih =>
    ext n
    rw [succ_nsmul, ih]
    simp only [Set.mem_add, Sums, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨s, hs, hsA, rfl⟩, a, ha, rfl⟩
      refine ⟨a ::ₘ s, by simp [hs], ?_, by simp [add_comm]⟩
      intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact ha
      · exact hsA x hx
    · rintro ⟨s, hs, hsA, rfl⟩
      classical
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
      refine ⟨(s.erase a).sum, ⟨s.erase a, ?_, fun x hx => hsA x (Multiset.mem_of_mem_erase hx),
        rfl⟩, a, hsA a ha, ?_⟩
      · rw [Multiset.card_erase_of_mem ha, hs]; rfl
      · conv_rhs => rw [← Multiset.cons_erase ha]
        simp [add_comm]

/-- The order of `A ⊆ G`: the least positive `h` such that `h • A` is cofinite in `G`,
or `⊤` if there is none. -/
noncomputable def order (A : Set G) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : 0 < h ∧ Cof (h • A)), (h : ℕ∞)

/-- The typical deletion order of `A`: the least `k` such that `order (A \ {a}) ≤ k` for all
but finitely many `a ∈ A`. -/
noncomputable def typicalOrder (A : Set G) : ℕ∞ :=
  sInf {k : ℕ∞ | {a | a ∈ A ∧ k < order (A \ {a})}.Finite}

/-- `S_G(h)`: the least bound on the typical deletion order valid for every basis of `G` of
order at most `h`. -/
noncomputable def S (G : Type*) [AddCommGroup G] (h : ℕ) : ℕ∞ :=
  ⨆ (A : Set G) (_ : order A ≤ h), typicalOrder A

/-- A small helper replacing `linarith` in abelian groups. -/
lemma aeq {x y u v : G} (h : u = v) (e : x - y = u - v) : x = y := by
  rw [← sub_eq_zero, e, h, sub_self]

lemma order_le_of_cof {A : Set G} {h : ℕ} (hh : 0 < h) (hc : Cof (h • A)) : order A ≤ h :=
  iInf₂_le h ⟨hh, hc⟩

lemma cof_succ {B : Set G} {h : ℕ} (hB : B.Nonempty) (hc : Cof (h • B)) :
    Cof ((h + 1) • B) := by
  obtain ⟨b, hb⟩ := hB
  refine (hc.image (fun x => x + b)).subset fun y hy => ⟨y - b, fun hm => hy ?_, by abel⟩
  rw [succ_nsmul]
  exact ⟨y - b, hm, b, hb, by abel⟩

lemma cof_mono {B : Set G} {h k : ℕ} (hB : B.Nonempty) (hhk : h ≤ k)
    (hc : Cof (h • B)) : Cof (k • B) := by
  induction k, hhk using Nat.le_induction with
  | base => exact hc
  | succ k _ ih => exact cof_succ hB ih

lemma cof_of_order_le {B : Set G} {k : ℕ} (hB : B.Nonempty) (hk : order B ≤ k) :
    Cof (k • B) := by
  by_contra hcon
  have : (k : ℕ∞) < order B := by
    unfold order
    rw [lt_iInf_iff]
    refine ⟨((k + 1 : ℕ) : ℕ∞), by exact_mod_cast Nat.lt_succ_self k, ?_⟩
    intro h
    refine le_iInf fun hh => ?_
    have hkh : k < h := by
      by_contra hle
      exact hcon (cof_mono hB (not_lt.1 hle) hh.2)
    exact_mod_cast hkh
  exact absurd hk (not_le.2 this)

lemma le_order_of_not_cof {B : Set G} {k : ℕ} (hB : B.Nonempty) (hk : ¬ Cof (k • B)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ order B := by
  unfold order
  refine le_iInf₂ fun j hj => ?_
  have : k < j := by
    by_contra hle
    exact hk (cof_mono hB (not_lt.1 hle) hj.2)
  exact_mod_cast this

lemma nonempty_of_order_ne_top [Infinite G] [DecidableEq G] {A : Set G} (h : order A ≠ ⊤) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  subst hA
  apply h
  unfold order
  refine iInf₂_eq_top.2 fun j hj => ?_
  exfalso
  have hfin : ((j • (∅ : Set G))ᶜ).Finite := hj.2
  rw [nsmul_eq_sums] at hfin
  have hempty : Sums (∅ : Set G) j = ∅ := by
    ext n
    simp only [Sums, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨s, hs, hsA, -⟩
    obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
    exact hsA x hx
  rw [hempty, Set.compl_empty] at hfin
  exact Set.infinite_univ hfin

end Defs

/-! ## The upper bound `S_G(h) ≤ 2h - 1` -/

section Upper

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- `c ∈ A` is *bad* (for `h = m + 1`): `(2m+1)(A \ {c})` is not cofinite. -/
def Bad (A : Set G) (m : ℕ) (c : G) : Prop := c ∈ A ∧ ¬ Cof (Sums (A \ {c}) (2 * m + 1))

/-- Standing hypotheses of the proof by contradiction. -/
structure Hyp (A : Set G) (m : ℕ) : Prop where
  hm : 1 ≤ m
  base : Cof (Sums A (m + 1))
  inf : {c | Bad A m c}.Infinite

lemma Bad.omit {A : Set G} {m : ℕ} {c : G} (hc : Bad A m c) {F : Set G} (hF : F.Finite) :
    ∃ n ∉ F, n ∉ Sums (A \ {c}) (2 * m + 1) := by
  have hinf : (Sums (A \ {c}) (2 * m + 1))ᶜ.Infinite := hc.2
  obtain ⟨n, hn, hnF⟩ := (hinf.sdiff hF).nonempty
  exact ⟨n, hnF, hn⟩

lemma mem_sums_diff {A : Set G} {c : G} {k : ℕ} {s : Multiset G} (hs : Multiset.card s = k)
    (hA : ∀ x ∈ s, x ∈ A) (hc : ∀ x ∈ s, x ≠ c) : s.sum ∈ Sums (A \ {c}) k :=
  ⟨s, hs, fun x hx => ⟨hA x hx, hc x hx⟩, rfl⟩

/-- The (finite) set of translates `x + f i` of the complement of `Sums A (m+1)`. -/
lemma base_avoid {A : Set G} {m : ℕ} (H : Hyp A m) {ι : Type*} (I : Finset ι) (f : ι → G) :
    ∃ X : Set G, X.Finite ∧ ∀ n ∉ X, ∀ i ∈ I, n - f i ∈ Sums A (m + 1) := by
  refine ⟨⋃ i ∈ I, (fun x => x + f i) '' (Sums A (m + 1))ᶜ,
    I.finite_toSet.biUnion fun i _ => H.base.image _, fun n hn i hi => ?_⟩
  by_contra hcon
  exact hn (Set.mem_biUnion hi ⟨n - f i, hcon, by abel⟩)

/-- **Reflection.** -/
lemma reflect {A : Set G} {m : ℕ} (H : Hyp A m) {ι : Type*} (I : Finset ι) (f : ι → G)
    (hf : ∀ i ∈ I, f i ∈ Sums A m) {F : Set G} (hF : F.Finite) :
    ∃ z ∉ F, ∀ i ∈ I, z - f i ∈ Sums A m := by
  choose! ρ hρ using hf
  obtain ⟨c, ⟨hc, hcF⟩⟩ := (H.inf.sdiff (I.biUnion fun i => (ρ i).toFinset).finite_toSet).nonempty
  obtain ⟨X, hX, hXn⟩ := base_avoid H I f
  obtain ⟨n, hn, hnot⟩ := hc.omit (hX.union (hF.image (fun x => x + c)))
  refine ⟨n - c, fun hmem => hn (Or.inr ⟨n - c, hmem, by abel⟩), fun i hi => ?_⟩
  obtain ⟨hρc, hρA, hρs⟩ := hρ i hi
  obtain ⟨s, hs, hsA, hsum⟩ := hXn n (fun h => hn (Or.inl h)) i hi
  by_cases hcs : c ∈ s
  · refine ⟨s.erase c, ?_, fun x hx => hsA x (Multiset.mem_of_mem_erase hx), ?_⟩
    · rw [Multiset.card_erase_of_mem hcs, hs]; rfl
    · have := Multiset.sum_erase hcs
      rw [hsum] at this
      exact aeq this (by abel)
  · exfalso
    apply hnot
    have hcρ : ∀ x ∈ ρ i, x ≠ c := by
      rintro x hx rfl
      exact hcF (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i, hi, Multiset.mem_toFinset.2 hx⟩))
    have := mem_sums_diff (s := s + ρ i) (k := 2 * m + 1) (A := A) (c := c)
      (by rw [Multiset.card_add, hs, hρc]; ring)
      (fun x hx => (Multiset.mem_add.1 hx).elim (hsA x) (hρA x))
      (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hcs h) (hcρ x))
    rwa [Multiset.sum_add, hsum, hρs, sub_add_cancel] at this

/-- **Adding a negative variable.** -/
lemma addNeg {A : Set G} {m : ℕ} (H : Hyp A m) {c : G} (hc : Bad A m c) {ι : Type*}
    (I : Finset ι) (f : ι → G) (h1 : ∀ i ∈ I, f i ∈ Sums (A \ {c}) m)
    (h2 : ∀ i ∈ I, f i + c ∈ Sums (A \ {c}) (m + 1)) (V : Finset G) (hV : ∀ v ∈ V, v ∈ A)
    {F : Set G} (hF : F.Finite) : ∃ z ∉ F, ∀ i ∈ I, ∀ v ∈ V, z + f i - v ∈ Sums A m := by
  obtain ⟨X, hX, hXn⟩ := base_avoid H I f
  obtain ⟨n, hn, hnot⟩ := hc.omit hX
  have key : ∀ i ∈ I, n - (c + c) - f i ∈ Sums A (m - 1) := by
    intro i hi
    obtain ⟨s, hs, hsA, hsum⟩ := hXn n hn i hi
    obtain ⟨r1, hr1c, hr1A, hr1s⟩ := h1 i hi
    obtain ⟨r2, hr2c, hr2A, hr2s⟩ := h2 i hi
    have hcount : 2 ≤ Multiset.count c s := by
      by_contra hlt
      apply hnot
      rcases (by omega : Multiset.count c s = 0 ∨ Multiset.count c s = 1) with h0 | h0
      · have hcs : c ∉ s := Multiset.count_eq_zero.1 h0
        have := mem_sums_diff (s := s + r1) (k := 2 * m + 1) (A := A) (c := c)
          (by rw [Multiset.card_add, hs, hr1c]; ring)
          (fun x hx => (Multiset.mem_add.1 hx).elim (hsA x) (fun h => (hr1A x h).1))
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hcs h)
            (fun h => (hr1A x h).2))
        rwa [Multiset.sum_add, hsum, hr1s, sub_add_cancel] at this
      · have hcs : c ∈ s := Multiset.count_pos.1 (by omega)
        have hce : c ∉ s.erase c := by
          rw [← Multiset.count_eq_zero, Multiset.count_erase_self]; omega
        have := mem_sums_diff (s := s.erase c + r2) (k := 2 * m + 1) (A := A) (c := c)
          (by rw [Multiset.card_add, Multiset.card_erase_of_mem hcs, hs, hr2c]; simp; ring)
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => hsA x (Multiset.mem_of_mem_erase h))
            (fun h => (hr2A x h).1))
          (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hce h)
            (fun h => (hr2A x h).2))
        have he := Multiset.sum_erase hcs
        rw [Multiset.sum_add, hr2s] at this
        rw [hsum] at he
        convert this using 1
        exact aeq he.symm (by abel)
    have hc1 : c ∈ s := Multiset.count_pos.1 (by omega)
    have hc2 : c ∈ s.erase c := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    refine ⟨(s.erase c).erase c, ?_, fun x hx => hsA x
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)), ?_⟩
    · rw [Multiset.card_erase_of_mem hc2, Multiset.card_erase_of_mem hc1, hs]; simp
    · have e1 := Multiset.sum_erase hc1
      have e2 := Multiset.sum_erase hc2
      rw [← e2, hsum] at e1
      exact aeq e1 (by abel)
  have key2 : ∀ p ∈ I ×ˢ V, n - (c + c) - f p.1 + p.2 ∈ Sums A m := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨s, hs, hsA, hsum⟩ := key p.1 hp1
    refine ⟨p.2 ::ₘ s, ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hs]; have := H.hm; omega
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hV _ hp2
      · exact hsA x hx
    · rw [Multiset.sum_cons, hsum]; abel
  obtain ⟨z, hz, hz'⟩ := reflect H (I ×ˢ V) _ key2 (hF.image (fun x => x + (n - (c + c))))
  refine ⟨z - (n - (c + c)), fun hmem => hz ⟨_, hmem, by abel⟩, fun i hi v hv => ?_⟩
  have := hz' (i, v) (Finset.mem_product.2 ⟨hi, hv⟩)
  convert this using 1
  abel

/-! ### A Ramsey lemma for finite products -/

open Fintype in
/-- Any colouring of a product of sufficiently large finite sets with `r` colours has a
monochromatic subproduct with every side of size `M`. -/
theorem prod_ramsey (n r M : ℕ) : ∃ L : ℕ, ∀ T : Fin n → Finset G, (∀ i, L ≤ (T i).card) →
    ∀ col : (Fin n → G) → Fin r, ∃ S : Fin n → Finset G, (∀ i, S i ⊆ T i) ∧
      (∀ i, (S i).card = M) ∧ ∃ k : Fin r, ∀ τ ∈ piFinset S, col τ = k := by
  induction n with
  | zero =>
    refine ⟨0, fun T _ col => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      col (fun i => i.elim0), fun τ _ => ?_⟩⟩
    congr 1
    funext i
    exact i.elim0
  | succ n ih =>
    obtain ⟨L', hL'⟩ := ih
    refine ⟨max L' (r ^ (L' ^ n) * M), fun T hT col => ?_⟩
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr; exact (col 0).elim0
    have hT' : ∀ i : Fin n, ∃ t ⊆ T i.succ, t.card = L' := fun i =>
      Finset.exists_subset_card_eq (le_trans (le_max_left _ _) (hT i.succ))
    choose T' hT'T hT'c using hT'
    let P := piFinset T'
    let pat : G → (P → Fin r) := fun a τ => col (Fin.cons a τ.1)
    have hcardP : (Finset.univ : Finset (P → Fin r)).card = r ^ (L' ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Fintype.card_piFinset]
      simp [hT'c]
    have : Nonempty (P → Fin r) := ⟨fun _ => ⟨0, hr⟩⟩
    obtain ⟨π, -, hπ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := T 0) (t := Finset.univ) (f := pat) (n := M) (fun _ _ => Finset.mem_univ _)
      Finset.univ_nonempty (by rw [hcardP]; exact le_trans (le_max_right _ _) (hT 0))
    let col' : (Fin n → G) → Fin r := fun τ => if hτ : τ ∈ P then π ⟨τ, hτ⟩ else ⟨0, hr⟩
    obtain ⟨S', hS'T, hS'c, k, hk⟩ := hL' T' (fun i => (hT'c i).ge) col'
    obtain ⟨S0, hS0, hS0c⟩ := Finset.exists_subset_card_eq hπ
    refine ⟨Fin.cons S0 S', fun i => ?_, fun i => ?_, k, fun τ hτ => ?_⟩
    · refine Fin.cases ?_ (fun j => ?_) i
      · simp only [Fin.cons_zero]
        exact hS0.trans (Finset.filter_subset _ _)
      · simp only [Fin.cons_succ]
        exact (hS'T j).trans (hT'T j)
    · refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hS0c
      · simpa using hS'c j
    · rw [← Fin.cons_self_tail τ] at hτ ⊢
      rw [Fin.cons_mem_piFinset_cons] at hτ
      have h0 := Finset.mem_filter.1 (hS0 hτ.1)
      have hP : Fin.tail τ ∈ P := by
        rw [Fintype.mem_piFinset] at hτ ⊢
        exact fun i => hS'T i (hτ.2 i)
      have h1 : pat (τ 0) ⟨Fin.tail τ, hP⟩ = π ⟨Fin.tail τ, hP⟩ := by rw [h0.2]
      have h2 := hk _ hτ.2
      simp only [col', hP, dite_true] at h2
      rw [← h2, ← h1]

/-! ### Arrays of sums -/

/-- The entry `∑ σᵢ τᵢ + w` of an array with sign pattern `σ`. -/
def ent {n : ℕ} (σ : Fin n → ℤ) (τ : Fin n → G) (w : G) : G := ∑ i, σ i • τ i + w

/-- The number of positions where `σ` takes the value `v`. -/
def npos {n : ℕ} (σ : Fin n → ℤ) (v : ℤ) : ℕ := ∑ i, if σ i = v then 1 else 0

/-- Pairwise disjoint sides of size at least `N`, all consisting of bad elements. -/
def GoodSides (A : Set G) (m n N : ℕ) (S : Fin n → Finset G) : Prop :=
  (∀ i, N ≤ (S i).card) ∧ (∀ i, ∀ x ∈ S i, Bad A m x) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j))

/-- The shape `(σ, W)` is available: for every side size there are good sides such that
translates of the array avoiding any finite set lie in `m • A`. -/
def Avail (A : Set G) (m n : ℕ) (σ : Fin n → ℤ) (W : Finset G) : Prop :=
  ∀ N : ℕ, ∃ S : Fin n → Finset G, GoodSides A m n N S ∧
    ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ W,
      z + ent σ τ w ∈ Sums A m

/-- A sum of `k` terms outside `Sums U k` has at most `k - 1` terms in `U`. -/
lemma card_filter_le_of_not_mem {s : Multiset G} {U : Finset G} {k : ℕ}
    (hs : Multiset.card s = k) (hsum : s.sum ∉ Sums (U : Set G) k) :
    Multiset.card (s.filter (· ∈ U)) ≤ k - 1 := by
  by_contra hlt
  have hle := Multiset.card_le_card (Multiset.filter_le (· ∈ U) s)
  have heq : s.filter (· ∈ U) = s :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ s) (by omega)
  apply hsum
  refine ⟨s, hs, fun x hx => ?_, rfl⟩
  rw [← heq] at hx
  exact (Multiset.mem_filter.1 hx).2

lemma sums_finite (U : Finset G) (k : ℕ) : (Sums (U : Set G) k).Finite := by
  rw [← nsmul_eq_sums, ← Finset.coe_nsmul]
  exact Finset.finite_toSet _

lemma sum_update_smul {n : ℕ} (σ : Fin n → ℤ) (τ : Fin n → G) (i : Fin n) (x : G) :
    ∑ j, σ j • Function.update τ i x j = ∑ j, σ j • τ j + σ i • (x - τ i) := by
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, σ j • Function.update τ i x j =
      ∑ j ∈ Finset.univ.erase i, σ j • τ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this, smul_sub]; abel

lemma ent_update {n : ℕ} (σ : Fin n → ℤ) (τ : Fin n → G) (i : Fin n) (hi : σ i = 1) (x w : G) :
    ent σ (Function.update τ i x) w = ent σ τ w - τ i + x := by
  unfold ent; rw [sum_update_smul, hi, one_smul]; abel

lemma card_filter_eq_npos {n : ℕ} (σ : Fin n → ℤ) (v : ℤ) :
    (Finset.univ.filter (fun i => σ i = v)).card = npos σ v := by
  rw [Finset.card_filter]; rfl

/-- Avoiding a finite set with every translate by a finite set of offsets. -/
lemma avoid_offsets {F : Set G} (hF : F.Finite) (E : Finset G) :
    ∃ F' : Set G, F'.Finite ∧ ∀ z ∉ F', ∀ e ∈ E, z + e ∉ F := by
  refine ⟨⋃ e ∈ E, (fun x => x - e) '' F, E.finite_toSet.biUnion fun e _ => hF.image _,
    fun z hz e he hmem => hz (Set.mem_biUnion he ⟨z + e, hmem, by abel⟩)⟩

/-- **One step of the array induction** (unused position, product Ramsey, adding a negative
variable). -/
lemma step {A : Set G} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ} {W : Finset G}
    (hav : Avail A m n σ W) (hpos : (m - 1) * W.card < npos σ 1) (N : ℕ) :
    ∃ S : Fin n → Finset G, GoodSides A m n N S ∧ ∀ V : Finset G, (∀ v ∈ V, v ∈ A) →
      ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ W, ∀ v ∈ V,
        z + ent σ τ w - v ∈ Sums A m := by
  set M := N + m * W.card * N ^ n + 1 with hM
  obtain ⟨L, hL⟩ := prod_ramsey (G := G) n n M
  obtain ⟨Tb, ⟨hTcard, hTbad, hTdisj⟩, hTz⟩ := hav L
  set U := Finset.univ.biUnion Tb with hU
  obtain ⟨F0, hF0, hF0z⟩ := avoid_offsets (sums_finite U m)
    ((Fintype.piFinset Tb ×ˢ W).image (fun p => ent σ p.1 p.2))
  obtain ⟨z, hzF, hz⟩ := hTz F0 hF0
  have hrep : ∀ p ∈ Fintype.piFinset Tb ×ˢ W, z + ent σ p.1 p.2 ∈ Sums A m := fun p hp =>
    hz p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
  choose! ρ hρ using hrep
  have hsmall : ∀ p ∈ Fintype.piFinset Tb ×ˢ W,
      Multiset.card ((ρ p).filter (· ∈ U)) ≤ m - 1 := by
    intro p hp
    obtain ⟨hc, -, hs⟩ := hρ p hp
    refine card_filter_le_of_not_mem hc ?_
    rw [hs]
    exact hF0z z hzF _ (Finset.mem_image_of_mem _ hp)
  have hTU : ∀ i, ∀ x ∈ Tb i, x ∈ U := fun i x hx =>
    Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩
  -- existence of an unused positive position
  have hex : ∀ τ ∈ Fintype.piFinset Tb, ∃ i, σ i = 1 ∧ ∀ w ∈ W, τ i ∉ ρ (τ, w) := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    have hτ' := Fintype.mem_piFinset.1 hτ
    have hsub : (Finset.univ.filter (fun i => σ i = 1)).image τ ⊆
        W.biUnion (fun w => ((ρ (τ, w)).filter (· ∈ U)).toFinset) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, hiw⟩ := hcon i (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨w, hw, Multiset.mem_toFinset.2
        (Multiset.mem_filter.2 ⟨hiw, hTU i _ (hτ' i)⟩)⟩
    have hinj : Set.InjOn τ (Finset.univ.filter (fun i => σ i = 1) : Set (Fin n)) := by
      intro i _ j _ hij
      by_contra hne
      exact Finset.disjoint_left.1 (hTdisj i j hne) (hτ' i) (hij ▸ hτ' j)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, card_filter_eq_npos] at h1
    have h2 : (W.biUnion (fun w => ((ρ (τ, w)).filter (· ∈ U)).toFinset)).card ≤
        W.card * (m - 1) := by
      refine Finset.card_biUnion_le.trans ?_
      refine Finset.sum_le_card_nsmul _ _ _ fun w hw => ?_
      exact (Multiset.toFinset_card_le _).trans
        (hsmall (τ, w) (Finset.mem_product.2 ⟨hτ, hw⟩))
    rw [mul_comm] at h2
    omega
  have hn : 0 < n := by
    by_contra h0
    have : n = 0 := by omega
    subst this
    simp [npos] at hpos
  let i₀ : Fin n := ⟨0, hn⟩
  let col : (Fin n → G) → Fin n := fun τ =>
    if hτ : τ ∈ Fintype.piFinset Tb then (hex τ hτ).choose else i₀
  have hcol : ∀ τ ∈ Fintype.piFinset Tb, σ (col τ) = 1 ∧ ∀ w ∈ W, τ (col τ) ∉ ρ (τ, w) := by
    intro τ hτ
    simp only [col, hτ, dite_true]
    exact (hex τ hτ).choose_spec
  obtain ⟨S', hS'T, hS'c, k, hk⟩ := hL Tb hTcard col
  have hNS' : ∀ i, ∃ t ⊆ S' i, t.card = N := fun i =>
    Finset.exists_subset_card_eq (by rw [hS'c i]; omega)
  choose S hSS' hSc using hNS'
  have hSTb : ∀ i, S i ⊆ Tb i := fun i => (hSS' i).trans (hS'T i)
  have hPi : Fintype.piFinset S ⊆ Fintype.piFinset Tb :=
    Fintype.piFinset_subset _ _ hSTb
  set R := (Fintype.piFinset S ×ˢ W).biUnion (fun p => (ρ p).toFinset) with hR
  have hRcard' : R.card ≤ N ^ n * W.card * m := by
    refine Finset.card_biUnion_le.trans ?_
    have : (Fintype.piFinset S ×ˢ W).card = N ^ n * W.card := by
      rw [Finset.card_product, Fintype.card_piFinset]; simp [hSc]
    rw [← this]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hp' : p ∈ Fintype.piFinset Tb ×ˢ W :=
      Finset.mem_product.2 ⟨hPi (Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2⟩
    exact (Multiset.toFinset_card_le _).trans (hρ p hp').1.le
  have hRcard : R.card < (S' k \ S k).card := by
    rw [Finset.card_sdiff_of_subset (hSS' k), hS'c k, hSc k]
    have : N ^ n * W.card * m = m * W.card * N ^ n := by ring
    omega
  obtain ⟨c, hcR, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hRcard
  obtain ⟨hcS', hcS⟩ := Finset.mem_sdiff.1 hcR
  have hcbad : Bad A m c := hTbad k c (hS'T k hcS')
  refine ⟨S, ⟨fun i => (hSc i).ge, fun i x hx => hTbad i x (hSTb i hx),
    fun i j hij => Finset.disjoint_of_subset_left (hSTb i)
      (Finset.disjoint_of_subset_right (hSTb j) (hTdisj i j hij))⟩, fun V hV F hF => ?_⟩
  have hnotc : ∀ p ∈ Fintype.piFinset S ×ˢ W, ∀ x ∈ ρ p, x ≠ c := by
    rintro p hp x hx rfl
    exact hcU (Finset.mem_biUnion.2 ⟨p, hp, Multiset.mem_toFinset.2 hx⟩)
  have H1 : ∀ p ∈ Fintype.piFinset S ×ˢ W, z + ent σ p.1 p.2 ∈ Sums (A \ {c}) m := by
    intro p hp
    have hp' : p ∈ Fintype.piFinset Tb ×ˢ W :=
      Finset.mem_product.2 ⟨hPi (Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2⟩
    obtain ⟨hc1, hc2, hc3⟩ := hρ p hp'
    rw [← hc3]
    exact mem_sums_diff hc1 hc2 (hnotc p hp)
  have H2 : ∀ p ∈ Fintype.piFinset S ×ˢ W, z + ent σ p.1 p.2 + c ∈ Sums (A \ {c}) (m + 1) := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    have hp1' := Fintype.mem_piFinset.1 hp1
    set τ' := Function.update p.1 k c with hτ'
    have hτ'S' : τ' ∈ Fintype.piFinset S' := by
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j = k
      · subst hj; simp [τ', hcS']
      · simp only [τ', Function.update_of_ne hj]; exact hSS' j (hp1' j)
    have hτ'Tb : τ' ∈ Fintype.piFinset Tb :=
      Fintype.piFinset_subset _ _ hS'T hτ'S'
    have hcolk : col τ' = k := hk τ' hτ'S'
    obtain ⟨hσk, hunused⟩ := hcol τ' hτ'Tb
    rw [hcolk] at hσk hunused
    have hτ'k : τ' k = c := by simp [τ']
    rw [hτ'k] at hunused
    have hq : (τ', p.2) ∈ Fintype.piFinset Tb ×ˢ W := Finset.mem_product.2 ⟨hτ'Tb, hp2⟩
    obtain ⟨hc1, hc2, hc3⟩ := hρ _ hq
    have hpk : p.1 k ∈ S k := hp1' k
    have hpkA : p.1 k ∈ A := (hTbad k _ (hSTb k hpk)).1
    have hpkc : p.1 k ≠ c := by rintro h; exact hcS (h ▸ hpk)
    have := mem_sums_diff (A := A) (c := c) (s := p.1 k ::ₘ ρ (τ', p.2)) (k := m + 1)
      (by rw [Multiset.card_cons, hc1])
      (fun x hx => (Multiset.mem_cons.1 hx).elim (fun h => h ▸ hpkA) (hc2 x))
      (fun x hx => (Multiset.mem_cons.1 hx).elim (fun h => h ▸ hpkc)
        (fun h => by rintro rfl; exact hunused p.2 hp2 h))
    rw [Multiset.sum_cons, hc3, ent_update σ p.1 k hσk] at this
    convert this using 1; abel
  obtain ⟨z', hz'F, hz'⟩ := addNeg H hcbad (Fintype.piFinset S ×ˢ W)
    (fun p => z + ent σ p.1 p.2) H1 H2 V hV (hF.image (fun x => x - z))
  refine ⟨z' + z, fun hmem => hz'F ⟨_, hmem, by abel⟩, fun τ hτ w hw v hv => ?_⟩
  have := hz' (τ, w) (Finset.mem_product.2 ⟨hτ, hw⟩) v hv
  convert this using 1
  abel

/-! ### Growing the arrays -/

lemma extend_sides {A : Set G} {m : ℕ} (H : Hyp A m) {n N : ℕ} {S : Fin n → Finset G}
    (hS : GoodSides A m n N S) : ∃ V : Finset G, GoodSides A m (n + 1) N (Fin.cons V S) := by
  obtain ⟨hc, hb, hd⟩ := hS
  obtain ⟨V, hVC, hVcard⟩ :=
    (H.inf.sdiff (Finset.univ.biUnion S).finite_toSet).exists_subset_card_eq N
  have hVb : ∀ x ∈ V, Bad A m x := fun x hx => (hVC hx).1
  have hVd : ∀ j, Disjoint V (S j) := fun j => Finset.disjoint_left.2 fun x hx hxS =>
    (hVC hx).2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hxS⟩))
  refine ⟨V, fun i => ?_, fun i => ?_, fun i j hij => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [hVcard]
    · simpa using hc j
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hVb
    · simpa using hb j
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hVd j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hVd i).symm
      | succ j => simpa using hd i j (fun h => hij (by rw [h]))

lemma exists_goodSides {A : Set G} {m : ℕ} (H : Hyp A m) (n N : ℕ) :
    ∃ S : Fin n → Finset G, GoodSides A m n N S := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih
    obtain ⟨V, hV⟩ := extend_sides H hS
    exact ⟨_, hV⟩

lemma npos_cons {n : ℕ} (x : ℤ) (σ : Fin n → ℤ) (v : ℤ) :
    npos (Fin.cons x σ : Fin (n + 1) → ℤ) v = (if x = v then 1 else 0) + npos σ v := by
  simp only [npos, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

lemma npos_neg {n : ℕ} (σ : Fin n → ℤ) : npos (fun i => -σ i) 1 = npos σ (-1) := by
  unfold npos
  refine Finset.sum_congr rfl fun i _ => ?_
  have : (-σ i = 1) ↔ (σ i = -1) := by constructor <;> intro h <;> linarith
  simp only [this]

lemma npos_const {n : ℕ} : npos (fun _ : Fin n => (1 : ℤ)) 1 = n := by
  simp [npos]

/-- The base shape: `m` positive positions and no shift. -/
lemma availBase {A : Set G} {m : ℕ} (H : Hyp A m) : Avail A m m (fun _ => 1) {0} := by
  intro N
  obtain ⟨S, hS⟩ := exists_goodSides H m N
  refine ⟨S, hS, fun F hF => ?_⟩
  have h0 : ∀ τ ∈ Fintype.piFinset S, ∑ i, τ i ∈ Sums A m := by
    intro τ hτ
    refine ⟨Finset.univ.val.map τ, by simp, fun x hx => ?_, rfl⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (hS.2.1 i _ (Fintype.mem_piFinset.1 hτ i)).1
  obtain ⟨z0, -, hz0⟩ := reflect H _ _ h0 Set.finite_empty
  obtain ⟨z, hz, hz'⟩ := reflect H _ _ hz0 (hF.image (fun x => x + z0))
  refine ⟨z - z0, fun hmem => hz ⟨_, hmem, by abel⟩, fun τ hτ w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp only [ent, one_smul, add_zero]
  abel

/-- Adding a negative side. -/
lemma availNeg {A : Set G} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ}
    (hav : Avail A m n σ {0}) (hpos : m ≤ npos σ 1) :
    Avail A m (n + 1) (Fin.cons (-1) σ) {0} := by
  intro N
  have hpos' : (m - 1) * ({0} : Finset G).card < npos σ 1 := by
    have := H.hm; simp; omega
  obtain ⟨S, hS, hz⟩ := step H hav hpos' N
  obtain ⟨hc, hb, hd⟩ := hS
  obtain ⟨V, hVC, hVcard⟩ :=
    (H.inf.sdiff (Finset.univ.biUnion S).finite_toSet).exists_subset_card_eq N
  have hVb : ∀ x ∈ V, Bad A m x := fun x hx => (hVC hx).1
  have hVd : ∀ j, Disjoint V (S j) := fun j => Finset.disjoint_left.2 fun x hx hxS =>
    (hVC hx).2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hxS⟩))
  refine ⟨Fin.cons V S, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun F hF => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp [hVcard]
    · simpa using hc j
  · refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hVb
    · simpa using hb j
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => simpa using hVd j
    | succ i =>
      induction j using Fin.cases with
      | zero => simpa using (hVd i).symm
      | succ j => simpa using hd i j (fun h => hij (by rw [h]))
  · obtain ⟨z, hzF, hz'⟩ := hz V (fun v hv => (hVb v hv).1) F hF
    refine ⟨z, hzF, fun τ hτ w hw => ?_⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [← Fin.cons_self_tail τ] at hτ ⊢
    rw [Fin.cons_mem_piFinset_cons] at hτ
    have := hz' (Fin.tail τ) hτ.2 0 (Finset.mem_singleton_self 0) (τ 0) hτ.1
    convert this using 1
    simp only [ent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, add_zero,
      neg_smul, one_smul]
    abel

/-- Reflecting an array changes all its signs. -/
lemma availFlip {A : Set G} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ}
    (hav : Avail A m n σ {0}) : Avail A m n (fun i => -σ i) {0} := by
  intro N
  obtain ⟨S, hS, hz⟩ := hav N
  refine ⟨S, hS, fun F hF => ?_⟩
  obtain ⟨z0, -, hz0⟩ := hz ∅ Set.finite_empty
  obtain ⟨z, hzF, hz'⟩ := reflect H (Fintype.piFinset S) (fun τ => z0 + ent σ τ 0)
    (fun τ hτ => hz0 τ hτ 0 (Finset.mem_singleton_self 0)) (hF.image (fun x => x + z0))
  refine ⟨z - z0, fun hmem => hzF ⟨_, hmem, by abel⟩, fun τ hτ w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp only [ent, neg_smul, Finset.sum_neg_distrib, add_zero]
  abel

/-- Subtracting a finite set of elements of `A` from the shift set. -/
lemma availSub {A : Set G} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ} {W : Finset G}
    (hav : Avail A m n σ W) (hpos : (m - 1) * W.card < npos σ 1) (D : Finset G)
    (hD : ∀ x ∈ D, x ∈ A) : Avail A m n σ (W - D) := by
  intro N
  obtain ⟨S, hS, hz⟩ := step H hav hpos N
  refine ⟨S, hS, fun F hF => ?_⟩
  obtain ⟨z, hzF, hz'⟩ := hz D hD F hF
  refine ⟨z, hzF, fun τ hτ u hu => ?_⟩
  obtain ⟨w, hw, v, hv, rfl⟩ := Finset.mem_sub.1 hu
  have := hz' τ hτ w hw v hv
  convert this using 1
  simp only [ent]
  abel

/-- `Wseq D j = -(j D)` (as a set of shifts). -/
def Wseq (D : Finset G) : ℕ → Finset G
  | 0 => {0}
  | j + 1 => Wseq D j - D

lemma Wseq_card (D : Finset G) (j : ℕ) : (Wseq D j).card ≤ D.card ^ j := by
  induction j with
  | zero => simp [Wseq]
  | succ j ih =>
    simp only [Wseq]
    refine Finset.card_sub_le.trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ih

lemma Wseq_sub_mul (D : Finset G) {j : ℕ} {w x : G} (hw : w ∈ Wseq D j) (hx : x ∈ D)
    (r : ℕ) : w - r • x ∈ Wseq D (j + r) := by
  induction r with
  | zero => simpa using hw
  | succ r ih =>
    have := Finset.sub_mem_sub ih hx
    show w - (r + 1) • x ∈ Wseq D ((j + r) + 1)
    simp only [Wseq]
    convert this using 1
    rw [succ_nsmul]; abel

/-! ### The grid and the final repair -/

/-- The summand `r a_i + (m - r) e` of a grid point. -/
def gF (m : ℕ) {d : ℕ} (a : Fin d → G) (e : G) (i : Fin d) (r : ℕ) : G :=
  r • a i + (m - r) • e

/-- The grid point `-∑ (tᵢ aᵢ + (m - tᵢ) e)`. -/
def gval (m : ℕ) {d : ℕ} (a : Fin d → G) (e : G) (t : Fin d → Fin (m + 1)) : G :=
  -∑ i, gF m a e i (t i)

lemma gval_update (m : ℕ) {d : ℕ} (a : Fin d → G) (e : G) (t : Fin d → Fin (m + 1))
    (i : Fin d) (r : Fin (m + 1)) :
    gval m a e (Function.update t i r) = gval m a e t + gF m a e i (t i) - gF m a e i r := by
  unfold gval
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, gF m a e j (Function.update t i r j) =
      ∑ j ∈ Finset.univ.erase i, gF m a e j (t j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; abel

lemma gval_mem (m : ℕ) {d : ℕ} (a : Fin d → G) (e : G) (D : Finset G) (ha : ∀ i, a i ∈ D)
    (he : e ∈ D) (t : Fin d → Fin (m + 1)) : gval m a e t ∈ Wseq D (m * d) := by
  have key : ∀ s : Finset (Fin d), -∑ i ∈ s, gF m a e i (t i) ∈ Wseq D (m * s.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [Wseq]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
      have h1 := Wseq_sub_mul D ih (ha i) (t i)
      have h2 := Wseq_sub_mul D h1 he (m - (t i : ℕ))
      have hti : (t i : ℕ) ≤ m := Nat.lt_succ_iff.1 (t i).2
      have hidx : m * s.card + (t i : ℕ) + (m - (t i : ℕ)) = m * (s.card + 1) := by
        rw [Nat.mul_succ]; omega
      rw [hidx] at h2
      convert h2 using 1
      unfold gF; abel
  have := key Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **The grid contradiction.** -/
lemma grid_contra {A : Set G} {m : ℕ} (H : Hyp A m) {d : ℕ} (a : Fin d → G)
    (ha : Function.Injective a) (haC : ∀ i, Bad A m (a i)) (e : G) (heA : e ∈ A)
    (hea : ∀ i, e ≠ a i) (hd : (m + 1) * (m - 1) < d)
    (hgrid : ∀ F : Set G, F.Finite → ∃ z ∉ F, ∀ t : Fin d → Fin (m + 1),
      z + gval m a e t ∈ Sums A m) :
    False := by
  set U := Finset.univ.image a with hU
  obtain ⟨F0, hF0, hF0z⟩ := avoid_offsets (sums_finite U m) (Finset.univ.image (gval m a e))
  obtain ⟨z, hzF, hz⟩ := hgrid F0 hF0
  choose ρ hρ using hz
  -- at most `m - 1` marks occur in each chosen representation
  have hused : ∀ t, (Finset.univ.filter (fun i => a i ∈ ρ t)).card ≤ m - 1 := by
    intro t
    obtain ⟨hc, -, hs⟩ := hρ t
    have hsmall := card_filter_le_of_not_mem (U := U) hc (by
      rw [hs]; exact hF0z z hzF _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
    have hsub : (Finset.univ.filter (fun i => a i ∈ ρ t)).image a ⊆
        ((ρ t).filter (· ∈ U)).toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2
        ⟨(Finset.mem_filter.1 hi).2, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩)
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ ha] at this
    exact this.trans ((Multiset.toFinset_card_le _).trans hsmall)
  -- some line is free of its own mark
  have hline : ∃ i t, ∀ r : Fin (m + 1), a i ∉ ρ (Function.update t i r) := by
    by_contra hno
    push Not at hno
    have hcount : ∀ i, (m + 1) ^ d ≤ (m + 1) *
        (Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)).card := by
      intro i
      have hsurj : Set.SurjOn (fun p : (Fin d → Fin (m + 1)) × Fin (m + 1) =>
          Function.update p.1 i p.2)
          ↑((Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)) ×ˢ
            (Finset.univ : Finset (Fin (m + 1))))
          ↑(Finset.univ : Finset (Fin d → Fin (m + 1))) := by
        intro u _
        obtain ⟨r, hr⟩ := hno i u
        refine ⟨(Function.update u i r, u i), ?_, ?_⟩
        · simp [hr]
        · simp
      have := Finset.card_le_card_of_surjOn _ hsurj
      rw [Finset.card_product, Finset.card_univ, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin] at this
      linarith
    have hsum : ∑ i, (Finset.univ.filter (fun t : Fin d → Fin (m + 1) => a i ∈ ρ t)).card =
        ∑ t, (Finset.univ.filter (fun i => a i ∈ ρ t)).card := by
      simp only [Finset.card_filter]
      exact Finset.sum_comm
    have h1 : d * (m + 1) ^ d ≤ (m + 1) * ∑ t : Fin d → Fin (m + 1),
        (Finset.univ.filter (fun i => a i ∈ ρ t)).card := by
      rw [← hsum, Finset.mul_sum]
      have := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin d))) fun i _ => hcount i
      simpa using this
    have h2 : ∑ t : Fin d → Fin (m + 1), (Finset.univ.filter (fun i => a i ∈ ρ t)).card ≤
        (m + 1) ^ d * (m - 1) := by
      have := Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin d → Fin (m + 1))) _ (m - 1)
        (fun t _ => hused t)
      simpa [Fintype.card_fun] using this
    have h3 : d * (m + 1) ^ d ≤ ((m + 1) * (m - 1)) * (m + 1) ^ d := by
      calc d * (m + 1) ^ d ≤ (m + 1) * ((m + 1) ^ d * (m - 1)) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ = ((m + 1) * (m - 1)) * (m + 1) ^ d := by ring
    have := Nat.le_of_mul_le_mul_right h3 (by positivity)
    omega
  obtain ⟨i, t, hfree⟩ := hline
  set s := z + gval m a e (Function.update t i (Fin.last m)) with hs
  -- the repair data at `a i`
  have hrep : ∀ j : ℕ, j ≤ m → s + j • a i ∈ Sums (A \ {a i}) (m + j) := by
    intro j hj
    set r : Fin (m + 1) := ⟨m - j, by omega⟩ with hr
    obtain ⟨hc, hA, hsum⟩ := hρ (Function.update t i r)
    have := mem_sums_diff (A := A) (c := a i) (k := m + j)
      (s := ρ (Function.update t i r) + Multiset.replicate j e)
      (by rw [Multiset.card_add, hc, Multiset.card_replicate])
      (fun x hx => (Multiset.mem_add.1 hx).elim (hA x)
        (fun h => (Multiset.eq_of_mem_replicate h) ▸ heA))
      (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => by rintro rfl; exact hfree r h)
        (fun h => (Multiset.eq_of_mem_replicate h) ▸ hea i))
    rw [Multiset.sum_add, hsum, Multiset.sum_replicate] at this
    convert this using 1
    rw [hs, gval_update, gval_update]
    simp only [gF, Fin.val_last, hr]
    have h1 : m - (m - j) = j := by omega
    rw [h1, Nat.sub_self, zero_smul, add_zero]
    have h2 : m = (m - j) + j := by omega
    conv_lhs => rw [show m • a i = ((m - j) + j) • a i by rw [← h2]]
    rw [add_nsmul]
    abel
  -- the final omission
  obtain ⟨X, hX, hXn⟩ := base_avoid H {()} (fun _ => s)
  obtain ⟨n, hn, hnot⟩ := (haC i).omit (hX.union (Set.finite_singleton (s + (m + 1) • a i)))
  obtain ⟨r, hrc, hrA, hrs⟩ := hXn n (fun h => hn (Or.inl h)) () (Finset.mem_singleton_self _)
  set j := Multiset.count (a i) r with hj
  have hjm : j ≤ m := by
    by_contra hlt
    have hj1 : j = Multiset.card r := le_antisymm (Multiset.count_le_card _ _) (by omega)
    have hrep' : r = Multiset.replicate (Multiset.card r) (a i) :=
      Multiset.eq_replicate_card.2 fun b hb =>
        (Multiset.count_eq_card.1 (show Multiset.count (a i) r = Multiset.card r from hj1) b hb).symm
    rw [hrep', Multiset.sum_replicate, hrc] at hrs
    apply hn
    right
    rw [Set.mem_singleton_iff, hrs]
    abel
  apply hnot
  have hsplit := Multiset.filter_add_not (· = a i) r
  rw [Multiset.filter_eq' r (a i)] at hsplit
  have hcard : Multiset.card (r.filter (fun x => ¬ x = a i)) = m + 1 - j := by
    have := congrArg Multiset.card hsplit
    rw [Multiset.card_add, Multiset.card_replicate, hrc] at this
    omega
  have hsum' : (r.filter (fun x => ¬ x = a i)).sum = n - s - j • a i := by
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, hrs, ← hj] at this
    exact aeq this (by abel)
  obtain ⟨q, hqc, hqA, hqs⟩ := hrep j hjm
  have := mem_sums_diff (A := A) (c := a i) (k := 2 * m + 1)
    (s := r.filter (fun x => ¬ x = a i) + q)
    (by rw [Multiset.card_add, hcard, hqc]; omega)
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => hrA x (Multiset.mem_of_mem_filter h))
      (fun h => (hqA x h).1))
    (fun x hx => (Multiset.mem_add.1 hx).elim (fun h => (Multiset.mem_filter.1 h).2)
      (fun h => (hqA x h).2))
  rw [Multiset.sum_add, hsum', hqs] at this
  convert this using 1
  abel

/-! ### Assembly of the upper bound -/

/-- Under the standing hypotheses (in particular, infinitely many bad elements) we reach a
contradiction. -/
theorem hyp_false {A : Set G} {m : ℕ} (H : Hyp A m) : False := by
  set d := (m + 1) * (m - 1) + 1 with hd
  set k := m * d with hk
  let f := H.inf.natEmbedding
  let a : Fin d → G := fun i => (f i).1
  let e : G := (f d).1
  have ha : Function.Injective a := by
    intro i j hij
    have := f.injective (Subtype.ext hij)
    exact Fin.ext (by exact_mod_cast this)
  have haC : ∀ i, Bad A m (a i) := fun i => (f i).2
  have heC : Bad A m e := (f d).2
  have hea : ∀ i, e ≠ a i := by
    intro i h
    have := f.injective (Subtype.ext h)
    have : (d : ℕ) = i := this
    exact absurd i.2 (by omega)
  set D : Finset G := insert e (Finset.univ.image a) with hD
  have hDA : ∀ x ∈ D, x ∈ A := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact heC.1
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (haC i).1
  have hDcard : D.card ≤ d + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_image_le (s := (Finset.univ : Finset (Fin d))) (f := a)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    omega
  set q := (m - 1) * (d + 1) ^ k + 1 with hq
  have hneg : ∀ j : ℕ, ∃ n, ∃ σ : Fin n → ℤ, Avail A m n σ {0} ∧ m ≤ npos σ 1 ∧
      j ≤ npos σ (-1) := by
    intro j
    induction j with
    | zero => exact ⟨m, fun _ => 1, availBase H, by rw [npos_const], Nat.zero_le _⟩
    | succ j ih =>
      obtain ⟨n, σ, hav, h1, h2⟩ := ih
      refine ⟨n + 1, Fin.cons (-1) σ, availNeg H hav h1, ?_, ?_⟩
      · rw [npos_cons]; simpa using h1
      · rw [npos_cons]; simp only [ite_true]; omega
  obtain ⟨n, σ, hav, -, hq'⟩ := hneg q
  have hflip := availFlip H hav
  have hposf : q ≤ npos (fun i => -σ i) 1 := by rw [npos_neg]; exact hq'
  have hW : ∀ j ≤ k, Avail A m n (fun i => -σ i) (Wseq D j) := by
    intro j
    induction j with
    | zero => intro _; exact hflip
    | succ j ih =>
      intro hj
      refine availSub H (ih (by omega)) ?_ D hDA
      have h1 := Wseq_card D j
      have h2 : D.card ^ j ≤ (d + 1) ^ k :=
        (Nat.pow_le_pow_left hDcard j).trans (Nat.pow_le_pow_right (by omega) (by omega))
      have h3 : (m - 1) * (Wseq D j).card ≤ (m - 1) * (d + 1) ^ k :=
        Nat.mul_le_mul_left _ (h1.trans h2)
      omega
  obtain ⟨S, ⟨hSc, -, -⟩, hz⟩ := hW k le_rfl 1
  obtain ⟨τ₀, hτ₀⟩ : (Fintype.piFinset S).Nonempty :=
    Fintype.piFinset_nonempty.2 fun i => Finset.card_pos.1 (by have := hSc i; omega)
  refine grid_contra H a ha haC e heC.1 hea (by omega) fun F hF => ?_
  obtain ⟨z, hzF, hz'⟩ := hz _ (hF.image (fun x => x - ent (fun i => -σ i) τ₀ 0))
  refine ⟨z + ent (fun i => -σ i) τ₀ 0, fun hmem => hzF ⟨_, hmem, by abel⟩, fun t => ?_⟩
  have hmem := gval_mem m a e D (fun i => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem a (Finset.mem_univ i))) (Finset.mem_insert_self e _) t
  have := hz' τ₀ hτ₀ _ hmem
  convert this using 1
  simp only [ent]; abel

/-- **Upper bound, finiteness form.** If `(m+1) • A` is cofinite and `m ≥ 1`, then only
finitely many `c ∈ A` have `(2m+1) • (A \ {c})` not cofinite. -/
theorem bad_finite {A : Set G} {m : ℕ} (hm : 1 ≤ m) (hA : Cof ((m + 1) • A)) :
    {c | c ∈ A ∧ ¬ Cof ((2 * m + 1) • (A \ {c}))}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  refine hyp_false (A := A) (m := m) ⟨hm, ?_, ?_⟩
  · rw [← nsmul_eq_sums]; exact hA
  · convert hinf using 2
    simp [Bad, nsmul_eq_sums]

end Upper

section Main

variable {G : Type*} [AddCommGroup G]

/-- **Upper bound for one basis.** If `order A ≤ h` with `h ≥ 2`, then the typical deletion
order of `A` is at most `2h - 1`. -/
theorem typicalOrder_le [Infinite G] {A : Set G} {h : ℕ} (h2 : 2 ≤ h) (hA : order A ≤ h) :
    typicalOrder A ≤ ((2 * h - 1 : ℕ) : ℕ∞) := by
  classical
  have hne : A.Nonempty := nonempty_of_order_ne_top (ne_top_of_le_ne_top (by simp) hA)
  have hc := cof_of_order_le hne hA
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  refine sInf_le ((bad_finite (by omega) hc).subset fun a ⟨haA, hlt⟩ => ⟨haA, fun hgood => ?_⟩)
  have := order_le_of_cof (by omega) hgood
  exact absurd hlt (not_lt.2 (this.trans (le_of_eq (by congr 1))))

/-- **`S_G(h) ≤ 2h - 1`** for every infinite abelian group and every `h ≥ 2`. -/
theorem S_le [Infinite G] (h : ℕ) (h2 : 2 ≤ h) : S G h ≤ ((2 * h - 1 : ℕ) : ℕ∞) :=
  iSup_le fun _ => iSup_le fun hA => typicalOrder_le h2 hA

/-- If `order A ≤ h` and infinitely many single deletions `b` leave `(k • (A \ {b}))` not
cofinite, then `k + 1 ≤ S_G(h)`. -/
theorem le_S_of_basis {h k : ℕ} {A : Set G} (hA : order A ≤ h)
    (hinf : {b | b ∈ A ∧ ¬ Cof (k • (A \ {b}))}.Infinite) :
    ((k + 1 : ℕ) : ℕ∞) ≤ S G h := by
  refine le_trans ?_ (le_iSup_of_le A (le_iSup_of_le hA le_rfl))
  refine le_sInf fun j hj => ?_
  by_contra hlt
  push Not at hlt
  apply hinf
  refine hj.subset fun b hb => ⟨hb.1, lt_of_lt_of_le hlt ?_⟩
  have hne : (A \ {b}).Nonempty := by
    obtain ⟨c, hc, hcb⟩ := (Set.Infinite.sdiff hinf (Set.finite_singleton b)).nonempty
    exact ⟨c, hc.1, hcb⟩
  exact le_order_of_not_cof hne hb.2

end Main

/-! ## The symmetric construction (groups whose small dilates have full cardinality) -/

section Small

open Cardinal

variable {G : Type*} [AddCommGroup G]

/-- A subset is *small* if its cardinality is less than that of the group. -/
def Small (X : Set G) : Prop := #X < #G

variable [Infinite G]

lemma small_of_finite {X : Set G} (hX : X.Finite) : Small X :=
  lt_of_lt_of_le hX.lt_aleph0 (aleph0_le_mk G)

lemma small_union {X Y : Set G} (hX : Small X) (hY : Small Y) : Small (X ∪ Y) :=
  lt_of_le_of_lt (mk_union_le X Y) (add_lt_of_lt (aleph0_le_mk G) hX hY)

lemma small_mono {X Y : Set G} (hXY : X ⊆ Y) (hY : Small Y) : Small X :=
  lt_of_le_of_lt (mk_le_mk_of_subset hXY) hY

lemma small_image {X : Set G} (f : G → G) (hX : Small X) : Small (f '' X) :=
  lt_of_le_of_lt mk_image_le hX

lemma small_image2 {X Y : Set G} (f : G → G → G) (hX : Small X) (hY : Small Y) :
    Small (Set.image2 f X Y) :=
  lt_of_le_of_lt mk_image2_le (mul_lt_of_lt (aleph0_le_mk G) hX hY)

lemma small_nsmul {X : Set G} (hX : Small X) (k : ℕ) : Small (k • X) := by
  induction k with
  | zero => rw [zero_nsmul]; exact small_of_finite (Set.finite_singleton 0)
  | succ k ih =>
    rw [succ_nsmul, ← Set.image2_add]
    exact small_image2 _ ih hX

lemma small_biUnion {ι : Type*} (S : Finset ι) (f : ι → Set G) (hf : ∀ i ∈ S, Small (f i)) :
    Small (⋃ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using small_of_finite (X := (∅ : Set G)) Set.finite_empty
  | insert a S ha ih =>
    rw [Finset.set_biUnion_insert]
    exact small_union (hf a (Finset.mem_insert_self a S))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Small

section Symmetric

open Cardinal

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- All sums of at most `n` elements of `E`. -/
def Tset (E : Set G) (n : ℕ) : Set G := ⋃ k ∈ Finset.range (n + 1), k • E

lemma mem_Tset {E : Set G} {n : ℕ} {s : Multiset G} (hs : ∀ x ∈ s, x ∈ E)
    (hn : Multiset.card s ≤ n) : s.sum ∈ Tset E n := by
  refine Set.mem_biUnion (x := Multiset.card s) (Finset.mem_range.2 (by omega)) ?_
  rw [nsmul_eq_sums]
  exact ⟨s, rfl, hs, rfl⟩

lemma small_Tset [Infinite G] {E : Set G} (hE : Small E) (n : ℕ) : Small (Tset E n) :=
  small_biUnion _ _ fun k _ => small_nsmul hE k

lemma mem_Tset_self {E : Set G} {n : ℕ} (hn : 1 ≤ n) {x : G} (hx : x ∈ E) : x ∈ Tset E n := by
  have := mem_Tset (E := E) (n := n) (s := {x}) (by simpa using hx) (by simpa using hn)
  simpa using this

lemma pad {E : Set G} (h0 : (0 : G) ∈ E) {s : Multiset G} (hs : ∀ x ∈ s, x ∈ E) {k : ℕ}
    (hk : Multiset.card s ≤ k) : s.sum ∈ Sums E k := by
  refine ⟨s + Multiset.replicate (k - Multiset.card s) 0, by simp; omega, fun x hx => ?_,
    by simp⟩
  rcases Multiset.mem_add.1 hx with hx | hx
  · exact hs x hx
  · rw [Multiset.eq_of_mem_replicate hx]; exact h0

lemma neg_mem_of_symm {E : Set G} (hE : ∀ x ∈ E, -x ∈ E) {s : Multiset G}
    (hs : ∀ x ∈ s, x ∈ E) : ∀ x ∈ s.map (fun x => -x), x ∈ E := by
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.1 hx
  exact hE y (hs y hy)

lemma sums_mono {A B : Set G} (hAB : A ⊆ B) (k : ℕ) : Sums A k ⊆ Sums B k :=
  fun _ ⟨s, hs, hsA, hsum⟩ => ⟨s, hs, fun x hx => hAB (hsA x hx), hsum⟩

/-- The new part of a word: `p i` copies of `v i` and `q i` copies of `-v i`. -/
def newPart {r : ℕ} (v : Fin r → G) (p q : Fin r → ℕ) : Multiset G :=
  ∑ i, (Multiset.replicate (p i) (v i) + Multiset.replicate (q i) (-v i))

lemma newPart_card {r : ℕ} (v : Fin r → G) (p q : Fin r → ℕ) :
    Multiset.card (newPart v p q) = ∑ i, (p i + q i) := by
  unfold newPart
  rw [Multiset.card_sum]
  simp

lemma newPart_sum {r : ℕ} (v : Fin r → G) (p q : Fin r → ℕ) :
    (newPart v p q).sum = ∑ i, ((p i : ℤ) - q i) • v i := by
  unfold newPart
  rw [Multiset.sum_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sub_smul, natCast_zsmul]
  abel

lemma newPart_eq {r : ℕ} (v : Fin r → G) (p : Fin r → ℕ) :
    newPart v p p = (∑ i, Multiset.replicate (p i) (v i)) +
      (∑ i, Multiset.replicate (p i) (v i)).map (fun x => -x) := by
  unfold newPart
  have hm : (∑ i, Multiset.replicate (p i) (v i)).map (fun x => -x) =
      ∑ i, (Multiset.replicate (p i) (v i)).map (fun x => -x) :=
    map_sum (Multiset.mapAddMonoidHom _) _ _
  rw [hm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Multiset.map_replicate]

/-- Every word over `E ∪ {± v i}` splits into an old part and a new part. -/
lemma decompose (E : Set G) {r : ℕ} (v : Fin r → G) (s : Multiset G)
    (hs : ∀ x ∈ s, x ∈ E ∨ (∃ i, x = v i) ∨ (∃ i, x = -v i)) :
    ∃ s0 : Multiset G, ∃ p q : Fin r → ℕ, (∀ x ∈ s0, x ∈ E) ∧ s0 ≤ s ∧
      s = s0 + newPart v p q := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0, 0, 0, by simp, le_rfl, by simp [newPart]⟩
  | cons a s ih =>
    obtain ⟨s0, p, q, h0, hle, heq⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    rcases hs a (Multiset.mem_cons_self a s) with ha | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · refine ⟨a ::ₘ s0, p, q, fun x hx => ?_, Multiset.cons_le_cons a hle, ?_⟩
      · rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact ha
        · exact h0 x hx
      · rw [heq, Multiset.cons_add]
    · refine ⟨s0, Function.update p i (p i + 1), q, h0,
        hle.trans (Multiset.le_cons_self s _), ?_⟩
      rw [heq]
      unfold newPart
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, (Multiset.replicate (Function.update p i (p i + 1) j)
          (v j) + Multiset.replicate (q j) (-v j)) =
          ∑ j ∈ Finset.univ.erase i, (Multiset.replicate (p j) (v j) +
            Multiset.replicate (q j) (-v j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, Function.update_self, Multiset.replicate_succ]
      simp only [Multiset.cons_add, Multiset.add_cons]
    · refine ⟨s0, p, Function.update q i (q i + 1), h0,
        hle.trans (Multiset.le_cons_self s _), ?_⟩
      rw [heq]
      unfold newPart
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : ∑ j ∈ Finset.univ.erase i, (Multiset.replicate (p j) (v j) +
          Multiset.replicate (Function.update q i (q i + 1) j) (-v j)) =
          ∑ j ∈ Finset.univ.erase i, (Multiset.replicate (p j) (v j) +
            Multiset.replicate (q j) (-v j)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
      rw [this, Function.update_self, Multiset.replicate_succ]
      simp only [Multiset.cons_add, Multiset.add_cons]

/-! ### Choosing generic elements -/

/-- The dilate hypothesis of the symmetric construction: `#(d • G) = #G` for `1 ≤ d ≤ B`. -/
def DilFull (G : Type*) [AddCommGroup G] (B : ℕ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → d ≤ B → #(Set.range (fun g : G => d • g)) = #G

/-- Avoiding small sets of values of finitely many dilates of full cardinality
(the one-variable argument of `proof.md`). -/
lemma avoid_dilates [Infinite G] (D : Finset ℕ)
    (hD : ∀ d ∈ D, #(Set.range (fun g : G => d • g)) = #G)
    (F : ℕ → Set G) (hF : ∀ d ∈ D, Small (F d)) : ∃ x : G, ∀ d ∈ D, d • x ∉ F d := by
  induction D using Finset.induction_on generalizing F with
  | empty => exact ⟨0, by simp⟩
  | insert d D hdD ih =>
    have hsub : Small (F d - F d) := by
      rw [← Set.image2_sub]
      exact small_image2 _ (hF d (Finset.mem_insert_self d D)) (hF d (Finset.mem_insert_self d D))
    obtain ⟨u, hu⟩ : ∃ u : G, d • u ∉ F d - F d := by
      by_contra hcon
      push Not at hcon
      have : Set.range (fun g : G => d • g) ⊆ F d - F d := by
        rintro _ ⟨g, rfl⟩; exact hcon g
      have := small_mono this hsub
      rw [Small, hD d (Finset.mem_insert_self d D)] at this
      exact lt_irrefl _ this
    obtain ⟨x, hx⟩ := ih (fun e he => hD e (Finset.mem_insert_of_mem he))
      (fun e => F e ∪ (fun f => f - e • u) '' F e)
      (fun e he => small_union (hF e (Finset.mem_insert_of_mem he))
        (small_image _ (hF e (Finset.mem_insert_of_mem he))))
    have hx1 : ∀ e ∈ D, e • x ∉ F e := fun e he hmem => hx e he (Or.inl hmem)
    have hx2 : ∀ e ∈ D, e • (x + u) ∉ F e := fun e he hmem =>
      hx e he (Or.inr ⟨_, hmem, by rw [smul_add]; abel⟩)
    by_cases hdx : d • x ∈ F d
    · refine ⟨x + u, fun e he => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he
      · intro hmem
        exact hu ⟨_, hmem, _, hdx, by rw [smul_add]; abel⟩
      · exact hx2 e he
    · refine ⟨x, fun e he => ?_⟩
      rcases Finset.mem_insert.1 he with rfl | he
      · exact hdx
      · exact hx1 e he

lemma avoid_one [Infinite G] {B : ℕ} (hdil : DilFull G B) {Λ : Set G} (hΛ : Small Λ) :
    ∃ x : G, ∀ c : ℤ, c ≠ 0 → c.natAbs ≤ B → c • x ∉ Λ := by
  obtain ⟨x, hx⟩ := avoid_dilates (Finset.Icc 1 B)
    (fun d hd => hdil d (Finset.mem_Icc.1 hd).1 (Finset.mem_Icc.1 hd).2)
    (fun _ => Λ ∪ (fun g => -g) '' Λ) (fun _ _ => small_union hΛ (small_image _ hΛ))
  refine ⟨x, fun c hc hcB hmem => ?_⟩
  have hd : c.natAbs ∈ Finset.Icc 1 B := Finset.mem_Icc.2 ⟨by omega, hcB⟩
  apply hx _ hd
  rcases Int.natAbs_eq c with h | h
  · rw [h, natCast_zsmul] at hmem
    exact Or.inl hmem
  · rw [h, neg_smul, natCast_zsmul] at hmem
    exact Or.inr ⟨_, hmem, neg_neg _⟩

/-- Generic elements `x₀, …, x_{r-1}`: no nontrivial bounded relation with a fixed element
`z` and a value in a fixed small set `T`. -/
lemma generic [Infinite G] {B : ℕ} (hdil : DilFull G B) {T : Set G} (hT : Small T) (z : G) :
    ∀ r : ℕ, ∃ x : Fin r → G, ∀ e : Fin r → ℤ, (∀ i, (e i).natAbs ≤ B) → ∀ k : ℤ,
      k.natAbs ≤ B → ∀ w ∈ T, ∑ i, e i • x i + k • z = w → ∀ i, e i = 0 := by
  intro r
  induction r with
  | zero => exact ⟨Fin.elim0, fun e _ k _ w _ _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨rest, hrest⟩ := ih
    set Λ : Set G := ⋃ q ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(B : ℤ)) B) ×ˢ
      Finset.Icc (-(B : ℤ)) B), (fun w => w - q.2 • z - ∑ i, q.1 i • rest i) '' T with hΛ
    have hΛs : Small Λ := small_biUnion _ _ fun q _ => small_image _ hT
    obtain ⟨x0, hx0⟩ := avoid_one hdil hΛs
    refine ⟨Fin.cons x0 rest, fun e he k hk w hw hrel => ?_⟩
    rw [Fin.sum_univ_succ] at hrel
    simp only [Fin.cons_zero, Fin.cons_succ] at hrel
    have he0 : e 0 = 0 := by
      by_contra hne
      apply hx0 (e 0) hne (he 0)
      refine Set.mem_biUnion (x := ((fun i => e i.succ), k)) ?_ ⟨w, hw, ?_⟩
      · refine Finset.mem_product.2 ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          have := he i.succ
          exact Finset.mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
        · exact Finset.mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
      · dsimp only
        exact aeq hrel.symm (by abel)
    rw [he0, zero_smul, zero_add] at hrel
    have htail := hrest (fun i => e i.succ) (fun i => he i.succ) k hk w hw hrel
    intro i
    refine Fin.cases he0 (fun j => htail j) i

/-! ### The invariant and the two operations -/

/-- The invariant of the symmetric construction at order `h` (`P = 2h - 2`):
`E` is symmetric and contains `0`; every zero-sum word of even length at most `P` pairs off
into opposite pairs; and each marked pair `(b, y)` is an omission:
`b + y ∉ P • (E \ {b})`. -/
structure Inv (h : ℕ) (E : Set G) (M : Set (G × G)) : Prop where
  symm : ∀ x ∈ E, -x ∈ E
  zero : (0 : G) ∈ E
  pair : ∀ s : Multiset G, (∀ x ∈ s, x ∈ E) → Multiset.card s ≤ 2 * h - 2 →
    Even (Multiset.card s) → s.sum = 0 → ∃ t : Multiset G, s = t + t.map (fun x => -x)
  mark : ∀ p ∈ M, p.1 ∈ E ∧ p.2 ∈ E ∧ p.2 ≠ p.1 ∧ -p.2 ≠ p.1 ∧
    p.1 + p.2 ∉ Sums (E \ {p.1}) (2 * h - 2)

lemma pair_of_balanced {h : ℕ} {E : Set G} {M : Set (G × G)} (hI : Inv h E M)
    {s0 : Multiset G} (h0 : ∀ x ∈ s0, x ∈ E) {r : ℕ} (v : Fin r → G) (p : Fin r → ℕ)
    (hcard : Multiset.card (s0 + newPart v p p) ≤ 2 * h - 2)
    (heven : Even (Multiset.card (s0 + newPart v p p)))
    (hsum : (s0 + newPart v p p).sum = 0) :
    ∃ t : Multiset G, s0 + newPart v p p = t + t.map (fun x => -x) := by
  have hnp : (newPart v p p).sum = 0 := by
    rw [newPart_sum]; simp
  rw [Multiset.sum_add, hnp, add_zero] at hsum
  have hc : Multiset.card (newPart v p p) = 2 * ∑ i, p i := by
    rw [newPart_card, Finset.mul_sum]; simp [two_mul]
  rw [Multiset.card_add, hc] at hcard heven
  obtain ⟨t0, ht0⟩ := hI.pair s0 h0 (by omega)
    (by rcases heven with ⟨k, hk⟩; exact ⟨k - ∑ i, p i, by omega⟩) hsum
  refine ⟨t0 + ∑ i, Multiset.replicate (p i) (v i), ?_⟩
  rw [ht0, newPart_eq, Multiset.map_add]
  abel

lemma mark_of_balanced {h : ℕ} {E : Set G} {M : Set (G × G)} (hI : Inv h E M)
    {b y' : G} (hp : (b, y') ∈ M) {s0 : Multiset G} (h0 : ∀ x ∈ s0, x ∈ E ∧ x ≠ b)
    {r : ℕ} (v : Fin r → G) (p : Fin r → ℕ)
    (hcard : Multiset.card (s0 + newPart v p p) = 2 * h - 2)
    (hsum : (s0 + newPart v p p).sum = b + y') : False := by
  obtain ⟨-, hy'E, hy'b, hny'b, hnot⟩ := hI.mark _ hp
  have hnp : (newPart v p p).sum = 0 := by
    rw [newPart_sum]; simp
  rw [Multiset.sum_add, hnp, add_zero] at hsum
  have hc : Multiset.card (newPart v p p) = (∑ i, p i) + ∑ i, p i := by
    rw [newPart_card, Finset.sum_add_distrib]
  rw [Multiset.card_add, hc] at hcard
  apply hnot
  refine ⟨s0 + (Multiset.replicate (∑ i, p i) y' + Multiset.replicate (∑ i, p i) (-y')),
    by simp; omega, fun x hx => ?_, ?_⟩
  · rcases Multiset.mem_add.1 hx with hx | hx
    · exact ⟨(h0 x hx).1, (h0 x hx).2⟩
    · rcases Multiset.mem_add.1 hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨hy'E, hy'b⟩
      · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨hI.symm _ hy'E, hny'b⟩
  · simp [hsum]

lemma count_pair (t : Multiset G) (a : G) :
    Multiset.count a (t + t.map (fun x => -x)) =
      Multiset.count (-a) (t + t.map (fun x => -x)) := by
  have hinj : Function.Injective (fun x : G => -x) := neg_injective
  have h1 : ∀ c : G, Multiset.count c (t.map (fun x => -x)) = Multiset.count (-c) t := by
    intro c
    conv_lhs => rw [← neg_neg c]
    exact Multiset.count_map_eq_count' _ _ hinj _
  rw [Multiset.count_add, Multiset.count_add, h1, h1, neg_neg, add_comm]

lemma count_pair_self (t : Multiset G) {a : G} (ha : -a = a) :
    Even (Multiset.count a (t + t.map (fun x => -x))) := by
  have hinj : Function.Injective (fun x : G => -x) := neg_injective
  have h1 : Multiset.count a (t.map (fun x => -x)) = Multiset.count a t := by
    conv_lhs => rw [← ha]
    exact Multiset.count_map_eq_count' _ _ hinj _
  rw [Multiset.count_add, h1]
  exact ⟨_, rfl⟩

lemma newPart_one_sum (y : G) (p q : Fin 1 → ℕ) :
    (newPart (fun _ => y) p q).sum = ((p 0 : ℤ) - q 0) • y := by
  rw [newPart_sum, Fin.sum_univ_one]

lemma newPart_one_card (y : G) (p q : Fin 1 → ℕ) :
    Multiset.card (newPart (fun _ => y) p q) = p 0 + q 0 := by
  rw [newPart_card, Fin.sum_univ_one]

/-- **Creating omissions.** Adjoin `± y` for a generic `y` and mark `(b, y)` for every old `b`. -/
lemma op3 [Infinite G] {h : ℕ} (h2 : 2 ≤ h) (hdil : DilFull G (2 * h - 1)) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) :
    ∃ y : G, y ∉ E ∧ Inv h (E ∪ {y, -y}) (M ∪ E ×ˢ {y}) := by
  obtain ⟨y, hy⟩ := avoid_one hdil (small_Tset hE (2 * h))
  have hyE : y ∉ E := fun hmem => hy 1 one_ne_zero (by simp; omega)
    (by rw [one_smul]; exact mem_Tset_self (by omega) hmem)
  have hnyE : -y ∉ E := fun hmem => hyE (by simpa using hI.symm _ hmem)
  set v : Fin 1 → G := fun _ => y with hv
  have hmemE' : ∀ x ∈ E ∪ {y, -y}, x ∈ E ∨ (∃ i, x = v i) ∨ (∃ i, x = -v i) := by
    rintro x (hx | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
  have hp1 : ∀ p q : Fin 1 → ℕ, p 0 = q 0 → p = q := fun p q h => by
    funext i; rw [Fin.fin_one_eq_zero i]; exact h
  refine ⟨y, hyE, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro x (hx | rfl | rfl)
    · exact Or.inl (hI.symm x hx)
    · exact Or.inr (Or.inr rfl)
    · rw [neg_neg]; exact Or.inr (Or.inl rfl)
  · exact Or.inl hI.zero
  · intro s hs hcard heven hsum
    obtain ⟨s0, p, q, h0, -, rfl⟩ := decompose E v s (fun x hx => hmemE' x (hs x hx))
    have hc := newPart_one_card y p q
    rw [Multiset.card_add, hc] at hcard
    by_cases hpq : p 0 = q 0
    · obtain rfl := hp1 p q hpq
      exact pair_of_balanced hI h0 v p (by rw [Multiset.card_add, hc]; omega) heven hsum
    · exfalso
      rw [Multiset.sum_add, newPart_one_sum] at hsum
      refine hy ((p 0 : ℤ) - q 0) (by omega) (by omega) ?_
      have hmem := mem_Tset (n := 2 * h) (neg_mem_of_symm hI.symm h0) (by simp; omega)
      rw [Multiset.sum_map_neg'] at hmem
      convert hmem using 1
      exact aeq hsum (by abel)
  · rintro pr (hpr | hpr)
    · obtain ⟨hb, hy', hne, hne', hnot⟩ := hI.mark pr hpr
      refine ⟨Or.inl hb, Or.inl hy', hne, hne', ?_⟩
      rintro ⟨s, hcard, hs, hsum⟩
      obtain ⟨s0, p, q, h0, hle, rfl⟩ :=
        decompose E v s (fun x hx => hmemE' x (hs x hx).1)
      have h0' : ∀ x ∈ s0, x ∈ E ∧ x ≠ pr.1 :=
        fun x hx => ⟨h0 x hx, (hs x (Multiset.mem_of_le hle hx)).2⟩
      have hc := newPart_one_card y p q
      by_cases hpq : p 0 = q 0
      · obtain rfl := hp1 p q hpq
        exact mark_of_balanced hI (b := pr.1) (y' := pr.2) hpr h0' v p hcard hsum
      · rw [Multiset.card_add, hc] at hcard
        rw [Multiset.sum_add, newPart_one_sum] at hsum
        refine hy ((p 0 : ℤ) - q 0) (by omega) (by omega) ?_
        have hmem := mem_Tset (n := 2 * h)
          (s := pr.1 ::ₘ pr.2 ::ₘ s0.map (fun x => -x)) (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hb
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hy'
            exact neg_mem_of_symm hI.symm h0 x hx) (by simp; omega)
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg'] at hmem
        convert hmem using 1
        exact aeq hsum (by abel)
    · obtain ⟨hb', hyy⟩ := hpr
      rw [Set.mem_singleton_iff] at hyy
      refine ⟨Or.inl hb', by rw [hyy]; exact Or.inr (Or.inl rfl),
        fun h => hyE (by rw [← hyy, h]; exact hb'),
        fun h => hnyE (by rw [← hyy, h]; exact hb'), ?_⟩
      rintro ⟨s, hcard, hs, hsum⟩
      obtain ⟨s0, p, q, h0, hle, rfl⟩ :=
        decompose E v s (fun x hx => hmemE' x (hs x hx).1)
      have h0b : ∀ x ∈ s0, x ≠ pr.1 := fun x hx => (hs x (Multiset.mem_of_le hle hx)).2
      have hc := newPart_one_card y p q
      rw [Multiset.card_add, hc] at hcard
      rw [Multiset.sum_add, newPart_one_sum, hyy] at hsum
      by_cases hpq : (p 0 : ℤ) - q 0 - 1 = 0
      · -- the new terms reduce to a single `y`
        have hs0 : s0.sum = pr.1 := by
          have : ((p 0 : ℤ) - q 0) = 1 := by omega
          rw [this, one_smul] at hsum
          exact add_right_cancel hsum
        obtain ⟨t, ht⟩ := hI.pair (-pr.1 ::ₘ s0)
          (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hI.symm _ hb'
            · exact h0 x hx)
          (by simp; omega) (by simp; exact ⟨(Multiset.card s0 + 1) / 2, by omega⟩)
          (by rw [Multiset.sum_cons, hs0]; abel)
        have hcount0 : Multiset.count pr.1 s0 = 0 :=
          Multiset.count_eq_zero.2 fun hmem => h0b _ hmem rfl
        by_cases hself : -pr.1 = pr.1
        · have hev := count_pair_self t hself
          rw [← ht, Multiset.count_cons, hself] at hev
          simp only [ite_true, hcount0] at hev
          exact Nat.not_even_one hev
        · have hcp := count_pair t pr.1
          rw [← ht, Multiset.count_cons, Multiset.count_cons, hcount0] at hcp
          simp [Ne.symm hself] at hcp
      · refine hy ((p 0 : ℤ) - q 0 - 1) hpq (by omega) ?_
        have hmem := mem_Tset (n := 2 * h) (s := pr.1 ::ₘ s0.map (fun x => -x))
          (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hb'
            exact neg_mem_of_symm hI.symm h0 x hx) (by simp; omega)
        rw [Multiset.sum_cons, Multiset.sum_map_neg'] at hmem
        convert hmem using 1
        rw [sub_smul, one_smul]
        exact aeq hsum (by abel)

lemma le_sum_two {r : ℕ} (f : Fin (r + 1) → ℕ) (i : Fin r) : f 0 + f i.succ ≤ ∑ j, f j := by
  rw [Fin.sum_univ_succ]
  have := Finset.single_le_sum (f := fun j : Fin r => f j.succ) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)
  omega

lemma le_sum_one {r : ℕ} (f : Fin r → ℕ) (i : Fin r) : f i ≤ ∑ j, f j :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- **Adjoining a representation.** If `z ∉ h • E`, adjoin `± x_1, …, ± x_h` with
`x_1 + ⋯ + x_h = z`, chosen generically (at most `2h` new elements). -/
lemma op1 [Infinite G] {h : ℕ} (h2 : 2 ≤ h) (hdil : DilFull G (2 * h - 1)) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) {z : G} (hz : z ∉ Sums E h) :
    ∃ S : Finset G, S.card ≤ 2 * h ∧ Inv h (E ∪ ↑S) M ∧ z ∈ Sums (E ∪ ↑S) h := by
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  set T := Tset E (2 * (r + 1)) with hT
  obtain ⟨x, hx⟩ := generic hdil (small_Tset hE (2 * (r + 1))) z r
  set v : Fin (r + 1) → G := Fin.cons (z - ∑ i, x i) x with hv
  have hvsum : ∑ j, v j = z := by
    rw [Fin.sum_univ_succ]; simp only [hv, Fin.cons_zero, Fin.cons_succ]; abel
  -- the relation lemma: all coefficients are equal
  have hrel : ∀ p q : Fin (r + 1) → ℕ, ∑ j, (p j + q j) ≤ 2 * (r + 1) - 2 → ∀ w ∈ T,
      ∑ j, ((p j : ℤ) - q j) • v j = w → ∀ j, (p j : ℤ) - q j = p 0 - q 0 := by
    intro p q hpq w hw hsum
    set c : Fin (r + 1) → ℤ := fun j => (p j : ℤ) - q j with hc
    have hexp : ∑ j, c j • v j = ∑ i, (c i.succ - c 0) • x i + c 0 • z := by
      rw [Fin.sum_univ_succ]
      simp only [hv, Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib,
        smul_sub, Finset.smul_sum]
      abel
    rw [hexp] at hsum
    have he := hx (fun i => c i.succ - c 0) (fun i => by
        have := le_sum_two (fun j => p j + q j) i
        simp only [hc]; omega)
      (c 0) (by have := le_sum_one (fun j => p j + q j) 0; simp only [hc]; omega) w hw hsum
    intro j
    refine Fin.cases rfl (fun i => ?_) j
    have := he i
    simp only [hc] at this ⊢
    omega
  set S : Finset G := Finset.univ.image v ∪ Finset.univ.image (fun j => -v j) with hS
  have hScard : S.card ≤ 2 * (r + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1)))) (f := v)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1))))
      (f := fun j => -v j)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hmemE' : ∀ y ∈ E ∪ ↑S, y ∈ E ∨ (∃ i, y = v i) ∨ (∃ i, y = -v i) := by
    rintro y (hy | hy)
    · exact Or.inl hy
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr (Or.inl ⟨i, rfl⟩)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hvS : ∀ i, v i ∈ E ∪ ↑S := fun i => Or.inr (Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  have hnvS : ∀ i, -v i ∈ E ∪ ↑S := fun i => Or.inr (Finset.mem_coe.2
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  -- in the unbalanced case the common coefficient is `± 1` and few old terms remain
  have hunbal : ∀ p q : Fin (r + 1) → ℕ, ∀ s0 : Multiset G,
      Multiset.card s0 + ∑ j, (p j + q j) ≤ 2 * (r + 1) - 2 →
      (∀ j, (p j : ℤ) - q j = p 0 - q 0) → (p 0 : ℤ) - q 0 ≠ 0 →
      ((p 0 : ℤ) - q 0 = 1 ∨ (p 0 : ℤ) - q 0 = -1) ∧ Multiset.card s0 ≤ r - 1 ∧
      (newPart v p q).sum = ((p 0 : ℤ) - q 0) • z := by
    intro p q s0 hcard hall hne
    have hlow : (r + 1) * ((p 0 : ℤ) - q 0).natAbs ≤ ∑ j, (p j + q j) := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin (r + 1)))
        (fun j => p j + q j) (((p 0 : ℤ) - q 0).natAbs) (fun j _ => by
          have := hall j; omega)
      simpa using this
    have hab1 : 1 ≤ ((p 0 : ℤ) - q 0).natAbs := by omega
    have hab2 : ((p 0 : ℤ) - q 0).natAbs ≤ 1 := by
      by_contra hlt
      have : (r + 1) * 2 ≤ (r + 1) * ((p 0 : ℤ) - q 0).natAbs :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    refine ⟨by omega, ?_, ?_⟩
    · have : (r + 1) * 1 ≤ (r + 1) * ((p 0 : ℤ) - q 0).natAbs := Nat.mul_le_mul_left _ hab1
      omega
    · rw [newPart_sum, ← hvsum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hall j]
  have hpad : ∀ s : Multiset G, (∀ y ∈ s, y ∈ E) → Multiset.card s ≤ r + 1 → s.sum ≠ z :=
    fun s hs hc heq => hz (heq ▸ pad hI.zero (fun y hy => hs y hy) hc)
  refine ⟨S, hScard, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases hmemE' y hy with hy | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (hI.symm y hy)
    · exact hnvS i
    · rw [neg_neg]; exact hvS i
  · exact Or.inl hI.zero
  · intro s hs hcard heven hsum
    obtain ⟨s0, p, q, h0, -, rfl⟩ := decompose E v s (fun y hy => hmemE' y (hs y hy))
    have hcard' := hcard
    rw [Multiset.card_add, newPart_card] at hcard'
    have hall := hrel p q (by omega) _ (mem_Tset (n := 2 * (r + 1))
      (neg_mem_of_symm hI.symm h0) (by simp; omega)) (by
        rw [Multiset.sum_map_neg', ← newPart_sum]
        rw [Multiset.sum_add] at hsum
        exact aeq hsum (by abel))
    by_cases hc0 : (p 0 : ℤ) - q 0 = 0
    · have hpq : p = q := by funext j; have := hall j; omega
      subst hpq
      exact pair_of_balanced hI h0 v p hcard heven hsum
    · exfalso
      obtain ⟨hpm, hs0, hnp⟩ := hunbal p q s0 hcard' hall hc0
      rw [Multiset.sum_add, hnp] at hsum
      rcases hpm with h1 | h1
      · rw [h1, one_smul] at hsum
        refine hpad (s0.map (fun y => -y)) (neg_mem_of_symm hI.symm h0) (by simp; omega) ?_
        rw [Multiset.sum_map_neg']; exact aeq hsum.symm (by abel)
      · rw [h1, neg_one_smul] at hsum
        refine hpad s0 h0 (by omega) ?_
        exact aeq hsum (by abel)
  · intro pr hpr
    obtain ⟨hb, hy', hne, hne', hnot⟩ := hI.mark pr hpr
    refine ⟨Or.inl hb, Or.inl hy', hne, hne', ?_⟩
    rintro ⟨s, hcard, hs, hsum⟩
    obtain ⟨s0, p, q, h0, hle, rfl⟩ := decompose E v s (fun y hy => hmemE' y (hs y hy).1)
    have h0' : ∀ y ∈ s0, y ∈ E ∧ y ≠ pr.1 :=
      fun y hy => ⟨h0 y hy, (hs y (Multiset.mem_of_le hle hy)).2⟩
    have hcard' := hcard
    rw [Multiset.card_add, newPart_card] at hcard'
    have hall := hrel p q (by omega) _ (mem_Tset (n := 2 * (r + 1))
      (s := pr.1 ::ₘ pr.2 ::ₘ s0.map (fun y => -y)) (fun y hy => by
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hb
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hy'
        exact neg_mem_of_symm hI.symm h0 y hy) (by simp; omega)) (by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg', ← newPart_sum]
        rw [Multiset.sum_add] at hsum
        exact aeq hsum (by abel))
    by_cases hc0 : (p 0 : ℤ) - q 0 = 0
    · have hpq : p = q := by funext j; have := hall j; omega
      subst hpq
      exact mark_of_balanced hI (b := pr.1) (y' := pr.2) hpr h0' v p hcard hsum
    · obtain ⟨hpm, hs0, hnp⟩ := hunbal p q s0 (by omega) hall hc0
      rw [Multiset.sum_add, hnp] at hsum
      rcases hpm with h1 | h1
      · rw [h1, one_smul] at hsum
        refine hpad (pr.1 ::ₘ pr.2 ::ₘ s0.map (fun y => -y)) (fun y hy => by
          rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hb
          rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hy'
          exact neg_mem_of_symm hI.symm h0 y hy) (by simp; omega) ?_
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg']
        exact aeq hsum.symm (by abel)
      · rw [h1, neg_one_smul] at hsum
        refine hpad (-pr.1 ::ₘ -pr.2 ::ₘ s0) (fun y hy => by
          rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hI.symm _ hb
          rcases Multiset.mem_cons.1 hy with rfl | hy
          · exact hI.symm _ hy'
          exact h0 y hy) (by simp; omega) ?_
        rw [Multiset.sum_cons, Multiset.sum_cons]
        exact aeq hsum (by abel)
  · refine ⟨Finset.univ.val.map v, by simp, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      exact hvS i
    · rw [← hvsum]; rfl

lemma inv_init (h : ℕ) : Inv h ({0} : Set G) ∅ := by
  refine ⟨by simp, by simp, fun s hs _ heven _ => ?_, by simp⟩
  have hs0 : s = Multiset.replicate (Multiset.card s) 0 :=
    Multiset.eq_replicate_card.2 fun x hx => by simpa using hs x hx
  obtain ⟨k, hk⟩ := heven
  refine ⟨Multiset.replicate k 0, ?_⟩
  rw [hs0, Multiset.map_replicate, neg_zero, ← Multiset.replicate_add, ← hk]

/-- What one stage achieves: at most `2h + 2` new elements, the invariant, the target `z`
supplied at length `h`, and a new omission at every old element. -/
def StageSpec (h : ℕ) (E : Set G) (M : Set (G × G)) (z : G) (p : Finset G × Set (G × G)) :
    Prop :=
  p.1.card ≤ 2 * h + 2 ∧ Inv h (E ∪ ↑p.1) p.2 ∧ M ⊆ p.2 ∧ z ∈ Sums (E ∪ ↑p.1) h ∧
    ∃ y ∈ p.1, y ∉ E ∧ ∀ b ∈ E, (b, y) ∈ p.2

lemma stage [Infinite G] {h : ℕ} (h2 : 2 ≤ h) (hdil : DilFull G (2 * h - 1)) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) (z : G) :
    ∃ p, StageSpec h E M z p := by
  obtain ⟨S1, hS1c, hI1, hz1⟩ : ∃ S1 : Finset G, S1.card ≤ 2 * h ∧ Inv h (E ∪ ↑S1) M ∧
      z ∈ Sums (E ∪ ↑S1) h := by
    by_cases hz : z ∈ Sums E h
    · exact ⟨∅, by simp, by simpa using hI, by simpa using hz⟩
    · exact op1 h2 hdil hI hE hz
  have hE1 : Small (E ∪ ↑S1) := small_union hE (small_of_finite S1.finite_toSet)
  obtain ⟨y, hyE1, hI'⟩ := op3 h2 hdil hI1 hE1
  have hset : E ∪ ↑(S1 ∪ {y, -y}) = (E ∪ ↑S1) ∪ {y, -y} := by
    rw [Finset.coe_union, ← Set.union_assoc]; simp
  refine ⟨(S1 ∪ {y, -y}, M ∪ (E ∪ ↑S1) ×ˢ {y}), ?_, ?_, Set.subset_union_left, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_le_two (a := y) (b := -y)
    omega
  · rw [hset]; exact hI'
  · rw [hset]
    exact sums_mono Set.subset_union_left h hz1
  · refine ⟨y, by simp, fun hy => hyE1 (Or.inl hy), fun b hb => Or.inr ⟨Or.inl hb, rfl⟩⟩

open Classical in
/-- The choice made at one stage (an arbitrary fallback if no valid stage exists). -/
noncomputable def nxt (h : ℕ) (E : Set G) (M : Set (G × G)) (z : G) :
    Finset G × Set (G × G) :=
  if hh : ∃ p, StageSpec h E M z p then Classical.choose hh else (∅, M)

lemma nxt_card (h : ℕ) (E : Set G) (M : Set (G × G)) (z : G) :
    (nxt h E M z).1.card ≤ 2 * h + 2 := by
  unfold nxt
  split_ifs with hh
  · exact (Classical.choose_spec hh).1
  · simp

lemma nxt_mono (h : ℕ) (E : Set G) (M : Set (G × G)) (z : G) : M ⊆ (nxt h E M z).2 := by
  unfold nxt
  split_ifs with hh
  · exact (Classical.choose_spec hh).2.2.1
  · exact subset_rfl

lemma nxt_spec (h : ℕ) {E : Set G} {M : Set (G × G)} {z : G} (hh : ∃ p, StageSpec h E M z p) :
    StageSpec h E M z (nxt h E M z) := by
  unfold nxt
  split_ifs
  exact Classical.choose_spec hh

/-- A finite word in a directed union lies in one member above any given member. -/
lemma exists_upper {ι : Type*} (E : ι → Set G) (M : ι → Set (G × G))
    (hdir : ∀ i j, ∃ k, E i ⊆ E k ∧ E j ⊆ E k ∧ M i ⊆ M k ∧ M j ⊆ M k)
    (s : Multiset G) (hs : ∀ x ∈ s, x ∈ ⋃ i, E i) (i0 : ι) :
    ∃ k, E i0 ⊆ E k ∧ M i0 ⊆ M k ∧ ∀ x ∈ s, x ∈ E k := by
  induction s using Multiset.induction_on generalizing i0 with
  | empty => exact ⟨i0, subset_rfl, subset_rfl, by simp⟩
  | cons a s ih =>
    obtain ⟨ia, hia⟩ := Set.mem_iUnion.1 (hs a (Multiset.mem_cons_self a s))
    obtain ⟨j, h1, h2, h3, -⟩ := hdir i0 ia
    obtain ⟨k, hk1, hk2, hk3⟩ := ih (fun x hx => hs x (Multiset.mem_cons_of_mem hx)) j
    refine ⟨k, h1.trans hk1, h3.trans hk2, fun x hx => ?_⟩
    rcases Multiset.mem_cons.1 hx with rfl | hx
    · exact hk1 (h2 hia)
    · exact hk3 x hx

/-- The invariant passes to directed unions (all conditions are finitary). -/
lemma inv_iUnion {h : ℕ} {ι : Type*} [Nonempty ι] (E : ι → Set G) (M : ι → Set (G × G))
    (hI : ∀ i, Inv h (E i) (M i))
    (hdir : ∀ i j, ∃ k, E i ⊆ E k ∧ E j ⊆ E k ∧ M i ⊆ M k ∧ M j ⊆ M k) :
    Inv h (⋃ i, E i) (⋃ i, M i) := by
  obtain ⟨i0⟩ := ‹Nonempty ι›
  refine ⟨fun x hx => ?_, Set.mem_iUnion.2 ⟨i0, (hI i0).zero⟩, fun s hs hc he hsum => ?_,
    fun p hp => ?_⟩
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    exact Set.mem_iUnion.2 ⟨i, (hI i).symm x hi⟩
  · obtain ⟨k, -, -, hk⟩ := exists_upper E M hdir s hs i0
    exact (hI k).pair s hk hc he hsum
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
    obtain ⟨hb, hy, hne, hne', -⟩ := (hI i).mark p hi
    refine ⟨Set.mem_iUnion.2 ⟨i, hb⟩, Set.mem_iUnion.2 ⟨i, hy⟩, hne, hne', ?_⟩
    rintro ⟨s, hcard, hs, hsum⟩
    obtain ⟨k, -, hMk, hk⟩ := exists_upper E M hdir s (fun x hx => (hs x hx).1) i
    exact ((hI k).mark p (hMk hi)).2.2.2.2 ⟨s, hcard, fun x hx => ⟨hk x hx, (hs x hx).2⟩, hsum⟩

/-! ### Transfinite iteration along a well-order of minimal type -/

section Recursion

variable (h : ℕ) (r : G → G → Prop) (hwf : WellFounded r)

/-- The data added at stage `x`, by well-founded recursion. -/
noncomputable def Nrec : G → Finset G × Set (G × G) :=
  hwf.fix (fun x IH => nxt h ({0} ∪ ⋃ y, ⋃ (hy : r y x), (↑(IH y hy).1 : Set G))
    (⋃ y, ⋃ (hy : r y x), (IH y hy).2) x)

/-- The elements before stage `x`. -/
def U1 (x : G) : Set G := {0} ∪ ⋃ y, ⋃ (_ : r y x), (↑(Nrec h r hwf y).1 : Set G)

/-- The marks before stage `x`. -/
def U2 (x : G) : Set (G × G) := ⋃ y, ⋃ (_ : r y x), (Nrec h r hwf y).2

lemma Nrec_eq (x : G) : Nrec h r hwf x = nxt h (U1 h r hwf x) (U2 h r hwf x) x := by
  unfold Nrec
  rw [WellFounded.fix_eq]
  rfl

end Recursion

/-- **Transfinite iteration** (`proof.md`, *Iteration and order*): if every small stage can be
extended as in `StageSpec`, iterating along a well-order of `G` of minimal order type gives an
infinite set `A` with `h • A = G` such that for **every** `b ∈ A` the sumset
`(2h - 2) • (A \ {b})` misses infinitely many elements. -/
theorem construction_of_stage [Infinite G] {h : ℕ}
    (hstage : ∀ (E : Set G) (M : Set (G × G)), Inv h E M → Small E → ∀ z : G,
      ∃ p, StageSpec h E M z p) :
    ∃ A : Set G, A.Infinite ∧ h • A = Set.univ ∧
      ∀ b ∈ A, ((2 * h - 2) • (A \ {b}))ᶜ.Infinite := by
  obtain ⟨r, wo, hr⟩ := Cardinal.exists_ord_eq G
  have hwf : WellFounded r := wo.wf
  have htrans : ∀ a b c, r a b → r b c → r a c := fun a b c hab hbc => IsTrans.trans a b c hab hbc
  have htri : ∀ a b, r a b ∨ a = b ∨ r b a := by
    intro a b
    by_cases h1 : r a b
    · exact Or.inl h1
    by_cases h2 : r b a
    · exact Or.inr (Or.inr h2)
    exact Or.inr (Or.inl (wo.trichotomous a b h1 h2))
  have hseg : ∀ x, #{y // r y x} < #G := by
    intro x
    have := Cardinal.lt_ord.1 (hr ▸ Ordinal.typein_lt_type r x)
    rwa [Ordinal.card_typein] at this
  set N := Nrec h r hwf with hN
  set U1' := U1 h r hwf with hU1
  set U2' := U2 h r hwf with hU2
  have hNeq : ∀ x, N x = nxt h (U1' x) (U2' x) x := Nrec_eq h r hwf
  have hU1mono : ∀ y x, r y x → U1' y ⊆ U1' x := by
    intro y x hyx z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · obtain ⟨y', hy'⟩ := Set.mem_iUnion.1 hz
      obtain ⟨hy'y, hz'⟩ := Set.mem_iUnion.1 hy'
      exact Or.inr (Set.mem_iUnion.2 ⟨y', Set.mem_iUnion.2 ⟨htrans _ _ _ hy'y hyx, hz'⟩⟩)
  have hNsub : ∀ y x, r y x → (↑(N y).1 : Set G) ⊆ U1' x := fun y x hyx z hz =>
    Or.inr (Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyx, hz⟩⟩)
  have hN2sub : ∀ y x, r y x → (N y).2 ⊆ U2' x := fun y x hyx p hp =>
    Set.mem_iUnion.2 ⟨y, Set.mem_iUnion.2 ⟨hyx, hp⟩⟩
  have hM : ∀ y, U2' y ⊆ (N y).2 := fun y => by rw [hNeq]; exact nxt_mono _ _ _ _
  have hchain : ∀ a b, r a b → U1' a ∪ ↑(N a).1 ⊆ U1' b ∪ ↑(N b).1 ∧ (N a).2 ⊆ (N b).2 :=
    fun a b hab => ⟨Set.union_subset ((hU1mono a b hab).trans Set.subset_union_left)
      ((hNsub a b hab).trans Set.subset_union_left), (hN2sub a b hab).trans (hM b)⟩
  -- every stage starts from a small set
  have hsmall : ∀ x, Small (U1' x) := by
    intro x
    refine small_union (small_of_finite (Set.finite_singleton 0)) ?_
    have h1 : #(⋃ y ∈ {y | r y x}, (↑(N y).1 : Set G)) ≤
        #{y | r y x} * ⨆ y : {y | r y x}, #(↑(N y.1).1 : Set G) :=
      Cardinal.mk_biUnion_le _ _
    have h2 : (⨆ y : {y | r y x}, #(↑(N y.1).1 : Set G)) ≤ ((2 * h + 2 : ℕ) : Cardinal) := by
      refine ciSup_le' fun y => ?_
      simp only [Cardinal.mk_fintype, Finset.coe_sort_coe, Fintype.card_coe]
      exact_mod_cast (show (N y.1).1.card ≤ 2 * h + 2 by rw [hNeq]; exact nxt_card _ _ _ _)
    have h3 : #{y | r y x} * ((2 * h + 2 : ℕ) : Cardinal) < #G :=
      Cardinal.mul_lt_of_lt (Cardinal.aleph0_le_mk G) (hseg x)
        (lt_of_lt_of_le (Cardinal.natCast_lt_aleph0) (Cardinal.aleph0_le_mk G))
    exact lt_of_le_of_lt (h1.trans (mul_le_mul_right h2 _)) h3
  have hspec : ∀ x, Inv h (U1' x) (U2' x) → StageSpec h (U1' x) (U2' x) x (N x) := by
    intro x hI
    rw [hNeq]
    exact nxt_spec h (hstage _ _ hI (hsmall x) x)
  -- the invariant holds before every stage
  have hinv : ∀ x, Inv h (U1' x) (U2' x) := by
    intro x
    induction x using hwf.induction with
    | _ x IH =>
    let E : Option {y // r y x} → Set G := fun i => match i with
      | none => {0}
      | some y => U1' y.1 ∪ ↑(N y.1).1
    let M : Option {y // r y x} → Set (G × G) := fun i => match i with
      | none => ∅
      | some y => (N y.1).2
    have hEq1 : U1' x = ⋃ i, E i := by
      ext z
      constructor
      · rintro (hz | hz)
        · exact Set.mem_iUnion.2 ⟨none, hz⟩
        · obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hz
          obtain ⟨hyx, hz'⟩ := Set.mem_iUnion.1 hy
          exact Set.mem_iUnion.2 ⟨some ⟨y, hyx⟩, Or.inr hz'⟩
      · intro hz
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hz
        rcases i with _ | ⟨y, hyx⟩
        · exact Or.inl hi
        · rcases hi with hi | hi
          · exact hU1mono y x hyx hi
          · exact hNsub y x hyx hi
    have hEq2 : U2' x = ⋃ i, M i := by
      ext p
      constructor
      · intro hp
        obtain ⟨y, hy⟩ := Set.mem_iUnion.1 hp
        obtain ⟨hyx, hp'⟩ := Set.mem_iUnion.1 hy
        exact Set.mem_iUnion.2 ⟨some ⟨y, hyx⟩, hp'⟩
      · intro hp
        obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hp
        rcases i with _ | ⟨y, hyx⟩
        · exact absurd hi (Set.notMem_empty p)
        · exact hN2sub y x hyx hi
    rw [hEq1, hEq2]
    refine inv_iUnion E M (fun i => ?_) (fun i j => ?_)
    · rcases i with _ | ⟨y, hyx⟩
      · exact inv_init h
      · exact (hspec y (IH y hyx)).2.1
    · have h0 : ∀ y : {y // r y x}, (0 : G) ∈ U1' y.1 ∪ ↑(N y.1).1 :=
        fun y => Or.inl (Or.inl rfl)
      rcases i with _ | y <;> rcases j with _ | y'
      · exact ⟨none, subset_rfl, subset_rfl, subset_rfl, subset_rfl⟩
      · exact ⟨some y', by simpa [E] using h0 y', subset_rfl, by simp [M], subset_rfl⟩
      · exact ⟨some y, subset_rfl, by simpa [E] using h0 y, subset_rfl, by simp [M]⟩
      · rcases htri y.1 y'.1 with hlt | heq | hlt
        · exact ⟨some y', (hchain _ _ hlt).1, subset_rfl, (hchain _ _ hlt).2, subset_rfl⟩
        · have : y = y' := Subtype.ext heq
          subst this
          exact ⟨some y, subset_rfl, subset_rfl, subset_rfl, subset_rfl⟩
        · exact ⟨some y, subset_rfl, (hchain _ _ hlt).1, subset_rfl, (hchain _ _ hlt).2⟩
  -- the stages
  set V1 : G → Set G := fun x => U1' x ∪ ↑(N x).1 with hV1
  have hV : ∀ x, StageSpec h (U1' x) (U2' x) x (N x) := fun x => hspec x (hinv x)
  have hdirV : ∀ a b, ∃ k, V1 a ⊆ V1 k ∧ V1 b ⊆ V1 k ∧ (N a).2 ⊆ (N k).2 ∧
      (N b).2 ⊆ (N k).2 := by
    intro a b
    rcases htri a b with hlt | rfl | hlt
    · exact ⟨b, (hchain _ _ hlt).1, subset_rfl, (hchain _ _ hlt).2, subset_rfl⟩
    · exact ⟨a, subset_rfl, subset_rfl, subset_rfl, subset_rfl⟩
    · exact ⟨a, subset_rfl, (hchain _ _ hlt).1, subset_rfl, (hchain _ _ hlt).2⟩
  choose y hyN hyU hyM using fun x => (hV x).2.2.2.2
  set A : Set G := ⋃ x, V1 x with hA
  have hyinj : ∀ a b, r a b → y a ≠ y b := by
    intro a b hab heq
    exact hyU b (heq ▸ hNsub a b hab (hyN a))
  -- infinitely many stages after any given one
  have hafter : ∀ x0, {x | r x0 x}.Infinite := by
    intro x0 hfin
    have hcov : (Set.univ : Set G) ⊆ {y | r y x0} ∪ {x0} ∪ {x | r x0 x} := by
      intro x _
      rcases htri x x0 with h1 | h1 | h1
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr h1)
      · exact Or.inr h1
    have := small_mono hcov (small_union (small_union (hseg x0)
      (small_of_finite (Set.finite_singleton x0))) (small_of_finite hfin))
    rw [Small, Cardinal.mk_univ] at this
    exact lt_irrefl _ this
  have hyinjOn : ∀ x0, Set.InjOn y {x | r x0 x} := by
    intro x0 a _ b _ hab
    by_contra hne
    rcases htri a b with h1 | h1 | h1
    · exact hyinj a b h1 hab
    · exact hne h1
    · exact hyinj b a h1 hab.symm
  obtain ⟨x0⟩ : Nonempty G := inferInstance
  refine ⟨A, ?_, ?_, fun b hb => ?_⟩
  · refine ((hafter x0).image (hyinjOn x0)).mono ?_
    rintro _ ⟨x, -, rfl⟩
    exact Set.mem_iUnion.2 ⟨x, Or.inr (hyN x)⟩
  · rw [nsmul_eq_sums, Set.eq_univ_iff_forall]
    intro z
    exact sums_mono (fun w hw => Set.mem_iUnion.2 ⟨z, hw⟩) h (hV z).2.2.2.1
  · obtain ⟨xb, hxb⟩ := Set.mem_iUnion.1 hb
    have hinjb : Set.InjOn (fun x => b + y x) {x | r xb x} := fun a ha c hc hac =>
      hyinjOn xb ha hc (add_left_cancel hac)
    refine ((hafter xb).image hinjb).mono ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.mem_compl_iff, nsmul_eq_sums]
    rintro ⟨s, hcard, hs, hsum⟩
    have hbU : b ∈ U1' x := by
      rcases hxb with h' | h'
      · exact hU1mono xb x hx h'
      · exact hNsub xb x hx h'
    have hmark := hyM x b hbU
    obtain ⟨k, -, hMk, hk⟩ := exists_upper V1 (fun x => (N x).2) hdirV s
      (fun w hw => (hs w hw).1) x
    exact (((hV k).2.1).mark _ (hMk hmark)).2.2.2.2
      ⟨s, hcard, fun w hw => ⟨hk w hw, (hs w hw).2⟩, hsum⟩

/-! ### The exponent-two case (`proof.md`, second case: coefficients modulo two) -/

lemma neg_eq_self2 (h2G : ∀ g : G, g + g = 0) (g : G) : -g = g :=
  neg_eq_of_add_eq_zero_right (h2G g)

lemma zsmul_even2 (h2G : ∀ g : G, g + g = 0) {c : ℤ} (hc : Even c) (g : G) : c • g = 0 := by
  obtain ⟨k, rfl⟩ := hc
  rw [add_zsmul, ← smul_add, h2G, smul_zero]

lemma zsmul_odd2 (h2G : ∀ g : G, g + g = 0) {c : ℤ} (hc : Odd c) (g : G) : c • g = g := by
  obtain ⟨k, rfl⟩ := hc
  rw [add_zsmul, zsmul_even2 h2G (even_two_mul k), one_smul, zero_add]

lemma generic2 [Infinite G] {B : ℕ} {T : Set G} (hT : Small T) (z : G) :
    ∀ r : ℕ, ∃ x : Fin r → G, ∀ e : Fin r → ℤ, (∀ i, (e i).natAbs ≤ B) → ∀ k : ℤ,
      k.natAbs ≤ B → ∀ w ∈ T, (∀ g : G, g + g = 0) → ∑ i, e i • x i + k • z = w →
        ∀ i, Even (e i) := by
  intro r
  induction r with
  | zero => exact ⟨Fin.elim0, fun e _ k _ w _ _ _ i => i.elim0⟩
  | succ r ih =>
    obtain ⟨rest, hrest⟩ := ih
    set Λ : Set G := ⋃ q ∈ (Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(B : ℤ)) B) ×ˢ
      Finset.Icc (-(B : ℤ)) B), (fun w => w - q.2 • z - ∑ i, q.1 i • rest i) '' T with hΛ
    have hΛs : Small Λ := small_biUnion _ _ fun q _ => small_image _ hT
    obtain ⟨x0, hx0⟩ : ∃ x0, x0 ∉ Λ := by
      by_contra hcon
      push Not at hcon
      have := small_mono (X := Set.univ) (fun g _ => hcon g) hΛs
      rw [Small, Cardinal.mk_univ] at this
      exact lt_irrefl _ this
    refine ⟨Fin.cons x0 rest, fun e he k hk w hw h2G hrel => ?_⟩
    rw [Fin.sum_univ_succ] at hrel
    simp only [Fin.cons_zero, Fin.cons_succ] at hrel
    have he0 : Even (e 0) := by
      by_contra hne
      rw [Int.not_even_iff_odd] at hne
      rw [zsmul_odd2 h2G hne] at hrel
      apply hx0
      refine Set.mem_biUnion (x := ((fun i => e i.succ), k)) ?_ ⟨w, hw, ?_⟩
      · refine Finset.mem_product.2 ⟨?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          have := he i.succ
          exact Finset.mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
        · exact Finset.mem_Icc.2 ⟨by dsimp only; omega, by dsimp only; omega⟩
      · dsimp only
        exact aeq hrel.symm (by abel)
    rw [zsmul_even2 h2G he0, zero_add] at hrel
    have htail := hrest (fun i => e i.succ) (fun i => he i.succ) k hk w hw h2G hrel
    intro i
    refine Fin.cases he0 (fun j => htail j) i

lemma newPart_even2 (h2G : ∀ g : G, g + g = 0) {r : ℕ} (v : Fin r → G) (p q : Fin r → ℕ)
    (hev : ∀ j, Even (p j + q j)) : ∃ R : Multiset G, newPart v p q = R + R.map (fun x => -x) := by
  refine ⟨∑ j, Multiset.replicate ((p j + q j) / 2) (v j), ?_⟩
  have hm : (∑ j, Multiset.replicate ((p j + q j) / 2) (v j)).map (fun x => -x) =
      ∑ j, (Multiset.replicate ((p j + q j) / 2) (v j)).map (fun x => -x) :=
    map_sum (Multiset.mapAddMonoidHom _) _ _
  rw [hm, ← Finset.sum_add_distrib]
  unfold newPart
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Multiset.map_replicate, neg_eq_self2 h2G, ← Multiset.replicate_add, ← Multiset.replicate_add]
  congr 1
  obtain ⟨k, hk⟩ := hev j
  omega

lemma pair_of_sym {h : ℕ} {E : Set G} {M : Set (G × G)} (hI : Inv h E M)
    {s0 : Multiset G} (h0 : ∀ x ∈ s0, x ∈ E) (R : Multiset G)
    (hcard : Multiset.card (s0 + (R + R.map (fun x => -x))) ≤ 2 * h - 2)
    (heven : Even (Multiset.card (s0 + (R + R.map (fun x => -x)))))
    (hsum : (s0 + (R + R.map (fun x => -x))).sum = 0) :
    ∃ t : Multiset G, s0 + (R + R.map (fun x => -x)) = t + t.map (fun x => -x) := by
  have hnp : (R + R.map (fun x => -x)).sum = 0 := by
    rw [Multiset.sum_add, Multiset.sum_map_neg']; abel
  rw [Multiset.sum_add, hnp, add_zero] at hsum
  have hc : Multiset.card (R + R.map (fun x => -x)) = 2 * Multiset.card R := by
    simp [two_mul]
  rw [Multiset.card_add, hc] at hcard heven
  obtain ⟨t0, ht0⟩ := hI.pair s0 h0 (by omega)
    (by rcases heven with ⟨k, hk⟩; exact ⟨k - Multiset.card R, by omega⟩) hsum
  refine ⟨t0 + R, ?_⟩
  rw [ht0, Multiset.map_add]
  abel

lemma mark_of_sym {h : ℕ} {E : Set G} {M : Set (G × G)} (hI : Inv h E M)
    {b y' : G} (hp : (b, y') ∈ M) {s0 : Multiset G} (h0 : ∀ x ∈ s0, x ∈ E ∧ x ≠ b)
    (R : Multiset G)
    (hcard : Multiset.card (s0 + (R + R.map (fun x => -x))) = 2 * h - 2)
    (hsum : (s0 + (R + R.map (fun x => -x))).sum = b + y') : False := by
  obtain ⟨-, hy'E, hy'b, hny'b, hnot⟩ := hI.mark _ hp
  have hnp : (R + R.map (fun x => -x)).sum = 0 := by
    rw [Multiset.sum_add, Multiset.sum_map_neg']; abel
  rw [Multiset.sum_add, hnp, add_zero] at hsum
  have hc : Multiset.card (R + R.map (fun x => -x)) = Multiset.card R + Multiset.card R := by
    simp
  rw [Multiset.card_add, hc] at hcard
  apply hnot
  refine ⟨s0 + (Multiset.replicate (Multiset.card R) y' +
    Multiset.replicate (Multiset.card R) (-y')), by simp; omega, fun x hx => ?_, ?_⟩
  · rcases Multiset.mem_add.1 hx with hx | hx
    · exact ⟨(h0 x hx).1, (h0 x hx).2⟩
    · rcases Multiset.mem_add.1 hx with hx | hx
      · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨hy'E, hy'b⟩
      · rw [Multiset.eq_of_mem_replicate hx]; exact ⟨hI.symm _ hy'E, hny'b⟩
  · simp [hsum]

lemma op3_two [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ} (h2 : 2 ≤ h) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) :
    ∃ y : G, y ∉ E ∧ Inv h (E ∪ {y, -y}) (M ∪ E ×ˢ {y}) := by
  obtain ⟨y, hy⟩ : ∃ y, y ∉ Tset E (2 * h) := by
    by_contra hcon
    push Not at hcon
    have := small_mono (X := Set.univ) (fun g _ => hcon g) (small_Tset hE (2 * h))
    rw [Small, Cardinal.mk_univ] at this
    exact lt_irrefl _ this
  have hyE : y ∉ E := fun hmem => hy (mem_Tset_self (by omega) hmem)
  have hnyE : -y ∉ E := fun hmem => hyE (by simpa using hI.symm _ hmem)
  set v : Fin 1 → G := fun _ => y with hv
  have hmemE' : ∀ x ∈ E ∪ {y, -y}, x ∈ E ∨ (∃ i, x = v i) ∨ (∃ i, x = -v i) := by
    rintro x (hx | rfl | rfl)
    · exact Or.inl hx
    · exact Or.inr (Or.inl ⟨0, rfl⟩)
    · exact Or.inr (Or.inr ⟨0, rfl⟩)
  have hev1 : ∀ p q : Fin 1 → ℕ, Even (p 0 + q 0) → ∀ j, Even (p j + q j) := fun p q h j => by
    rw [Fin.fin_one_eq_zero j]; exact h
  have hpar : ∀ p q : Fin 1 → ℕ, Even (p 0 + q 0) → Even ((p 0 : ℤ) - q 0) := by
    intro p q h; rcases h with ⟨k, hk⟩; exact ⟨(k : ℤ) - q 0, by omega⟩
  have hpar' : ∀ p q : Fin 1 → ℕ, ¬ Even (p 0 + q 0) → Odd ((p 0 : ℤ) - q 0) := by
    intro p q h
    rw [Nat.not_even_iff_odd] at h
    rcases h with ⟨k, hk⟩; exact ⟨(k : ℤ) - q 0, by omega⟩
  refine ⟨y, hyE, ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro x (hx | rfl | rfl)
    · exact Or.inl (hI.symm x hx)
    · exact Or.inr (Or.inr rfl)
    · rw [neg_neg]; exact Or.inr (Or.inl rfl)
  · exact Or.inl hI.zero
  · intro s hs hcard heven hsum
    obtain ⟨s0, p, q, h0, -, rfl⟩ := decompose E v s (fun x hx => hmemE' x (hs x hx))
    by_cases hpq : Even (p 0 + q 0)
    · obtain ⟨R, hR⟩ := newPart_even2 h2G v p q (hev1 p q hpq)
      rw [hR] at hcard heven hsum ⊢
      exact pair_of_sym hI h0 R hcard heven hsum
    · exfalso
      rw [Multiset.sum_add, newPart_one_sum, zsmul_odd2 h2G (hpar' p q hpq)] at hsum
      apply hy
      have hmem := mem_Tset (n := 2 * h) (neg_mem_of_symm hI.symm h0)
        (by rw [Multiset.card_add] at hcard; simp; omega)
      rw [Multiset.sum_map_neg'] at hmem
      convert hmem using 1
      exact aeq hsum (by abel)
  · rintro pr (hpr | hpr)
    · obtain ⟨hb, hy', hne, hne', hnot⟩ := hI.mark pr hpr
      refine ⟨Or.inl hb, Or.inl hy', hne, hne', ?_⟩
      rintro ⟨s, hcard, hs, hsum⟩
      obtain ⟨s0, p, q, h0, hle, rfl⟩ :=
        decompose E v s (fun x hx => hmemE' x (hs x hx).1)
      have h0' : ∀ x ∈ s0, x ∈ E ∧ x ≠ pr.1 :=
        fun x hx => ⟨h0 x hx, (hs x (Multiset.mem_of_le hle hx)).2⟩
      by_cases hpq : Even (p 0 + q 0)
      · obtain ⟨R, hR⟩ := newPart_even2 h2G v p q (hev1 p q hpq)
        rw [hR] at hcard hsum
        exact mark_of_sym hI (b := pr.1) (y' := pr.2) hpr h0' R hcard hsum
      · rw [Multiset.card_add] at hcard
        rw [Multiset.sum_add, newPart_one_sum, zsmul_odd2 h2G (hpar' p q hpq)] at hsum
        apply hy
        have hmem := mem_Tset (n := 2 * h)
          (s := pr.1 ::ₘ pr.2 ::ₘ s0.map (fun x => -x)) (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hb
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hy'
            exact neg_mem_of_symm hI.symm h0 x hx) (by simp; omega)
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg'] at hmem
        convert hmem using 1
        exact aeq hsum (by abel)
    · obtain ⟨hb', hyy⟩ := hpr
      rw [Set.mem_singleton_iff] at hyy
      refine ⟨Or.inl hb', by rw [hyy]; exact Or.inr (Or.inl rfl),
        fun h => hyE (by rw [← hyy, h]; exact hb'),
        fun h => hnyE (by rw [← hyy, h]; exact hb'), ?_⟩
      rintro ⟨s, hcard, hs, hsum⟩
      obtain ⟨s0, p, q, h0, hle, rfl⟩ :=
        decompose E v s (fun x hx => hmemE' x (hs x hx).1)
      have h0b : ∀ x ∈ s0, x ≠ pr.1 := fun x hx => (hs x (Multiset.mem_of_le hle hx)).2
      have hc := newPart_one_card y p q
      rw [Multiset.card_add, hc] at hcard
      rw [Multiset.sum_add, newPart_one_sum, hyy] at hsum
      by_cases hpq : Even (p 0 + q 0)
      · rw [zsmul_even2 h2G (hpar p q hpq), add_zero] at hsum
        apply hy
        have hmem := mem_Tset (n := 2 * h) (s := pr.1 ::ₘ s0)
          (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hb'
            exact h0 x hx) (by simp; omega)
        rw [Multiset.sum_cons, hsum] at hmem
        convert hmem using 1
        rw [← add_assoc, h2G, zero_add]
      · rw [zsmul_odd2 h2G (hpar' p q hpq)] at hsum
        have hs0 : s0.sum = pr.1 := add_right_cancel hsum
        have hodd : Odd (p 0 + q 0) := Nat.not_even_iff_odd.1 hpq
        obtain ⟨t, ht⟩ := hI.pair (-pr.1 ::ₘ s0)
          (fun x hx => by
            rcases Multiset.mem_cons.1 hx with rfl | hx
            · exact hI.symm _ hb'
            · exact h0 x hx)
          (by simp; rcases hodd with ⟨k, hk⟩; omega)
          (by simp; rcases hodd with ⟨k, hk⟩; exact ⟨(Multiset.card s0 + 1) / 2, by omega⟩)
          (by rw [Multiset.sum_cons, hs0]; abel)
        have hcount0 : Multiset.count pr.1 s0 = 0 :=
          Multiset.count_eq_zero.2 fun hmem => h0b _ hmem rfl
        have hself : -pr.1 = pr.1 := neg_eq_self2 h2G _
        have hev := count_pair_self t hself
        rw [← ht, Multiset.count_cons, hself] at hev
        simp only [ite_true, hcount0] at hev
        exact Nat.not_even_one hev

/-- **The symmetric construction** (`proof.md`, first case), for an infinite abelian group of
arbitrary cardinality whose dilates `d • G`, `1 ≤ d ≤ 2h - 1`, all have the cardinality of
`G`. -/
theorem symmetric_construction [Infinite G] {h : ℕ} (h2 : 2 ≤ h)
    (hdil : DilFull G (2 * h - 1)) :
    ∃ A : Set G, A.Infinite ∧ h • A = Set.univ ∧
      ∀ b ∈ A, ((2 * h - 2) • (A \ {b}))ᶜ.Infinite :=
  construction_of_stage fun _ _ hI hE z => stage h2 hdil hI hE z

lemma op1_two [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ} (h2 : 2 ≤ h) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) {z : G} (hz : z ∉ Sums E h) :
    ∃ S : Finset G, S.card ≤ 2 * h ∧ Inv h (E ∪ ↑S) M ∧ z ∈ Sums (E ∪ ↑S) h := by
  obtain ⟨r, rfl⟩ : ∃ r, h = r + 1 := ⟨h - 1, by omega⟩
  set T := Tset E (2 * (r + 1)) with hT
  obtain ⟨x, hx⟩ := generic2 (B := 2 * (r + 1)) (small_Tset hE (2 * (r + 1))) z r
  set v : Fin (r + 1) → G := Fin.cons (z - ∑ i, x i) x with hv
  have hvsum : ∑ j, v j = z := by
    rw [Fin.sum_univ_succ]; simp only [hv, Fin.cons_zero, Fin.cons_succ]; abel
  -- the relation lemma: all coefficients have the same parity
  have hrel : ∀ p q : Fin (r + 1) → ℕ, ∑ j, (p j + q j) ≤ 2 * (r + 1) - 2 → ∀ w ∈ T,
      ∑ j, ((p j : ℤ) - q j) • v j = w → ∀ j, (Even (p j + q j) ↔ Even (p 0 + q 0)) := by
    intro p q hpq w hw hsum
    set c : Fin (r + 1) → ℤ := fun j => (p j : ℤ) - q j with hc
    have hexp : ∑ j, c j • v j = ∑ i, (c i.succ - c 0) • x i + c 0 • z := by
      rw [Fin.sum_univ_succ]
      simp only [hv, Fin.cons_zero, Fin.cons_succ, sub_smul, Finset.sum_sub_distrib,
        smul_sub, Finset.smul_sum]
      abel
    rw [hexp] at hsum
    have he := hx (fun i => c i.succ - c 0) (fun i => by
        have := le_sum_two (fun j => p j + q j) i
        simp only [hc]; omega)
      (c 0) (by have := le_sum_one (fun j => p j + q j) 0; simp only [hc]; omega) w hw h2G hsum
    intro j
    refine Fin.cases Iff.rfl (fun i => ?_) j
    obtain ⟨k, hk⟩ := he i
    simp only [hc] at hk
    rw [Nat.even_iff, Nat.even_iff]
    omega
  set S : Finset G := Finset.univ.image v ∪ Finset.univ.image (fun j => -v j) with hS
  have hScard : S.card ≤ 2 * (r + 1) := by
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1)))) (f := v)
    have h2 := Finset.card_image_le (s := (Finset.univ : Finset (Fin (r + 1))))
      (f := fun j => -v j)
    simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
    omega
  have hmemE' : ∀ y ∈ E ∪ ↑S, y ∈ E ∨ (∃ i, y = v i) ∨ (∃ i, y = -v i) := by
    rintro y (hy | hy)
    · exact Or.inl hy
    · rcases Finset.mem_union.1 (Finset.mem_coe.1 hy) with hy | hy
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr (Or.inl ⟨i, rfl⟩)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hy; exact Or.inr (Or.inr ⟨i, rfl⟩)
  have hvS : ∀ i, v i ∈ E ∪ ↑S := fun i => Or.inr (Finset.mem_coe.2
    (Finset.mem_union_left _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  have hnvS : ∀ i, -v i ∈ E ∪ ↑S := fun i => Or.inr (Finset.mem_coe.2
    (Finset.mem_union_right _ (Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩)))
  -- in the odd case every symbol occurs and the new part sums to `z`
  have hodd : ∀ p q : Fin (r + 1) → ℕ, ∀ s0 : Multiset G,
      Multiset.card s0 + ∑ j, (p j + q j) ≤ 2 * (r + 1) - 2 →
      (∀ j, (Even (p j + q j) ↔ Even (p 0 + q 0))) → ¬ Even (p 0 + q 0) →
      Multiset.card s0 ≤ r - 1 ∧ (newPart v p q).sum = z := by
    intro p q s0 hcard hall hne
    have hpos : ∀ j, 1 ≤ p j + q j := fun j => by
      by_contra h0
      exact hne ((hall j).1 (by rw [show p j + q j = 0 by omega]; exact ⟨0, rfl⟩))
    have hlow : (r + 1) * 1 ≤ ∑ j, (p j + q j) := by
      have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin (r + 1)))
        (fun j => p j + q j) 1 (fun j _ => hpos j)
      simpa using this
    refine ⟨by omega, ?_⟩
    rw [newPart_sum, ← hvsum]
    refine Finset.sum_congr rfl fun j _ => zsmul_odd2 h2G ?_ _
    have : ¬ Even (p j + q j) := fun hj => hne ((hall j).1 hj)
    rw [Nat.not_even_iff_odd] at this
    obtain ⟨k, hk⟩ := this
    exact ⟨(k : ℤ) - q j, by omega⟩
  have hpad : ∀ s : Multiset G, (∀ y ∈ s, y ∈ E) → Multiset.card s ≤ r + 1 → s.sum ≠ z :=
    fun s hs hc heq => hz (heq ▸ pad hI.zero (fun y hy => hs y hy) hc)
  refine ⟨S, hScard, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y hy
    rcases hmemE' y hy with hy | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact Or.inl (hI.symm y hy)
    · exact hnvS i
    · rw [neg_neg]; exact hvS i
  · exact Or.inl hI.zero
  · intro s hs hcard heven hsum
    obtain ⟨s0, p, q, h0, -, rfl⟩ := decompose E v s (fun y hy => hmemE' y (hs y hy))
    have hcard' := hcard
    rw [Multiset.card_add, newPart_card] at hcard'
    have hall := hrel p q (by omega) _ (mem_Tset (n := 2 * (r + 1))
      (neg_mem_of_symm hI.symm h0) (by simp; omega)) (by
        rw [Multiset.sum_map_neg', ← newPart_sum]
        rw [Multiset.sum_add] at hsum
        exact aeq hsum (by abel))
    by_cases hc0 : Even (p 0 + q 0)
    · obtain ⟨R, hR⟩ := newPart_even2 h2G v p q (fun j => (hall j).2 hc0)
      rw [hR] at hcard heven hsum ⊢
      exact pair_of_sym hI h0 R hcard heven hsum
    · exfalso
      obtain ⟨hs0, hnp⟩ := hodd p q s0 hcard' hall hc0
      rw [Multiset.sum_add, hnp] at hsum
      refine hpad (s0.map (fun y => -y)) (neg_mem_of_symm hI.symm h0) (by simp; omega) ?_
      rw [Multiset.sum_map_neg']; exact aeq hsum.symm (by abel)
  · intro pr hpr
    obtain ⟨hb, hy', hne, hne', hnot⟩ := hI.mark pr hpr
    refine ⟨Or.inl hb, Or.inl hy', hne, hne', ?_⟩
    rintro ⟨s, hcard, hs, hsum⟩
    obtain ⟨s0, p, q, h0, hle, rfl⟩ := decompose E v s (fun y hy => hmemE' y (hs y hy).1)
    have h0' : ∀ y ∈ s0, y ∈ E ∧ y ≠ pr.1 :=
      fun y hy => ⟨h0 y hy, (hs y (Multiset.mem_of_le hle hy)).2⟩
    have hcard' := hcard
    rw [Multiset.card_add, newPart_card] at hcard'
    have hall := hrel p q (by omega) _ (mem_Tset (n := 2 * (r + 1))
      (s := pr.1 ::ₘ pr.2 ::ₘ s0.map (fun y => -y)) (fun y hy => by
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hb
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hy'
        exact neg_mem_of_symm hI.symm h0 y hy) (by simp; omega)) (by
        rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg', ← newPart_sum]
        rw [Multiset.sum_add] at hsum
        exact aeq hsum (by abel))
    by_cases hc0 : Even (p 0 + q 0)
    · obtain ⟨R, hR⟩ := newPart_even2 h2G v p q (fun j => (hall j).2 hc0)
      rw [hR] at hcard hsum
      exact mark_of_sym hI (b := pr.1) (y' := pr.2) hpr h0' R hcard hsum
    · obtain ⟨hs0, hnp⟩ := hodd p q s0 (by omega) hall hc0
      rw [Multiset.sum_add, hnp] at hsum
      refine hpad (pr.1 ::ₘ pr.2 ::ₘ s0.map (fun y => -y)) (fun y hy => by
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hb
        rcases Multiset.mem_cons.1 hy with rfl | hy
        · exact hy'
        exact neg_mem_of_symm hI.symm h0 y hy) (by simp; omega) ?_
      rw [Multiset.sum_cons, Multiset.sum_cons, Multiset.sum_map_neg']
      exact aeq hsum.symm (by abel)
  · refine ⟨Finset.univ.val.map v, by simp, fun y hy => ?_, ?_⟩
    · obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hy
      exact hvS i
    · rw [← hvsum]; rfl

lemma stage_two [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ} (h2 : 2 ≤ h) {E : Set G}
    {M : Set (G × G)} (hI : Inv h E M) (hE : Small E) (z : G) :
    ∃ p, StageSpec h E M z p := by
  obtain ⟨S1, hS1c, hI1, hz1⟩ : ∃ S1 : Finset G, S1.card ≤ 2 * h ∧ Inv h (E ∪ ↑S1) M ∧
      z ∈ Sums (E ∪ ↑S1) h := by
    by_cases hz : z ∈ Sums E h
    · exact ⟨∅, by simp, by simpa using hI, by simpa using hz⟩
    · exact op1_two h2G h2 hI hE hz
  have hE1 : Small (E ∪ ↑S1) := small_union hE (small_of_finite S1.finite_toSet)
  obtain ⟨y, hyE1, hI'⟩ := op3_two h2G h2 hI1 hE1
  have hset : E ∪ ↑(S1 ∪ {y, -y}) = (E ∪ ↑S1) ∪ {y, -y} := by
    rw [Finset.coe_union, ← Set.union_assoc]; simp
  refine ⟨(S1 ∪ {y, -y}, M ∪ (E ∪ ↑S1) ×ˢ {y}), ?_, ?_, Set.subset_union_left, ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have := Finset.card_le_two (a := y) (b := -y)
    omega
  · rw [hset]; exact hI'
  · rw [hset]
    exact sums_mono Set.subset_union_left h hz1
  · refine ⟨y, by simp, fun hy => hyE1 (Or.inl hy), fun b hb => Or.inr ⟨Or.inl hb, rfl⟩⟩

/-- **The symmetric construction in exponent two** (`proof.md`, second case). -/
theorem exponent_two_construction [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ}
    (h2 : 2 ≤ h) :
    ∃ A : Set G, A.Infinite ∧ h • A = Set.univ ∧
      ∀ b ∈ A, ((2 * h - 2) • (A \ {b}))ᶜ.Infinite :=
  construction_of_stage fun _ _ hI hE z => stage_two h2G h2 hI hE z

end Symmetric

section Final

variable {G : Type*} [AddCommGroup G]

/-- A basis of order at most `h` from which infinitely many single deletions leave a
non-cofinite `(2h - 2)`-fold sumset gives `2h - 1 ≤ S_G(h)`. -/
theorem le_S_of_construction {h : ℕ} (h2 : 2 ≤ h)
    (hA : ∃ A : Set G, A.Infinite ∧ h • A = Set.univ ∧
      ∀ b ∈ A, ((2 * h - 2) • (A \ {b}))ᶜ.Infinite) :
    ((2 * h - 1 : ℕ) : ℕ∞) ≤ S G h := by
  obtain ⟨A, hAinf, hAh, hbad⟩ := hA
  have hord : order A ≤ h :=
    order_le_of_cof (by omega) (by
      rw [hAh]; show (Set.univᶜ : Set G).Finite; rw [Set.compl_univ]; exact Set.finite_empty)
  have := le_S_of_basis (k := 2 * h - 2) hord
    (hAinf.mono fun b hb => ⟨hb, fun hc => hbad b hb hc⟩)
  have he : 2 * h - 2 + 1 = 2 * h - 1 := by omega
  rwa [he] at this

/-- **Lower bound** `2h - 1 ≤ S_G(h)` whenever `#(d • G) = #G` for `1 ≤ d ≤ 2h - 1`. -/
theorem le_S_of_dilFull [Infinite G] {h : ℕ} (h2 : 2 ≤ h) (hdil : DilFull G (2 * h - 1)) :
    ((2 * h - 1 : ℕ) : ℕ∞) ≤ S G h := by
  classical
  exact le_S_of_construction h2 (symmetric_construction h2 hdil)

/-- **Lower bound** `2h - 1 ≤ S_G(h)` for infinite groups of exponent two. -/
theorem le_S_of_exponent_two [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ} (h2 : 2 ≤ h) :
    ((2 * h - 1 : ℕ) : ℕ∞) ≤ S G h := by
  classical
  exact le_S_of_construction h2 (exponent_two_construction h2G h2)

/-- **Main theorem (groups with large dilates).** If `G` is an infinite abelian group with
`#(d • G) = #G` for every `1 ≤ d ≤ 2h - 1`, then `S_G(h) = 2h - 1`. -/
theorem S_eq_of_dilFull [Infinite G] {h : ℕ} (h2 : 2 ≤ h) (hdil : DilFull G (2 * h - 1)) :
    S G h = ((2 * h - 1 : ℕ) : ℕ∞) :=
  le_antisymm (S_le h h2) (le_S_of_dilFull h2 hdil)

/-- Torsion-free groups satisfy the dilate hypothesis. -/
lemma dilFull_of_torsionFree (htf : ∀ (d : ℕ) (g : G), d ≠ 0 → d • g = 0 → g = 0) (B : ℕ) :
    DilFull G B := by
  intro d hd _
  refine Cardinal.mk_range_eq _ fun x y hxy => ?_
  have : d • (x - y) = 0 := by rw [smul_sub]; exact sub_eq_zero.2 hxy
  exact sub_eq_zero.1 (htf d _ (by omega) this)

/-- Divisible groups satisfy the dilate hypothesis. -/
lemma dilFull_of_divisible (hdiv : ∀ (d : ℕ) (g : G), d ≠ 0 → ∃ x : G, d • x = g) (B : ℕ) :
    DilFull G B := by
  intro d hd _
  have : Set.range (fun g : G => d • g) = Set.univ :=
    Set.eq_univ_iff_forall.2 fun g => hdiv d g (by omega)
  rw [this, Cardinal.mk_univ]

/-- `S_G(h) = 2h - 1` for every infinite torsion-free abelian group. -/
theorem S_eq_of_torsionFree [Infinite G] (htf : ∀ (d : ℕ) (g : G), d ≠ 0 → d • g = 0 → g = 0)
    {h : ℕ} (h2 : 2 ≤ h) : S G h = ((2 * h - 1 : ℕ) : ℕ∞) :=
  S_eq_of_dilFull h2 (dilFull_of_torsionFree htf _)

/-- `S_G(h) = 2h - 1` for every infinite divisible abelian group. -/
theorem S_eq_of_divisible [Infinite G] (hdiv : ∀ (d : ℕ) (g : G), d ≠ 0 → ∃ x : G, d • x = g)
    {h : ℕ} (h2 : 2 ≤ h) : S G h = ((2 * h - 1 : ℕ) : ℕ∞) :=
  S_eq_of_dilFull h2 (dilFull_of_divisible hdiv _)

/-- `S_ℤ(h) = 2h - 1` for every `h ≥ 2`. -/
theorem S_int (h : ℕ) (h2 : 2 ≤ h) : S ℤ h = ((2 * h - 1 : ℕ) : ℕ∞) := by
  refine S_eq_of_torsionFree (fun d g hd hdg => ?_) h2
  rw [nsmul_eq_mul] at hdg
  exact (mul_eq_zero.1 hdg).resolve_left (by exact_mod_cast hd)

/-- `S_G(h) = 2h - 1` for every infinite abelian group of exponent two. -/
theorem S_eq_of_exponent_two [Infinite G] (h2G : ∀ g : G, g + g = 0) {h : ℕ} (h2 : 2 ≤ h) :
    S G h = ((2 * h - 1 : ℕ) : ℕ∞) :=
  le_antisymm (S_le h h2) (le_S_of_exponent_two h2G h2)

/-- **The formalized main theorem.** Let `G` be an infinite abelian group and `h ≥ 2`.
Always `S_G(h) ≤ 2h - 1`; and if either `#(d • G) = #G` for all `1 ≤ d ≤ 2h - 1`, or `G`
has exponent two (the two hypotheses of `proof.md`), then `S_G(h) = 2h - 1`. -/
theorem main [Infinite G] {h : ℕ} (h2 : 2 ≤ h) :
    S G h ≤ ((2 * h - 1 : ℕ) : ℕ∞) ∧
      (DilFull G (2 * h - 1) ∨ (∀ g : G, g + g = 0) → S G h = ((2 * h - 1 : ℕ) : ℕ∞)) :=
  ⟨S_le h h2, fun hyp => hyp.elim (S_eq_of_dilFull h2) (fun h2G => S_eq_of_exponent_two h2G h2)⟩

end Final

end GrekosGroupOrders

#print axioms GrekosGroupOrders.S_le
#print axioms GrekosGroupOrders.le_S_of_basis
#print axioms GrekosGroupOrders.symmetric_construction
#print axioms GrekosGroupOrders.S_eq_of_dilFull
#print axioms GrekosGroupOrders.S_eq_of_torsionFree
#print axioms GrekosGroupOrders.S_eq_of_divisible
#print axioms GrekosGroupOrders.S_int
#print axioms GrekosGroupOrders.S_eq_of_exponent_two
#print axioms GrekosGroupOrders.main
