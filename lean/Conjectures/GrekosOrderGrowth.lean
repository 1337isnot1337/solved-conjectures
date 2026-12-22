import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Tuple.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Multiset
import Mathlib.Tactic.Linarith
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Conjectures.GrekosOrderGrowth.Cyclic

open Pointwise Filter

namespace GrekosOrderGrowth

/-- `X` contains every sufficiently large integer. -/
def Cof (X : Set ℤ) : Prop := ∃ N : ℤ, ∀ n ≥ N, n ∈ X

/-- Sums of exactly `k` elements of `A` (repetitions allowed), as multisets. -/
def Sums (A : Set ℤ) (k : ℕ) : Set ℤ :=
  {n | ∃ s : Multiset ℤ, Multiset.card s = k ∧ (∀ x ∈ s, x ∈ A) ∧ s.sum = n}

lemma nsmul_eq_sums (A : Set ℤ) (k : ℕ) : k • A = Sums A k := by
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
      obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
      refine ⟨(s.erase a).sum, ⟨s.erase a, ?_, fun x hx => hsA x (Multiset.mem_of_mem_erase hx), rfl⟩,
        a, hsA a ha, ?_⟩
      · rw [Multiset.card_erase_of_mem ha, hs]; rfl
      · conv_rhs => rw [← Multiset.cons_erase ha]
        simp [add_comm]

/-- Grekos's order `G(A)`: the least positive `h` with `h • A` containing all sufficiently
large integers, `⊤` if there is none. -/
noncomputable def order (A : Set ℤ) : ℕ∞ :=
  ⨅ (h : ℕ) (_ : 0 < h ∧ Cof (h • A)), (h : ℕ∞)

/-- `limsup_{a → ∞, a ∈ A} G(A \ {a})`. -/
noncomputable def typicalOrder (A : Set ℤ) : ℕ∞ :=
  limsup (fun a => order (A \ {a})) (atTop ⊓ 𝓟 A)

/-- Grekos's `S(h)`: the supremum of the typical order over all sets of integers bounded
below with `G(A) ≤ h`. -/
noncomputable def S (h : ℕ) : ℕ∞ :=
  ⨆ (A : Set ℤ) (_ : BddBelow A) (_ : order A ≤ h), typicalOrder A

lemma order_le_of_cof {A : Set ℤ} {h : ℕ} (hh : 0 < h) (hc : Cof (h • A)) : order A ≤ h :=
  iInf₂_le h ⟨hh, hc⟩

lemma cof_succ {B : Set ℤ} {h : ℕ} (hB : B.Nonempty) (hc : Cof (h • B)) :
    Cof ((h + 1) • B) := by
  obtain ⟨b, hb⟩ := hB
  obtain ⟨N, hN⟩ := hc
  refine ⟨N + b, fun n hn => ?_⟩
  rw [succ_nsmul]
  exact ⟨n - b, hN _ (by omega), b, hb, by ring⟩

lemma cof_mono {B : Set ℤ} {h k : ℕ} (hB : B.Nonempty) (hhk : h ≤ k)
    (hc : Cof (h • B)) : Cof (k • B) := by
  induction k, hhk using Nat.le_induction with
  | base => exact hc
  | succ k _ ih => exact cof_succ hB ih

lemma cof_of_order_le {B : Set ℤ} {k : ℕ} (hB : B.Nonempty) (hk : order B ≤ k) :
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

lemma le_order_of_not_cof {B : Set ℤ} {k : ℕ} (hB : B.Nonempty) (hk : ¬ Cof (k • B)) :
    ((k + 1 : ℕ) : ℕ∞) ≤ order B := by
  unfold order
  refine le_iInf₂ fun j hj => ?_
  have : k < j := by
    by_contra hle
    exact hk (cof_mono hB (not_lt.1 hle) hj.2)
  exact_mod_cast this


/-! ## The upper bound -/

/-- `c ∈ A` is *bad* (for `h = m + 1`): `(2m+1)(A \ {c})` misses arbitrarily large integers. -/
def Bad (A : Set ℤ) (m : ℕ) (c : ℤ) : Prop := c ∈ A ∧ ¬ Cof (Sums (A \ {c}) (2 * m + 1))

/-- Standing hypotheses of the proof by contradiction. -/
structure Hyp (A : Set ℤ) (m : ℕ) : Prop where
  hm : 1 ≤ m
  base : ∃ N0 : ℤ, ∀ n ≥ N0, n ∈ Sums A (m + 1)
  inf : {c | Bad A m c}.Infinite

lemma Bad.omit {A : Set ℤ} {m : ℕ} {c : ℤ} (hc : Bad A m c) (T : ℤ) :
    ∃ n ≥ T, n ∉ Sums (A \ {c}) (2 * m + 1) := by
  by_contra H
  push Not at H
  exact hc.2 ⟨T, H⟩

lemma exists_bound {ι : Type*} (I : Finset ι) (f : ι → ℤ) :
    ∃ K : ℤ, 0 ≤ K ∧ ∀ i ∈ I, -K ≤ f i ∧ f i ≤ K :=
  ⟨∑ i ∈ I, |f i|, Finset.sum_nonneg (fun j _ => abs_nonneg (f j)), fun _ hi =>
    abs_le.1 (Finset.single_le_sum (f := fun j => |f j|) (fun j _ => abs_nonneg (f j)) hi)⟩

lemma mem_sums_diff {A : Set ℤ} {c : ℤ} {k : ℕ} {s : Multiset ℤ} (hs : Multiset.card s = k)
    (hA : ∀ x ∈ s, x ∈ A) (hc : ∀ x ∈ s, x ≠ c) : s.sum ∈ Sums (A \ {c}) k :=
  ⟨s, hs, fun x hx => ⟨hA x hx, hc x hx⟩, rfl⟩

/-- **Reflection.** -/
lemma reflect {A : Set ℤ} {m : ℕ} (H : Hyp A m) {ι : Type*} (I : Finset ι) (f : ι → ℤ)
    (hf : ∀ i ∈ I, f i ∈ Sums A m) (T : ℤ) : ∃ z ≥ T, ∀ i ∈ I, z - f i ∈ Sums A m := by
  classical
  obtain ⟨N0, hN0⟩ := H.base
  choose! ρ hρ using hf
  obtain ⟨c, ⟨hc, hcF⟩⟩ := (H.inf.sdiff (I.biUnion fun i => (ρ i).toFinset).finite_toSet).nonempty
  obtain ⟨K, hK0, hK⟩ := exists_bound I f
  obtain ⟨n, hn, hnot⟩ := hc.omit (|T| + |c| + |N0| + K)
  have h1 := le_abs_self T; have h2 := le_abs_self c; have h3 := le_abs_self N0
  have h4 := neg_abs_le c
  have h5 := abs_nonneg T; have h6 := abs_nonneg c; have h7 := abs_nonneg N0
  refine ⟨n - c, by linarith, fun i hi => ?_⟩
  obtain ⟨hρc, hρA, hρs⟩ := hρ i hi
  obtain ⟨s, hs, hsA, hsum⟩ := hN0 (n - f i) (by linarith [(hK i hi).2])
  by_cases hcs : c ∈ s
  · refine ⟨s.erase c, ?_, fun x hx => hsA x (Multiset.mem_of_mem_erase hx), ?_⟩
    · rw [Multiset.card_erase_of_mem hcs, hs]; rfl
    · have := Multiset.sum_erase hcs
      linarith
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
lemma addNeg {A : Set ℤ} {m : ℕ} (H : Hyp A m) {c : ℤ} (hc : Bad A m c) {ι : Type*}
    (I : Finset ι) (f : ι → ℤ) (h1 : ∀ i ∈ I, f i ∈ Sums (A \ {c}) m)
    (h2 : ∀ i ∈ I, f i + c ∈ Sums (A \ {c}) (m + 1)) (V : Finset ℤ) (hV : ∀ v ∈ V, v ∈ A)
    (T : ℤ) : ∃ z ≥ T, ∀ i ∈ I, ∀ v ∈ V, z + f i - v ∈ Sums A m := by
  classical
  obtain ⟨N0, hN0⟩ := H.base
  obtain ⟨K, hK0, hK⟩ := exists_bound I f
  obtain ⟨n, hn, hnot⟩ := hc.omit (|N0| + K)
  have h3 := le_abs_self N0
  have key : ∀ i ∈ I, n - 2 * c - f i ∈ Sums A (m - 1) := by
    intro i hi
    obtain ⟨s, hs, hsA, hsum⟩ := hN0 (n - f i) (by linarith [(hK i hi).2])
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
        convert this using 1
        linarith
    have hc1 : c ∈ s := Multiset.count_pos.1 (by omega)
    have hc2 : c ∈ s.erase c := by
      rw [← Multiset.count_pos, Multiset.count_erase_self]; omega
    refine ⟨(s.erase c).erase c, ?_, fun x hx => hsA x
      (Multiset.mem_of_mem_erase (Multiset.mem_of_mem_erase hx)), ?_⟩
    · rw [Multiset.card_erase_of_mem hc2, Multiset.card_erase_of_mem hc1, hs]; simp
    · have e1 := Multiset.sum_erase hc1
      have e2 := Multiset.sum_erase hc2
      linarith
  have key2 : ∀ p ∈ I ×ˢ V, n - 2 * c - f p.1 + p.2 ∈ Sums A m := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.1 hp
    obtain ⟨s, hs, hsA, hsum⟩ := key p.1 hp1
    refine ⟨p.2 ::ₘ s, ?_, ?_, ?_⟩
    · rw [Multiset.card_cons, hs]; have := H.hm; omega
    · intro x hx
      rcases Multiset.mem_cons.1 hx with rfl | hx
      · exact hV _ hp2
      · exact hsA x hx
    · rw [Multiset.sum_cons, hsum]; ring
  obtain ⟨z, hz, hz'⟩ := reflect H (I ×ˢ V) _ key2 (T + n - 2 * c)
  refine ⟨z - n + 2 * c, by linarith, fun i hi v hv => ?_⟩
  have := hz' (i, v) (Finset.mem_product.2 ⟨hi, hv⟩)
  convert this using 1
  ring


/-! ### A Ramsey lemma for finite products -/

open Fintype in
/-- Any colouring of a product of sufficiently large finite sets with `r` colours has a
monochromatic subproduct with every side of size `M`. -/
theorem prod_ramsey (n r M : ℕ) : ∃ L : ℕ, ∀ T : Fin n → Finset ℤ, (∀ i, L ≤ (T i).card) →
    ∀ col : (Fin n → ℤ) → Fin r, ∃ S : Fin n → Finset ℤ, (∀ i, S i ⊆ T i) ∧
      (∀ i, (S i).card = M) ∧ ∃ k : Fin r, ∀ τ ∈ piFinset S, col τ = k := by
  classical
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
    let pat : ℤ → (P → Fin r) := fun a τ => col (Fin.cons a τ.1)
    have hcardP : (Finset.univ : Finset (P → Fin r)).card = r ^ (L' ^ n) := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
        Fintype.card_piFinset]
      simp [hT'c]
    have : Nonempty (P → Fin r) := ⟨fun _ => ⟨0, hr⟩⟩
    obtain ⟨π, -, hπ⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (s := T 0) (t := Finset.univ) (f := pat) (n := M) (fun _ _ => Finset.mem_univ _)
      Finset.univ_nonempty (by rw [hcardP]; exact le_trans (le_max_right _ _) (hT 0))
    let col' : (Fin n → ℤ) → Fin r := fun τ => if hτ : τ ∈ P then π ⟨τ, hτ⟩ else ⟨0, hr⟩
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
def ent {n : ℕ} (σ τ : Fin n → ℤ) (w : ℤ) : ℤ := ∑ i, σ i * τ i + w

/-- The number of positions where `σ` takes the value `v`. -/
def npos {n : ℕ} (σ : Fin n → ℤ) (v : ℤ) : ℕ := ∑ i, if σ i = v then 1 else 0

/-- Pairwise disjoint sides of size at least `N`, all consisting of bad elements. -/
def GoodSides (A : Set ℤ) (m n N : ℕ) (S : Fin n → Finset ℤ) : Prop :=
  (∀ i, N ≤ (S i).card) ∧ (∀ i, ∀ x ∈ S i, Bad A m x) ∧
    (∀ i j, i ≠ j → Disjoint (S i) (S j))

/-- The shape `(σ, W)` is available: for every side size there are good sides such that
arbitrarily far translates of the array lie in `m • A`. -/
def Avail (A : Set ℤ) (m n : ℕ) (σ : Fin n → ℤ) (W : Finset ℤ) : Prop :=
  ∀ N : ℕ, ∃ S : Fin n → Finset ℤ, GoodSides A m n N S ∧
    ∀ T : ℤ, ∃ z ≥ T, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ W, z + ent σ τ w ∈ Sums A m

lemma card_filter_le_of_sum {s : Multiset ℤ} {K : ℤ} {k : ℕ} (hs : Multiset.card s = k)
    (hsum : (k : ℤ) * K < s.sum) : Multiset.card (s.filter (· ≤ K)) ≤ k - 1 := by
  classical
  have hx : ∃ x ∈ s, K < x := by
    by_contra H
    push Not at H
    have := Multiset.sum_le_card_nsmul s K H
    rw [hs, nsmul_eq_mul] at this
    linarith
  obtain ⟨x, hxs, hxK⟩ := hx
  have h1 := congrArg Multiset.card (Multiset.filter_add_not (· ≤ K) s)
  rw [Multiset.card_add, hs] at h1
  have h2 : 0 < Multiset.card (s.filter (fun a => ¬ a ≤ K)) :=
    Multiset.card_pos_iff_exists_mem.2 ⟨x, Multiset.mem_filter.2 ⟨hxs, not_le.2 hxK⟩⟩
  omega

lemma sum_update_mul {n : ℕ} (σ τ : Fin n → ℤ) (i : Fin n) (x : ℤ) :
    ∑ j, σ j * Function.update τ i x j = ∑ j, σ j * τ j + σ i * (x - τ i) := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, σ j * Function.update τ i x j =
      ∑ j ∈ Finset.univ.erase i, σ j * τ j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; ring

lemma ent_update {n : ℕ} (σ τ : Fin n → ℤ) (i : Fin n) (hi : σ i = 1) (x w : ℤ) :
    ent σ (Function.update τ i x) w = ent σ τ w - τ i + x := by
  unfold ent; rw [sum_update_mul, hi]; ring

lemma card_filter_eq_npos {n : ℕ} (σ : Fin n → ℤ) (v : ℤ) :
    (Finset.univ.filter (fun i => σ i = v)).card = npos σ v := by
  rw [Finset.card_filter]; rfl

/-- **One step of the array induction** (unused position, product Ramsey, adding a negative
variable). -/
lemma step {A : Set ℤ} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ} {W : Finset ℤ}
    (hav : Avail A m n σ W) (hpos : (m - 1) * W.card < npos σ 1) (N : ℕ) :
    ∃ S : Fin n → Finset ℤ, GoodSides A m n N S ∧ ∀ V : Finset ℤ, (∀ v ∈ V, v ∈ A) →
      ∀ T : ℤ, ∃ z ≥ T, ∀ τ ∈ Fintype.piFinset S, ∀ w ∈ W, ∀ v ∈ V,
        z + ent σ τ w - v ∈ Sums A m := by
  classical
  set M := N + m * W.card * N ^ n + 1 with hM
  obtain ⟨L, hL⟩ := prod_ramsey n n M
  obtain ⟨Tb, ⟨hTcard, hTbad, hTdisj⟩, hTz⟩ := hav L
  obtain ⟨K, hK0, hK⟩ := exists_bound (Finset.univ.biUnion Tb) id
  obtain ⟨E, hE0, hE⟩ := exists_bound (Fintype.piFinset Tb ×ˢ W) (fun p => ent σ p.1 p.2)
  obtain ⟨z, hzT, hz⟩ := hTz (m * K + 1 + E)
  have hrep : ∀ p ∈ Fintype.piFinset Tb ×ˢ W, z + ent σ p.1 p.2 ∈ Sums A m := fun p hp =>
    hz p.1 (Finset.mem_product.1 hp).1 p.2 (Finset.mem_product.1 hp).2
  choose! ρ hρ using hrep
  have hsmall : ∀ p ∈ Fintype.piFinset Tb ×ˢ W,
      Multiset.card ((ρ p).filter (· ≤ K)) ≤ m - 1 := by
    intro p hp
    obtain ⟨hc, -, hs⟩ := hρ p hp
    refine card_filter_le_of_sum hc ?_
    rw [hs]
    have := (hE p hp).1
    have : (0 : ℤ) ≤ m * K := mul_nonneg (by positivity) hK0
    linarith
  have hTK : ∀ i, ∀ x ∈ Tb i, x ≤ K := fun i x hx =>
    (hK x (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hx⟩)).2
  -- existence of an unused positive position
  have hex : ∀ τ ∈ Fintype.piFinset Tb, ∃ i, σ i = 1 ∧ ∀ w ∈ W, τ i ∉ ρ (τ, w) := by
    intro τ hτ
    by_contra hcon
    push Not at hcon
    have hτ' := Fintype.mem_piFinset.1 hτ
    have hsub : (Finset.univ.filter (fun i => σ i = 1)).image τ ⊆
        W.biUnion (fun w => ((ρ (τ, w)).filter (· ≤ K)).toFinset) := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨w, hw, hiw⟩ := hcon i (Finset.mem_filter.1 hi).2
      exact Finset.mem_biUnion.2 ⟨w, hw, Multiset.mem_toFinset.2
        (Multiset.mem_filter.2 ⟨hiw, hTK i _ (hτ' i)⟩)⟩
    have hinj : Set.InjOn τ (Finset.univ.filter (fun i => σ i = 1) : Set (Fin n)) := by
      intro i _ j _ hij
      by_contra hne
      exact Finset.disjoint_left.1 (hTdisj i j hne) (hτ' i) (hij ▸ hτ' j)
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injOn hinj, card_filter_eq_npos] at h1
    have h2 : (W.biUnion (fun w => ((ρ (τ, w)).filter (· ≤ K)).toFinset)).card ≤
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
  let col : (Fin n → ℤ) → Fin n := fun τ =>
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
  set U := (Fintype.piFinset S ×ˢ W).biUnion (fun p => (ρ p).toFinset) with hU
  have hUcard : U.card ≤ N ^ n * W.card * m := by
    refine Finset.card_biUnion_le.trans ?_
    have : (Fintype.piFinset S ×ˢ W).card = N ^ n * W.card := by
      rw [Finset.card_product, Fintype.card_piFinset]; simp [hSc]
    rw [← this]
    refine Finset.sum_le_card_nsmul _ _ _ fun p hp => ?_
    have hp' : p ∈ Fintype.piFinset Tb ×ˢ W :=
      Finset.mem_product.2 ⟨hPi (Finset.mem_product.1 hp).1, (Finset.mem_product.1 hp).2⟩
    exact (Multiset.toFinset_card_le _).trans (hρ p hp').1.le
  have hRcard : U.card < (S' k \ S k).card := by
    rw [Finset.card_sdiff_of_subset (hSS' k), hS'c k, hSc k]
    have : N ^ n * W.card * m = m * W.card * N ^ n := by ring
    omega
  obtain ⟨c, hcR, hcU⟩ := Finset.exists_mem_notMem_of_card_lt_card hRcard
  obtain ⟨hcS', hcS⟩ := Finset.mem_sdiff.1 hcR
  have hcbad : Bad A m c := hTbad k c (hS'T k hcS')
  refine ⟨S, ⟨fun i => (hSc i).ge, fun i x hx => hTbad i x (hSTb i hx),
    fun i j hij => Finset.disjoint_of_subset_left (hSTb i)
      (Finset.disjoint_of_subset_right (hSTb j) (hTdisj i j hij))⟩, fun V hV T => ?_⟩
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
    convert this using 1; ring
  obtain ⟨z', hz'T, hz'⟩ := addNeg H hcbad (Fintype.piFinset S ×ˢ W)
    (fun p => z + ent σ p.1 p.2) H1 H2 V hV (T - z)
  refine ⟨z' + z, by linarith, fun τ hτ w hw v hv => ?_⟩
  have := hz' (τ, w) (Finset.mem_product.2 ⟨hτ, hw⟩) v hv
  convert this using 1
  ring


/-! ### Growing the arrays -/

lemma extend_sides {A : Set ℤ} {m : ℕ} (H : Hyp A m) {n N : ℕ} {S : Fin n → Finset ℤ}
    (hS : GoodSides A m n N S) : ∃ V : Finset ℤ, GoodSides A m (n + 1) N (Fin.cons V S) := by
  classical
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

lemma exists_goodSides {A : Set ℤ} {m : ℕ} (H : Hyp A m) (n N : ℕ) :
    ∃ S : Fin n → Finset ℤ, GoodSides A m n N S := by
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
lemma availBase {A : Set ℤ} {m : ℕ} (H : Hyp A m) : Avail A m m (fun _ => 1) {0} := by
  intro N
  obtain ⟨S, hS⟩ := exists_goodSides H m N
  refine ⟨S, hS, fun T => ?_⟩
  have h0 : ∀ τ ∈ Fintype.piFinset S, ∑ i, τ i ∈ Sums A m := by
    intro τ hτ
    refine ⟨Finset.univ.val.map τ, by simp, fun x hx => ?_, rfl⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (hS.2.1 i _ (Fintype.mem_piFinset.1 hτ i)).1
  obtain ⟨z0, -, hz0⟩ := reflect H _ _ h0 0
  obtain ⟨z, hz, hz'⟩ := reflect H _ _ hz0 (T + z0)
  refine ⟨z - z0, by linarith, fun τ hτ w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp [ent]
  ring

/-- Adding a negative side. -/
lemma availNeg {A : Set ℤ} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ}
    (hav : Avail A m n σ {0}) (hpos : m ≤ npos σ 1) :
    Avail A m (n + 1) (Fin.cons (-1) σ) {0} := by
  intro N
  have hpos' : (m - 1) * ({0} : Finset ℤ).card < npos σ 1 := by
    have := H.hm; simp; omega
  obtain ⟨S, hS, hz⟩ := step H hav hpos' N
  obtain ⟨hc, hb, hd⟩ := hS
  classical
  obtain ⟨V, hVC, hVcard⟩ :=
    (H.inf.sdiff (Finset.univ.biUnion S).finite_toSet).exists_subset_card_eq N
  have hVb : ∀ x ∈ V, Bad A m x := fun x hx => (hVC hx).1
  have hVd : ∀ j, Disjoint V (S j) := fun j => Finset.disjoint_left.2 fun x hx hxS =>
    (hVC hx).2 (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hxS⟩))
  refine ⟨Fin.cons V S, ⟨fun i => ?_, fun i => ?_, fun i j hij => ?_⟩, fun T => ?_⟩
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
  · obtain ⟨z, hzT, hz'⟩ := hz V (fun v hv => (hVb v hv).1) T
    refine ⟨z, hzT, fun τ hτ w hw => ?_⟩
    rw [Finset.mem_singleton] at hw
    subst hw
    rw [← Fin.cons_self_tail τ] at hτ ⊢
    rw [Fin.cons_mem_piFinset_cons] at hτ
    have := hz' (Fin.tail τ) hτ.2 0 (Finset.mem_singleton_self 0) (τ 0) hτ.1
    convert this using 1
    simp only [ent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, add_zero]
    ring

/-- Reflecting an array changes all its signs. -/
lemma availFlip {A : Set ℤ} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ}
    (hav : Avail A m n σ {0}) : Avail A m n (fun i => -σ i) {0} := by
  intro N
  obtain ⟨S, hS, hz⟩ := hav N
  refine ⟨S, hS, fun T => ?_⟩
  obtain ⟨z0, -, hz0⟩ := hz 0
  obtain ⟨z, hzT, hz'⟩ := reflect H (Fintype.piFinset S) (fun τ => z0 + ent σ τ 0)
    (fun τ hτ => hz0 τ hτ 0 (Finset.mem_singleton_self 0)) (T + z0)
  refine ⟨z - z0, by linarith, fun τ hτ w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp [ent]
  ring

/-- Subtracting a finite set of elements of `A` from the shift set. -/
lemma availSub {A : Set ℤ} {m : ℕ} (H : Hyp A m) {n : ℕ} {σ : Fin n → ℤ} {W : Finset ℤ}
    (hav : Avail A m n σ W) (hpos : (m - 1) * W.card < npos σ 1) (D : Finset ℤ)
    (hD : ∀ x ∈ D, x ∈ A) : Avail A m n σ (W - D) := by
  intro N
  obtain ⟨S, hS, hz⟩ := step H hav hpos N
  refine ⟨S, hS, fun T => ?_⟩
  obtain ⟨z, hzT, hz'⟩ := hz D hD T
  refine ⟨z, hzT, fun τ hτ u hu => ?_⟩
  obtain ⟨w, hw, v, hv, rfl⟩ := Finset.mem_sub.1 hu
  have := hz' τ hτ w hw v hv
  convert this using 1
  simp [ent]
  ring

/-- `Wseq D j = -(j D)` (as a set of shifts). -/
def Wseq (D : Finset ℤ) : ℕ → Finset ℤ
  | 0 => {0}
  | j + 1 => Wseq D j - D

lemma Wseq_card (D : Finset ℤ) (j : ℕ) : (Wseq D j).card ≤ D.card ^ j := by
  induction j with
  | zero => simp [Wseq]
  | succ j ih =>
    simp only [Wseq]
    refine Finset.card_sub_le.trans ?_
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ ih

lemma Wseq_sub_mul (D : Finset ℤ) {j : ℕ} {w x : ℤ} (hw : w ∈ Wseq D j) (hx : x ∈ D)
    (r : ℕ) : w - (r : ℤ) * x ∈ Wseq D (j + r) := by
  induction r with
  | zero => simpa using hw
  | succ r ih =>
    have := Finset.sub_mem_sub ih hx
    show w - ((r + 1 : ℕ) : ℤ) * x ∈ Wseq D ((j + r) + 1)
    simp only [Wseq]
    convert this using 1
    push_cast; ring


/-! ### The grid and the final repair -/

/-- The summand `r a_i + (m - r) e` of a grid point. -/
def gF (m : ℕ) {d : ℕ} (a : Fin d → ℤ) (e : ℤ) (i : Fin d) (r : ℕ) : ℤ :=
  (r : ℤ) * a i + ((m - r : ℕ) : ℤ) * e

/-- The grid point `-∑ (tᵢ aᵢ + (m - tᵢ) e)`. -/
def gval (m : ℕ) {d : ℕ} (a : Fin d → ℤ) (e : ℤ) (t : Fin d → Fin (m + 1)) : ℤ :=
  -∑ i, gF m a e i (t i)

lemma gval_update (m : ℕ) {d : ℕ} (a : Fin d → ℤ) (e : ℤ) (t : Fin d → Fin (m + 1))
    (i : Fin d) (r : Fin (m + 1)) :
    gval m a e (Function.update t i r) = gval m a e t + gF m a e i (t i) - gF m a e i r := by
  classical
  unfold gval
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  rw [Function.update_self]
  have : ∑ j ∈ Finset.univ.erase i, gF m a e j (Function.update t i r j) =
      ∑ j ∈ Finset.univ.erase i, gF m a e j (t j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [this]; ring

lemma gval_mem (m : ℕ) {d : ℕ} (a : Fin d → ℤ) (e : ℤ) (D : Finset ℤ) (ha : ∀ i, a i ∈ D)
    (he : e ∈ D) (t : Fin d → Fin (m + 1)) : gval m a e t ∈ Wseq D (m * d) := by
  classical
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
      unfold gF; ring
  have := key Finset.univ
  rwa [Finset.card_univ, Fintype.card_fin] at this

/-- **The grid contradiction.** -/
lemma grid_contra {A : Set ℤ} {m : ℕ} (H : Hyp A m) {d : ℕ} (a : Fin d → ℤ)
    (ha : Function.Injective a) (haC : ∀ i, Bad A m (a i)) (e : ℤ) (heA : e ∈ A)
    (hea : ∀ i, e ≠ a i) (hd : (m + 1) * (m - 1) < d)
    (hgrid : ∀ T : ℤ, ∃ z ≥ T, ∀ t : Fin d → Fin (m + 1), z + gval m a e t ∈ Sums A m) :
    False := by
  classical
  obtain ⟨N0, hN0⟩ := H.base
  obtain ⟨K, hK0, hK⟩ := exists_bound Finset.univ a
  obtain ⟨G, hG0, hG⟩ := exists_bound Finset.univ (gval m a e)
  obtain ⟨z, hzT, hz⟩ := hgrid (m * K + 1 + G)
  choose ρ hρ using hz
  -- at most `m - 1` marks occur in each chosen representation
  have hused : ∀ t, (Finset.univ.filter (fun i => a i ∈ ρ t)).card ≤ m - 1 := by
    intro t
    obtain ⟨hc, -, hs⟩ := hρ t
    have hsmall := card_filter_le_of_sum (K := K) hc (by
      rw [hs]
      have := (hG t (Finset.mem_univ _)).1
      have : (0 : ℤ) ≤ m * K := mul_nonneg (by positivity) hK0
      linarith)
    have hsub : (Finset.univ.filter (fun i => a i ∈ ρ t)).image a ⊆
        ((ρ t).filter (· ≤ K)).toFinset := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hx
      exact Multiset.mem_toFinset.2 (Multiset.mem_filter.2
        ⟨(Finset.mem_filter.1 hi).2, (hK i (Finset.mem_univ _)).2⟩)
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
  have hrep : ∀ j : ℕ, j ≤ m → s + j * a i ∈ Sums (A \ {a i}) (m + j) := by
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
    rw [Multiset.sum_add, hsum, Multiset.sum_replicate, nsmul_eq_mul] at this
    convert this using 1
    rw [hs, gval_update, gval_update]
    simp only [gF, Fin.val_last, hr]
    have : ((m - (m - j) : ℕ) : ℤ) = j := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hj]; ring
    rw [this, Nat.sub_self, Nat.cast_sub hj]
    push_cast; ring
  -- the final omission
  obtain ⟨n, hn, hnot⟩ := (haC i).omit (|N0| + |s| + (m + 1) * K + 1)
  have h3 := le_abs_self N0; have h6 := abs_nonneg N0; have h4 := neg_abs_le s; have h5 := le_abs_self s
  have hai := (hK i (Finset.mem_univ _)).2
  obtain ⟨r, hrc, hrA, hrs⟩ := hN0 (n - s) (by
    have : (0 : ℤ) ≤ (m + 1) * K := mul_nonneg (by positivity) hK0
    linarith)
  set j := Multiset.count (a i) r with hj
  have hjm : j ≤ m := by
    by_contra hlt
    have hj1 : j = Multiset.card r := le_antisymm (Multiset.count_le_card _ _) (by omega)
    have hrep' : r = Multiset.replicate (Multiset.card r) (a i) :=
      Multiset.eq_replicate_card.2 fun b hb => (Multiset.count_eq_card.1 (show Multiset.count (a i) r = Multiset.card r from hj1) b hb).symm
    rw [hrep', Multiset.sum_replicate, nsmul_eq_mul, hrc] at hrs
    push_cast at hrs
    have : ((m : ℤ) + 1) * a i ≤ (m + 1) * K :=
      mul_le_mul_of_nonneg_left hai (by positivity)
    linarith
  apply hnot
  have hsplit := Multiset.filter_add_not (· = a i) r
  rw [Multiset.filter_eq' r (a i)] at hsplit
  have hcard : Multiset.card (r.filter (fun x => ¬ x = a i)) = m + 1 - j := by
    have := congrArg Multiset.card hsplit
    rw [Multiset.card_add, Multiset.card_replicate, hrc] at this
    omega
  have hsum' : (r.filter (fun x => ¬ x = a i)).sum = n - s - j * a i := by
    have := congrArg Multiset.sum hsplit
    rw [Multiset.sum_add, Multiset.sum_replicate, nsmul_eq_mul, hrs] at this
    linarith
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
  ring


/-! ### Assembly of the upper bound -/

/-- Under the standing hypotheses (in particular, infinitely many bad elements) we reach a
contradiction. -/
theorem hyp_false {A : Set ℤ} {m : ℕ} (H : Hyp A m) : False := by
  classical
  set d := (m + 1) * (m - 1) + 1 with hd
  set k := m * d with hk
  -- `d + 1` distinct bad elements
  let f := H.inf.natEmbedding
  let a : Fin d → ℤ := fun i => (f i).1
  let e : ℤ := (f d).1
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
  set D : Finset ℤ := insert e (Finset.univ.image a) with hD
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
  -- many negative positions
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
  -- subtract `D` repeatedly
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
  refine grid_contra H a ha haC e heC.1 hea (by omega) fun T => ?_
  obtain ⟨z, hzT, hz'⟩ := hz (T - ent (fun i => -σ i) τ₀ 0)
  refine ⟨z + ent (fun i => -σ i) τ₀ 0, by linarith, fun t => ?_⟩
  have hmem := gval_mem m a e D (fun i => Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem a (Finset.mem_univ i))) (Finset.mem_insert_self e _) t
  have := hz' τ₀ hτ₀ _ hmem
  convert this using 1
  simp only [ent]; ring

/-- **Upper bound, finiteness form.** If `(m+1) • A` contains all sufficiently large
integers, `m ≥ 1`, then only finitely many `c ∈ A` have `(2m+1) • (A \ {c})` missing
arbitrarily large integers. -/
theorem bad_finite {A : Set ℤ} {m : ℕ} (hm : 1 ≤ m) (hA : Cof ((m + 1) • A)) :
    {c | c ∈ A ∧ ¬ Cof ((2 * m + 1) • (A \ {c}))}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  obtain ⟨N0, hN0⟩ := hA
  refine hyp_false (A := A) (m := m) ⟨hm, ⟨N0, fun n hn => ?_⟩, ?_⟩
  · rw [← nsmul_eq_sums]; exact hN0 n hn
  · convert hinf using 2
    simp [Bad, nsmul_eq_sums]

lemma nonempty_of_order_ne_top {A : Set ℤ} (h : order A ≠ ⊤) : A.Nonempty := by
  by_contra hA
  rw [Set.not_nonempty_iff_eq_empty] at hA
  subst hA
  apply h
  unfold order
  refine iInf₂_eq_top.2 fun j hj => ?_
  exfalso
  obtain ⟨N, hN⟩ := hj.2
  have := hN N le_rfl
  rw [nsmul_eq_sums] at this
  obtain ⟨s, hs, hsA, -⟩ := this
  obtain ⟨x, hx⟩ := Multiset.card_pos_iff_exists_mem.1 (by omega : 0 < Multiset.card s)
  exact hsA x hx

/-- **Upper bound for one basis.** If `G(A) ≤ h` with `h ≥ 2`, then the typical deletion order
of `A` is at most `2h - 1`. -/
theorem typicalOrder_le {A : Set ℤ} {h : ℕ} (h2 : 2 ≤ h) (hA : order A ≤ h) :
    typicalOrder A ≤ ((2 * h - 1 : ℕ) : ℕ∞) := by
  have hne : A.Nonempty := nonempty_of_order_ne_top (ne_top_of_le_ne_top (by simp) hA)
  have hc := cof_of_order_le hne hA
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  obtain ⟨M, hM⟩ := (bad_finite (by omega) hc).bddAbove
  unfold typicalOrder
  refine Filter.limsup_le_of_le (by isBoundedDefault) ?_
  rw [Filter.eventually_inf_principal]
  refine Filter.eventually_atTop.2 ⟨M + 1, fun a ha haA => ?_⟩
  have hgood : Cof ((2 * m + 1) • (A \ {a})) := by
    by_contra hbad
    have := hM ⟨haA, hbad⟩
    omega
  have := order_le_of_cof (by omega) hgood
  refine this.trans (le_of_eq ?_)
  congr 1

/-- **`S(h) ≤ 2h - 1`** for every `h ≥ 2`. -/
theorem S_le (h : ℕ) (h2 : 2 ≤ h) : S h ≤ ((2 * h - 1 : ℕ) : ℕ∞) :=
  iSup_le fun _ => iSup_le fun _ => iSup_le fun hA => typicalOrder_le h2 hA


/-! ## From a basis with infinitely many essential deletions to the lower bound -/

/-- If `A` is bounded below, `G(A) ≤ h`, and infinitely many `b ∈ A` leave
`(2h-3)(A \ {b})` missing arbitrarily large integers, then `S(h) ≥ 2h - 2`. -/
theorem le_S_of_basis {h : ℕ} (h2 : 2 ≤ h) {A : Set ℤ} (hbdd : BddBelow A) (hA : order A ≤ h)
    (hinf : {b | b ∈ A ∧ ¬ Cof ((2 * h - 3) • (A \ {b}))}.Infinite) :
    ((2 * h - 2 : ℕ) : ℕ∞) ≤ S h := by
  refine le_trans ?_ (le_iSup_of_le A (le_iSup_of_le hbdd (le_iSup_of_le hA le_rfl)))
  unfold typicalOrder
  refine Filter.le_limsup_of_frequently_le ?_ (by isBoundedDefault)
  rw [Filter.frequently_inf_principal, Filter.frequently_atTop]
  intro M
  obtain ⟨lo, hlo⟩ := hbdd
  by_contra hcon
  push Not at hcon
  apply hinf
  refine (Set.finite_Icc lo M).subset fun b hb => ⟨hlo hb.1, ?_⟩
  by_contra hbM
  have hbM' : M ≤ b := le_of_lt (not_le.1 hbM)
  refine absurd (hcon b hbM' hb.1) (not_lt.2 ?_)
  have hne : (A \ {b}).Nonempty := by
    obtain ⟨c, hc, hcb⟩ := (Set.Infinite.sdiff hinf (Set.finite_singleton b)).nonempty
    exact ⟨c, hc.1, hcb⟩
  have := le_order_of_not_cof hne hb.2
  refine le_trans (le_of_eq ?_) this
  congr 1
  omega

/-- The existence statement that the lower bound needs: a basis of order at most `h`,
bounded below, from which infinitely many single deletions leave a set whose
`(2h-3)`-fold sumset misses infinitely many integers. The written construction
(`construction.md`, `blocks.md`) provides such a set; that construction is **not**
formalized here, so this is an explicit hypothesis. -/
def LowerConstruction (h : ℕ) : Prop :=
  ∃ A : Set ℤ, BddBelow A ∧ order A ≤ h ∧
    {b | b ∈ A ∧ ¬ Cof ((2 * h - 3) • (A \ {b}))}.Infinite

/-- The two-sided bound `2h-2 ≤ S(h) ≤ 2h-1`, with the upper bound proved unconditionally
and the lower bound conditional on `LowerConstruction h`. -/
theorem bounds_of_construction (h : ℕ) (h3 : 3 ≤ h) (hc : LowerConstruction h) :
    ((2 * h - 2 : ℕ) : ℕ∞) ≤ S h ∧ S h ≤ ((2 * h - 1 : ℕ) : ℕ∞) := by
  obtain ⟨A, hbdd, hA, hinf⟩ := hc
  exact ⟨le_S_of_basis (by omega) hbdd hA hinf, S_le h (by omega)⟩

end GrekosOrderGrowth

#print axioms GrekosOrderGrowth.typicalOrder_le
#print axioms GrekosOrderGrowth.S_le
#print axioms GrekosOrderGrowth.le_S_of_basis
#print axioms GrekosOrderGrowth.bounds_of_construction
#print axioms GrekosOrderGrowth.cyclic
