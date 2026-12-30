import Mathlib.Data.Set.Card
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring

/-!
# Counting with two states

A contact is described block by block: the block either keeps its type or changes it, and the
changes alternate between `0 → 1` and `1 → 0`. The state records which change may come next. The
number of admissible descriptions is bounded by a product of two by two matrices.
-/

open Set

namespace ErdosRogersStarNumber

/-- The pattern of changes `ch` is allowed when the first change must start at type `s`, and
later changes alternate. Here `t` lists the types of the starting site. -/
def Valid : (r : ℕ) → (t : Fin r → Bool) → Bool → (Fin r → Bool) → Prop
  | 0, _, _, _ => True
  | r + 1, t, s, ch =>
    if ch 0 then t 0 = s ∧ Valid r (Fin.tail t) (!s) (Fin.tail ch)
    else Valid r (Fin.tail t) s (Fin.tail ch)

/-- The number of descriptions that start in state `s`, with `k i` choices for a block that keeps
its type and `c i` choices for one that changes it. -/
def pathCount : (r : ℕ) → (t : Fin r → Bool) → (k c : Fin r → ℕ) → Bool → ℕ
  | 0, _, _, _, _ => 1
  | r + 1, t, k, c, s =>
    k 0 * pathCount r (Fin.tail t) (Fin.tail k) (Fin.tail c) s +
      if t 0 = s then c 0 * pathCount r (Fin.tail t) (Fin.tail k) (Fin.tail c) (!s) else 0

/-- The transfer matrix of one block. State `0` allows a change from type zero to type one. -/
def transfer (t : Bool) (k c : ℕ) : Matrix (Fin 2) (Fin 2) ℕ :=
  if t then !![k, 0; c, k] else !![k, c; 0, k]

/-- `pathCount` is the product of the transfer matrices applied to the all-ones column. -/
theorem pathCount_eq (r : ℕ) (t : Fin r → Bool) (k c : Fin r → ℕ) :
    ((List.ofFn fun i => transfer (t i) (k i) (c i)).prod.mulVec ![1, 1]) =
      ![pathCount r t k c false, pathCount r t k c true] := by
  induction r with
  | zero => ext i; fin_cases i <;> simp [pathCount]
  | succ r ih =>
    rw [List.ofFn_succ, List.prod_cons, ← Matrix.mulVec_mulVec]
    have := ih (Fin.tail t) (Fin.tail k) (Fin.tail c)
    simp only [Fin.tail] at this
    rw [this]
    ext i
    cases h : t 0 <;> fin_cases i <;>
      simp [pathCount, transfer, h, Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- The sum of the two entries: `1ᵀ M₁ ⋯ M_r 1`. -/
def pathTotal (r : ℕ) (t : Fin r → Bool) (k c : Fin r → ℕ) : ℕ :=
  pathCount r t k c false + pathCount r t k c true

theorem pathTotal_eq (r : ℕ) (t : Fin r → Bool) (k c : Fin r → ℕ) :
    pathTotal r t k c =
      ![1, 1] ⬝ᵥ (List.ofFn fun i => transfer (t i) (k i) (c i)).prod.mulVec ![1, 1] := by
  rw [pathCount_eq]; simp [pathTotal]

/-- Changes alternate: consecutive changes start at different types. -/
def Alternates {r : ℕ} (t ch : Fin r → Bool) : Prop :=
  ∀ i j, i < j → ch i → ch j → (∀ k, i < k → k < j → ch k = false) → t i ≠ t j

theorem valid_of_first {r : ℕ} {t ch : Fin r → Bool} (h : Alternates t ch) {s : Bool}
    (hs : ∀ i, ch i → (∀ k, k < i → ch k = false) → t i = s) : Valid r t s ch := by
  induction r generalizing s with
  | zero => trivial
  | succ r ih =>
    have htail : Alternates (Fin.tail t) (Fin.tail ch) := by
      intro i j hij hi hj hk
      refine h i.succ j.succ (Fin.succ_lt_succ_iff.2 hij) hi hj fun k h1 h2 => ?_
      obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h1)
      exact hk k (Fin.succ_lt_succ_iff.1 h1) (Fin.succ_lt_succ_iff.1 h2)
    unfold Valid
    split_ifs with h0
    · have h1 := hs 0 h0 fun k hk => absurd hk (Fin.not_lt_zero k)
      refine ⟨h1, ih htail fun i hi hk => ?_⟩
      have h2 := h 0 i.succ (Fin.succ_pos i) h0 hi fun k h3 h4 => by
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.2 (Fin.ne_zero_of_lt h3)
        exact hk k (Fin.succ_lt_succ_iff.1 h4)
      rw [h1] at h2
      change t i.succ = !s
      exact (Bool.eq_not.2 (Ne.symm h2))
    · refine ih htail fun i hi hk => hs i.succ hi fun k h1 => ?_
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · simpa using h0
      · exact hk k (Fin.succ_lt_succ_iff.1 h1)

theorem exists_valid {r : ℕ} {t ch : Fin r → Bool} (h : Alternates t ch) :
    ∃ s, Valid r t s ch := by
  by_cases hex : ∃ i, ch i
  · obtain ⟨i, hi', hmin⟩ : ∃ i, ch i = true ∧ ∀ j, ch j = true → i ≤ j := by
      have hne : (Finset.univ.filter fun i => ch i = true).Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simpa using hi⟩
      refine ⟨_, by simpa using Finset.min'_mem _ hne, fun j hj => ?_⟩
      exact Finset.min'_le _ _ (by simpa using hj)
    refine ⟨t i, valid_of_first h fun j hj hk => ?_⟩
    have h1 : i = j := by
      rcases lt_trichotomy i j with hij | rfl | hij
      · rw [hk i hij] at hi'; simp at hi'
      · rfl
      · exact absurd (hmin j hj) hij.not_ge
    rw [h1]
  · push Not at hex
    exact ⟨false, valid_of_first h fun i hi => absurd hi (hex i)⟩

theorem valid_of_no_change {r : ℕ} {t ch : Fin r → Bool} (h : ∀ i, ch i = false) (s : Bool) :
    Valid r t s ch :=
  valid_of_first (fun i _ _ hi => by simp [h i] at hi) fun i hi => by simp [h i] at hi

/-- The descriptions that start in state `s`. -/
def paths (r : ℕ) (t : Fin r → Bool) (k c : Fin r → ℕ) (s : Bool) :
    Set (∀ i, Fin (k i) ⊕ Fin (c i)) :=
  {o | Valid r t s fun i => (o i).isRight}

theorem encard_paths_le (r : ℕ) (t : Fin r → Bool) (k c : Fin r → ℕ) (s : Bool) :
    (paths r t k c s).encard ≤ pathCount r t k c s := by
  induction r generalizing s with
  | zero => exact (encard_le_one_iff.2 fun a b _ _ => Subsingleton.elim a b)
  | succ r ih =>
    let P : Bool → Set (∀ i : Fin r, Fin (k i.succ) ⊕ Fin (c i.succ)) := fun s =>
      paths r (Fin.tail t) (Fin.tail k) (Fin.tail c) s
    let f₁ : Fin (k 0) × (∀ i : Fin r, Fin (k i.succ) ⊕ Fin (c i.succ)) →
        ∀ i, Fin (k i) ⊕ Fin (c i) := fun x => Fin.cons (Sum.inl x.1) x.2
    let f₂ : Fin (c 0) × (∀ i : Fin r, Fin (k i.succ) ⊕ Fin (c i.succ)) →
        ∀ i, Fin (k i) ⊕ Fin (c i) := fun x => Fin.cons (Sum.inr x.1) x.2
    have hsub : paths (r + 1) t k c s ⊆
        f₁ '' (univ ×ˢ P s) ∪ if t 0 = s then f₂ '' (univ ×ˢ P (!s)) else ∅ := by
      intro o ho
      simp only [paths, mem_ofPred_eq, Valid] at ho
      cases h0 : o 0 with
      | inl a =>
        simp only [h0, Sum.isRight_inl, Bool.false_eq_true, ite_false] at ho
        refine Or.inl ⟨(a, Fin.tail o), ⟨mem_univ _, ho⟩, ?_⟩
        simp only [f₁, ← h0]
        exact Fin.cons_self_tail o
      | inr a =>
        simp only [h0, Sum.isRight_inr, ite_true] at ho
        refine Or.inr ?_
        rw [ite_eq_left ho.1]
        refine ⟨(a, Fin.tail o), ⟨mem_univ _, ho.2⟩, ?_⟩
        simp only [f₂, ← h0]
        exact Fin.cons_self_tail o
    have h1 : ∀ s, (P s).encard ≤ pathCount r (Fin.tail t) (Fin.tail k) (Fin.tail c) s :=
      fun s => ih (Fin.tail t) (Fin.tail k) (Fin.tail c) s
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
    simp only [pathCount, Nat.cast_add, Nat.cast_mul]
    refine add_le_add ?_ ?_
    · refine (encard_image_le _ _).trans ?_
      rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
      gcongr
      exact h1 s
    · split_ifs with h
      · refine (encard_image_le _ _).trans ?_
        rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        push_cast
        gcongr
        exact h1 _
      · simp

variable {r : ℕ} {V : Type*}

/-- A set with at most `n` elements can be labelled injectively by `Fin n`. -/
theorem exists_label {A : Set V} {n : ℕ} (h : A.encard ≤ n) :
    ∃ e : A → Fin n, Function.Injective e := by
  have hfin : A.Finite := finite_of_encard_le_coe h
  have := hfin.fintype
  rw [← hfin.cast_ncard_eq, Nat.cast_le, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card] at h
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := A) (β := Fin n) (by simpa using h)
  exact ⟨e, e.injective⟩

/-- The common hypotheses of the two counting lemmas: every member `d` of `D` has a sign such
that unchanged blocks lie in the sets `Kp` for this sign and changed blocks lie in `Ch`, and the
changes alternate. -/
structure Described (D : Set (Fin r → V)) (t : Fin r → Bool) (ch : ∀ _ : Fin r, V → Bool)
    (Kp : Bool → Fin r → Set V) (Ch : Fin r → Set V) (sgn : (Fin r → V) → Bool) : Prop where
  alternates : ∀ d ∈ D, Alternates t fun i => ch i (d i)
  keep : ∀ d ∈ D, ∀ i, ch i (d i) = false → d i ∈ Kp (sgn d) i
  change : ∀ d ∈ D, ∀ i, ch i (d i) = true → d i ∈ Ch i

section Label

variable {t : Fin r → Bool} {ch : ∀ _ : Fin r, V → Bool} {Kp : Bool → Fin r → Set V}
  {Ch : Fin r → Set V} {k c : Fin r → ℕ}

/-- Injective labels of all choices, for both signs. -/
theorem exists_labels (hK : ∀ s i, (Kp s i).encard ≤ k i) (hC : ∀ i, (Ch i).encard ≤ c i) :
    ∃ e : Bool → (i : Fin r) → V → Option (Fin (k i) ⊕ Fin (c i)),
      (∀ s i x, ch i x = false → x ∈ Kp s i → ∃ a, e s i x = some (Sum.inl a)) ∧
      (∀ s i x, ch i x = true → x ∈ Ch i → ∃ a, e s i x = some (Sum.inr a)) ∧
      (∀ s i x y a, e s i x = some (Sum.inl a) → e s i y = some (Sum.inl a) → x = y) ∧
      (∀ s s' i x y a, e s i x = some (Sum.inr a) → e s' i y = some (Sum.inr a) → x = y) := by
  classical
  choose eK hK using fun s i => exists_label (hK s i)
  choose eC hC using fun i => exists_label (hC i)
  refine ⟨fun s i x => if ch i x = true then
      (if h : x ∈ Ch i then some (Sum.inr (eC i ⟨x, h⟩)) else none)
      else if h : x ∈ Kp s i then some (Sum.inl (eK s i ⟨x, h⟩)) else none, ?_, ?_, ?_, ?_⟩
  · intro s i x h1 h2
    exact ⟨eK s i ⟨x, h2⟩, by simp [h1, h2]⟩
  · intro s i x h1 h2
    exact ⟨eC i ⟨x, h2⟩, by simp [h1, h2]⟩
  · intro s i x y a hx hy
    beta_reduce at hx hy
    split_ifs at hx hy <;> simp at hx hy
    exact congrArg Subtype.val (hK s i (hx.trans hy.symm))
  · intro s s' i x y a hx hy
    beta_reduce at hx hy
    split_ifs at hx hy <;> simp at hx hy
    exact congrArg Subtype.val (hC i (hx.trans hy.symm))

/-- The data used by both counting lemmas: a state and a list of labels for every member. -/
theorem exists_description {D : Set (Fin r → V)} {sgn : (Fin r → V) → Bool}
    (h : Described D t ch Kp Ch sgn) (hK : ∀ s i, (Kp s i).encard ≤ k i)
    (hC : ∀ i, (Ch i).encard ≤ c i) :
    ∃ e : Bool → (i : Fin r) → V → Option (Fin (k i) ⊕ Fin (c i)),
      (∀ d ∈ D, ∃ o : ∀ i, Fin (k i) ⊕ Fin (c i), (∀ i, e (sgn d) i (d i) = some (o i)) ∧
        ∀ i, (o i).isRight = ch i (d i)) ∧
      (∀ z : Fin r → V, (∀ i, ch i (z i) = false) → ∀ s, (∀ i, z i ∈ Kp s i) →
        ∃ o : ∀ i, Fin (k i) ⊕ Fin (c i), (∀ i, e s i (z i) = some (o i)) ∧
          ∀ i, (o i).isRight = false) ∧
      (∀ s i x y a, e s i x = some a → e s i y = some a → x = y) ∧
      (∀ s s' i x y a, a.isRight = true → e s i x = some a → e s' i y = some a → x = y) := by
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_labels (ch := ch) hK hC
  refine ⟨e, fun d hd => ?_, fun z hz s hzK => ?_, ?_, ?_⟩
  · have : ∀ i, ∃ a, e (sgn d) i (d i) = some a ∧ a.isRight = ch i (d i) := by
      intro i
      cases hc : ch i (d i) with
      | false =>
        obtain ⟨a, ha⟩ := h1 (sgn d) i _ hc (h.keep d hd i hc)
        exact ⟨_, ha, rfl⟩
      | true =>
        obtain ⟨a, ha⟩ := h2 (sgn d) i _ hc (h.change d hd i hc)
        exact ⟨_, ha, rfl⟩
    choose o ho using this
    exact ⟨o, fun i => (ho i).1, fun i => (ho i).2⟩
  · choose o ho using fun i => h1 s i (z i) (hz i) (hzK i)
    exact ⟨fun i => Sum.inl (o i), ho, fun _ => rfl⟩
  · rintro s i x y (a | a) hx hy
    · exact h3 s i x y a hx hy
    · exact h4 s s i x y a hx hy
  · rintro s s' i x y (a | a) ha hx hy
    · simp at ha
    · exact h4 s s' i x y a hx hy

/-- Counting with both signs taken separately. -/
theorem encard_le_two_mul {D : Set (Fin r → V)} {sgn : (Fin r → V) → Bool}
    (h : Described D t ch Kp Ch sgn) (hK : ∀ s i, (Kp s i).encard ≤ k i)
    (hC : ∀ i, (Ch i).encard ≤ c i) : D.encard ≤ 2 * pathTotal r t k c := by
  obtain ⟨e, h1, -, h3, -⟩ := exists_description h hK hC
  rcases D.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
  · simp
  have : ∀ d, ∃ (s : Bool) (o : ∀ i, Fin (k i) ⊕ Fin (c i)), d ∈ D →
      o ∈ paths r t k c s ∧ ∀ i, e (sgn d) i (d i) = some (o i) := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨o, ho, ho'⟩ := h1 d hd
      obtain ⟨s, hs⟩ := exists_valid (h.alternates d hd)
      exact ⟨s, o, fun _ => ⟨by simpa only [paths, mem_ofPred_eq, ho'] using hs, ho⟩⟩
    · exact ⟨true, (h1 d₀ hd₀).choose, fun hh => absurd hh hd⟩
  choose st o ho using this
  have hle : D.encard ≤ ((univ : Set Bool) ×ˢ
      (Prod.mk false '' paths r t k c false ∪ Prod.mk true '' paths r t k c true)).encard := by
    refine encard_le_encard_of_injOn (f := fun d => (sgn d, st d, o d)) ?_ ?_
    · intro d hd
      refine ⟨mem_univ _, ?_⟩
      have h5 := (ho d hd).1
      change (st d, o d) ∈ _
      cases hs : st d with
      | false => exact Or.inl ⟨_, hs ▸ h5, rfl⟩
      | true => exact Or.inr ⟨_, hs ▸ h5, rfl⟩
    · intro d hd d' hd' heq
      simp only [Prod.mk.injEq] at heq
      obtain ⟨h5, -, h6⟩ := heq
      funext i
      refine h3 (sgn d) i _ _ (o d i) ((ho d hd).2 i) ?_
      rw [h5, h6]
      exact (ho d' hd').2 i
  refine hle.trans ?_
  rw [encard_prod, encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_bool, pathTotal]
  push_cast
  gcongr
  refine (encard_union_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (encard_image_le _ _).trans (encard_paths_le _ _ _ _ _)

/-- Counting when the changed blocks determine the sign. The two copies of the unchanged site
`z` are counted once, which saves one unit. -/
theorem encard_add_one_le {D : Set (Fin r → V)} {sgn : (Fin r → V) → Bool}
    (h : Described D t ch Kp Ch sgn) (hK : ∀ s i, (Kp s i).encard ≤ k i)
    (hC : ∀ i, (Ch i).encard ≤ c i)
    (hsgn : ∀ d ∈ D, ∀ d' ∈ D, (∃ i, ch i (d i) = true) → (∀ i, ch i (d i) = ch i (d' i)) →
      (∀ i, ch i (d i) = true → d i = d' i) → sgn d = sgn d')
    {z : Fin r → V} (hz : ∀ i, ch i (z i) = false) (hzK : ∀ i, z i ∈ Kp false i)
    (hzs : sgn z = true) : D.encard + 1 ≤ pathTotal r t k c := by
  classical
  obtain ⟨e, h1, h2, h3, h4⟩ := exists_description h hK hC
  obtain ⟨o₀, ho₀, ho₀'⟩ := h2 z hz false hzK
  have : ∀ d, ∃ (s : Bool) (o : ∀ i, Fin (k i) ⊕ Fin (c i)), d ∈ D →
      o ∈ paths r t k c s ∧ (∀ i, e (sgn d) i (d i) = some (o i)) ∧
        (∀ i, (o i).isRight = ch i (d i)) ∧ ((∀ i, ch i (d i) = false) → s = sgn d) := by
    intro d
    by_cases hd : d ∈ D
    · obtain ⟨o, ho, ho'⟩ := h1 d hd
      by_cases hc : ∀ i, ch i (d i) = false
      · refine ⟨sgn d, o, fun _ => ⟨?_, ho, ho', fun _ => rfl⟩⟩
        exact valid_of_no_change (fun i => (ho' i).trans (hc i)) _
      · obtain ⟨s, hs⟩ := exists_valid (h.alternates d hd)
        exact ⟨s, o, fun _ => ⟨by simpa only [paths, mem_ofPred_eq, ho'] using hs, ho, ho',
          fun hh => absurd hh hc⟩⟩
    · exact ⟨true, o₀, fun hh => absurd hh hd⟩
  choose st o ho using this
  let f : Option (Fin r → V) → Bool × (∀ i, Fin (k i) ⊕ Fin (c i)) := fun x =>
    x.elim (false, o₀) fun d => (st d, o d)
  have hnone : (none : Option (Fin r → V)) ∉ some '' D := by simp
  have hle : (insert none (some '' D)).encard ≤
      (Prod.mk false '' paths r t k c false ∪ Prod.mk true '' paths r t k c true).encard := by
    refine encard_le_encard_of_injOn (f := f) ?_ ?_
    · rintro _ (rfl | ⟨d, hd, rfl⟩)
      · exact Or.inl ⟨o₀, valid_of_no_change ho₀' _, rfl⟩
      · have h5 := (ho d hd).1
        change (st d, o d) ∈ _
        cases hs : st d with
        | false => exact Or.inl ⟨_, hs ▸ h5, rfl⟩
        | true => exact Or.inr ⟨_, hs ▸ h5, rfl⟩
    · have key : ∀ d ∈ D, f none ≠ f (some d) := by
        intro d hd heq
        simp only [f, Option.elim, Prod.mk.injEq] at heq
        obtain ⟨h5, h6⟩ := heq
        obtain ⟨-, h7, h8, h9⟩ := ho d hd
        have h10 : ∀ i, ch i (d i) = false := fun i => by rw [← h8, ← h6]; exact ho₀' i
        have h11 := h9 h10
        have h12 : d = z := by
          funext i
          refine h3 false i _ _ (o₀ i) ?_ (ho₀ i)
          rw [h6, h5, h11]
          exact h7 i
        rw [h12, hzs, ← h12, ← h5] at h11
        simp at h11
      rintro _ (rfl | ⟨d, hd, rfl⟩) _ (rfl | ⟨d', hd', rfl⟩) heq
      · rfl
      · exact absurd heq (key d' hd')
      · exact absurd heq.symm (key d hd)
      · simp only [f, Option.elim, Prod.mk.injEq] at heq
        obtain ⟨h5, h6⟩ := heq
        obtain ⟨-, h7, h8, h9⟩ := ho d hd
        obtain ⟨-, h7', h8', h9'⟩ := ho d' hd'
        have h10 : ∀ i, ch i (d i) = ch i (d' i) := fun i => by rw [← h8, ← h8', h6]
        have h11 : sgn d = sgn d' := by
          by_cases hc : ∀ i, ch i (d i) = false
          · rw [← h9 hc, h5, h9' fun i => (h10 i).symm.trans (hc i)]
          · push Not at hc
            obtain ⟨i, hi⟩ := hc
            refine hsgn d hd d' hd' ⟨i, by simpa using hi⟩ h10 fun i hi => ?_
            refine h4 (sgn d) (sgn d') i _ _ (o d i) (by rw [h8, hi]) (h7 i) ?_
            rw [h6]
            exact h7' i
        congr 1
        funext i
        refine h3 (sgn d) i _ _ (o d i) (h7 i) ?_
        rw [h11, h6]
        exact h7' i
  rw [encard_insert_of_notMem hnone, (Option.some_injective _).encard_image] at hle
  refine hle.trans ?_
  rw [pathTotal]
  push_cast
  refine (encard_union_le _ _).trans (add_le_add ?_ ?_) <;>
    exact (encard_image_le _ _).trans (encard_paths_le _ _ _ _ _)

end Label

end ErdosRogersStarNumber
