import Mathlib.NumberTheory.Bertrand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset

/-!
# Frankl–Füredi zero-or-two problem: a quadratic lower bound

Formalization of `results/frankl-furedi-zero-two/PROOF.md`.

* `frankl_furedi_zero_two_lower_bound`: for `r ≥ 2` and `n ≥ r + 1` there is an `r`-graph
  on `Fin n` with at least `C(n,r)/(800 r²)` edges in which every `(r+1)`-set spans zero or
  two edges (`frankl_furedi_zero_two_lower_bound_nat` is the same in `ℕ`).
* `frankl_furedi_even_cap_lower_bound`: for the allowed counts `0, 2, …, 2k` (`k ≥ 1`) there
  is such an `r`-graph with at least `C(n,r)/(800 r^(1+1/k))` edges.

The proof is the repository's construction (labels in `ZMod p`, two power-sum equations,
a parity bit and global bits indexed by choices inside repeated classes), the parent
argument `parent_zero_or_two` / `parent_even_le` valid for every choice of the parameters,
and the first-moment argument done as exact finite double counting over all labelings,
parameters and bit assignments.  The asymptotic constants `3/(2e)` and
`((2k+1)!/(e k))^(1/k)/4` are not formalized.
-/

namespace FranklFurediZeroTwo

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section Core

variable {α F : Type*} [DecidableEq α] [DecidableEq F]

/-- The vertices of `E` carrying label `i` (the class of `i` inside `E`). -/
def cls (ℓ : α → F) (E : Finset α) (i : F) : Finset α := E.filter (fun v => ℓ v = i)

/-- The number of vertices of `E` with label `i`. -/
def cnt (ℓ : α → F) (E : Finset α) (i : F) : ℕ := (cls ℓ E i).card

/-- The sets `T ⊆ E` that omit exactly one vertex from every occupied class of `E`.
For a set with classes of size at most two these are the sets choosing one vertex in
every doubled class and no other vertices. -/
def choices (ℓ : α → F) (E : Finset α) : Finset (Finset α) :=
  E.powerset.filter (fun T => ∀ v ∈ E, cnt ℓ T (ℓ v) + 1 = cnt ℓ E (ℓ v))

/-- The bit test: the sum of the global bits `f T` over all choices `T ⊆ E`. -/
def bit (ℓ : α → F) (f : Finset α → ZMod 2) (E : Finset α) : ZMod 2 :=
  ∑ T ∈ choices ℓ E, f T

lemma cls_erase (ℓ : α → F) (S : Finset α) (v : α) (i : F) :
    cls ℓ (S.erase v) i = (cls ℓ S i).erase v := by
  simp [cls, filter_erase]

lemma cnt_erase (ℓ : α → F) {S : Finset α} {v : α} (hv : v ∈ S) :
    cnt ℓ (S.erase v) = Function.update (cnt ℓ S) (ℓ v) (cnt ℓ S (ℓ v) - 1) := by
  funext i
  by_cases h : i = ℓ v
  · subst h
    simp only [cnt, cls_erase, Function.update_self]
    rw [card_erase_of_mem]
    simp [cls, hv]
  · rw [Function.update_of_ne h]
    simp only [cnt, cls_erase]
    rw [erase_eq_of_notMem]
    simp [cls, Ne.symm h]

lemma mem_cls {ℓ : α → F} {E : Finset α} {i : F} {v : α} :
    v ∈ cls ℓ E i ↔ v ∈ E ∧ ℓ v = i := by simp [cls]

lemma cls_mono (ℓ : α → F) {T S : Finset α} (h : T ⊆ S) (i : F) : cls ℓ T i ⊆ cls ℓ S i :=
  fun _ hv => mem_cls.2 ⟨h (mem_cls.1 hv).1, (mem_cls.1 hv).2⟩

lemma cnt_pos (ℓ : α → F) {S : Finset α} {v : α} (hv : v ∈ S) : 0 < cnt ℓ S (ℓ v) :=
  card_pos.2 ⟨v, mem_cls.2 ⟨hv, rfl⟩⟩

lemma cnt_eq_zero_iff (ℓ : α → F) (T : Finset α) (i : F) :
    cnt ℓ T i = 0 ↔ ∀ v ∈ T, ℓ v ≠ i := by
  simp [cnt, cls, filter_eq_empty_iff]

lemma eq_of_cnt_one (ℓ : α → F) {S : Finset α} {v w : α} (hv : v ∈ S) (hw : w ∈ S)
    (h1 : cnt ℓ S (ℓ v) = 1) (hl : ℓ w = ℓ v) : w = v :=
  card_le_one.1 h1.le w (mem_cls.2 ⟨hw, hl⟩) v (mem_cls.2 ⟨hv, rfl⟩)

lemma mem_choices {ℓ : α → F} {E T : Finset α} :
    T ∈ choices ℓ E ↔ T ⊆ E ∧ ∀ v ∈ E, cnt ℓ T (ℓ v) + 1 = cnt ℓ E (ℓ v) := by
  simp [choices]

/-- Deleting a singleton does not change the choices. -/
lemma choices_erase_single (ℓ : α → F) {S : Finset α} {v : α} (hv : v ∈ S)
    (h1 : cnt ℓ S (ℓ v) = 1) : choices ℓ (S.erase v) = choices ℓ S := by
  have hne : ∀ w ∈ S, w ≠ v → ℓ w ≠ ℓ v := fun w hw hwv hl =>
    hwv (eq_of_cnt_one ℓ hv hw h1 hl)
  ext T
  rw [mem_choices, mem_choices, subset_erase, cnt_erase ℓ hv]
  constructor
  · rintro ⟨⟨hTS, hvT⟩, h⟩
    refine ⟨hTS, fun w hw => ?_⟩
    by_cases hwv : w = v
    · subst hwv
      rw [h1, Nat.add_eq_right, cnt_eq_zero_iff]
      intro u hu hl
      exact hvT (eq_of_cnt_one ℓ hw (hTS hu) h1 hl ▸ hu)
    · have := h w (mem_erase.2 ⟨hwv, hw⟩)
      rwa [Function.update_of_ne (hne w hw hwv)] at this
  · rintro ⟨hTS, h⟩
    have hvT : v ∉ T := by
      intro hvT
      have := h v hv
      rw [h1] at this
      have := cnt_pos ℓ hvT
      omega
    refine ⟨⟨hTS, hvT⟩, fun w hw => ?_⟩
    obtain ⟨hwv, hw⟩ := mem_erase.1 hw
    rw [Function.update_of_ne (hne w hw hwv)]
    exact h w hw

lemma choices_erase_double_sub (ℓ : α → F) {S : Finset α} {u w : α} (hu : u ∈ S) (hw : w ∈ S)
    (huw : u ≠ w) (hl : ℓ u = ℓ w) (h2 : cnt ℓ S (ℓ u) = 2) :
    choices ℓ (S.erase u) ⊆ choices ℓ (S.erase w) := by
  intro T hT
  rw [mem_choices, subset_erase, cnt_erase ℓ hu] at hT
  rw [mem_choices, subset_erase, cnt_erase ℓ hw, ← hl]
  obtain ⟨⟨hTS, huT⟩, h⟩ := hT
  have hw' := h w (mem_erase.2 ⟨huw.symm, hw⟩)
  rw [← hl, Function.update_self, h2] at hw'
  have hwT : w ∉ T := by
    intro hwT
    have := cnt_pos ℓ hwT
    rw [← hl] at this
    omega
  refine ⟨⟨hTS, hwT⟩, fun x hx => ?_⟩
  obtain ⟨hxw, hx⟩ := mem_erase.1 hx
  by_cases hxu : x = u
  · subst hxu
    rw [Function.update_self, h2]
    omega
  · exact h x (mem_erase.2 ⟨hxu, hx⟩)

lemma choices_erase_double (ℓ : α → F) {S : Finset α} {u w : α} (hu : u ∈ S) (hw : w ∈ S)
    (huw : u ≠ w) (hl : ℓ u = ℓ w) (h2 : cnt ℓ S (ℓ u) = 2) :
    choices ℓ (S.erase u) = choices ℓ (S.erase w) :=
  Subset.antisymm (choices_erase_double_sub ℓ hu hw huw hl h2)
    (choices_erase_double_sub ℓ hw hu huw.symm hl.symm (hl ▸ h2))

lemma zmod2_two_nsmul (x : ZMod 2) : (2 : ℕ) • x = 0 := by
  revert x; decide

lemma zmod2_sum_eq_card {ι : Type*} (s : Finset ι) (g : ι → ZMod 2) :
    ∑ i ∈ s, g i = ((s.filter (fun i => g i = 1)).card : ZMod 2) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  generalize g i = y
  revert y; decide

/-- In a class of exactly three vertices, the three bit tests sum to zero modulo two. -/
lemma bit_sum_triple (ℓ : α → F) (f : Finset α → ZMod 2) {S : Finset α} {i : F}
    (h3 : cnt ℓ S i = 3) : ∑ v ∈ cls ℓ S i, bit ℓ f (S.erase v) = 0 := by
  set X := S.powerset.filter
    (fun T => cnt ℓ T i = 1 ∧ ∀ w ∈ S, ℓ w ≠ i → cnt ℓ T (ℓ w) + 1 = cnt ℓ S (ℓ w)) with hX
  have key : ∀ v ∈ cls ℓ S i, choices ℓ (S.erase v) = X.filter (fun T => v ∉ T) := by
    intro v hv
    obtain ⟨hvS, hvi⟩ := mem_cls.1 hv
    ext T
    rw [mem_choices, subset_erase, cnt_erase ℓ hvS, hvi]
    simp only [hX, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hTS, hvT⟩, h⟩
      have : ∃ x ∈ cls ℓ S i, x ≠ v := by
        by_contra hc
        simp only [not_exists, not_and, ne_eq, not_not] at hc
        have : cls ℓ S i ⊆ {v} := fun x hx => mem_singleton.2 (hc x hx)
        have := card_le_card this
        simp [cnt] at h3
        rw [card_singleton] at this
        omega
      obtain ⟨x, hx, hxv⟩ := this
      obtain ⟨hxS, hxi⟩ := mem_cls.1 hx
      have hx' := h x (mem_erase.2 ⟨hxv, hxS⟩)
      rw [hxi, Function.update_self, h3] at hx'
      refine ⟨⟨hTS, by omega, fun w hw hwi => ?_⟩, hvT⟩
      have hwv : w ≠ v := fun h => hwi (h ▸ hvi)
      have := h w (mem_erase.2 ⟨hwv, hw⟩)
      rwa [Function.update_of_ne hwi] at this
    · rintro ⟨⟨hTS, hTi, h⟩, hvT⟩
      refine ⟨⟨hTS, hvT⟩, fun x hx => ?_⟩
      obtain ⟨_, hx⟩ := mem_erase.1 hx
      by_cases hxi : ℓ x = i
      · rw [hxi, Function.update_self, h3, hTi]
      · rw [Function.update_of_ne hxi]
        exact h x hx hxi
  have hcard : ∀ T ∈ X, ((cls ℓ S i).filter (fun v => v ∉ T)).card = 2 := by
    intro T hT
    simp only [hX, mem_filter, mem_powerset] at hT
    have h1 := card_filter_add_card_filter_not (s := cls ℓ S i) (fun v => v ∈ T)
    have h2 : (cls ℓ S i).filter (fun v => v ∈ T) = cls ℓ T i := by
      ext v
      simp only [mem_filter, mem_cls]
      constructor
      · rintro ⟨⟨_, h⟩, hT⟩; exact ⟨hT, h⟩
      · rintro ⟨hT', h⟩; exact ⟨⟨hT.1 hT', h⟩, hT'⟩
    rw [h2] at h1
    simp only [cnt] at h3 hT
    omega
  calc ∑ v ∈ cls ℓ S i, bit ℓ f (S.erase v)
      = ∑ v ∈ cls ℓ S i, ∑ T ∈ X, if v ∉ T then f T else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [bit, key v hv, sum_filter]
    _ = ∑ T ∈ X, ∑ v ∈ cls ℓ S i, if v ∉ T then f T else 0 := sum_comm
    _ = ∑ T ∈ X, ((cls ℓ S i).filter (fun v => v ∉ T)).card • f T := by
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter, sum_const]
    _ = 0 := by
        refine sum_eq_zero fun T hT => ?_
        rw [hcard T hT, zmod2_two_nsmul]

end Core

section Labels

variable {F : Type*} [DecidableEq F] [Fintype F] [Field F]

/-- Occupied labels of a class-count function. -/
def occ (c : F → ℕ) : Finset F := univ.filter (fun i => c i ≠ 0)

/-- Doubled labels of a class-count function. -/
def dbl (c : F → ℕ) : Finset F := univ.filter (fun i => c i = 2)

/-- Tests 1 and 2 of the construction together with the occupancy condition, as a
property of the class counts `c i` of a candidate set: every class has at most two
vertices, the number of occupied labels has parity `ε` (for an `r`-set this is the
parity test on the number of doubled labels), and some singleton label `x` satisfies
the two power-sum equations. -/
def Q (ε : ℕ) (a b : F) (c : F → ℕ) : Prop :=
  (∀ i, c i ≤ 2) ∧ (occ c).card % 2 = ε ∧
    ∃ x, c x = 1 ∧ (∑ i ∈ occ c, i) - x = a ∧
      (∑ i ∈ occ c, i ^ 2) - x ^ 2 + ∑ i ∈ dbl c, i = b

instance (ε : ℕ) (a b : F) (c : F → ℕ) : Decidable (Q ε a b c) := by
  unfold Q; infer_instance

lemma occ_update_one {c : F → ℕ} {j : F} (h : c j = 1) :
    occ (Function.update c j 0) = (occ c).erase j := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [occ]
  · simp [occ, Function.update_of_ne hij, hij]

lemma dbl_update_one {c : F → ℕ} {j : F} (h : c j = 1) :
    dbl (Function.update c j 0) = dbl c := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [dbl, h]
  · simp [dbl, Function.update_of_ne hij]

lemma occ_update_two {c : F → ℕ} {j : F} (h : c j = 2) :
    occ (Function.update c j 1) = occ c := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [occ, h]
  · simp [occ, Function.update_of_ne hij]

lemma dbl_update_two {c : F → ℕ} {j : F} (h : c j = 2) :
    dbl (Function.update c j 1) = (dbl c).erase j := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [dbl]
  · simp [dbl, Function.update_of_ne hij, hij]

lemma mem_occ {c : F → ℕ} {j : F} : j ∈ occ c ↔ c j ≠ 0 := by simp [occ]

lemma mem_dbl {c : F → ℕ} {j : F} : j ∈ dbl c ↔ c j = 2 := by simp [dbl]

/-- A singleton deletion and a deletion from a double cannot both pass (parity). -/
lemma Q_single_double {ε : ℕ} {a b : F} {c : F → ℕ} {j₁ j₂ : F} (h1 : c j₁ = 1)
    (hQ1 : Q ε a b (Function.update c j₁ 0)) (h2 : c j₂ = 2)
    (hQ2 : Q ε a b (Function.update c j₂ 1)) : False := by
  obtain ⟨-, hp1, -⟩ := hQ1
  obtain ⟨-, hp2, -⟩ := hQ2
  rw [occ_update_one h1, card_erase_of_mem (mem_occ.2 (by omega))] at hp1
  rw [occ_update_two h2] at hp2
  have : 0 < (occ c).card := card_pos.2 ⟨j₁, mem_occ.2 (by omega)⟩
  omega

/-- At most one doubled label can lose a vertex successfully. -/
lemma Q_double_unique {ε : ℕ} {a b : F} {c : F → ℕ} {j₁ j₂ : F} (h1 : c j₁ = 2)
    (hQ1 : Q ε a b (Function.update c j₁ 1)) (h2 : c j₂ = 2)
    (hQ2 : Q ε a b (Function.update c j₂ 1)) : j₁ = j₂ := by
  obtain ⟨-, -, x₁, -, ha1, hb1⟩ := hQ1
  obtain ⟨-, -, x₂, -, ha2, hb2⟩ := hQ2
  rw [occ_update_two h1] at ha1 hb1
  rw [occ_update_two h2] at ha2 hb2
  rw [dbl_update_two h1, sum_erase_eq_sub (mem_dbl.2 h1)] at hb1
  rw [dbl_update_two h2, sum_erase_eq_sub (mem_dbl.2 h2)] at hb2
  have hx : x₁ = x₂ := by linear_combination ha2 - ha1
  subst hx
  linear_combination hb2 - hb1

/-- Singleton deletions pass in pairs: if one passes, exactly one partner passes too. -/
lemma Q_single_pair (h2F : (2 : F) ≠ 0) {ε : ℕ} {a b : F} {c : F → ℕ} {j : F} (h1 : c j = 1)
    (hQ : Q ε a b (Function.update c j 0)) :
    ∃ x, x ≠ j ∧ c x = 1 ∧ Q ε a b (Function.update c x 0) ∧
      ∀ y, c y = 1 → Q ε a b (Function.update c y 0) → y = j ∨ y = x := by
  obtain ⟨hle, hp, x, hx, ha, hb⟩ := hQ
  have hxj : x ≠ j := by
    rintro rfl; simp at hx
  rw [Function.update_of_ne hxj] at hx
  rw [occ_update_one h1, sum_erase_eq_sub (mem_occ.2 (by omega))] at ha hb
  rw [dbl_update_one h1] at hb
  rw [occ_update_one h1] at hp
  have hle' : ∀ i, c i ≤ 2 := by
    intro i
    by_cases hij : i = j
    · subst hij; omega
    · have := hle i; rwa [Function.update_of_ne hij] at this
  refine ⟨x, hxj, hx, ⟨fun i => ?_, ?_, j, ?_, ?_, ?_⟩, ?_⟩
  · by_cases hix : i = x
    · subst hix; simp
    · rw [Function.update_of_ne hix]; exact hle' i
  · rw [occ_update_one hx, card_erase_of_mem (mem_occ.2 (by omega))]
    rwa [card_erase_of_mem (mem_occ.2 (by omega))] at hp
  · rw [Function.update_of_ne hxj.symm, h1]
  · rw [occ_update_one hx, sum_erase_eq_sub (mem_occ.2 (by omega))]
    linear_combination ha
  · rw [occ_update_one hx, sum_erase_eq_sub (mem_occ.2 (by omega)), dbl_update_one hx]
    linear_combination hb
  · intro y hy hQy
    obtain ⟨-, -, z, hz, ha', hb'⟩ := hQy
    have hzy : z ≠ y := by
      rintro rfl; simp at hz
    rw [occ_update_one hy, sum_erase_eq_sub (mem_occ.2 (by omega))] at ha' hb'
    rw [dbl_update_one hy] at hb'
    have hz' : z = j + x - y := by linear_combination ha - ha'
    subst hz'
    have : (2 : F) * ((y - j) * (y - x)) = 0 := by linear_combination hb - hb'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2F
    · rcases mul_eq_zero.1 h with h | h
      · left; linear_combination h
      · right; linear_combination h

end Labels

section Parent

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype F] [Field F]

/-- The construction: an `r`-set `E` is an edge if its class counts pass `Q` and the
bit test over its choices equals one. -/
def IsEdge (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) (E : Finset α) : Prop :=
  Q ε a b (cnt ℓ E) ∧ bit ℓ f E = 1

instance (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) (E : Finset α) :
    Decidable (IsEdge ℓ ε a b f E) := by
  unfold IsEdge; infer_instance

lemma card_filter_pair {β : Type*} [DecidableEq β] {u w : β} (huw : u ≠ w) (p : β → Prop)
    [DecidablePred p] (hp : p u ↔ p w) :
    (({u, w} : Finset β).filter p).card = 0 ∨ (({u, w} : Finset β).filter p).card = 2 := by
  by_cases hu : p u
  · right
    rw [filter_true_of_mem]
    · exact card_pair huw
    · intro x hx
      rcases mem_insert.1 hx with rfl | hx
      · exact hu
      · rw [mem_singleton.1 hx]; exact hp.1 hu
  · left
    rw [card_eq_zero, filter_eq_empty_iff]
    intro x hx
    rcases mem_insert.1 hx with rfl | hx
    · exact hu
    · rw [mem_singleton.1 hx]; exact fun h => hu (hp.2 h)

/-- **Every parent works.** For every labeling, every choice of `ε, a, b` and every
choice of the bits, every finite set `S` has either zero or two vertices whose deletion
gives an edge. -/
theorem parent_zero_or_two (h2F : (2 : F) ≠ 0) (ℓ : α → F) (ε : ℕ) (a b : F)
    (f : Finset α → ZMod 2) (S : Finset α) :
    (S.filter (fun v => IsEdge ℓ ε a b f (S.erase v))).card = 0 ∨
      (S.filter (fun v => IsEdge ℓ ε a b f (S.erase v))).card = 2 := by
  classical
  set c := cnt ℓ S with hc
  let A : F → Prop := fun j => Q ε a b (Function.update c j (c j - 1))
  have hfilt : S.filter (fun v => IsEdge ℓ ε a b f (S.erase v)) =
      S.filter (fun v => A (ℓ v) ∧ bit ℓ f (S.erase v) = 1) := by
    refine filter_congr fun v hv => ?_
    simp only [IsEdge, A, cnt_erase ℓ hv, hc]
  rw [hfilt]
  set P := S.filter (fun v => A (ℓ v) ∧ bit ℓ f (S.erase v) = 1) with hP
  -- If `A j` holds for an occupied label `j`, all other classes have at most two vertices.
  have hA0 : ∀ j, A j → ∀ i, i ≠ j → c i ≤ 2 := by
    intro j hj i hij
    have := hj.1 i
    rwa [Function.update_of_ne hij] at this
  have hA0' : ∀ j, A j → c j ≤ 3 := by
    intro j hj
    have := hj.1 j
    rw [Function.update_self] at this
    omega
  by_cases htriple : ∃ i, 3 ≤ c i
  · obtain ⟨i, hi⟩ := htriple
    by_cases hPe : P = ∅
    · left; rw [hPe, card_empty]
    obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.2 hPe
    rw [hP, mem_filter] at hv₀
    have hlab : ∀ v ∈ P, ℓ v = i := by
      intro v hv
      rw [hP, mem_filter] at hv
      by_contra h
      have := hA0 (ℓ v) hv.2.1 i (Ne.symm h)
      omega
    have hv₀i := hlab v₀ (by rw [hP, mem_filter]; exact hv₀)
    have hAi : A i := hv₀i ▸ hv₀.2.1
    have hci : c i = 3 := le_antisymm (hA0' i hAi) hi
    have hPeq : P = (cls ℓ S i).filter (fun v => bit ℓ f (S.erase v) = 1) := by
      ext v
      constructor
      · intro hv
        have hvi := hlab v hv
        rw [hP, mem_filter] at hv
        exact mem_filter.2 ⟨mem_cls.2 ⟨hv.1, hvi⟩, hv.2.2⟩
      · intro hv
        obtain ⟨hv, hb⟩ := mem_filter.1 hv
        obtain ⟨hvS, hvi⟩ := mem_cls.1 hv
        rw [hP, mem_filter]
        exact ⟨hvS, hvi ▸ hAi, hb⟩
    have hsum := bit_sum_triple ℓ f (S := S) (i := i) hci
    rw [zmod2_sum_eq_card, ← hPeq] at hsum
    have hle : P.card ≤ 3 := by
      rw [hPeq]
      exact (card_filter_le _ _).trans (le_of_eq hci)
    have h2 : 2 ∣ P.card := Fin.natCast_eq_zero.mp hsum
    omega
  simp only [not_exists, not_le] at htriple
  have hc2 : ∀ i, c i ≤ 2 := fun i => Nat.lt_succ_iff.1 (htriple i)
  have hc12 : ∀ v ∈ S, c (ℓ v) = 1 ∨ c (ℓ v) = 2 := by
    intro v hv
    have : 0 < c (ℓ v) := cnt_pos ℓ hv
    have := hc2 (ℓ v)
    omega
  by_cases hdouble : ∃ v₀ ∈ S, c (ℓ v₀) = 2 ∧ A (ℓ v₀)
  · obtain ⟨v₀, hv₀S, hv₀2, hAv₀⟩ := hdouble
    set j := ℓ v₀ with hj
    have hAj : A j ↔ Q ε a b (Function.update c j 1) := by
      simp only [A, hv₀2]
    have hPeq : P = (cls ℓ S j).filter (fun v => bit ℓ f (S.erase v) = 1) := by
      ext v
      constructor
      · intro hv
        rw [hP, mem_filter] at hv
        obtain ⟨hvS, hAv, hb⟩ := hv
        have hvj : ℓ v = j := by
          rcases hc12 v hvS with h1 | h2
          · exfalso
            refine Q_single_double h1 ?_ hv₀2 (hAj.1 hAv₀)
            have := hAv; simp only [A, h1] at this; exact this
          · refine Q_double_unique h2 ?_ hv₀2 (hAj.1 hAv₀)
            have := hAv; simp only [A, h2] at this; exact this
        exact mem_filter.2 ⟨mem_cls.2 ⟨hvS, hvj⟩, hb⟩
      · intro hv
        obtain ⟨hv, hb⟩ := mem_filter.1 hv
        obtain ⟨hvS, hvj⟩ := mem_cls.1 hv
        rw [hP, mem_filter]
        exact ⟨hvS, hvj ▸ hAv₀, hb⟩
    obtain ⟨u, w, huw, huw'⟩ := card_eq_two.1 (show (cls ℓ S j).card = 2 from hv₀2)
    have hu : u ∈ cls ℓ S j := huw' ▸ mem_insert_self _ _
    have hw : w ∈ cls ℓ S j := huw' ▸ mem_insert_of_mem (mem_singleton_self _)
    obtain ⟨huS, huj⟩ := mem_cls.1 hu
    obtain ⟨hwS, hwj⟩ := mem_cls.1 hw
    have hch : choices ℓ (S.erase u) = choices ℓ (S.erase w) :=
      choices_erase_double ℓ huS hwS huw (huj.trans hwj.symm) (by rw [huj]; exact hv₀2)
    rw [hPeq, huw']
    exact card_filter_pair huw _ (by simp only [bit, hch])
  · simp only [not_exists, not_and] at hdouble
    by_cases hPe : P = ∅
    · left; rw [hPe, card_empty]
    right
    obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.2 hPe
    have hsingle : ∀ v ∈ P, c (ℓ v) = 1 ∧ Q ε a b (Function.update c (ℓ v) 0) := by
      intro v hv
      rw [hP, mem_filter] at hv
      rcases hc12 v hv.1 with h1 | h2
      · refine ⟨h1, ?_⟩
        have := hv.2.1; simp only [A, h1] at this; exact this
      · exact absurd hv.2.1 (hdouble v hv.1 h2)
    obtain ⟨h1₀, hQ₀⟩ := hsingle v₀ hv₀
    have hv₀' := hv₀
    rw [hP, mem_filter] at hv₀'
    obtain ⟨x, hxj, hx1, hQx, huniq⟩ := Q_single_pair h2F h1₀ hQ₀
    obtain ⟨vx, hvx⟩ := card_pos.1 (show 0 < (cls ℓ S x).card by
      simp only [hc, cnt] at hx1; omega)
    obtain ⟨hvxS, hvxl⟩ := mem_cls.1 hvx
    have hvxP : vx ∈ P := by
      rw [hP, mem_filter]
      refine ⟨hvxS, ?_, ?_⟩
      · show Q ε a b (Function.update c (ℓ vx) (c (ℓ vx) - 1))
        rw [hvxl, hx1]; exact hQx
      · have e1 := choices_erase_single ℓ hvxS (by rw [hvxl]; exact hx1)
        have e2 := choices_erase_single ℓ hv₀'.1 h1₀
        have := hv₀'.2.2
        simp only [bit] at this ⊢
        rw [e1]; rw [e2] at this; exact this
    have hne : v₀ ≠ vx := by
      intro h; apply hxj; rw [← hvxl, h]
    have hPeq : P = {v₀, vx} := by
      ext v
      constructor
      · intro hv
        obtain ⟨h1, hQ⟩ := hsingle v hv
        have hvS : v ∈ S := (mem_filter.1 (hP ▸ hv)).1
        rcases huniq (ℓ v) h1 hQ with h | h
        · rw [eq_of_cnt_one ℓ hv₀'.1 hvS h1₀ h]; exact mem_insert_self _ _
        · rw [eq_of_cnt_one ℓ hvxS hvS (by rw [hvxl]; exact hx1) (h.trans hvxl.symm)]
          exact mem_insert_of_mem (mem_singleton_self _)
      · intro hv
        rcases mem_insert.1 hv with rfl | hv
        · exact hv₀
        · rw [mem_singleton.1 hv]; exact hvxP
    rw [hPeq, card_pair hne]

end Parent

section Bits

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype α]

/-- Every set has a choice: delete the least vertex of each class. -/
lemma choices_nonempty [LinearOrder α] (ℓ : α → F) (E : Finset α) : (choices ℓ E).Nonempty := by
  refine ⟨E.filter (fun v => ∃ w ∈ E, ℓ w = ℓ v ∧ w < v), mem_choices.2 ⟨filter_subset _ _, ?_⟩⟩
  intro v hv
  have hne : (cls ℓ E (ℓ v)).Nonempty := ⟨v, mem_cls.2 ⟨hv, rfl⟩⟩
  set m := (cls ℓ E (ℓ v)).min' hne with hm
  have hmem : m ∈ cls ℓ E (ℓ v) := min'_mem _ _
  have heq : cls ℓ (E.filter (fun v => ∃ w ∈ E, ℓ w = ℓ v ∧ w < v)) (ℓ v) =
      (cls ℓ E (ℓ v)).erase m := by
    ext x
    simp only [mem_cls, mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨hxE, w, hwE, hwl, hwx⟩, hxl⟩
      refine ⟨?_, hxE, hxl⟩
      rintro rfl
      have := min'_le (cls ℓ E (ℓ v)) w (mem_cls.2 ⟨hwE, hwl.trans hxl⟩)
      rw [← hm] at this
      exact absurd hwx (not_lt.2 this)
    · rintro ⟨hxm, hxE, hxl⟩
      refine ⟨⟨hxE, m, (mem_cls.1 hmem).1, (mem_cls.1 hmem).2.trans hxl.symm, ?_⟩, hxl⟩
      exact lt_of_le_of_ne (min'_le _ x (mem_cls.2 ⟨hxE, hxl⟩)) (Ne.symm hxm)
  simp only [cnt]
  rw [heq, card_erase_of_mem hmem]
  have := card_pos.2 hne
  omega

/-- Exactly half of all bit assignments pass the bit test of a given set. -/
lemma two_mul_card_bit_one [LinearOrder α] (ℓ : α → F) (E : Finset α) :
    2 * ((univ : Finset (Finset α → ZMod 2)).filter (fun f => bit ℓ f E = 1)).card =
      Fintype.card (Finset α → ZMod 2) := by
  obtain ⟨T₀, hT₀⟩ := choices_nonempty ℓ E
  let φ : (Finset α → ZMod 2) → (Finset α → ZMod 2) := fun f => Function.update f T₀ (f T₀ + 1)
  have hφ : ∀ f, bit ℓ (φ f) E = bit ℓ f E + 1 := by
    intro f
    simp only [bit, φ]
    rw [sum_update_of_mem hT₀, ← add_sum_erase _ _ hT₀, sdiff_singleton_eq_erase]
    ring
  have hφφ : ∀ f, φ (φ f) = f := by
    intro f
    funext T
    by_cases hT : T = T₀
    · subst hT
      simp only [φ, Function.update_self]
      generalize f T = y
      revert y; decide
    · simp [φ, Function.update_of_ne hT]
  have h01 : ((univ : Finset (Finset α → ZMod 2)).filter (fun f => bit ℓ f E = 1)).card =
      ((univ : Finset (Finset α → ZMod 2)).filter (fun f => ¬ bit ℓ f E = 1)).card := by
    refine card_nbij' φ φ ?_ ?_ ?_ ?_
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      rw [hφ, hf]; decide
    · intro f hf
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      rw [hφ]
      generalize bit ℓ f E = y at hf
      revert y; decide
    · intro f _; exact hφφ f
    · intro f _; exact hφφ f
  have := card_filter_add_card_filter_not (s := (univ : Finset (Finset α → ZMod 2)))
    (fun f => bit ℓ f E = 1)
  rw [card_univ] at this
  omega

/-- Some choice of the bits keeps at least half of any family of sets. -/
lemma exists_bits [LinearOrder α] (ℓ : α → F) (K : Finset (Finset α)) :
    ∃ f : Finset α → ZMod 2, K.card ≤ 2 * (K.filter (fun E => bit ℓ f E = 1)).card := by
  have hsum : ∑ f : Finset α → ZMod 2, K.card ≤
      ∑ f : Finset α → ZMod 2, 2 * (K.filter (fun E => bit ℓ f E = 1)).card := by
    apply le_of_eq
    rw [sum_const, card_univ, smul_eq_mul, ← mul_sum]
    simp only [card_filter]
    rw [sum_comm, mul_sum]
    simp only [← card_filter]
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun E _ => ?_
    exact (two_mul_card_bit_one ℓ E).symm
  obtain ⟨f, -, hf⟩ := exists_le_of_sum_le univ_nonempty hsum
  exact ⟨f, hf⟩

end Bits

section Labelings

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype α] [Fintype F] [Field F]

/-- Number of singleton vertices of `E`. -/
def numSingle (ℓ : α → F) (E : Finset α) : ℕ := (E.filter (fun v => cnt ℓ E (ℓ v) = 1)).card

/-- Ordered pairs of distinct vertices of `E` with equal labels. -/
def numPairs (ℓ : α → F) (E : Finset α) : ℕ := (E.offDiag.filter (fun x => ℓ x.1 = ℓ x.2)).card

/-- Monochromatic triples in `E`. -/
def numMono (ℓ : α → F) (E : Finset α) : ℕ :=
  ((E.powersetCard 3).filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ℓ x = ℓ y)).card

/-- The parameter pairs `(a,b)` for which `E` passes tests 1–2 with matching parity. -/
def goodAB (ℓ : α → F) (E : Finset α) : Finset (F × F) :=
  (univ : Finset (F × F)).filter
    (fun ab => Q ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E))

lemma numSingle_le_goodAB (ℓ : α → F) (E : Finset α) (hG : ∀ i, cnt ℓ E i ≤ 2) :
    numSingle ℓ E ≤ (goodAB ℓ E).card := by
  set c := cnt ℓ E
  let g : α → F × F := fun v =>
    ((∑ i ∈ occ c, i) - ℓ v, (∑ i ∈ occ c, i ^ 2) - ℓ v ^ 2 + ∑ i ∈ dbl c, i)
  refine card_le_card_of_injOn g ?_ ?_
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq] at hv
    simp only [goodAB, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hG, rfl, ℓ v, hv.2, rfl, rfl⟩
  · intro v hv w hw hvw
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    have h1 : ℓ v = ℓ w := by
      have := congrArg Prod.fst hvw
      simp only [g] at this
      linear_combination -this
    exact (eq_of_cnt_one ℓ hw.1 hv.1 hw.2 h1)

lemma pointwise_bound (ℓ : α → F) (E : Finset α) :
    (E.card : ℤ) - numPairs ℓ E - E.card * numMono ℓ E ≤
      if (∀ i, cnt ℓ E i ≤ 2) then (numSingle ℓ E : ℤ) else 0 := by
  have hns : E.card ≤ numSingle ℓ E + numPairs ℓ E := by
    have h := card_filter_add_card_filter_not (s := E) (fun v => cnt ℓ E (ℓ v) = 1)
    have h2 : (E.filter (fun v => ¬ cnt ℓ E (ℓ v) = 1)).card ≤ numPairs ℓ E := by
      refine card_le_card_of_surjOn Prod.fst ?_
      intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      have h1 : 1 < (cls ℓ E (ℓ v)).card := by
        have := cnt_pos ℓ hv.1; simp only [cnt] at this hv; omega
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne h1 v
      refine ⟨(v, w), ?_, rfl⟩
      simp only [numPairs, coe_filter, mem_offDiag, Set.mem_ofPred_eq]
      exact ⟨⟨hv.1, (mem_cls.1 hw).1, hwv.symm⟩, (mem_cls.1 hw).2.symm⟩
    simp only [numSingle]
    omega
  have hU : numSingle ℓ E ≤ E.card := card_filter_le _ _
  split_ifs with hG
  · have : (0 : ℤ) ≤ E.card * numMono ℓ E := by positivity
    omega
  · have hm : 1 ≤ numMono ℓ E := by
      simp only [not_forall, not_le] at hG
      obtain ⟨i, hi⟩ := hG
      obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (s := cls ℓ E i) (n := 3) (by
        simp only [cnt] at hi; omega)
      refine card_pos.2 ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx => (mem_cls.1 (hT hx)).1,
        hT3⟩, fun x hx y hy => ?_⟩⟩
      rw [(mem_cls.1 (hT hx)).2, (mem_cls.1 (hT hy)).2]
    have : (E.card : ℤ) ≤ E.card * numMono ℓ E := by
      have : (E.card : ℤ) * 1 ≤ E.card * numMono ℓ E :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
      linarith
    omega

lemma card_mul_pair_le {v w : α} (hvw : v ≠ w) :
    ((univ : Finset (α → F)).filter (fun ℓ => ℓ v = ℓ w)).card * Fintype.card F ≤
      Fintype.card (α → F) := by
  rw [← card_univ (α := F), ← card_product, ← card_univ (α := α → F)]
  refine card_le_card_of_injOn (fun x => Function.update x.1 w (x.1 w + x.2))
    (fun _ _ => by simp) ?_
  rintro ⟨ℓ, t⟩ h ⟨ℓ', t'⟩ h' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
    coe_univ, Set.mem_univ, and_true] at h h'
  simp only at heq
  have hv := congrFun heq v
  simp only [Function.update_of_ne hvw] at hv
  have hw := congrFun heq w
  simp only [Function.update_self] at hw
  have htt : t = t' := by
    rw [← h, ← h', hv] at hw
    exact add_left_cancel hw
  subst htt
  refine Prod.ext ?_ rfl
  funext x
  by_cases hx : x = w
  · subst hx; show ℓ _ = ℓ' _; rw [← h, ← h', hv]
  · have := congrFun heq x
    simpa [Function.update_of_ne hx] using this

lemma card_mul_triple_le {u v w : α} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ((univ : Finset (α → F)).filter (fun ℓ => ℓ u = ℓ v ∧ ℓ u = ℓ w)).card *
      (Fintype.card F * Fintype.card F) ≤ Fintype.card (α → F) := by
  rw [← card_univ (α := F), ← card_product, ← card_product, ← card_univ (α := α → F)]
  refine card_le_card_of_injOn
    (fun x => Function.update (Function.update x.1 v (x.1 v + x.2.1)) w (x.1 w + x.2.2))
    (fun _ _ => by simp) ?_
  rintro ⟨ℓ, s, t⟩ h ⟨ℓ', s', t'⟩ h' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
    coe_univ, Set.mem_univ, and_true] at h h'
  simp only at heq
  have hu := congrFun heq u
  simp only [Function.update_of_ne huw, Function.update_of_ne huv] at hu
  have hv := congrFun heq v
  simp only [Function.update_of_ne hvw, Function.update_self] at hv
  have hw := congrFun heq w
  simp only [Function.update_self] at hw
  have hss : s = s' := by
    rw [← h.1, ← h'.1, hu] at hv
    exact add_left_cancel hv
  have htt : t = t' := by
    rw [← h.2, ← h'.2, hu] at hw
    exact add_left_cancel hw
  subst hss htt
  refine Prod.ext ?_ rfl
  funext x
  by_cases hxw : x = w
  · subst hxw; show ℓ _ = ℓ' _; rw [← h.2, ← h'.2, hu]
  by_cases hxv : x = v
  · subst hxv; show ℓ _ = ℓ' _; rw [← h.1, ← h'.1, hu]
  · have := congrFun heq x
    simpa [Function.update_of_ne hxw, Function.update_of_ne hxv] using this

lemma sum_numPairs_le (E : Finset α) :
    (∑ ℓ : α → F, numPairs ℓ E) * Fintype.card F ≤
      (E.card * E.card - E.card) * Fintype.card (α → F) := by
  simp only [numPairs, card_filter]
  rw [sum_comm, sum_mul, ← offDiag_card, card_eq_sum_ones E.offDiag, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [one_mul, ← card_filter]
  exact card_mul_pair_le (mem_offDiag.1 hx).2.2

lemma sum_numMono_le (E : Finset α) :
    (∑ ℓ : α → F, numMono ℓ E) * (Fintype.card F * Fintype.card F) ≤
      E.card.choose 3 * Fintype.card (α → F) := by
  simp only [numMono, card_filter]
  rw [sum_comm, sum_mul, ← card_powersetCard, card_eq_sum_ones (E.powersetCard 3), sum_mul]
  refine sum_le_sum fun T hT => ?_
  rw [one_mul, ← card_filter]
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.1 (mem_powersetCard.1 hT).2
  calc ((univ : Finset (α → F)).filter
        (fun ℓ => ∀ a ∈ ({x, y, z} : Finset α), ∀ b ∈ ({x, y, z} : Finset α), ℓ a = ℓ b)).card *
        (Fintype.card F * Fintype.card F)
      = ((univ : Finset (α → F)).filter (fun ℓ => ℓ x = ℓ y ∧ ℓ x = ℓ z)).card *
        (Fintype.card F * Fintype.card F) := by
        congr 2
        ext ℓ
        simp only [mem_filter, mem_univ, true_and]
        constructor
        · intro H
          exact ⟨H x (by simp) y (by simp), H x (by simp) z (by simp)⟩
        · rintro ⟨h1, h2⟩ a ha b hb
          simp only [mem_insert, mem_singleton] at ha hb
          have key : ∀ c ∈ ({x, y, z} : Finset α), ℓ c = ℓ x := by
            intro c hc
            simp only [mem_insert, mem_singleton] at hc
            rcases hc with hc | hc | hc <;> rw [hc]
            · exact h1.symm
            · exact h2.symm
          rw [key a (by simpa using ha), key b (by simpa using hb)]
    _ ≤ Fintype.card (α → F) := card_mul_triple_le hxy hxz hyz

/-- **First-moment estimate.** For an `r`-set `E` and `q = |F|` with `q² > 16 r³`,
the number of pairs `(labeling, (a,b))` for which `E` passes tests 1–2 is at least
`r · q^n / 2`. -/
lemma sum_goodAB_ge (E : Finset α) (hq : 16 * E.card ^ 3 < Fintype.card F ^ 2) :
    E.card * Fintype.card (α → F) ≤ 2 * ∑ ℓ : α → F, (goodAB ℓ E).card := by
  set r := E.card
  set q := Fintype.card F
  set N := Fintype.card (α → F)
  have h1 := sum_numPairs_le (F := F) E
  have h2 := sum_numMono_le (F := F) E
  have hch : r.choose 3 ≤ r ^ 3 := Nat.choose_le_pow r 3
  have hpt : ∀ ℓ : α → F, (r : ℤ) - numPairs ℓ E - r * numMono ℓ E ≤ (goodAB ℓ E).card := by
    intro ℓ
    refine (pointwise_bound ℓ E).trans ?_
    split_ifs with hG
    · exact_mod_cast numSingle_le_goodAB ℓ E hG
    · positivity
  have hsum : ∑ ℓ : α → F, ((r : ℤ) - numPairs ℓ E - r * numMono ℓ E) ≤
      ∑ ℓ : α → F, ((goodAB ℓ E).card : ℤ) := sum_le_sum fun ℓ _ => hpt ℓ
  simp only [sum_sub_distrib, sum_const, card_univ, ← mul_sum] at hsum
  rw [nsmul_eq_mul] at hsum
  set SP := ∑ ℓ : α → F, numPairs ℓ E
  set SM := ∑ ℓ : α → F, numMono ℓ E
  set SG := ∑ ℓ : α → F, (goodAB ℓ E).card
  have hsum' : (N : ℤ) * r - SP - r * SM ≤ SG := by
    have : ((SG : ℕ) : ℤ) = ∑ ℓ : α → F, ((goodAB ℓ E).card : ℤ) := by simp [SG]
    rw [this]; push_cast [SP, SM] at hsum ⊢; linarith
  have h1' : (SP : ℤ) * q ≤ ((r : ℤ) * r - r) * N := by
    have h0 : r ≤ r * r := Nat.le_mul_self r
    have : ((r * r - r : ℕ) : ℤ) = (r : ℤ) * r - r := by push_cast [h0]; ring
    rw [← this]; exact_mod_cast h1
  have h2' : (SM : ℤ) * (q * q) ≤ (r : ℤ) ^ 3 * N := by
    have : (SM : ℤ) * (q * q) ≤ (r.choose 3 : ℤ) * N := by exact_mod_cast h2
    have h3 : (r.choose 3 : ℤ) ≤ (r : ℤ) ^ 3 := by exact_mod_cast hch
    have hN : (0 : ℤ) ≤ N := by positivity
    nlinarith
  have hq' : (16 : ℤ) * r ^ 3 < (q : ℤ) ^ 2 := by exact_mod_cast hq
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hN0 : (0 : ℤ) ≤ N := by positivity
  -- `q ≥ 4 r`.
  have hq4 : (4 : ℤ) * r ≤ q := by
    by_contra hc
    push Not at hc
    have : (q : ℤ) ^ 2 ≤ 16 * r ^ 2 := by nlinarith
    have : (r : ℤ) ^ 2 ≤ r ^ 3 := by
      rcases Nat.eq_zero_or_pos r with h | h
      · simp [h]
      · have : (1 : ℤ) ≤ r := by exact_mod_cast h
        nlinarith
    linarith
  suffices h : (r : ℤ) * N ≤ 2 * SG by exact_mod_cast h
  -- Multiply through by `q²`.
  have key : (r : ℤ) * N * (q * q) ≤ 2 * SG * (q * q) := by
    have e1 : (2 * SG : ℤ) * (q * q) ≥ 2 * ((N : ℤ) * r - SP - r * SM) * (q * q) := by
      have : (0 : ℤ) ≤ q * q := by positivity
      nlinarith
    have e2 : 2 * ((N : ℤ) * r - SP - r * SM) * (q * q) =
        2 * N * r * (q * q) - 2 * q * (SP * q) - 2 * r * (SM * (q * q)) := by ring
    have e3 : (2 * q : ℤ) * (SP * q) ≤ 2 * q * (((r : ℤ) * r - r) * N) :=
      mul_le_mul_of_nonneg_left h1' (by positivity)
    have e4 : (2 * r : ℤ) * (SM * (q * q)) ≤ 2 * r * ((r : ℤ) ^ 3 * N) :=
      mul_le_mul_of_nonneg_left h2' (by positivity)
    -- Remaining: r N q² ≤ 2 N r q² - 2 q (r² - r) N - 2 r⁴ N.
    have e5 : (r : ℤ) * N * (q * q) + 2 * q * (((r : ℤ) * r - r) * N) + 2 * r * ((r : ℤ) ^ 3 * N)
        ≤ 2 * N * r * (q * q) := by
      have hrN : (0 : ℤ) ≤ r * N := by positivity
      have hqa : (q : ℤ) * (4 * r) ≤ q * q := mul_le_mul_of_nonneg_left hq4 hq0
      have I : (2 : ℤ) * q * (r - 1) + 2 * r ^ 3 ≤ q * q := by nlinarith
      have := mul_le_mul_of_nonneg_left I hrN
      nlinarith [this]
    linarith
  have hqq : (0 : ℤ) < q * q := by
    have : (0 : ℤ) < q := by
      have : 0 < q := Fintype.card_pos
      exact_mod_cast this
    positivity
  exact le_of_mul_le_mul_right key hqq

end Labelings

section Assembly

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype α] [Fintype F] [Field F]

/-- The `r`-graph of the construction with labeling `ℓ`, parity bit `ε`, field elements
`a, b` and global bits `f`: all `r`-subsets of the vertex set passing all tests. -/
def graph (r : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) : Finset (Finset α) :=
  (univ.powersetCard r).filter (IsEdge ℓ ε a b f)

lemma mem_graph {r : ℕ} {ℓ : α → F} {ε : ℕ} {a b : F} {f : Finset α → ZMod 2} {E : Finset α} :
    E ∈ graph r ℓ ε a b f ↔ E.card = r ∧ IsEdge ℓ ε a b f E := by
  simp [graph, mem_powersetCard]

lemma graph_parent (r : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2)
    {S : Finset α} (hS : S.card = r + 1) :
    ((graph r ℓ ε a b f).filter (fun e => e ⊆ S)).card =
      (S.filter (fun v => IsEdge ℓ ε a b f (S.erase v))).card := by
  have himg : (graph r ℓ ε a b f).filter (fun e => e ⊆ S) =
      (S.filter (fun v => IsEdge ℓ ε a b f (S.erase v))).image (fun v => S.erase v) := by
    ext E
    simp only [mem_filter, mem_graph, mem_image]
    constructor
    · rintro ⟨⟨hE, hedge⟩, hES⟩
      have hcard : (S \ E).card = 1 := by rw [card_sdiff_of_subset hES]; omega
      obtain ⟨v, hv⟩ := card_eq_one.1 hcard
      have hvS : v ∈ S := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
      have hEq : S.erase v = E := by
        rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hES]
      exact ⟨v, ⟨hvS, hEq ▸ hedge⟩, hEq⟩
    · rintro ⟨v, ⟨hvS, hedge⟩, rfl⟩
      refine ⟨⟨?_, hedge⟩, erase_subset _ _⟩
      rw [card_erase_of_mem hvS, hS]; rfl
  rw [himg, card_image_of_injOn]
  intro v hv w hw hvw
  simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
  by_contra hne
  have : w ∈ S.erase v := mem_erase.2 ⟨Ne.symm hne, hw.1⟩
  rw [show S.erase v = S.erase w from hvw] at this
  exact (notMem_erase w S) this

/-- For any field `F` of characteristic not two with `|F|² > 16 r³`, some instance of the
construction has at least `r · C(|α|, r) / (8 |F|²)` edges. -/
lemma exists_large_graph [LinearOrder α] (r : ℕ) (hq : 16 * r ^ 3 < Fintype.card F ^ 2) :
    ∃ (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2),
      r * (Fintype.card α).choose r ≤ 8 * Fintype.card F ^ 2 * (graph r ℓ ε a b f).card := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (α → F)
  set R := (univ : Finset α).powersetCard r
  let K : (α → F) → F × F → Finset (Finset α) := fun ℓ ab =>
    R.filter (fun E => Q ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E))
  have hswap : ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card =
      ∑ E ∈ R, ∑ ℓ : α → F, (goodAB ℓ E).card := by
    simp only [K, goodAB, card_filter]
    calc _ = ∑ ℓ : α → F, ∑ E ∈ R, ∑ ab : F × F,
          (if Q ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E) then 1 else 0) :=
          sum_congr rfl fun ℓ _ => sum_comm
      _ = _ := sum_comm
  have hRcard : R.card = (Fintype.card α).choose r := by
    simp [R, card_powersetCard, card_univ]
  have htot : R.card * (r * N) ≤ 2 * ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card := by
    rw [hswap, mul_sum]
    calc R.card * (r * N) = ∑ E ∈ R, r * N := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := ?_
    refine sum_le_sum fun E hE => ?_
    have hEr : E.card = r := (mem_powersetCard.1 hE).2
    have := sum_goodAB_ge (F := F) E (by rw [hEr]; exact hq)
    rw [hEr] at this
    exact this
  -- Pigeonhole over `(ℓ, (a, b))`.
  have hpig : ∑ x ∈ (univ : Finset (α → F)) ×ˢ (univ : Finset (F × F)), R.card * r ≤
      ∑ x ∈ (univ : Finset (α → F)) ×ˢ (univ : Finset (F × F)), 2 * q ^ 2 * (K x.1 x.2).card := by
    rw [sum_const, card_product, card_univ, card_univ, Fintype.card_prod, ← mul_sum,
      sum_product, smul_eq_mul]
    have hqq : q ^ 2 = q * q := by ring
    calc N * (q * q) * (R.card * r) = q ^ 2 * (R.card * (r * N)) := by ring
      _ ≤ q ^ 2 * (2 * ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card) :=
          Nat.mul_le_mul_left _ htot
      _ = 2 * q ^ 2 * ∑ x : α → F, ∑ y : F × F, (K x y).card := by ring
  obtain ⟨⟨ℓ, a, b⟩, -, hlab⟩ := exists_le_of_sum_le
    (univ_nonempty.product univ_nonempty) hpig
  simp only at hlab
  -- Choose the parity bit.
  let Kε : ℕ → Finset (Finset α) := fun ε => R.filter (fun E => Q ε a b (cnt ℓ E))
  have hεsplit : (K ℓ (a, b)).card ≤ (Kε 0).card + (Kε 1).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro E hE
    simp only [K, mem_filter] at hE
    rw [mem_union]
    rcases Nat.mod_two_eq_zero_or_one (occ (cnt ℓ E)).card with h | h
    · left; exact mem_filter.2 ⟨hE.1, h ▸ hE.2⟩
    · right; exact mem_filter.2 ⟨hE.1, h ▸ hE.2⟩
  obtain ⟨ε, hε⟩ : ∃ ε, (K ℓ (a, b)).card ≤ 2 * (Kε ε).card := by
    by_cases h : (Kε 1).card ≤ (Kε 0).card
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨f, hf⟩ := exists_bits ℓ (Kε ε)
  have hgraph : (Kε ε).filter (fun E => bit ℓ f E = 1) = graph r ℓ ε a b f := by
    ext E
    simp only [Kε, graph, mem_filter, IsEdge, R]
    tauto
  rw [hgraph] at hf
  refine ⟨ℓ, ε, a, b, f, ?_⟩
  rw [← hRcard]
  calc r * R.card = R.card * r := by ring
    _ ≤ 2 * q ^ 2 * (K ℓ (a, b)).card := hlab
    _ ≤ 2 * q ^ 2 * (2 * (2 * (graph r ℓ ε a b f).card)) :=
        Nat.mul_le_mul_left _ (hε.trans (Nat.mul_le_mul_left _ hf))
    _ = 8 * q ^ 2 * (graph r ℓ ε a b f).card := by ring

end Assembly

section Main

/-- Choice of the prime: `16 r³ < p²` and `p² ≤ 100 r³`, with `p` odd. -/
lemma exists_prime_window (r : ℕ) (hr : 1 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ 2 < p ∧ 16 * r ^ 3 < p ^ 2 ∧ p ^ 2 ≤ 100 * r ^ 3 := by
  set s := Nat.sqrt (16 * r ^ 3)
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul (s + 1) (by omega)
  have h1 : 16 * r ^ 3 < (s + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h2 : s ^ 2 ≤ 16 * r ^ 3 := Nat.sqrt_le' _
  have hlow : 16 * r ^ 3 < p ^ 2 :=
    lt_of_lt_of_le h1 (Nat.pow_le_pow_left hmp.le 2)
  have hs : s ≤ 4 * r ^ 2 := by
    by_contra hc
    push Not at hc
    have : (4 * r ^ 2) ^ 2 < s ^ 2 := Nat.pow_lt_pow_left hc (by decide)
    have : r ^ 3 ≤ r ^ 4 := Nat.pow_le_pow_right hr (by decide)
    nlinarith
  refine ⟨p, hp, ?_, hlow, ?_⟩
  · by_contra hc
    push Not at hc
    have : p ^ 2 ≤ 2 ^ 2 := Nat.pow_le_pow_left hc 2
    have : 1 ≤ r ^ 3 := Nat.one_le_pow _ _ hr
    omega
  · have hp2 : p ^ 2 ≤ (2 * (s + 1)) ^ 2 := Nat.pow_le_pow_left hp2m 2
    have hr2 : r ^ 2 ≤ r ^ 3 := Nat.pow_le_pow_right hr (by decide)
    have hr1 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
    nlinarith

/-- **Main theorem (finite form, natural-number inequality).** For all `r ≥ 2` and
`n ≥ r + 1` there is an `r`-uniform hypergraph `H` on the vertex set `Fin n` such that every
`(r+1)`-subset of the vertices contains exactly zero or exactly two edges of `H`, and
`C(n, r) ≤ 800 r² |H|`. -/
theorem frankl_furedi_zero_two_lower_bound_nat (r n : ℕ) (hr : 2 ≤ r) (_hn : r + 1 ≤ n) :
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r + 1 →
        (H.filter (fun e => e ⊆ S)).card = 0 ∨ (H.filter (fun e => e ⊆ S)).card = 2) ∧
      n.choose r ≤ 800 * r ^ 2 * H.card := by
  obtain ⟨p, hp, hp2, hlow, hhigh⟩ := exists_prime_window r (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h2F : (2 : ZMod p) ≠ 0 := by
    intro h2
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2)
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  obtain ⟨ℓ, ε, a, b, f, hbig⟩ :=
    exists_large_graph (α := Fin n) (F := ZMod p) r (by rw [hcard]; exact hlow)
  rw [hcard, Fintype.card_fin] at hbig
  refine ⟨graph r ℓ ε a b f, fun e he => (mem_graph.1 he).1, fun S hS => ?_, ?_⟩
  · rw [graph_parent r ℓ ε a b f hS]
    exact parent_zero_or_two h2F ℓ ε a b f S
  · have hr0 : 0 < r := by omega
    have : r * n.choose r ≤ r * (800 * r ^ 2 * (graph r ℓ ε a b f).card) := by
      calc r * n.choose r ≤ 8 * p ^ 2 * (graph r ℓ ε a b f).card := hbig
        _ ≤ 8 * (100 * r ^ 3) * (graph r ℓ ε a b f).card := by
          apply Nat.mul_le_mul_right; omega
        _ = r * (800 * r ^ 2 * (graph r ℓ ε a b f).card) := by ring
    exact Nat.le_of_mul_le_mul_left this hr0

/-- **Main theorem (as stated in PROOF.md).** For every `r ≥ 2` and `n ≥ r + 1` there is an
`r`-graph on `n` vertices with at least `C(n, r) / (800 r²)` edges in which every `r + 1`
vertices span either zero or two edges. -/
theorem frankl_furedi_zero_two_lower_bound (r n : ℕ) (hr : 2 ≤ r) (hn : r + 1 ≤ n) :
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r + 1 →
        (H.filter (fun e => e ⊆ S)).card = 0 ∨ (H.filter (fun e => e ⊆ S)).card = 2) ∧
      (n.choose r : ℝ) / (800 * r ^ 2) ≤ H.card := by
  obtain ⟨H, h1, h2, h3⟩ := frankl_furedi_zero_two_lower_bound_nat r n hr hn
  refine ⟨H, h1, h2, ?_⟩
  have hr0 : (0 : ℝ) < 800 * r ^ 2 := by
    have : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    positivity
  rw [div_le_iff₀ hr0]
  have : (n.choose r : ℝ) ≤ 800 * r ^ 2 * H.card := by exact_mod_cast h3
  linarith

end Main

/-! ## Any fixed even cap `{0, 2, …, 2k}` -/

section CapCore

variable {α F : Type*} [DecidableEq α] [DecidableEq F]

/-- In a class with `h ≥ 2` vertices, the `h` bit tests sum to zero modulo two. -/
lemma bit_sum_class (ℓ : α → F) (f : Finset α → ZMod 2) {S : Finset α} {i : F}
    (h2 : 2 ≤ cnt ℓ S i) : ∑ v ∈ cls ℓ S i, bit ℓ f (S.erase v) = 0 := by
  set h := cnt ℓ S i with hh
  set X := S.powerset.filter
    (fun T => cnt ℓ T i + 2 = h ∧ ∀ w ∈ S, ℓ w ≠ i → cnt ℓ T (ℓ w) + 1 = cnt ℓ S (ℓ w)) with hX
  have key : ∀ v ∈ cls ℓ S i, choices ℓ (S.erase v) = X.filter (fun T => v ∉ T) := by
    intro v hv
    obtain ⟨hvS, hvi⟩ := mem_cls.1 hv
    ext T
    rw [mem_choices, subset_erase, cnt_erase ℓ hvS, hvi]
    simp only [hX, mem_filter, mem_powerset]
    constructor
    · rintro ⟨⟨hTS, hvT⟩, hT⟩
      obtain ⟨x, hx, hxv⟩ := exists_mem_ne (show 1 < (cls ℓ S i).card by
        simp only [hh, cnt] at h2; omega) v
      obtain ⟨hxS, hxi⟩ := mem_cls.1 hx
      have hx' := hT x (mem_erase.2 ⟨hxv, hxS⟩)
      rw [hxi, Function.update_self] at hx'
      refine ⟨⟨hTS, by omega, fun w hw hwi => ?_⟩, hvT⟩
      have hwv : w ≠ v := fun h => hwi (h ▸ hvi)
      have := hT w (mem_erase.2 ⟨hwv, hw⟩)
      rwa [Function.update_of_ne hwi] at this
    · rintro ⟨⟨hTS, hTi, hT⟩, hvT⟩
      refine ⟨⟨hTS, hvT⟩, fun x hx => ?_⟩
      obtain ⟨_, hx⟩ := mem_erase.1 hx
      by_cases hxi : ℓ x = i
      · rw [hxi, Function.update_self]; omega
      · rw [Function.update_of_ne hxi]
        exact hT x hx hxi
  have hcard : ∀ T ∈ X, ((cls ℓ S i).filter (fun v => v ∉ T)).card = 2 := by
    intro T hT
    simp only [hX, mem_filter, mem_powerset] at hT
    have h1 := card_filter_add_card_filter_not (s := cls ℓ S i) (fun v => v ∈ T)
    have h2' : (cls ℓ S i).filter (fun v => v ∈ T) = cls ℓ T i := by
      ext v
      simp only [mem_filter, mem_cls]
      constructor
      · rintro ⟨⟨_, h⟩, hT⟩; exact ⟨hT, h⟩
      · rintro ⟨hT', h⟩; exact ⟨⟨hT.1 hT', h⟩, hT'⟩
    rw [h2'] at h1
    simp only [hh, cnt] at hT h1 ⊢
    omega
  calc ∑ v ∈ cls ℓ S i, bit ℓ f (S.erase v)
      = ∑ v ∈ cls ℓ S i, ∑ T ∈ X, if v ∉ T then f T else 0 := by
        refine sum_congr rfl fun v hv => ?_
        rw [bit, key v hv, sum_filter]
    _ = ∑ T ∈ X, ∑ v ∈ cls ℓ S i, if v ∉ T then f T else 0 := sum_comm
    _ = ∑ T ∈ X, ((cls ℓ S i).filter (fun v => v ∉ T)).card • f T := by
        refine sum_congr rfl fun T _ => ?_
        rw [← sum_filter, sum_const]
    _ = 0 := by
        refine sum_eq_zero fun T hT => ?_
        rw [hcard T hT, zmod2_two_nsmul]

end CapCore

section CapLabels

variable {F : Type*} [DecidableEq F] [Fintype F] [Field F]

/-- The excess sum `∑ dᵢ i` with `dᵢ = max(cᵢ - 1, 0)`. -/
def wsum (c : F → ℕ) : F := ∑ i ∈ occ c, ((c i - 1 : ℕ) : F) * i

/-- Tests 1–2 for the cap `2k`: classes have at most `2k` vertices, the number of occupied
labels has parity `ε` (for `r`-sets equivalent to the parity of the total excess), and some
singleton label `x` satisfies both field equations, the second one using `∑ dᵢ i`. -/
def Qk (k ε : ℕ) (a b : F) (c : F → ℕ) : Prop :=
  (∀ i, c i ≤ 2 * k) ∧ (occ c).card % 2 = ε ∧
    ∃ x, c x = 1 ∧ (∑ i ∈ occ c, i) - x = a ∧ (∑ i ∈ occ c, i ^ 2) - x ^ 2 + wsum c = b

instance (k ε : ℕ) (a b : F) (c : F → ℕ) : Decidable (Qk k ε a b c) := by
  unfold Qk; infer_instance

lemma occ_update_pred {c : F → ℕ} {j : F} (h : 2 ≤ c j) :
    occ (Function.update c j (c j - 1)) = occ c := by
  ext i
  by_cases hij : i = j
  · subst hij; simp [occ]; omega
  · simp [occ, Function.update_of_ne hij]

lemma wsum_update_one {c : F → ℕ} {j : F} (h : c j = 1) :
    wsum (Function.update c j 0) = wsum c := by
  unfold wsum
  have hj : j ∈ occ c := mem_occ.2 (by omega)
  rw [occ_update_one h, ← add_sum_erase (occ c) (fun i => ((c i - 1 : ℕ) : F) * i) hj, h]
  simp only [Nat.sub_self, Nat.cast_zero, zero_mul, zero_add]
  refine sum_congr rfl fun i hi => ?_
  rw [Function.update_of_ne (ne_of_mem_erase hi)]

lemma wsum_update_pred {c : F → ℕ} {j : F} (h : 2 ≤ c j) :
    wsum (Function.update c j (c j - 1)) = wsum c - j := by
  unfold wsum
  have hj : j ∈ occ c := mem_occ.2 (by omega)
  rw [occ_update_pred h,
    ← add_sum_erase (occ c) (fun i => ((Function.update c j (c j - 1) i - 1 : ℕ) : F) * i) hj,
    ← add_sum_erase (occ c) (fun i => ((c i - 1 : ℕ) : F) * i) hj]
  rw [Function.update_self]
  have hs : ∑ i ∈ (occ c).erase j, ((Function.update c j (c j - 1) i - 1 : ℕ) : F) * i =
      ∑ i ∈ (occ c).erase j, ((c i - 1 : ℕ) : F) * i := by
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hs]
  have : ((c j - 1 : ℕ) : F) = ((c j - 1 - 1 : ℕ) : F) + 1 := by
    rw [← Nat.cast_succ]; congr 1; omega
  rw [this]; ring

lemma Qk_single_nonsingle {k ε : ℕ} {a b : F} {c : F → ℕ} {j₁ j₂ : F} (h1 : c j₁ = 1)
    (hQ1 : Qk k ε a b (Function.update c j₁ 0)) (h2 : 2 ≤ c j₂)
    (hQ2 : Qk k ε a b (Function.update c j₂ (c j₂ - 1))) : False := by
  obtain ⟨-, hp1, -⟩ := hQ1
  obtain ⟨-, hp2, -⟩ := hQ2
  rw [occ_update_one h1, card_erase_of_mem (mem_occ.2 (by omega))] at hp1
  rw [occ_update_pred h2] at hp2
  have : 0 < (occ c).card := card_pos.2 ⟨j₁, mem_occ.2 (by omega)⟩
  omega

lemma Qk_nonsingle_unique {k ε : ℕ} {a b : F} {c : F → ℕ} {j₁ j₂ : F} (h1 : 2 ≤ c j₁)
    (hQ1 : Qk k ε a b (Function.update c j₁ (c j₁ - 1))) (h2 : 2 ≤ c j₂)
    (hQ2 : Qk k ε a b (Function.update c j₂ (c j₂ - 1))) : j₁ = j₂ := by
  obtain ⟨-, -, x₁, -, ha1, hb1⟩ := hQ1
  obtain ⟨-, -, x₂, -, ha2, hb2⟩ := hQ2
  rw [occ_update_pred h1] at ha1 hb1
  rw [occ_update_pred h2] at ha2 hb2
  rw [wsum_update_pred h1] at hb1
  rw [wsum_update_pred h2] at hb2
  have hx : x₁ = x₂ := by linear_combination ha2 - ha1
  subst hx
  linear_combination hb2 - hb1

lemma Qk_single_pair (h2F : (2 : F) ≠ 0) {k ε : ℕ} (hk : 1 ≤ k) {a b : F} {c : F → ℕ} {j : F}
    (h1 : c j = 1) (hQ : Qk k ε a b (Function.update c j 0)) :
    ∃ x, x ≠ j ∧ c x = 1 ∧ Qk k ε a b (Function.update c x 0) ∧
      ∀ y, c y = 1 → Qk k ε a b (Function.update c y 0) → y = j ∨ y = x := by
  obtain ⟨hle, hp, x, hx, ha, hb⟩ := hQ
  have hxj : x ≠ j := by
    rintro rfl; simp at hx
  rw [Function.update_of_ne hxj] at hx
  rw [occ_update_one h1, sum_erase_eq_sub (mem_occ.2 (by omega))] at ha hb
  rw [wsum_update_one h1] at hb
  rw [occ_update_one h1] at hp
  have hle' : ∀ i, c i ≤ 2 * k := by
    intro i
    by_cases hij : i = j
    · subst hij; omega
    · have := hle i; rwa [Function.update_of_ne hij] at this
  refine ⟨x, hxj, hx, ⟨fun i => ?_, ?_, j, ?_, ?_, ?_⟩, ?_⟩
  · by_cases hix : i = x
    · subst hix; simp
    · rw [Function.update_of_ne hix]; exact hle' i
  · rw [occ_update_one hx, card_erase_of_mem (mem_occ.2 (by omega))]
    rwa [card_erase_of_mem (mem_occ.2 (by omega))] at hp
  · rw [Function.update_of_ne hxj.symm, h1]
  · rw [occ_update_one hx, sum_erase_eq_sub (mem_occ.2 (by omega))]
    linear_combination ha
  · rw [occ_update_one hx, sum_erase_eq_sub (mem_occ.2 (by omega)), wsum_update_one hx]
    linear_combination hb
  · intro y hy hQy
    obtain ⟨-, -, z, hz, ha', hb'⟩ := hQy
    rw [occ_update_one hy, sum_erase_eq_sub (mem_occ.2 (by omega))] at ha' hb'
    rw [wsum_update_one hy] at hb'
    have hz' : z = j + x - y := by linear_combination ha - ha'
    subst hz'
    have : (2 : F) * ((y - j) * (y - x)) = 0 := by linear_combination hb - hb'
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h2F
    · rcases mul_eq_zero.1 h with h | h
      · left; linear_combination h
      · right; linear_combination h

end CapLabels

section CapParent

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype F] [Field F]

/-- The construction for the cap `2k`. -/
def IsEdgeK (k : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) (E : Finset α) :
    Prop :=
  Qk k ε a b (cnt ℓ E) ∧ bit ℓ f E = 1

instance (k : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) (E : Finset α) :
    Decidable (IsEdgeK k ℓ ε a b f E) := by
  unfold IsEdgeK; infer_instance

/-- **Every parent works, cap `2k`.** For every labeling and every choice of the
parameters and bits, every finite set `S` has an even number, at most `2k`, of vertices
whose deletion gives an edge. -/
theorem parent_even_le (h2F : (2 : F) ≠ 0) {k : ℕ} (hk : 1 ≤ k) (ℓ : α → F) (ε : ℕ) (a b : F)
    (f : Finset α → ZMod 2) (S : Finset α) :
    Even (S.filter (fun v => IsEdgeK k ℓ ε a b f (S.erase v))).card ∧
      (S.filter (fun v => IsEdgeK k ℓ ε a b f (S.erase v))).card ≤ 2 * k := by
  classical
  set c := cnt ℓ S with hc
  let A : F → Prop := fun j => Qk k ε a b (Function.update c j (c j - 1))
  have hfilt : S.filter (fun v => IsEdgeK k ℓ ε a b f (S.erase v)) =
      S.filter (fun v => A (ℓ v) ∧ bit ℓ f (S.erase v) = 1) := by
    refine filter_congr fun v hv => ?_
    simp only [IsEdgeK, A, cnt_erase ℓ hv, hc]
  rw [hfilt]
  set P := S.filter (fun v => A (ℓ v) ∧ bit ℓ f (S.erase v) = 1) with hP
  have hpos : ∀ v ∈ S, 1 ≤ c (ℓ v) := fun v hv => cnt_pos ℓ hv
  by_cases hns : ∃ v₀ ∈ S, 2 ≤ c (ℓ v₀) ∧ A (ℓ v₀)
  · obtain ⟨v₀, hv₀S, hv₀2, hAv₀⟩ := hns
    set y := ℓ v₀ with hy
    have hPeq : P = (cls ℓ S y).filter (fun v => bit ℓ f (S.erase v) = 1) := by
      ext v
      constructor
      · intro hv
        rw [hP, mem_filter] at hv
        obtain ⟨hvS, hAv, hb⟩ := hv
        have hvy : ℓ v = y := by
          by_cases h1 : c (ℓ v) = 1
          · exfalso
            refine Qk_single_nonsingle h1 ?_ hv₀2 hAv₀
            have := hAv; simp only [A, h1] at this; exact this
          · exact Qk_nonsingle_unique (by have := hpos v hvS; omega) hAv hv₀2 hAv₀
        exact mem_filter.2 ⟨mem_cls.2 ⟨hvS, hvy⟩, hb⟩
      · intro hv
        obtain ⟨hv, hb⟩ := mem_filter.1 hv
        obtain ⟨hvS, hvy⟩ := mem_cls.1 hv
        rw [hP, mem_filter]
        exact ⟨hvS, hvy ▸ hAv₀, hb⟩
    have hsum := bit_sum_class ℓ f (S := S) (i := y) hv₀2
    rw [zmod2_sum_eq_card, ← hPeq] at hsum
    have hev : 2 ∣ P.card := Fin.natCast_eq_zero.mp hsum
    have hle : P.card ≤ c y := by
      rw [hPeq]; exact card_filter_le _ _
    have hcy : c y - 1 ≤ 2 * k := by
      have := hAv₀.1 y
      rwa [Function.update_self] at this
    refine ⟨even_iff_two_dvd.2 hev, ?_⟩
    omega
  · simp only [not_exists, not_and] at hns
    by_cases hPe : P = ∅
    · rw [hPe, card_empty]; exact ⟨⟨0, rfl⟩, Nat.zero_le _⟩
    obtain ⟨v₀, hv₀⟩ := nonempty_iff_ne_empty.2 hPe
    have hsingle : ∀ v ∈ P, c (ℓ v) = 1 ∧ Qk k ε a b (Function.update c (ℓ v) 0) := by
      intro v hv
      rw [hP, mem_filter] at hv
      by_cases h1 : c (ℓ v) = 1
      · refine ⟨h1, ?_⟩
        have := hv.2.1; simp only [A, h1] at this; exact this
      · exact absurd hv.2.1 (hns v hv.1 (by have := hpos v hv.1; omega))
    obtain ⟨h1₀, hQ₀⟩ := hsingle v₀ hv₀
    have hv₀' := hv₀
    rw [hP, mem_filter] at hv₀'
    obtain ⟨x, hxj, hx1, hQx, huniq⟩ := Qk_single_pair h2F hk h1₀ hQ₀
    obtain ⟨vx, hvx⟩ := card_pos.1 (show 0 < (cls ℓ S x).card by
      simp only [hc, cnt] at hx1; omega)
    obtain ⟨hvxS, hvxl⟩ := mem_cls.1 hvx
    have hvxP : vx ∈ P := by
      rw [hP, mem_filter]
      refine ⟨hvxS, ?_, ?_⟩
      · show Qk k ε a b (Function.update c (ℓ vx) (c (ℓ vx) - 1))
        rw [hvxl, hx1]; exact hQx
      · have e1 := choices_erase_single ℓ hvxS (by rw [hvxl]; exact hx1)
        have e2 := choices_erase_single ℓ hv₀'.1 h1₀
        have := hv₀'.2.2
        simp only [bit] at this ⊢
        rw [e1]; rw [e2] at this; exact this
    have hne : v₀ ≠ vx := by
      intro h; apply hxj; rw [← hvxl, h]
    have hPeq : P = {v₀, vx} := by
      ext v
      constructor
      · intro hv
        obtain ⟨h1, hQ⟩ := hsingle v hv
        have hvS : v ∈ S := (mem_filter.1 (hP ▸ hv)).1
        rcases huniq (ℓ v) h1 hQ with h | h
        · rw [eq_of_cnt_one ℓ hv₀'.1 hvS h1₀ h]; exact mem_insert_self _ _
        · rw [eq_of_cnt_one ℓ hvxS hvS (by rw [hvxl]; exact hx1) (h.trans hvxl.symm)]
          exact mem_insert_of_mem (mem_singleton_self _)
      · intro hv
        rcases mem_insert.1 hv with rfl | hv
        · exact hv₀
        · rw [mem_singleton.1 hv]; exact hvxP
    rw [hPeq, card_pair hne]
    exact ⟨⟨1, rfl⟩, by omega⟩

end CapParent

section CapLabelings

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype α] [Fintype F] [Field F]

/-- Monochromatic `(m+1)`-subsets of `E`. -/
def numMonoK (m : ℕ) (ℓ : α → F) (E : Finset α) : ℕ :=
  ((E.powersetCard (m + 1)).filter (fun T => ∀ x ∈ T, ∀ y ∈ T, ℓ x = ℓ y)).card

/-- Parameter pairs `(a,b)` for which `E` passes tests 1–2 for the cap `2k`. -/
def goodABK (k : ℕ) (ℓ : α → F) (E : Finset α) : Finset (F × F) :=
  (univ : Finset (F × F)).filter
    (fun ab => Qk k ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E))

lemma numSingle_le_goodABK (k : ℕ) (ℓ : α → F) (E : Finset α) (hG : ∀ i, cnt ℓ E i ≤ 2 * k) :
    numSingle ℓ E ≤ (goodABK k ℓ E).card := by
  set c := cnt ℓ E
  let g : α → F × F := fun v =>
    ((∑ i ∈ occ c, i) - ℓ v, (∑ i ∈ occ c, i ^ 2) - ℓ v ^ 2 + wsum c)
  refine card_le_card_of_injOn g ?_ ?_
  · intro v hv
    simp only [coe_filter, Set.mem_ofPred_eq] at hv
    simp only [goodABK, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨hG, rfl, ℓ v, hv.2, rfl, rfl⟩
  · intro v hv w hw hvw
    simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
    have h1 : ℓ v = ℓ w := by
      have := congrArg Prod.fst hvw
      simp only [g] at this
      linear_combination -this
    exact (eq_of_cnt_one ℓ hw.1 hv.1 hw.2 h1)

lemma pointwise_boundK (k : ℕ) (ℓ : α → F) (E : Finset α) :
    (E.card : ℤ) - numPairs ℓ E - E.card * numMonoK (2 * k) ℓ E ≤
      if (∀ i, cnt ℓ E i ≤ 2 * k) then (numSingle ℓ E : ℤ) else 0 := by
  have hns : E.card ≤ numSingle ℓ E + numPairs ℓ E := by
    have h := card_filter_add_card_filter_not (s := E) (fun v => cnt ℓ E (ℓ v) = 1)
    have h2 : (E.filter (fun v => ¬ cnt ℓ E (ℓ v) = 1)).card ≤ numPairs ℓ E := by
      refine card_le_card_of_surjOn Prod.fst ?_
      intro v hv
      simp only [coe_filter, Set.mem_ofPred_eq] at hv
      have h1 : 1 < (cls ℓ E (ℓ v)).card := by
        have := cnt_pos ℓ hv.1; simp only [cnt] at this hv; omega
      obtain ⟨w, hw, hwv⟩ := exists_mem_ne h1 v
      refine ⟨(v, w), ?_, rfl⟩
      simp only [numPairs, coe_filter, mem_offDiag, Set.mem_ofPred_eq]
      exact ⟨⟨hv.1, (mem_cls.1 hw).1, hwv.symm⟩, (mem_cls.1 hw).2.symm⟩
    simp only [numSingle]
    omega
  have hU : numSingle ℓ E ≤ E.card := card_filter_le _ _
  split_ifs with hG
  · have : (0 : ℤ) ≤ E.card * numMonoK (2 * k) ℓ E := by positivity
    omega
  · have hm : 1 ≤ numMonoK (2 * k) ℓ E := by
      simp only [not_forall, not_le] at hG
      obtain ⟨i, hi⟩ := hG
      obtain ⟨T, hT, hT3⟩ := exists_subset_card_eq (s := cls ℓ E i) (n := 2 * k + 1) (by
        simp only [cnt] at hi; omega)
      refine card_pos.2 ⟨T, mem_filter.2 ⟨mem_powersetCard.2 ⟨fun x hx => (mem_cls.1 (hT hx)).1,
        hT3⟩, fun x hx y hy => ?_⟩⟩
      rw [(mem_cls.1 (hT hx)).2, (mem_cls.1 (hT hy)).2]
    have : (E.card : ℤ) ≤ E.card * numMonoK (2 * k) ℓ E := by
      have : (E.card : ℤ) * 1 ≤ E.card * numMonoK (2 * k) ℓ E :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)
      linarith
    omega

/-- Labelings constant on a set `T ∋ t₀` number at most `q^n / q^(|T|-1)`. -/
lemma card_mul_const_le (T : Finset α) {t₀ : α} (ht₀ : t₀ ∈ T) :
    ((univ : Finset (α → F)).filter (fun ℓ => ∀ x ∈ T, ℓ x = ℓ t₀)).card *
      Fintype.card F ^ (T.card - 1) ≤ Fintype.card (α → F) := by
  have hc : Fintype.card F ^ (T.card - 1) = Fintype.card ({x // x ∈ T.erase t₀} → F) := by
    rw [Fintype.card_fun, Fintype.card_coe, card_erase_of_mem ht₀]
  rw [hc, ← card_univ (α := {x // x ∈ T.erase t₀} → F), ← card_product,
    ← card_univ (α := α → F)]
  refine card_le_card_of_injOn
    (fun x => fun y => if h : y ∈ T.erase t₀ then x.1 y + x.2 ⟨y, h⟩ else x.1 y)
    (fun _ _ => by simp) ?_
  rintro ⟨ℓ, g⟩ h ⟨ℓ', g'⟩ h' heq
  simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod, Set.mem_ofPred_eq,
    coe_univ, Set.mem_univ, and_true] at h h'
  simp only at heq
  have hout : ∀ y, y ∉ T.erase t₀ → ℓ y = ℓ' y := by
    intro y hy
    have := congrFun heq y
    simpa [hy] using this
  have h0 : ℓ t₀ = ℓ' t₀ := hout t₀ (notMem_erase t₀ T)
  have hℓ : ℓ = ℓ' := by
    funext y
    by_cases hy : y ∈ T.erase t₀
    · rw [h y (mem_of_mem_erase hy), h' y (mem_of_mem_erase hy), h0]
    · exact hout y hy
  subst hℓ
  refine Prod.ext rfl ?_
  funext ⟨y, hy⟩
  have := congrFun heq y
  simp only [hy, dite_true] at this
  exact add_left_cancel this

lemma sum_numMonoK_le (m : ℕ) (E : Finset α) :
    (∑ ℓ : α → F, numMonoK m ℓ E) * Fintype.card F ^ m ≤
      E.card.choose (m + 1) * Fintype.card (α → F) := by
  simp only [numMonoK, card_filter]
  rw [sum_comm, sum_mul, ← card_powersetCard, card_eq_sum_ones (E.powersetCard (m + 1)), sum_mul]
  refine sum_le_sum fun T hT => ?_
  rw [one_mul, ← card_filter]
  have hTc : T.card = m + 1 := (mem_powersetCard.1 hT).2
  obtain ⟨t₀, ht₀⟩ := card_pos.1 (show 0 < T.card by omega)
  have := card_mul_const_le (F := F) T ht₀
  rw [hTc, Nat.add_sub_cancel] at this
  refine le_trans (le_of_eq ?_) this
  congr 2
  ext ℓ
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro H x hx; exact H x hx t₀ ht₀
  · intro H x hx y hy; rw [H x hx, H y hy]

/-- **First-moment estimate, cap `2k`.** If `|F| ≥ 4r` and `|F|^(2k) ≥ 4 r^(2k+1)`, the number
of pairs `(labeling, (a, b))` for which an `r`-set passes tests 1–2 is at least `r q^n / 2`. -/
lemma sum_goodABK_ge (k : ℕ) (E : Finset α) (h4 : 4 * E.card ≤ Fintype.card F)
    (hq : 4 * E.card ^ (2 * k + 1) ≤ Fintype.card F ^ (2 * k)) :
    E.card * Fintype.card (α → F) ≤ 2 * ∑ ℓ : α → F, (goodABK k ℓ E).card := by
  set r := E.card
  set q := Fintype.card F
  set N := Fintype.card (α → F)
  set Q2 := q ^ (2 * k)
  have h1 := sum_numPairs_le (F := F) E
  have h2 := sum_numMonoK_le (F := F) (2 * k) E
  have hch : r.choose (2 * k + 1) ≤ r ^ (2 * k + 1) := Nat.choose_le_pow r _
  have hpt : ∀ ℓ : α → F, (r : ℤ) - numPairs ℓ E - r * numMonoK (2 * k) ℓ E ≤
      (goodABK k ℓ E).card := by
    intro ℓ
    refine (pointwise_boundK k ℓ E).trans ?_
    split_ifs with hG
    · exact_mod_cast numSingle_le_goodABK k ℓ E hG
    · positivity
  have hsum : ∑ ℓ : α → F, ((r : ℤ) - numPairs ℓ E - r * numMonoK (2 * k) ℓ E) ≤
      ∑ ℓ : α → F, ((goodABK k ℓ E).card : ℤ) := sum_le_sum fun ℓ _ => hpt ℓ
  simp only [sum_sub_distrib, sum_const, card_univ, ← mul_sum] at hsum
  rw [nsmul_eq_mul] at hsum
  set SP := ∑ ℓ : α → F, numPairs ℓ E
  set SM := ∑ ℓ : α → F, numMonoK (2 * k) ℓ E
  set SG := ∑ ℓ : α → F, (goodABK k ℓ E).card
  have hsum' : (N : ℤ) * r - SP - r * SM ≤ SG := by
    have : ((SG : ℕ) : ℤ) = ∑ ℓ : α → F, ((goodABK k ℓ E).card : ℤ) := by simp [SG]
    rw [this]; push_cast [SP, SM] at hsum ⊢; linarith
  have h1' : (SP : ℤ) * q ≤ (r : ℤ) * r * N := by
    have h0 : r ≤ r * r := Nat.le_mul_self r
    have : (SP : ℤ) * q ≤ ((r * r - r : ℕ) : ℤ) * N := by exact_mod_cast h1
    have h3 : ((r * r - r : ℕ) : ℤ) ≤ (r : ℤ) * r := by push_cast [h0]; linarith
    have hN : (0 : ℤ) ≤ N := by positivity
    nlinarith
  have h2' : (SM : ℤ) * Q2 ≤ (r : ℤ) ^ (2 * k + 1) * N := by
    have : (SM : ℤ) * Q2 ≤ (r.choose (2 * k + 1) : ℤ) * N := by exact_mod_cast h2
    have h3 : (r.choose (2 * k + 1) : ℤ) ≤ (r : ℤ) ^ (2 * k + 1) := by exact_mod_cast hch
    have hN : (0 : ℤ) ≤ N := by positivity
    nlinarith
  have h4' : (4 : ℤ) * r ≤ q := by exact_mod_cast h4
  have hq' : (4 : ℤ) * r ^ (2 * k + 1) ≤ Q2 := by exact_mod_cast hq
  have hr0 : (0 : ℤ) ≤ r := by positivity
  have hq0 : (0 : ℤ) ≤ q := by positivity
  have hQ0 : (0 : ℤ) ≤ Q2 := by positivity
  have hN0 : (0 : ℤ) ≤ N := by positivity
  suffices h : (r : ℤ) * N ≤ 2 * SG by exact_mod_cast h
  have hqQ : (0 : ℤ) < q * Q2 := by
    have : 0 < q := Fintype.card_pos
    have : (0 : ℤ) < q := by exact_mod_cast this
    have : (0 : ℤ) < Q2 := by positivity
    positivity
  refine le_of_mul_le_mul_right ?_ hqQ
  -- `2 SG q Q2 ≥ 2 (N r - SP - r SM) q Q2 ≥ 2 r N q Q2 - 2 r² N Q2 - 2 r^(2k+2) N q`.
  have e1 : 2 * ((N : ℤ) * r - SP - r * SM) * (q * Q2) ≤ 2 * SG * (q * Q2) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have e3 : (SP : ℤ) * q * Q2 ≤ (r : ℤ) * r * N * Q2 := mul_le_mul_of_nonneg_right h1' hQ0
  have e4 : (r : ℤ) * (SM * Q2) * q ≤ r * ((r : ℤ) ^ (2 * k + 1) * N) * q :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2' hr0) hq0
  have e5 : (r : ℤ) * r * N * Q2 * 4 ≤ r * N * Q2 * q := by
    have := mul_le_mul_of_nonneg_left h4' (show (0 : ℤ) ≤ r * N * Q2 by positivity)
    linarith
  have e6 : (r : ℤ) * ((r : ℤ) ^ (2 * k + 1) * N) * q * 4 ≤ r * N * q * Q2 := by
    have := mul_le_mul_of_nonneg_left hq' (show (0 : ℤ) ≤ r * N * q by positivity)
    linarith
  have expand : 2 * ((N : ℤ) * r - SP - r * SM) * (q * Q2) =
      2 * (r * N * q * Q2) - 2 * (SP * q * Q2) - 2 * (r * (SM * Q2) * q) := by ring
  nlinarith

end CapLabelings

section CapAssembly

variable {α F : Type*} [DecidableEq α] [DecidableEq F] [Fintype α] [Fintype F] [Field F]

/-- The `r`-graph of the cap-`2k` construction. -/
def graphK (k r : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2) :
    Finset (Finset α) :=
  (univ.powersetCard r).filter (IsEdgeK k ℓ ε a b f)

lemma mem_graphK {k r : ℕ} {ℓ : α → F} {ε : ℕ} {a b : F} {f : Finset α → ZMod 2}
    {E : Finset α} : E ∈ graphK k r ℓ ε a b f ↔ E.card = r ∧ IsEdgeK k ℓ ε a b f E := by
  simp [graphK, mem_powersetCard]

lemma graphK_parent (k r : ℕ) (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2)
    {S : Finset α} (hS : S.card = r + 1) :
    ((graphK k r ℓ ε a b f).filter (fun e => e ⊆ S)).card =
      (S.filter (fun v => IsEdgeK k ℓ ε a b f (S.erase v))).card := by
  have himg : (graphK k r ℓ ε a b f).filter (fun e => e ⊆ S) =
      (S.filter (fun v => IsEdgeK k ℓ ε a b f (S.erase v))).image (fun v => S.erase v) := by
    ext E
    simp only [mem_filter, mem_graphK, mem_image]
    constructor
    · rintro ⟨⟨hE, hedge⟩, hES⟩
      have hcard : (S \ E).card = 1 := by rw [card_sdiff_of_subset hES]; omega
      obtain ⟨v, hv⟩ := card_eq_one.1 hcard
      have hvS : v ∈ S := (mem_sdiff.1 (hv ▸ mem_singleton_self v)).1
      have hEq : S.erase v = E := by
        rw [← sdiff_singleton_eq_erase, ← hv, Finset.sdiff_sdiff_eq_self hES]
      exact ⟨v, ⟨hvS, hEq ▸ hedge⟩, hEq⟩
    · rintro ⟨v, ⟨hvS, hedge⟩, rfl⟩
      refine ⟨⟨?_, hedge⟩, erase_subset _ _⟩
      rw [card_erase_of_mem hvS, hS]; rfl
  rw [himg, card_image_of_injOn]
  intro v hv w hw hvw
  simp only [coe_filter, Set.mem_ofPred_eq] at hv hw
  by_contra hne
  have : w ∈ S.erase v := mem_erase.2 ⟨Ne.symm hne, hw.1⟩
  rw [show S.erase v = S.erase w from hvw] at this
  exact (notMem_erase w S) this

lemma exists_large_graphK [LinearOrder α] (k r : ℕ) (h4 : 4 * r ≤ Fintype.card F)
    (hq : 4 * r ^ (2 * k + 1) ≤ Fintype.card F ^ (2 * k)) :
    ∃ (ℓ : α → F) (ε : ℕ) (a b : F) (f : Finset α → ZMod 2),
      r * (Fintype.card α).choose r ≤ 8 * Fintype.card F ^ 2 * (graphK k r ℓ ε a b f).card := by
  classical
  set q := Fintype.card F
  set N := Fintype.card (α → F)
  set R := (univ : Finset α).powersetCard r
  let K : (α → F) → F × F → Finset (Finset α) := fun ℓ ab =>
    R.filter (fun E => Qk k ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E))
  have hswap : ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card =
      ∑ E ∈ R, ∑ ℓ : α → F, (goodABK k ℓ E).card := by
    simp only [K, goodABK, card_filter]
    calc _ = ∑ ℓ : α → F, ∑ E ∈ R, ∑ ab : F × F,
          (if Qk k ((occ (cnt ℓ E)).card % 2) ab.1 ab.2 (cnt ℓ E) then 1 else 0) :=
          sum_congr rfl fun ℓ _ => sum_comm
      _ = _ := sum_comm
  have hRcard : R.card = (Fintype.card α).choose r := by
    simp [R, card_powersetCard, card_univ]
  have htot : R.card * (r * N) ≤ 2 * ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card := by
    rw [hswap, mul_sum]
    calc R.card * (r * N) = ∑ E ∈ R, r * N := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := ?_
    refine sum_le_sum fun E hE => ?_
    have hEr : E.card = r := (mem_powersetCard.1 hE).2
    have := sum_goodABK_ge (F := F) k E (by rw [hEr]; exact h4) (by rw [hEr]; exact hq)
    rw [hEr] at this
    exact this
  have hpig : ∑ x ∈ (univ : Finset (α → F)) ×ˢ (univ : Finset (F × F)), R.card * r ≤
      ∑ x ∈ (univ : Finset (α → F)) ×ˢ (univ : Finset (F × F)), 2 * q ^ 2 * (K x.1 x.2).card := by
    rw [sum_const, card_product, card_univ, card_univ, Fintype.card_prod, ← mul_sum,
      sum_product, smul_eq_mul]
    calc N * (q * q) * (R.card * r) = q ^ 2 * (R.card * (r * N)) := by ring
      _ ≤ q ^ 2 * (2 * ∑ ℓ : α → F, ∑ ab : F × F, (K ℓ ab).card) :=
          Nat.mul_le_mul_left _ htot
      _ = 2 * q ^ 2 * ∑ x : α → F, ∑ y : F × F, (K x y).card := by ring
  obtain ⟨⟨ℓ, a, b⟩, -, hlab⟩ := exists_le_of_sum_le
    (univ_nonempty.product univ_nonempty) hpig
  simp only at hlab
  let Kε : ℕ → Finset (Finset α) := fun ε => R.filter (fun E => Qk k ε a b (cnt ℓ E))
  have hεsplit : (K ℓ (a, b)).card ≤ (Kε 0).card + (Kε 1).card := by
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro E hE
    simp only [K, mem_filter] at hE
    rw [mem_union]
    rcases Nat.mod_two_eq_zero_or_one (occ (cnt ℓ E)).card with h | h
    · left; exact mem_filter.2 ⟨hE.1, h ▸ hE.2⟩
    · right; exact mem_filter.2 ⟨hE.1, h ▸ hE.2⟩
  obtain ⟨ε, hε⟩ : ∃ ε, (K ℓ (a, b)).card ≤ 2 * (Kε ε).card := by
    by_cases h : (Kε 1).card ≤ (Kε 0).card
    · exact ⟨0, by omega⟩
    · exact ⟨1, by omega⟩
  obtain ⟨f, hf⟩ := exists_bits ℓ (Kε ε)
  have hgraph : (Kε ε).filter (fun E => bit ℓ f E = 1) = graphK k r ℓ ε a b f := by
    ext E
    simp only [Kε, graphK, mem_filter, IsEdgeK, R]
    tauto
  rw [hgraph] at hf
  refine ⟨ℓ, ε, a, b, f, ?_⟩
  rw [← hRcard]
  calc r * R.card = R.card * r := by ring
    _ ≤ 2 * q ^ 2 * (K ℓ (a, b)).card := hlab
    _ ≤ 2 * q ^ 2 * (2 * (2 * (graphK k r ℓ ε a b f).card)) :=
        Nat.mul_le_mul_left _ (hε.trans (Nat.mul_le_mul_left _ hf))
    _ = 8 * q ^ 2 * (graphK k r ℓ ε a b f).card := by ring

end CapAssembly

section CapMain

/-- Prime window for the cap `2k`: `p ≥ 4r`, `p^(2k) ≥ 4 r^(2k+1)` and
`p² ≤ 100 r^(2 + 1/k)`. -/
lemma exists_prime_windowK (k r : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ p : ℕ, p.Prime ∧ 4 * r ≤ p ∧ 4 * r ^ (2 * k + 1) ≤ p ^ (2 * k) ∧
      (p : ℝ) ^ 2 ≤ 100 * (r : ℝ) ^ ((2 : ℝ) + 1 / k) := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) ≤ r := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set x : ℝ := (r : ℝ) ^ ((1 : ℝ) + 1 / (2 * k)) with hx
  have hx1 : (r : ℝ) ≤ x := by
    calc (r : ℝ) = (r : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le hr1 (by
          have : (0 : ℝ) ≤ 1 / (2 * k) := by positivity
          linarith)
  have hxpos : (1 : ℝ) ≤ x := le_trans hr1 hx1
  have hx2k : x ^ (2 * k) = (r : ℝ) ^ (2 * k + 1) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hr0, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hxsq : x ^ 2 = (r : ℝ) ^ ((2 : ℝ) + 1 / k) := by
    rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul hr0]
    congr 1
    push_cast
    field_simp
  set m := ⌈4 * x⌉₊ with hm
  have hm1 : 4 * x ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < 4 * x + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm0 : m ≠ 0 := by
    intro h; rw [h] at hm1; push_cast at hm1; linarith
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m hm0
  have hmpR : (m : ℝ) < p := by exact_mod_cast hmp
  have hp2mR : (p : ℝ) ≤ 2 * m := by exact_mod_cast hp2m
  refine ⟨p, hp, ?_, ?_, ?_⟩
  · have : (4 * r : ℝ) < p := by linarith
    exact_mod_cast this.le
  · have h4x : (4 : ℝ) * r ^ (2 * k + 1) ≤ (4 * x) ^ (2 * k) := by
      rw [mul_pow, hx2k]
      have : (4 : ℝ) ≤ 4 ^ (2 * k) := by
        calc (4 : ℝ) = 4 ^ 1 := (pow_one _).symm
          _ ≤ 4 ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      have : (0 : ℝ) ≤ (r : ℝ) ^ (2 * k + 1) := by positivity
      nlinarith
    have : (4 * x) ^ (2 * k) ≤ (p : ℝ) ^ (2 * k) :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    have : (4 : ℝ) * r ^ (2 * k + 1) ≤ (p : ℝ) ^ (2 * k) := le_trans h4x this
    exact_mod_cast this
  · have hp10 : (p : ℝ) ≤ 10 * x := by linarith
    have : (p : ℝ) ^ 2 ≤ (10 * x) ^ 2 := pow_le_pow_left₀ (by positivity) hp10 _
    rw [mul_pow, hxsq] at this
    linarith

/-- **Extension (any fixed even cap).** For every `k ≥ 1`, `r ≥ 1` and `n`, there is an
`r`-uniform hypergraph `H` on `Fin n` in which every `(r+1)`-set contains an even number,
at most `2k`, of edges, and `|H| ≥ C(n, r) / (800 r^(1 + 1/k))`. For `k = 1` this is the
main theorem. -/
theorem frankl_furedi_even_cap_lower_bound (k r n : ℕ) (hk : 1 ≤ k) (hr : 1 ≤ r) :
    ∃ H : Finset (Finset (Fin n)),
      (∀ e ∈ H, e.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r + 1 →
        Even (H.filter (fun e => e ⊆ S)).card ∧ (H.filter (fun e => e ⊆ S)).card ≤ 2 * k) ∧
      (n.choose r : ℝ) / (800 * (r : ℝ) ^ ((1 : ℝ) + 1 / k)) ≤ H.card := by
  obtain ⟨p, hp, h4, hq, hpR⟩ := exists_prime_windowK k r hk hr
  have : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p) = p := ZMod.card p
  have h2F : (2 : ZMod p) ≠ 0 := by
    intro h2
    have := (ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h2)
    exact absurd (Nat.le_of_dvd (by decide) this) (by omega)
  obtain ⟨ℓ, ε, a, b, f, hbig⟩ := exists_large_graphK (α := Fin n) (F := ZMod p) k r
    (by rw [hcard]; exact h4) (by rw [hcard]; exact hq)
  rw [hcard, Fintype.card_fin] at hbig
  refine ⟨graphK k r ℓ ε a b f, fun e he => (mem_graphK.1 he).1, fun S hS => ?_, ?_⟩
  · rw [graphK_parent k r ℓ ε a b f hS]
    exact parent_even_le h2F hk ℓ ε a b f S
  · set G := (graphK k r ℓ ε a b f).card
    have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
    have hbigR : (r : ℝ) * n.choose r ≤ 8 * (p : ℝ) ^ 2 * G := by exact_mod_cast hbig
    have hG0 : (0 : ℝ) ≤ G := by positivity
    have hsplit : (r : ℝ) ^ ((2 : ℝ) + 1 / k) = r * (r : ℝ) ^ ((1 : ℝ) + 1 / k) := by
      rw [show (2 : ℝ) + 1 / k = 1 + (1 + 1 / k) by ring, Real.rpow_add hr0, Real.rpow_one]
    have hpos : (0 : ℝ) < 800 * (r : ℝ) ^ ((1 : ℝ) + 1 / k) := by positivity
    rw [div_le_iff₀ hpos]
    have h1 : (r : ℝ) * n.choose r ≤ r * (800 * (r : ℝ) ^ ((1 : ℝ) + 1 / k) * G) := by
      calc (r : ℝ) * n.choose r ≤ 8 * (p : ℝ) ^ 2 * G := hbigR
        _ ≤ 8 * (100 * (r : ℝ) ^ ((2 : ℝ) + 1 / k)) * G := by gcongr
        _ = r * (800 * (r : ℝ) ^ ((1 : ℝ) + 1 / k) * G) := by rw [hsplit]; ring
    have := le_of_mul_le_mul_left h1 hr0
    linarith

end CapMain

end FranklFurediZeroTwo
