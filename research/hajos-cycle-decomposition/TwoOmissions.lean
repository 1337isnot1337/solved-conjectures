import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Two-block cuts in the weighted Hajós reduction. The trace retains every vertex
of an apex path, including its single vertex when the two attachments coincide. -/

namespace TwoOmissions

open Finset
variable {V I E L : Type}

inductive Trace (V : Type) where
  | stop (v : V)
  | step (v : V) (tail : Trace V)

def hit (c d : Bool) : ℕ := if d = c then 1 else 0

namespace Trace

def first : Trace V → V
  | stop v | step v _ => v

def last : Trace V → V
  | stop v => v
  | step _ q => q.last

def vertices : Trace V → List V
  | stop v => [v]
  | step v q => v :: q.vertices

theorem first_mem (q : Trace V) : q.first ∈ q.vertices := by cases q <;> simp [first,vertices]

variable (side : V → Bool)

def changes : Trace V → ℕ
  | stop _ => 0
  | step v q => (if side v = side q.first then 0 else 1) + changes q

def inside (c : Bool) (q : Trace V) : Prop :=
  ∀ v ∈ q.vertices, side v = c

def ends (c : Bool) (q : Trace V) : ℕ :=
  hit c (side q.first) + hit c (side q.last)

/-- Charge both ends if a path leaves the block and returns. -/
theorem charge (c : Bool) (q : Trace V) (h : ¬q.inside side c) :
    q.ends side c ≤ q.changes side := by
  induction q with
  | stop v =>
    have hv : side v ≠ c := fun hv => h (by simp [inside,vertices,hv])
    simp [ends,first,last,changes,hit,hv]
  | step v q ih =>
    change hit c (side v) + hit c (side q.last) ≤
        (if side v = side q.first then 0 else 1) + q.changes side
    by_cases hv : q.inside side c
    · have hh : side v ≠ c := by
        intro he
        apply h
        simpa only [inside,vertices,List.forall_mem_cons] using And.intro he hv
      have hf := hv _ q.first_mem
      simp only [hit, hf, ite_eq_right hh]
      split <;> omega
    · have le : hit c (side v) ≤
          (if side v = side q.first then 0 else 1) + hit c (side q.first) := by
        by_cases he : side v = side q.first
        · simp [he]
        · simp only [hit, ite_eq_right he]
          split <;> split <;> omega
      specialize ih hv
      unfold ends at ih
      omega

end Trace

variable [Fintype I]

/-- The crossing occurrences can be tagged by distinct interblock edges. -/
abbrev Tags (side : V → Bool) (p : I → Trace V) (E : Type) :=
  (Σ i, Fin ((p i).changes side)) ↪ E

theorem select [Fintype E] (side : V → Bool) (p : I → Trace V)
    (tags : Tags side p E) (cap : Fintype.card E < Fintype.card I)
    (bal : ∀ c, ∑ i, (p i).ends side c = Fintype.card I) :
    ∃ i j, i ≠ j ∧ (p i).inside side false ∧ (p j).inside side true ∧
      (p i).vertices.Disjoint (p j).vertices := by
  have count := Fintype.card_le_of_embedding tags
  simp only [Fintype.card_sigma, Fintype.card_fin] at count
  have found (c : Bool) : ∃ i, (p i).inside side c := by
    by_contra hn
    have le := sum_le_sum (s := univ) fun i _ =>
      (p i).charge side c (fun hi => hn ⟨i,hi⟩)
    rw [bal] at le
    exact (not_lt_of_ge (le.trans count)) cap
  obtain ⟨i,hi⟩ := found false
  obtain ⟨j,hj⟩ := found true
  have hd : (p i).vertices.Disjoint (p j).vertices := by
    apply List.disjoint_left.mpr
    intro x hx hy
    exact Bool.false_ne_true ((hi x hx).symm.trans (hj x hy))
  refine ⟨i,j,?_,hi,hj,hd⟩
  rintro rfl
  exact List.disjoint_left.mp hd (p i).first_mem (p i).first_mem

/-- The two labels of a pair can coincide on their shore only when they are in
the same block. At most one such coincidence leaves a usable internal pair
whenever the pairing is not all-cross. -/
theorem dichotomy (a b : I → Bool) (bad : I → Prop)
    (bal : ∀ c, ∑ i, (hit c (a i) + hit c (b i)) = Fintype.card I)
    (uniq : ∀ i j, bad i → bad j → i = j) :
    (∃ i, a i = b i ∧ ¬ bad i) ∨ ∀ i, a i ≠ b i := by
  by_cases good : ∃ i, a i = b i ∧ ¬ bad i
  · exact .inl good
  right
  have forced (i : I) (h : a i = b i) : bad i :=
    by_contra fun hn => good ⟨i,h,hn⟩
  intro i hi
  let c := !(a i)
  have hi0 : hit c (a i) + hit c (b i) < 1 := by
    rw [← hi]
    simp [hit,c]
  have le (j : I) (_ : j ∈ univ) : hit c (a j) + hit c (b j) ≤ 1 := by
    by_cases h : a j = b j
    · have he := uniq i j (forced i hi) (forced j h)
      subst j
      exact hi0.le
    · revert h
      generalize a j = x, b j = y
      cases x <;> cases y <;> cases c <;> decide
  have hlt := sum_lt_sum le ⟨i,mem_univ _,hi0⟩
  rw [bal] at hlt
  simp at hlt

variable [DecidableEq I] [Fintype L]

/-- Each block has one original label per pair and one end of every link.
Use the *same* equivalence in the two blocks. -/
def kept (i j : I) : Finset I := (univ.erase i).erase j

def mate (i j : I) (e : ↥(kept i j) ≃ L) : I ⊕ L → I ⊕ L
  | .inr l => .inl (e.symm l).val
  | .inl t =>
    if h : t ∈ kept i j then .inr (e ⟨t,h⟩)
    else if t = i then .inl j else .inl i

omit [Fintype L] in
theorem pairing (i j : I) (hne : i ≠ j) (e : ↥(kept i j) ≃ L) :
    Function.Involutive (mate i j e) ∧ (∀ x, mate i j e x ≠ x) ∧
    mate i j e (.inl i) = .inl j ∧
    ∀ r : ↥(kept i j), mate i j e (.inl r.val) = .inr (e r) := by
  have hi : mate i j e (.inl i) = .inl j := by simp [mate, kept]
  have hj : mate i j e (.inl j) = .inl i := by simp [mate, kept, hne.symm]
  have he (r : ↥(kept i j)) : mate i j e (.inl r.val) = .inr (e r) := by
    simp [mate, r.property]
  refine ⟨?_,?_,hi,he⟩
  · rintro (t|l)
    · by_cases ht : t ∈ kept i j
      · rw [he ⟨t,ht⟩]
        simp [mate]
      · simp [kept] at ht
        by_cases eq : t = j
        · subst t
          rw [hj,hi]
        · rw [ht eq,hi,hj]
    · change mate i j e (.inl (e.symm l).val) = _
      rw [he, e.apply_symm_apply]
  · rintro (t|l)
    · by_cases ht : t ∈ kept i j
      · rw [he ⟨t,ht⟩]
        simp
      · simp [kept] at ht
        by_cases eq : t = j
        · subst t
          simp [hj,hne]
        · rw [ht eq,hi]
          simp [hne.symm]
    · simp [mate]

/-- In the all-cross case, choose two disjoint paths and give the full
boundary pairing to use inside each minimum-cut block. -/
theorem repair [Fintype E] (side : V → Bool) (p : I → Trace V)
    (tags : Tags side p E) (k : 3 ≤ Fintype.card I)
    (cap : Fintype.card E = Fintype.card I - 2)
    (links : Fintype.card L = Fintype.card I - 2)
    (bal : ∀ c, ∑ i, (p i).ends side c = Fintype.card I) :
    ∃ i j, i ≠ j ∧ (p i).vertices.Disjoint (p j).vertices ∧
      ∃ e : ↥(kept i j) ≃ L, Function.Involutive (mate i j e) ∧
        (∀ x, mate i j e x ≠ x) ∧ mate i j e (.inl i) = .inl j ∧
        ∀ r : ↥(kept i j), mate i j e (.inl r.val) = .inr (e r) := by
  obtain ⟨i,j,hij,_,_,hd⟩ := select side p tags (by omega) bal
  have card : Fintype.card ↥(kept i j) = Fintype.card L := by
    rw [Fintype.card_coe, kept, card_erase_of_mem (by simp [hij.symm]),
        card_erase_of_mem (mem_univ i), card_univ]
    omega
  let e := Fintype.equivOfCardEq card
  exact ⟨i,j,hij,hd,e,pairing i j hij e⟩

omit [DecidableEq I] in
/-- With no two-block obstruction, any pair of distinct ends can be omitted. -/
theorem ordinary (k : 1 < Fintype.card I) (bad : I → Prop)
    (uniq : ∀ i j, bad i → bad j → i = j) : ∃ i, ¬bad i := by
  have hn := Fintype.one_lt_card_iff_nontrivial.mp k
  obtain ⟨i,j,hij⟩ := hn.exists_pair_ne
  by_cases h : bad i
  · exact ⟨j,fun hj => hij (uniq i j h hj)⟩
  · exact ⟨i,h⟩

/-- Count original labels u,v and links m in two minimum-cut blocks. -/
theorem block_counts (k u v m lam : ℕ) (cut : 2 * k = lam + 2)
    (parts : u + v = 2 * k) (left : u + m = lam) (right : v + m = lam) :
    u = k ∧ v = k ∧ m = k - 2 := by omega

def budget (x : ℕ) : ℕ := (x - 1) / 2

/-- z is the actual residual weight. Deleting routes may decrease it.
The apex partition uses k cycles meeting the apex and r untouched cycles. -/
theorem splice_bound (k x y g a d z r : ℕ) (hk : 3 ≤ k)
    (hy : 2 * k - 1 ≤ y) (ha : a ≤ 1)
    (hd : d = 1 ∨ d = 2) (hz : z ≤ y + d)
    (hr : r + k ≤ budget (x + 1 + a)) :
    x + 1 + a < x + y + g ∧ z < x + y + g ∧
      r + budget z + (k - d) ≤ budget (x + y + g) := by
  unfold budget at *
  omega

#print axioms ordinary
#print axioms block_counts
#print axioms dichotomy
#print axioms repair
#print axioms splice_bound

end TwoOmissions
