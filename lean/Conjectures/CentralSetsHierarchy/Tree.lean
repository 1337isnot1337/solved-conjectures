import Conjectures.CentralSetsHierarchy.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.List

/-!
# One tree construction for all three examples

A *node* is a number `r` of a tree and the list of the rows chosen so far, the last row first. A
system `M` says which labels are active at each row and which columns a label may use there. Each
node gets a scale `L`, the product of `r + 1` and a power of four, that is much larger than
everything seen at nodes with a smaller code. The shift at a node is `2 * L`. Only rows divisible
by sixteen times the scale of the parent are admissible, so an output is congruent to its
truncation. This replaces the choice of polynomial inequalities in Section 2 of `PROOF.md`.
-/

open Polynomial Finset

namespace CentralSetsHierarchy

/-- Integer polynomials with zero constant term. -/
abbrev Pol0 := {P : ℤ[X] // P.eval 0 = 0}

/-- A label is a polynomial and a natural number, whose meaning depends on the system. -/
abbrev Label := Pol0 × ℕ

/-- A row of integers. Only finitely many entries are nonzero. -/
abbrev Row := ℕ →₀ ℤ

/-- `lab r n` are the labels active at row `n` of tree `r`; a label with second component `a` may
use the columns `col a n` there. -/
structure Sys where
  lab : ℕ → ℕ → Finset Label
  col : ℕ → ℕ → Finset ℕ

/-- An injective numbering of the nodes with parents before children. -/
def code (r : ℕ) (v : List Row) : ℕ := Nat.pair r (Encodable.encode v)

theorem code_lt (r : ℕ) (y : Row) (v : List Row) : code r v < code r (y :: v) := by
  apply Nat.pair_lt_pair_right
  rw [Encodable.encode_list_cons]
  exact Nat.lt_succ_of_le (Nat.right_le_pair _ _)

theorem code_inj {r r' : ℕ} {v v' : List Row} (h : code r v = code r' v') : r = r' ∧ v = v' := by
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  exact ⟨h1, Encodable.encode_injective h2⟩

/-- The output of a pair (sum of shifts, sum of entries) for a label. -/
def val (l : Label) (p : ℤ × ℤ) : ℤ := p.1 + l.1.1.eval p.2

section defs

variable (M : Sys) (g : ℕ → ℕ) (r : ℕ)

/-- All pairs (sum of shifts, sum of entries) available for the label `l` at a node, when `g`
gives the scales. -/
noncomputable def E (l : Label) : List Row → Finset (ℤ × ℤ)
  | [] => {(0, 0)}
  | y :: v => E l v ∪ if l ∈ M.lab r v.length then
      (E l v ×ˢ M.col l.2 v.length).image
        fun q => (q.1.1 + 2 * (g (code r (y :: v)) : ℤ), q.1.2 + y q.2) else ∅

/-- The outputs for the label `l` that use the last row. -/
def New (l : Label) : List Row → ℤ → Prop
  | [], _ => False
  | y :: v, x => l ∈ M.lab r v.length ∧ ∃ p ∈ E M g r l v, ∃ j ∈ M.col l.2 v.length,
      x = 2 * (g (code r (y :: v)) : ℤ) + val l (p.1, p.2 + y j)

/-- The absolute values of the prospective outputs without the new shift, added up. -/
noncomputable def pros : List Row → ℕ
  | [] => 0
  | y :: v => ∑ l ∈ M.lab r v.length, ∑ q ∈ E M g r l v ×ˢ M.col l.2 v.length,
      (val l (q.1.1, q.1.2 + y q.2)).natAbs

/-- Every row is divisible by sixteen times the scale of its parent. -/
def Adm : List Row → Prop
  | [] => True
  | y :: v => Adm v ∧ ∀ j, (16 * (g (code r v) : ℤ)) ∣ y j

end defs

variable {M : Sys} {D : ℕ → ℕ} {L : ℕ → ℕ}

theorem mem_E_cons {g : ℕ → ℕ} {r : ℕ} {l : Label} {y : Row} {v : List Row} {p : ℤ × ℤ} :
    p ∈ E M g r l (y :: v) ↔ p ∈ E M g r l v ∨ (l ∈ M.lab r v.length ∧ ∃ q ∈ E M g r l v,
      ∃ j ∈ M.col l.2 v.length, p = (q.1 + 2 * (g (code r (y :: v)) : ℤ), q.2 + y j)) := by
  rw [E, Finset.mem_union]
  refine or_congr_right ?_
  split_ifs with h
  · simp only [h, true_and, Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨a, b, j, ⟨h1, h2⟩, rfl⟩
      exact ⟨a, b, h1, j, h2, rfl⟩
    · rintro ⟨a, b, h1, j, h2, rfl⟩
      exact ⟨a, b, j, ⟨h1, h2⟩, rfl⟩
  · simp [h]

/-- A label is active somewhere if it has an output. -/
theorem New.lab {r : ℕ} {l : Label} {v : List Row} {x : ℤ} (hx : New M L r l v x) :
    ∃ n, l ∈ M.lab r n := by
  cases v with
  | nil => exact hx.elim
  | cons y v => exact ⟨_, hx.1⟩

/-! ### Existence of the scales -/

/-- What is needed of the scales. `D` prescribes a lower bound depending on the depth. -/
structure Scale (M : Sys) (D L : ℕ → ℕ) : Prop where
  pow : ∀ r v, ∃ e, L (code r v) = (r + 1) * 4 ^ e
  dep : ∀ r (v : List Row), D v.length ≤ L (code r v)
  lt : ∀ c c', c < c' → 40 * L c < L c'
  pros : ∀ r y v, ∀ l ∈ M.lab r v.length, ∀ p ∈ E M L r l v, ∀ j ∈ M.col l.2 v.length,
    40 * |val l (p.1, p.2 + y j)| ≤ L (code r (y :: v))

theorem E_congr {g g' : ℕ → ℕ} {r : ℕ} (l : Label) (v : List Row)
    (h : ∀ i ≤ code r v, g i = g' i) : E M g r l v = E M g' r l v := by
  induction v with
  | nil => rfl
  | cons y v ih =>
    rw [E, E, ih fun i hi => h i (hi.trans (code_lt r y v).le), h _ le_rfl]

theorem pros_congr {g g' : ℕ → ℕ} {r : ℕ} (v : List Row)
    (h : ∀ i < code r v, g i = g' i) : pros M g r v = pros M g' r v := by
  cases v with
  | nil => rfl
  | cons y v =>
    simp only [pros]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [E_congr l v fun i hi => h i (hi.trans_lt (code_lt r y v))]

theorem exists_rec (F : ℕ → (ℕ → ℕ) → ℕ)
    (hF : ∀ n g g', (∀ i < n, g i = g' i) → F n g = F n g') : ∃ L : ℕ → ℕ, ∀ n, L n = F n L := by
  let L : ℕ → ℕ := fun n => Nat.strongRec (motive := fun _ => ℕ)
    (fun n ih => F n fun i => if h : i < n then ih i h else 0) n
  refine ⟨L, fun n => ?_⟩
  have : L n = F n fun i => if i < n then L i else 0 := by
    simp only [L]
    rw [Nat.strongRec_eq]
    simp only [dite_eq_ite]
  rw [this]
  exact hF n _ _ fun i hi => by simp [hi]

theorem exists_scale (M : Sys) (D : ℕ → ℕ) : ∃ L, Scale M D L := by
  classical
  let nd : ℕ → List Row := fun c => (Encodable.decode (Nat.unpair c).2).getD []
  have hnd : ∀ r v, nd (code r v) = v := fun r v => by simp [nd, code]
  have hr : ∀ r v, (Nat.unpair (code r v)).1 = r := fun r v => by simp [code]
  let F : ℕ → (ℕ → ℕ) → ℕ := fun c g =>
    if code (Nat.unpair c).1 (nd c) = c then
      ((Nat.unpair c).1 + 1) * 4 ^ (D (nd c).length + 40 * pros M g (Nat.unpair c).1 (nd c) +
        40 * ∑ i ∈ range c, g i)
    else 40 * ∑ i ∈ range c, g i + 1
  obtain ⟨L, hL⟩ := exists_rec F fun n g g' h => by
    have h1 : ∑ i ∈ range n, g i = ∑ i ∈ range n, g' i :=
      Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.1 hi)
    simp only [F]
    split_ifs with hc
    · rw [h1, pros_congr _ fun i hi => h i (hc ▸ hi)]
    · rw [h1]
  have key : ∀ r v, L (code r v) = (r + 1) * 4 ^ (D v.length + 40 * pros M L r v +
      40 * ∑ i ∈ range (code r v), L i) := fun r v => by
    rw [hL]; simp only [F, hnd, hr, ite_true]
  have big : ∀ r v, D v.length + 40 * pros M L r v + 40 * ∑ i ∈ range (code r v), L i
      < L (code r v) := fun r v => by
    rw [key]
    exact (Nat.lt_pow_self (by norm_num)).trans_le (Nat.le_mul_of_pos_left _ (Nat.succ_pos r))
  refine ⟨L, fun r v => ⟨_, key r v⟩, fun r v => by have := big r v; omega, fun c c' hc => ?_,
    fun r y v l hl p hp j hj => ?_⟩
  · have h1 : L c ≤ ∑ i ∈ range c', L i :=
      Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_range.2 hc)
    have h2 : 40 * ∑ i ∈ range c', L i < L c' := by
      by_cases h : code (Nat.unpair c').1 (nd c') = c'
      · have := big (Nat.unpair c').1 (nd c')
        rw [h] at this; omega
      · rw [hL c']; simp only [F, h, ite_false]; omega
    omega
  · have h1 : (val l (p.1, p.2 + y j)).natAbs ≤ pros M L r (y :: v) := by
      refine le_trans ?_ (Finset.single_le_sum (f := fun l => ∑ q ∈ E M L r l v ×ˢ
        M.col l.2 v.length, (val l (q.1.1, q.1.2 + y q.2)).natAbs) (fun i _ => Nat.zero_le _) hl)
      exact Finset.single_le_sum (f := fun q : (ℤ × ℤ) × ℕ =>
        (val l (q.1.1, q.1.2 + y q.2)).natAbs) (fun i _ => Nat.zero_le _)
        (Finset.mem_product.2 ⟨hp, hj⟩ : (p, j) ∈ _)
    have h2 := big r (y :: v)
    rw [Int.abs_eq_natAbs]
    omega

/-! ### Consequences for a fixed scale -/

/-- Evaluations of integer polynomials at congruent points are congruent. -/
theorem val_congr {l : Label} {m a u z : ℤ} (hz : m ∣ z) :
    m ∣ val l (a, u + z) - val l (a, u) := by
  have := (sub_dvd_eval_sub (u + z) u l.1.1)
  simp only [val, add_sub_add_left_eq_sub]
  exact (hz.trans ⟨1, by ring⟩).trans this

namespace Scale

variable (h : Scale M D L)
include h

theorem pos (r : ℕ) (v : List Row) : 0 < L (code r v) := by
  obtain ⟨e, he⟩ := h.pow r v
  rw [he]; positivity

theorem le_self (c : ℕ) : c ≤ L c := by
  induction c with
  | zero => exact Nat.zero_le _
  | succ c ih => have := h.lt c (c + 1) (Nat.lt_succ_self c); omega

theorem dvd_scale (r : ℕ) (v : List Row) : r + 1 ∣ L (code r v) := by
  obtain ⟨e, he⟩ := h.pow r v
  exact ⟨_, he⟩

/-- Later scales in the same tree are divisible by sixteen times the earlier ones. -/
theorem dvd_of_lt {r : ℕ} {v w : List Row} (hvw : code r v < code r w) :
    16 * L (code r v) ∣ L (code r w) := by
  obtain ⟨e, he⟩ := h.pow r v
  obtain ⟨e', he'⟩ := h.pow r w
  have h1 := h.lt _ _ hvw
  rw [he, he'] at h1 ⊢
  have h2 : 4 ^ (e + 2) < 4 ^ e' := by
    have : (r + 1) * 4 ^ (e + 2) < (r + 1) * 4 ^ e' := by
      calc (r + 1) * 4 ^ (e + 2) = 16 * ((r + 1) * 4 ^ e) := by ring
        _ ≤ 40 * ((r + 1) * 4 ^ e) := Nat.mul_le_mul_right _ (by norm_num)
        _ < _ := h1
    exact Nat.lt_of_mul_lt_mul_left this
  have h3 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
  have : 16 * ((r + 1) * 4 ^ e) = (r + 1) * 4 ^ (e + 2) := by ring
  rw [this]
  exact Nat.mul_dvd_mul_left _ (pow_dvd_pow 4 h3.le)

/-- New outputs lie between `1.9 L` and `2.1 L`. -/
theorem new_bounds {r : ℕ} {l : Label} {v : List Row} {x : ℤ} (hx : New M L r l v x) :
    19 * (L (code r v) : ℤ) ≤ 10 * x ∧ 10 * x ≤ 21 * (L (code r v) : ℤ) := by
  cases v with
  | nil => exact hx.elim
  | cons y v =>
    obtain ⟨hl, p, hp, j, hj, rfl⟩ := hx
    have := h.pros r y v l hl p hp j hj
    have h1 := le_abs_self (val l (p.1, p.2 + y j))
    have h2 := neg_abs_le (val l (p.1, p.2 + y j))
    constructor <;> linarith

omit h in
theorem val_new {g : ℕ → ℕ} {r : ℕ} {l : Label} {y : Row} {v : List Row} {q : ℤ × ℤ} {j : ℕ}
    (hl : l ∈ M.lab r v.length) (hq : q ∈ E M g r l v) (hj : j ∈ M.col l.2 v.length) :
    New M g r l (y :: v) (val l (q.1 + 2 * (g (code r (y :: v)) : ℤ), q.2 + y j)) :=
  ⟨hl, q, hq, j, hj, by simp only [val]; ring⟩

theorem val_bounds {r : ℕ} {l : Label} {v : List Row} {p : ℤ × ℤ} (hp : p ∈ E M L r l v) :
    0 ≤ val l p ∧ 10 * val l p ≤ 21 * (L (code r v) : ℤ) := by
  induction v generalizing p with
  | nil =>
    obtain rfl := Finset.mem_singleton.1 hp
    simp [val, l.1.2]
  | cons y v ih =>
    rcases mem_E_cons.1 hp with hp | ⟨hl, q, hq, j, hj, rfl⟩
    · have := h.lt _ _ (code_lt r y v)
      have := ih hp
      omega
    · have := h.new_bounds (val_new (y := y) hl hq hj)
      omega

/-- If new outputs satisfy `x₁ + x₃ = 2 x₂` then so do their truncations. -/
theorem old_ap {r : ℕ} {l : Label} {y : Row} {v : List Row} (hy : Adm L r (y :: v))
    {p q s : ℤ × ℤ} (hp : p ∈ E M L r l v) (hq : q ∈ E M L r l v) (hs : s ∈ E M L r l v)
    {i j k : ℕ} (he : val l (p.1, p.2 + y i) + val l (s.1, s.2 + y k) =
      2 * val l (q.1, q.2 + y j)) :
    val l p + val l s = 2 * val l q := by
  have h1 := val_congr (l := l) (a := p.1) (u := p.2) (hy.2 i)
  have h2 := val_congr (l := l) (a := q.1) (u := q.2) (hy.2 j)
  have h3 := val_congr (l := l) (a := s.1) (u := s.2) (hy.2 k)
  have h4 : (16 * (L (code r v) : ℤ)) ∣ val l p + val l s - 2 * val l q := by
    have := (dvd_sub (dvd_mul_of_dvd_right h2 2) (dvd_add h1 h3))
    convert this using 1
    simp only [Prod.mk.eta]
    linarith
  have b1 := h.val_bounds hp
  have b2 := h.val_bounds hq
  have b3 := h.val_bounds hs
  have hL := h.pos r v
  have := Int.eq_zero_of_abs_lt_dvd h4 (by rw [abs_lt]; constructor <;> linarith)
  linarith

/-- If two new outputs are equal then so are their truncations. -/
theorem old_eq {r : ℕ} {l : Label} {y : Row} {v : List Row} (hy : Adm L r (y :: v))
    {p q : ℤ × ℤ} (hp : p ∈ E M L r l v) (hq : q ∈ E M L r l v)
    {i j : ℕ} (he : val l (p.1, p.2 + y i) = val l (q.1, q.2 + y j)) : val l p = val l q := by
  have := h.old_ap hy hp hq hq (i := i) (j := j) (k := j) (by linarith)
  linarith

/-- Equal outputs at a node are both inherited or both new with equal truncations. -/
theorem eq_cases {r : ℕ} {l : Label} {y : Row} {v : List Row} (hy : Adm L r (y :: v))
    {p q : ℤ × ℤ} (hp : p ∈ E M L r l (y :: v)) (hq : q ∈ E M L r l (y :: v))
    (he : val l p = val l q) :
    (p ∈ E M L r l v ∧ q ∈ E M L r l v) ∨ ∃ p' ∈ E M L r l v, ∃ q' ∈ E M L r l v,
      val l p' = val l q' ∧ ∃ i ∈ M.col l.2 v.length, ∃ j ∈ M.col l.2 v.length,
        p = (p'.1 + 2 * (L (code r (y :: v)) : ℤ), p'.2 + y i) ∧
        q = (q'.1 + 2 * (L (code r (y :: v)) : ℤ), q'.2 + y j) := by
  have hlt := h.lt _ _ (code_lt r y v)
  rcases mem_E_cons.1 hp with hp | ⟨hl, p', hp', i, hi, rfl⟩ <;>
    rcases mem_E_cons.1 hq with hq | ⟨hl, q', hq', j, hj, rfl⟩
  · exact Or.inl ⟨hp, hq⟩
  · have h1 := h.val_bounds hp
    have h2 := h.new_bounds (val_new (y := y) hl hq' hj)
    omega
  · have h1 := h.val_bounds hq
    have h2 := h.new_bounds (val_new (y := y) hl hp' hi)
    omega
  · refine Or.inr ⟨p', hp', q', hq', h.old_eq hy hp' hq' (i := i) (j := j) ?_,
      i, hi, j, hj, rfl, rfl⟩
    simp only [val] at he ⊢
    linarith

/-- Two outputs at different nodes are far apart. -/
theorem far {r r' : ℕ} {l l' : Label} {v v' : List Row} {x x' : ℤ} (hx : New M L r l v x)
    (hx' : New M L r' l' v' x') (hne : code r v ≠ code r' v') : 0 < x ∧ x ≤ 2 * |x - x'| := by
  have b := h.new_bounds hx
  have b' := h.new_bounds hx'
  have hL := h.pos r v
  have h1 := le_abs_self (x - x')
  have h2 := neg_abs_le (x - x')
  refine ⟨by omega, ?_⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have := h.lt _ _ hlt
    omega
  · have := h.lt _ _ hlt
    omega

/-- Three outputs in arithmetic progression belong to the same node. -/
theorem same_node {r₁ r₂ r₃ : ℕ} {l₁ l₂ l₃ : Label} {v₁ v₂ v₃ : List Row} {x₁ x₂ x₃ : ℤ}
    (h₁ : New M L r₁ l₁ v₁ x₁) (h₂ : New M L r₂ l₂ v₂ x₂) (h₃ : New M L r₃ l₃ v₃ x₃)
    (he : x₁ + x₃ = 2 * x₂) :
    code r₁ v₁ = code r₂ v₂ ∧ code r₃ v₃ = code r₂ v₂ := by
  have b₁ := h.new_bounds h₁
  have b₂ := h.new_bounds h₂
  have b₃ := h.new_bounds h₃
  have p₁ := h.pos r₁ v₁
  have p₂ := h.pos r₂ v₂
  have p₃ := h.pos r₃ v₃
  rcases lt_trichotomy (code r₁ v₁) (code r₂ v₂) with a | a | a <;>
  rcases lt_trichotomy (code r₃ v₃) (code r₂ v₂) with c | c | c <;>
  rcases lt_trichotomy (code r₁ v₁) (code r₃ v₃) with d | d | d <;>
  first
  | exact ⟨a, c⟩
  | (exfalso
     first | have a := h.lt _ _ a | have a := congrArg L a
     first | have c := h.lt _ _ c | have c := congrArg L c
     first | have d := h.lt _ _ d | have d := congrArg L d
     omega)

/-- Every output in tree `r` is divisible by `r + 1`. -/
theorem dvd_E {r : ℕ} {l : Label} {v : List Row} (hv : Adm L r v) {p : ℤ × ℤ}
    (hp : p ∈ E M L r l v) : ((r + 1 : ℕ) : ℤ) ∣ p.1 ∧ ((r + 1 : ℕ) : ℤ) ∣ p.2 := by
  induction v generalizing p with
  | nil => obtain rfl := Finset.mem_singleton.1 hp; simp
  | cons y v ih =>
    rcases mem_E_cons.1 hp with hp | ⟨-, q, hq, j, -, rfl⟩
    · exact ih hv.1 hp
    · obtain ⟨h1, h2⟩ := ih hv.1 hq
      have h3 := Int.natCast_dvd_natCast.2 (h.dvd_scale r (y :: v))
      have h4 := Int.natCast_dvd_natCast.2 (h.dvd_scale r v)
      exact ⟨dvd_add h1 (dvd_mul_of_dvd_right h3 _),
        dvd_add h2 ((dvd_mul_of_dvd_right h4 _).trans (hv.2 j))⟩

theorem dvd_new {r : ℕ} {l : Label} {v : List Row} (hv : Adm L r v) {x : ℤ}
    (hx : New M L r l v x) : ((r + 1 : ℕ) : ℤ) ∣ x := by
  cases v with
  | nil => exact hx.elim
  | cons y v =>
    obtain ⟨hl, p, hp, j, hj, rfl⟩ := hx
    have h3 := h.dvd_E hv (mem_E_cons.2 (Or.inr ⟨hl, p, hp, j, hj, rfl⟩))
    have h4 := val_congr (l := l) (a := 0) (u := 0) h3.2
    simp only [val, zero_add, l.1.2, sub_zero] at h4 h3 ⊢
    have := dvd_add h3.1 h4
    convert this using 1
    ring

end Scale

/-! ### The set and its paths -/

/-- The union of the new outputs at all admissible nodes. -/
def outputs (M : Sys) (L : ℕ → ℕ) : Set ℤ := {x | ∃ r l v, Adm L r v ∧ New M L r l v x}

theorem Scale.outputs_pos (h : Scale M D L) : outputs M L ⊆ Set.Ici 1 := by
  rintro x ⟨r, l, v, -, hx⟩
  have := h.new_bounds hx
  have := h.pos r v
  simp only [Set.mem_Ici]; omega

/-- A block of indices from `s` on with all of the first `K` column sums divisible by `q`. -/
theorem exists_block (q : ℕ) (hq : 0 < q) (K s : ℕ) (f : ℕ → ℕ → ℤ) :
    ∃ H : Finset ℕ, H.Nonempty ∧ (∀ t ∈ H, s ≤ t) ∧ ∀ j < K, (q : ℤ) ∣ ∑ t ∈ H, f j t := by
  have : NeZero q := ⟨hq.ne'⟩
  obtain ⟨a, b, hne, hab⟩ := Finite.exists_ne_map_eq_of_infinite
    fun (m : ℕ) (j : Fin K) => ((∑ t ∈ Ico s (s + m), f j t : ℤ) : ZMod q)
  wlog hlt : a < b generalizing a b
  · exact this b a hne.symm hab.symm (by omega)
  refine ⟨Ico (s + a) (s + b), by simp [hlt], fun t ht => by
    have := (Finset.mem_Ico.1 ht).1; omega, fun j hj => ?_⟩
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h1 := congrFun hab ⟨j, hj⟩
  have h2 := Finset.sum_Ico_consecutive (f j) (Nat.le_add_right s a)
    (Nat.add_le_add_left hlt.le s)
  simp only at h1
  rw [← h2] at h1
  push_cast at h1 ⊢
  simpa using h1

/-- An infinite path in tree `r` whose rows are block sums of the given columns. At row `n` the
first `K n` columns are used. -/
theorem exists_path (h : Scale M D L) (r : ℕ) (K : ℕ → ℕ) (f : ℕ → ℕ → ℤ) :
    ∃ (H : ℕ → Finset ℕ) (y : ℕ → Row) (v : ℕ → List Row), Successive H ∧ v 0 = [] ∧
      (∀ n, v (n + 1) = y n :: v n) ∧ (∀ n, Adm L r (v n)) ∧
      ∀ n, ∀ j < K n, y n j = ∑ t ∈ H n, f j t := by
  classical
  have step : ∀ (n s : ℕ) (v : List Row), ∃ (H : Finset ℕ) (y : Row), H.Nonempty ∧
      (∀ t ∈ H, s ≤ t) ∧ (∀ j, (16 * (L (code r v) : ℤ)) ∣ y j) ∧
      ∀ j < K n, y j = ∑ t ∈ H, f j t := by
    intro n s v
    obtain ⟨H, h1, h2, h3⟩ := exists_block (16 * L (code r v))
      (Nat.mul_pos (by norm_num) (h.pos r v)) (K n) s f
    refine ⟨H, Finsupp.onFinset (range (K n)) (fun j => if j < K n then ∑ t ∈ H, f j t else 0)
      (fun j hj => by by_contra hc; simp_all), h1, h2, fun j => ?_, fun j hj => ?_⟩
    · rw [Finsupp.onFinset_apply]
      split_ifs with hj
      · exact_mod_cast h3 j hj
      · exact dvd_zero _
    · rw [Finsupp.onFinset_apply, ite_eq_left hj]
  choose H y h1 h2 h3 h4 using step
  -- the state is the first free index and the current node
  let st : ℕ → ℕ × List Row := fun n => Nat.rec (0, [])
    (fun n s => ((H n s.1 s.2).sup id + 1, y n s.1 s.2 :: s.2)) n
  have hst : ∀ n, st (n + 1) = ((H n (st n).1 (st n).2).sup id + 1,
    y n (st n).1 (st n).2 :: (st n).2) := fun n => rfl
  have hle : ∀ n, ∀ t ∈ H n (st n).1 (st n).2, t < (st (n + 1)).1 := fun n t ht => by
    rw [hst]; exact Nat.lt_succ_of_le (Finset.le_sup (f := id) ht)
  have hmono : Monotone fun n => (st n).1 := monotone_nat_of_le_succ fun n => by
    obtain ⟨t, ht⟩ := h1 n (st n).1 (st n).2
    exact (h2 _ _ _ t ht).trans (hle n t ht).le
  refine ⟨fun n => H n (st n).1 (st n).2, fun n => y n (st n).1 (st n).2, fun n => (st n).2,
    ⟨fun n => h1 _ _ _, fun m n hmn s hs t ht => ?_⟩, rfl, fun n => rfl, fun n => ?_,
    fun n => h4 _ _ _⟩
  · exact ((hle m s hs).trans_le (hmono hmn)).trans_le (h2 _ _ _ t ht)
  · induction n with
    | zero => trivial
    | succ n ih => exact ⟨ih, h3 _ _ _⟩

/-- All nonempty finite selections along a path are outputs. -/
theorem path_mem {r : ℕ} {y : ℕ → Row} {v : ℕ → List Row} (h0 : v 0 = [])
    (hv : ∀ n, v (n + 1) = y n :: v n) (hA : ∀ n, Adm L r (v n)) (l : Label) (j : ℕ → ℕ)
    (I : Finset ℕ) (hI : I.Nonempty) (hl : ∀ n ∈ I, l ∈ M.lab r n ∧ j n ∈ M.col l.2 n) :
    val l (∑ n ∈ I, 2 * (L (code r (v (n + 1))) : ℤ), ∑ n ∈ I, y n (j n)) ∈ outputs M L := by
  classical
  have hlen : ∀ n, (v n).length = n := by
    intro n
    induction n with
    | zero => rw [h0]; rfl
    | succ n ih => rw [hv, List.length_cons, ih]
  have key : ∀ N, ∀ J : Finset ℕ, (∀ n ∈ J, n < N) →
      (∀ n ∈ J, l ∈ M.lab r n ∧ j n ∈ M.col l.2 n) →
      (∑ n ∈ J, 2 * (L (code r (v (n + 1))) : ℤ), ∑ n ∈ J, y n (j n)) ∈ E M L r l (v N) := by
    intro N
    induction N with
    | zero =>
      intro J hJ _
      obtain rfl : J = ∅ := Finset.eq_empty_of_forall_notMem fun n hn => by
        have := hJ n hn; omega
      rw [h0]; exact Finset.mem_singleton_self _
    | succ N ih =>
      intro J hJ hJl
      rw [hv, mem_E_cons]
      by_cases hN : N ∈ J
      · right
        rw [hlen, ← hv]
        refine ⟨(hJl N hN).1, _, ih (J.erase N) (fun n hn => ?_)
          (fun n hn => hJl n (Finset.mem_of_mem_erase hn)), j N, (hJl N hN).2, ?_⟩
        · have := hJ n (Finset.mem_of_mem_erase hn)
          have := Finset.ne_of_mem_erase hn
          omega
        · rw [Finset.sum_erase_add _ _ hN, Finset.sum_erase_add _ _ hN]
      · refine Or.inl (ih J (fun n hn => ?_) hJl)
        have := hJ n hn
        have : n ≠ N := fun h => hN (h ▸ hn)
        omega
  have hm := I.max'_mem hI
  refine ⟨r, l, v (I.max' hI + 1), hA _, ?_⟩
  have h1 := key (I.max' hI) (I.erase (I.max' hI)) (fun n hn => lt_of_le_of_ne
    (I.le_max' n (Finset.mem_of_mem_erase hn)) (Finset.ne_of_mem_erase hn))
    fun n hn => hl n (Finset.mem_of_mem_erase hn)
  have h2 := Scale.val_new (y := y (I.max' hI)) (by rw [hlen]; exact (hl _ hm).1) h1
    (by rw [hlen]; exact (hl _ hm).2)
  rw [← hv] at h2
  simp only at h2
  rwa [Finset.sum_erase_add _ _ hm, Finset.sum_erase_add _ _ hm] at h2

end CentralSetsHierarchy
