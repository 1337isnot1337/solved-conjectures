import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Algebra.Order.Group.Unbundled.Int
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.DeriveCountable
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Basic.Countable.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# The forest `X` and its labelled automorphisms

This file constructs the countable set `X` of Section 3 of the written proof.  Its elements are stored as
normal forms of terms: spine vertices `sp i m`, which are the elements `(i; a_m)`, the two points `one` and
`two` of `Ξ`, and children `y[x]` that are not of this form.  The function `ch y x` is the child `y[x]`, and
every element is a child in exactly one way (`ch_inj`, `ch_par_last`).  The file `Sequences` identifies `X`
with `I × 𝒱(X)`.

`PP` is the group `P` of the permutations that map parents to parents and `lab g y` is the label of `g` at `y`.
-/

namespace NonElementaryGroupWithoutSimpleSections

open Equiv

/-- The index set `I` of the components. -/
abbrev Ix : Type := ℤ × ℤ

/-- The index `i_*` of the component that contains `Ξ`. -/
def ist : Ix := (0, -1)

/-- Terms for the elements of `X`. -/
inductive Tm : Type
  | sp (i : Ix) (m : ℤ)
  | one
  | two
  | node (y x : Tm)
  deriving DecidableEq, Countable

/-- The pairs `(y, x)` for which `y[x]` is a spine vertex or an element of `Ξ`. -/
def Tm.Special (y x : Tm) : Prop :=
  (∃ i m, y = .sp i m ∧ x = .sp ist (-1)) ∨ (y = .sp ist 0 ∧ (x = .one ∨ x = .two))

/-- Normal forms. -/
def Tm.NF : Tm → Prop
  | .sp _ _ => True
  | .one => True
  | .two => True
  | .node y x => ¬ Tm.Special y x ∧ y.NF ∧ x.NF

/-- The set `X`. -/
@[ext] structure X : Type where
  /-- The normal form. -/
  val : Tm
  property : val.NF

instance : Countable X :=
  Function.Injective.countable (f := X.val) fun _ _ h => X.ext h

noncomputable instance : DecidableEq X := Classical.decEq _

namespace X

/-- The spine vertex `(i; a_m)`. -/
def sp (i : Ix) (m : ℤ) : X := ⟨.sp i m, trivial⟩

/-- The element `1` of `Ξ`. -/
def one : X := ⟨.one, trivial⟩

/-- The element `2` of `Ξ`. -/
def two : X := ⟨.two, trivial⟩

/-- The base point `o = (i_*; a_{-1})`. -/
def o : X := sp ist (-1)

/-- The vertex `* = (i_*; a_0)`. -/
def star : X := sp ist 0

/-- The pairs `(y, x)` for which `y[x]` is a spine vertex or an element of `Ξ`. -/
def Special (y x : X) : Prop := Tm.Special y.1 x.1

theorem special_iff {y x : X} :
    Special y x ↔ (∃ i m, y = sp i m ∧ x = o) ∨ (y = star ∧ (x = one ∨ x = two)) := by
  simp only [Special, Tm.Special, sp, o, star, one, two, X.ext_iff]

theorem sp_inj {i j : Ix} {m n : ℤ} : sp i m = sp j n ↔ i = j ∧ m = n := by
  rw [X.ext_iff]
  exact ⟨fun h => by injection h; constructor <;> assumption, by rintro ⟨rfl, rfl⟩; rfl⟩

theorem one_ne_sp {i : Ix} {m : ℤ} : one ≠ sp i m := fun h => by
  have := congrArg X.val h; cases this
theorem two_ne_sp {i : Ix} {m : ℤ} : two ≠ sp i m := fun h => by
  have := congrArg X.val h; cases this
theorem one_ne_two : one ≠ two := fun h => by
  have := congrArg X.val h; cases this

/-- The index of the component of a vertex. -/
def comp : X → Ix := fun x => go x.1
where go : Tm → Ix
  | .sp i _ => i
  | .one => ist
  | .two => ist
  | .node y _ => go y

/-- The height of a vertex. -/
def ht : X → ℤ := fun x => go x.1
where go : Tm → ℤ
  | .sp _ m => m
  | .one => -1
  | .two => -1
  | .node y _ => go y - 1

/-- The parent of a vertex. -/
def par : X → X
  | ⟨.sp i m, _⟩ => sp i (m + 1)
  | ⟨.one, _⟩ => star
  | ⟨.two, _⟩ => star
  | ⟨.node y _, h⟩ => ⟨y, h.2.1⟩

/-- The last entry of a vertex: `x` is the child of `par x` with index `last x`. -/
def last : X → X
  | ⟨.sp _ _, _⟩ => o
  | ⟨.one, _⟩ => one
  | ⟨.two, _⟩ => two
  | ⟨.node _ x, h⟩ => ⟨x, h.2.2⟩

open Classical in
/-- The child `y[x]` of `y`. -/
noncomputable def ch (y x : X) : X :=
  if h : Special y x then
    if x = one then one else if x = two then two else sp (comp y) (ht y - 1)
  else ⟨.node y.1 x.1, h, y.2, x.2⟩

theorem ch_spine (i : Ix) (m : ℤ) : ch (sp i m) o = sp i (m - 1) := by
  rw [ch, dite_eq_left (special_iff.2 (.inl ⟨i, m, rfl, rfl⟩)), ite_eq_right (show o ≠ one from one_ne_sp.symm),
    ite_eq_right (show o ≠ two from two_ne_sp.symm)]
  rfl

theorem ch_star_one : ch star one = one := by
  rw [ch, dite_eq_left (special_iff.2 (.inr ⟨rfl, .inl rfl⟩)), ite_eq_left rfl]

theorem ch_star_two : ch star two = two := by
  rw [ch, dite_eq_left (special_iff.2 (.inr ⟨rfl, .inr rfl⟩)), ite_eq_right one_ne_two.symm, ite_eq_left rfl]

theorem ch_star_o : ch star o = o := ch_spine _ _

theorem ch_generic {y x : X} (h : ¬ Special y x) : ch y x = ⟨.node y.1 x.1, h, y.2, x.2⟩ := by
  rw [ch, dite_eq_right h]

@[simp] theorem par_sp (i : Ix) (m : ℤ) : par (sp i m) = sp i (m + 1) := rfl
@[simp] theorem last_sp (i : Ix) (m : ℤ) : last (sp i m) = o := rfl
@[simp] theorem par_one : par one = star := rfl
@[simp] theorem par_two : par two = star := rfl

@[simp] theorem par_ch (y x : X) : par (ch y x) = y := by
  by_cases h : Special y x
  · rcases special_iff.1 h with ⟨i, m, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [ch_spine, par_sp, sub_add_cancel]
    · rw [ch_star_one, par_one]
    · rw [ch_star_two, par_two]
  · rw [ch_generic h]; rfl

@[simp] theorem last_ch (y x : X) : last (ch y x) = x := by
  by_cases h : Special y x
  · rcases special_iff.1 h with ⟨i, m, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [ch_spine, last_sp]
    · rw [ch_star_one]; rfl
    · rw [ch_star_two]; rfl
  · rw [ch_generic h]; rfl

/-- Every element of `X` is `y[x]` with `y = par z` and `x = last z`. -/
@[simp] theorem ch_par_last (z : X) : ch (par z) (last z) = z := by
  obtain ⟨t, ht⟩ := z
  cases t with
  | sp i m => exact (ch_spine i (m + 1)).trans (by rw [add_sub_cancel_right]; rfl)
  | one => exact ch_star_one
  | two => exact ch_star_two
  | node y x => exact ch_generic (y := ⟨y, ht.2.1⟩) (x := ⟨x, ht.2.2⟩) ht.1

/-- Every element of `X` is `y[x]` for at most one pair `(y, x)`. -/
theorem ch_inj {y x y' x' : X} : ch y x = ch y' x' ↔ y = y' ∧ x = x' :=
  ⟨fun h => ⟨by simpa using congrArg par h, by simpa using congrArg last h⟩, by rintro ⟨rfl, rfl⟩; rfl⟩

/-- Induction over `X`. -/
theorem ind {p : X → Prop} (h1 : ∀ i m, p (sp i m)) (h2 : p one) (h3 : p two)
    (h4 : ∀ y x, ¬ Special y x → p y → p x → p (ch y x)) (x : X) : p x := by
  obtain ⟨t, ht⟩ := x
  induction t with
  | sp i m => exact h1 i m
  | one => exact h2
  | two => exact h3
  | node y x ihy ihx =>
    have := h4 ⟨y, ht.2.1⟩ ⟨x, ht.2.2⟩ ht.1 (ihy ht.2.1) (ihx ht.2.2)
    rwa [ch_generic (y := ⟨y, ht.2.1⟩) (x := ⟨x, ht.2.2⟩) ht.1] at this

@[simp] theorem comp_sp (i : Ix) (m : ℤ) : comp (sp i m) = i := rfl
@[simp] theorem ht_sp (i : Ix) (m : ℤ) : ht (sp i m) = m := rfl
@[simp] theorem comp_one : comp one = ist := rfl
@[simp] theorem comp_two : comp two = ist := rfl
@[simp] theorem ht_one : ht one = -1 := rfl
@[simp] theorem ht_two : ht two = -1 := rfl
@[simp] theorem comp_o : comp o = ist := rfl
@[simp] theorem ht_o : ht o = -1 := rfl
@[simp] theorem comp_star : comp star = ist := rfl
@[simp] theorem ht_star : ht star = 0 := rfl

@[simp] theorem comp_ch (y x : X) : comp (ch y x) = comp y := by
  by_cases h : Special y x
  · rcases special_iff.1 h with ⟨i, m, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [ch_spine]; rfl
    · rw [ch_star_one]; rfl
    · rw [ch_star_two]; rfl
  · rw [ch_generic h]; rfl

@[simp] theorem ht_ch (y x : X) : ht (ch y x) = ht y - 1 := by
  by_cases h : Special y x
  · rcases special_iff.1 h with ⟨i, m, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [ch_spine]; rfl
    · rw [ch_star_one]; rfl
    · rw [ch_star_two]; rfl
  · rw [ch_generic h]; rfl

@[simp] theorem comp_par (x : X) : comp (par x) = comp x := by
  conv_rhs => rw [← ch_par_last x, comp_ch]

@[simp] theorem ht_par (x : X) : ht (par x) = ht x + 1 := by
  conv_rhs => rw [← ch_par_last x, ht_ch, sub_add_cancel]

@[simp] theorem comp_iter (n : ℕ) (x : X) : comp (par^[n] x) = comp x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', comp_par, ih]

@[simp] theorem ht_iter (n : ℕ) (x : X) : ht (par^[n] x) = ht x + n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ht_par, ih]; push_cast; ring

theorem iter_sp (n : ℕ) (i : Ix) (m : ℤ) : par^[n] (sp i m) = sp i (m + n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, par_sp]; push_cast; rw [add_assoc]

/-- All high ancestors of a vertex are spine vertices. -/
theorem exists_iter (x : X) : ∃ N : ℕ, ∀ n ≥ N, par^[n] x = sp (comp x) (ht x + n) := by
  have key : ∀ {x : X} {N : ℕ}, par^[N] x = sp (comp x) (ht x + N) →
      ∀ n ≥ N, par^[n] x = sp (comp x) (ht x + n) := by
    intro x N h n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_add_apply, h, iter_sp]; push_cast; congr 1; ring
  suffices ∃ N : ℕ, par^[N] x = sp (comp x) (ht x + N) from this.imp fun _ => key
  refine ind (p := fun x => ∃ N : ℕ, par^[N] x = sp (comp x) (ht x + N)) ?_ ?_ ?_ ?_ x
  · exact fun i m => ⟨0, by simp⟩
  · exact ⟨1, rfl⟩
  · exact ⟨1, rfl⟩
  · rintro y x - ⟨N, hN⟩ -
    refine ⟨N + 1, ?_⟩
    rw [Function.iterate_succ_apply, par_ch, hN, comp_ch, ht_ch]; push_cast; congr 1; ring

/-- Two vertices of the same component have a common high ancestor. -/
theorem exists_common (x : X) (M : ℤ) : ∃ n : ℕ, ∃ m ≥ M, par^[n] x = sp (comp x) m := by
  obtain ⟨N, hN⟩ := exists_iter x
  exact ⟨N + (M - ht x).toNat, _, by push_cast; have := Int.self_le_toNat (M - ht x); omega,
    hN _ (Nat.le_add_right _ _)⟩

end X

open X

/-! ### Recursion -/

/-- The function on `X` with given values on the spine and on `1`, `2` that maps `y[x]` to
`(value at y)[L y x (value at x)]`. -/
noncomputable def build (S : Ix → ℤ → X) (e1 e2 : X) (L : X → X → X → X) (x : X) : X := go x.1 x.2
where go : (t : Tm) → t.NF → X
  | .sp i m, _ => S i m
  | .one, _ => e1
  | .two, _ => e2
  | .node y x, h => ch (go y h.2.1) (L ⟨y, h.2.1⟩ ⟨x, h.2.2⟩ (go x h.2.2))

section Build

variable {S : Ix → ℤ → X} {e1 e2 : X} {L : X → X → X → X}

theorem build_sp (i : Ix) (m : ℤ) : build S e1 e2 L (sp i m) = S i m := rfl
theorem build_one : build S e1 e2 L one = e1 := rfl
theorem build_two : build S e1 e2 L two = e2 := rfl

theorem build_ch (h1 : ∀ i m, S i (m - 1) = ch (S i m) (L (sp i m) o (S ist (-1))))
    (h2 : e1 = ch (S ist 0) (L star one e1)) (h3 : e2 = ch (S ist 0) (L star two e2)) (y x : X) :
    build S e1 e2 L (ch y x) = ch (build S e1 e2 L y) (L y x (build S e1 e2 L x)) := by
  by_cases h : Special y x
  · rcases special_iff.1 h with ⟨i, m, rfl, rfl⟩ | ⟨rfl, rfl | rfl⟩
    · rw [ch_spine]; exact h1 i m
    · rw [ch_star_one]; exact h2
    · rw [ch_star_two]; exact h3
  · rw [ch_generic h]; rfl

end Build

/-- There is a map with prescribed labels `h` that maps the high spine vertices to prescribed spine vertices. -/
theorem exists_map (h : X → X → X) (M : Ix → ℤ) (π : Ix → Ix) (k : ℤ)
    (hM : ∀ i m, M i < m → h (sp i m) o = o) : ∃ g : X → X,
      (∀ y x, g (ch y x) = ch (g y) (h y x)) ∧ ∀ i m, M i ≤ m → g (sp i m) = sp (π i) (m + k) := by
  let S' : Ix → ℕ → X := fun i n => Nat.rec (sp (π i) (M i + k)) (fun n z => ch z (h (sp i (M i - n)) o)) n
  let S : Ix → ℤ → X := fun i m => if M i ≤ m then sp (π i) (m + k) else S' i (M i - m).toNat
  have hS : ∀ i m, S i (m - 1) = ch (S i m) (h (sp i m) o) := by
    intro i m
    rcases lt_trichotomy (M i) m with hm | hm | hm
    · simp only [S]
      rw [ite_eq_left (by omega), ite_eq_left hm.le, hM i m hm, ch_spine]; congr 1; ring
    · subst hm
      simp only [S]
      rw [ite_eq_right (by omega), ite_eq_left le_rfl, sub_sub_cancel]
      simp [S']
    · simp only [S]
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      obtain ⟨n, hn⟩ : ∃ n : ℕ, M i - m = n := ⟨(M i - m).toNat, by omega⟩
      have h1 : (M i - (m - 1)).toNat = n + 1 := by omega
      have h2 : (M i - m).toNat = n := by omega
      rw [h1, h2, show m = M i - n by omega]
  refine ⟨build S (ch (S ist 0) (h star one)) (ch (S ist 0) (h star two)) fun y x _ => h y x,
    build_ch hS rfl rfl, fun i m hm => ?_⟩
  rw [build_sp]
  exact ite_eq_left hm

/-! ### The group `P` and the labels -/

theorem inv_app {α : Type*} (g : Perm α) (x : α) : g⁻¹ (g x) = x := g.symm_apply_apply x
theorem app_inv {α : Type*} (g : Perm α) (x : α) : g (g⁻¹ x) = x := g.apply_symm_apply x


/-- The group `P` of all permutations of `X` that map parents to parents. -/
def PP : Subgroup (Perm X) where
  carrier := {g | ∀ x, g (par x) = par (g x)}
  one_mem' _ := rfl
  mul_mem' {a b} ha hb x := by rw [Perm.mul_apply, Perm.mul_apply, hb x, ha (b x)]
  inv_mem' {a} ha x := by
    refine (Equiv.symm_apply_eq a).2 ?_
    rw [ha, app_inv]

theorem mem_PP {g : Perm X} : g ∈ PP ↔ ∀ x, g (par x) = par (g x) := Iff.rfl

theorem map_par {g : Perm X} (hg : g ∈ PP) (x : X) : g (par x) = par (g x) := hg x

theorem map_iter {g : Perm X} (hg : g ∈ PP) (n : ℕ) (x : X) : g (par^[n] x) = par^[n] (g x) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_par hg, ih]

open Classical in
/-- The label of `g ∈ P` at the vertex `y`, with the value 1 for permutations outside `P`. -/
noncomputable def lab (g : Perm X) (y : X) : Perm X :=
  if hg : g ∈ PP then
    { toFun := fun x => last (g (ch y x))
      invFun := fun x => last (g⁻¹ (ch (g y) x))
      left_inv := fun x => by
        have h1 : ch (g y) (last (g (ch y x))) = g (ch y x) := by
          conv_rhs => rw [← ch_par_last (g (ch y x)), ← map_par hg, par_ch]
        dsimp only
        rw [h1, inv_app, last_ch]
      right_inv := fun x => by
        have h1 : ch y (last (g⁻¹ (ch (g y) x))) = g⁻¹ (ch (g y) x) := by
          conv_rhs => rw [← ch_par_last (g⁻¹ (ch (g y) x)), ← map_par (PP.inv_mem hg), par_ch,
            inv_app]
        dsimp only
        rw [h1, app_inv, last_ch] }
  else 1

theorem lab_apply {g : Perm X} (hg : g ∈ PP) (y x : X) : lab g y x = last (g (ch y x)) := by
  rw [lab, dite_eq_left hg]; rfl

/-- The defining property of the labels: `g(y[x]) = g(y)[g_y(x)]`. -/
theorem map_ch {g : Perm X} (hg : g ∈ PP) (y x : X) : g (ch y x) = ch (g y) (lab g y x) := by
  rw [lab_apply hg]
  conv_lhs => rw [← ch_par_last (g (ch y x)), ← map_par hg, par_ch]

theorem lab_eq {g : Perm X} (hg : g ∈ PP) {y : X} {h : X → X} (H : ∀ x, g (ch y x) = ch (g y) (h x))
    (x : X) : lab g y x = h x := by rw [lab_apply hg, H, last_ch]

theorem mem_PP_of {g : Perm X} {h : X → X → X} (H : ∀ y x, g (ch y x) = ch (g y) (h y x)) : g ∈ PP :=
  fun x => by
    conv_rhs => rw [← ch_par_last x, H, par_ch]

@[simp] theorem lab_one (y : X) : lab 1 y = 1 :=
  Equiv.ext fun x => lab_eq PP.one_mem (h := id) (fun _ => rfl) x

/-- The first formula of (3.3). -/
theorem lab_mul {g h : Perm X} (hg : g ∈ PP) (hh : h ∈ PP) (y : X) :
    lab (g * h) y = lab g (h y) * lab h y := Equiv.ext fun x =>
  lab_eq (PP.mul_mem hg hh) (h := fun x => lab g (h y) (lab h y x))
    (fun x => by rw [Perm.mul_apply, Perm.mul_apply, map_ch hh, map_ch hg]) x

/-- The second formula of (3.3). -/
theorem lab_inv {g : Perm X} (hg : g ∈ PP) (y : X) : lab g⁻¹ y = (lab g (g⁻¹ y))⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← lab_mul hg (PP.inv_mem hg), mul_inv_cancel, lab_one]

/-- The action of an element of `P` on the components. -/
theorem comp_eq_of {g : Perm X} (hg : g ∈ PP) {x y : X} (h : comp x = comp y) :
    comp (g x) = comp (g y) ∧ ht (g x) - ht x = ht (g y) - ht y := by
  obtain ⟨N, hN⟩ := exists_iter x
  obtain ⟨N', hN'⟩ := exists_iter y
  let m := max (ht x + N) (ht y + N')
  have h1 := hN (m - ht x).toNat (by omega)
  have h2 := hN' (m - ht y).toNat (by omega)
  have h3 : par^[(m - ht x).toNat] x = par^[(m - ht y).toNat] y := by
    rw [h1, h2, h]; congr 1; omega
  have h4 : par^[(m - ht x).toNat] (g x) = par^[(m - ht y).toNat] (g y) := by
    rw [← map_iter hg, h3, map_iter hg]
  constructor
  · simpa using congrArg comp h4
  · have := congrArg ht h4
    rw [ht_iter, ht_iter] at this; omega

theorem eq_of_iter {g g' : Perm X} (hg : g ∈ PP) (hg' : g' ∈ PP) {n : ℕ} {x : X}
    (h : g (par^[n] x) = g' (par^[n] x)) (hl : ∀ k < n, lab g (par^[k + 1] x) = lab g' (par^[k + 1] x)) :
    g x = g' x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih =>
    have h1 : g (par x) = g' (par x) := ih h fun k hk => hl (k + 1) (by omega)
    rw [← ch_par_last x, map_ch hg, map_ch hg', h1]
    have := hl 0 (Nat.succ_pos n)
    rw [show par^[0 + 1] x = par x from rfl] at this
    rw [this]

/-- If two elements of `P` agree at one spine vertex `sp i m`, then they agree at the higher ones. -/
theorem eq_sp_of_le {g g' : Perm X} (hg : g ∈ PP) (hg' : g' ∈ PP) {i : Ix} {m m' : ℤ} (hm : m ≤ m')
    (h : g (sp i m) = g' (sp i m)) : g (sp i m') = g' (sp i m') := by
  obtain ⟨n, rfl⟩ := Int.le.dest hm
  rw [← iter_sp, map_iter hg, map_iter hg', h]

/-- An element of `P` is determined on a component by its labels there and by its value at one spine vertex.
Only the labels above `x` are needed for the value at `x`. -/
theorem eq_of_labels {g g' : Perm X} (hg : g ∈ PP) (hg' : g' ∈ PP) {x : X}
    (h : ∃ m, g (sp (comp x) m) = g' (sp (comp x) m))
    (hl : ∀ y, comp y = comp x → ht x < ht y → lab g y = lab g' y) : g x = g' x := by
  obtain ⟨m, hm⟩ := h
  obtain ⟨n, m', hm', hn⟩ := exists_common x m
  refine eq_of_iter hg hg' (n := n) ?_ fun k _ => hl _ (comp_iter _ _) (by rw [ht_iter]; push_cast; omega)
  rw [hn]
  exact eq_sp_of_le hg hg' hm' hm

theorem ext_labels {g g' : Perm X} (hg : g ∈ PP) (hg' : g' ∈ PP) (h : ∀ i, ∃ m, g (sp i m) = g' (sp i m))
    (hl : ∀ y, lab g y = lab g' y) : g = g' :=
  Equiv.ext fun _ => eq_of_labels hg hg' (h _) fun y _ _ => hl y

/-- Existence of permutations with prescribed labels. -/
theorem exists_perm (h : X → Perm X) (M : Ix → ℤ) (π : Perm Ix) (k : ℤ)
    (hM : ∀ i m, M i < m → h (sp i m) o = o) : ∃ g ∈ PP, (∀ y, lab g y = h y) ∧
      ∀ i m, M i ≤ m → g (sp i m) = sp (π i) (m + k) := by
  obtain ⟨g, hg, hgM⟩ := exists_map (fun y => h y) M π k hM
  have hp : ∀ x, g (par x) = par (g x) := fun x => by
    conv_rhs => rw [← ch_par_last x, hg, par_ch]
  have hpn : ∀ n x, g (par^[n] x) = par^[n] (g x) := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hp, ih]
  have hco : ∀ x, comp (g x) = π (comp x) ∧ ht (g x) = ht x + k := fun x => by
    obtain ⟨n, m, hm, hn⟩ := exists_common x (M (comp x))
    have h1 := hgM _ _ hm
    rw [← hn, hpn] at h1
    have h2 := congrArg comp h1
    have h3 := congrArg ht h1
    have h4 := congrArg ht hn
    rw [ht_iter, ht_sp] at h3 h4
    exact ⟨by simpa using h2, by omega⟩
  have hinj : Function.Injective g := by
    have key : ∀ (n : ℕ) x x', par^[n] x = par^[n] x' → g x = g x' → x = x' := by
      intro n
      induction n with
      | zero => exact fun x x' h _ => h
      | succ n ih =>
        intro x x' h1 h2
        have h3 := ih (par x) (par x') h1 (by rw [hp, hp, h2])
        rw [← ch_par_last x, ← ch_par_last x', hg, hg, ch_inj, h3] at h2
        rw [← ch_par_last x, ← ch_par_last x', h3, (h _).injective h2.2]
    intro x x' hx
    have h1 := hco x
    have h2 := hco x'
    rw [hx] at h1
    have h3 : comp x = comp x' := π.injective (h1.1.symm.trans h2.1)
    have h4 : ht x = ht x' := by omega
    obtain ⟨N, hN⟩ := exists_iter x
    obtain ⟨N', hN'⟩ := exists_iter x'
    exact key (max N N') x x' (by rw [hN _ (le_max_left _ _), hN' _ (le_max_right _ _), h3, h4]) hx
  have hsurj : Function.Surjective g := by
    have key : ∀ (n : ℕ) z, (∃ y, g y = par^[n] z) → ∃ y, g y = z := by
      intro n
      induction n with
      | zero => exact fun z h => h
      | succ n ih =>
        intro z h1
        obtain ⟨y, hy⟩ := ih (par z) h1
        exact ⟨ch y ((h y).symm (last z)), by rw [hg, hy, apply_symm_apply, ch_par_last]⟩
    intro z
    obtain ⟨n, m, hm, hn⟩ := exists_common z (M (π.symm (comp z)) + k)
    refine key n z ⟨sp (π.symm (comp z)) (m - k), ?_⟩
    rw [hgM _ _ (by omega), hn, apply_symm_apply, sub_add_cancel]
  let e : Perm X := Equiv.ofBijective g ⟨hinj, hsurj⟩
  have he : ∀ y x, e (ch y x) = ch (e y) (h y x) := hg
  exact ⟨e, mem_PP_of he, fun y => Equiv.ext fun x => lab_eq (mem_PP_of he) (he y) x, hgM⟩

end NonElementaryGroupWithoutSimpleSections
