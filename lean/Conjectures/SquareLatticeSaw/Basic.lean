import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Group.Pi.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Tactic.Abel

/-!
# Self-avoiding walks on `ℤ^d`

Points of the lattice are functions `Fin d → ℤ`. Two points are adjacent when
they differ by a signed unit vector. A walk is a nonempty list of points in
which consecutive entries are adjacent; its length is the number of edges,
one less than the length of the list. A walk is self-avoiding when the list
has no duplicates.
-/

namespace SquareLatticeSaw

open Finset

/-- The lattice `ℤ^d`. -/
abbrev Pt (d : ℕ) := Fin d → ℤ

variable {d : ℕ}

/-- The signed unit vector `±e_i`; `true` is the positive direction. -/
def dir (e : Fin d × Bool) : Pt d := Pi.single e.1 (if e.2 then 1 else -1)

/-- Nearest-neighbour adjacency in `ℤ^d`. -/
def Adj (x y : Pt d) : Prop := ∃ e : Fin d × Bool, y = x + dir e

theorem adj_iff {x y : Pt d} :
    Adj x y ↔ ∃ i, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j, j ≠ i → y j = x j := by
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · cases b <;> simp [dir, sub_eq_add_neg]
    · simp [dir, hj]
  · rintro ⟨i, hi, hj⟩
    rcases hi with hi | hi
    · refine ⟨(i, true), funext fun j => ?_⟩
      by_cases h : j = i
      · subst h; simp [dir, hi]
      · simp [dir, h, hj j h]
    · refine ⟨(i, false), funext fun j => ?_⟩
      by_cases h : j = i
      · subst h; simp [dir, hi]; omega
      · simp [dir, h, hj j h]

theorem Adj.symm {x y : Pt d} (h : Adj x y) : Adj y x := by
  obtain ⟨i, hi, hj⟩ := adj_iff.mp h
  exact adj_iff.mpr ⟨i, by omega, fun j hj' => (hj j hj').symm⟩

theorem Adj.ne {x y : Pt d} (h : Adj x y) : x ≠ y := by
  obtain ⟨i, hi, -⟩ := adj_iff.mp h
  rintro rfl; omega

theorem adj_add {x y : Pt d} (h : Adj x y) (c : Pt d) : Adj (x + c) (y + c) := by
  obtain ⟨e, rfl⟩ := h
  exact ⟨e, by abel⟩

theorem adj_add_dir (x : Pt d) (e : Fin d × Bool) : Adj x (x + dir e) := ⟨e, rfl⟩

/-- A map that is injective and sends adjacent points to adjacent points. -/
structure LatticeMap (d d' : ℕ) where
  toFun : Pt d → Pt d'
  inj : Function.Injective toFun
  adj : ∀ x y, Adj x y → Adj (toFun x) (toFun y)

/-! ## Walks -/

/-- A self-avoiding walk from `p`. -/
def IsSAW (p : Pt d) (γ : List (Pt d)) : Prop :=
  γ.head? = some p ∧ γ.IsChain Adj ∧ γ.Nodup

/-- Number of edges of a walk. -/
def len (γ : List (Pt d)) : ℕ := γ.length - 1

/-- All walks of length `n` from `x`. -/
def allWalks : Pt d → ℕ → Finset (List (Pt d))
  | x, 0 => {[x]}
  | x, n + 1 => univ.biUnion fun e => (allWalks (x + dir e) n).image (x :: ·)

theorem mem_allWalks {x : Pt d} {n : ℕ} {γ : List (Pt d)} :
    γ ∈ allWalks x n ↔ γ.length = n + 1 ∧ γ.head? = some x ∧ γ.IsChain Adj := by
  induction n generalizing x γ with
  | zero =>
    simp only [allWalks, mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, hh, -⟩
      match γ, hl, hh with
      | [a], _, hh => simp at hh; simp [hh]
  | succ n ih =>
    simp only [allWalks, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨e, t, ht, rfl⟩
      obtain ⟨hl, hh, hc⟩ := ih.mp ht
      refine ⟨by simp [hl], rfl, ?_⟩
      match t, hh with
      | a :: t, hh =>
        simp at hh; subst hh
        exact List.IsChain.cons_cons (adj_add_dir x e) hc
    · rintro ⟨hl, hh, hc⟩
      match γ, hl, hh, hc with
      | a :: b :: t, hl, hh, hc =>
        simp at hh; subst hh
        rw [List.isChain_cons_cons] at hc
        obtain ⟨e, he⟩ := hc.1
        refine ⟨e, b :: t, ih.mpr ⟨by simpa using hl, by simp [he], hc.2⟩, rfl⟩

/-- Self-avoiding walks of length `n` from `x`. -/
def saws (x : Pt d) (n : ℕ) : Finset (List (Pt d)) := (allWalks x n).filter List.Nodup

theorem mem_saws {x : Pt d} {n : ℕ} {γ : List (Pt d)} :
    γ ∈ saws x n ↔ IsSAW x γ ∧ γ.length = n + 1 := by
  simp only [saws, mem_filter, mem_allWalks, IsSAW]
  tauto

theorem IsSAW.length_pos {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) : 0 < γ.length := by
  cases γ with
  | nil => simp [IsSAW] at h
  | cons a t => simp

theorem IsSAW.eq_cons {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) : ∃ t, γ = p :: t := by
  match γ, h with
  | a :: t, h => exact ⟨t, by simp [IsSAW] at h; rw [h.1]⟩

theorem IsSAW.mem {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) : p ∈ γ := by
  obtain ⟨t, rfl⟩ := h.eq_cons; simp

theorem isSAW_singleton (p : Pt d) : IsSAW p [p] := by simp [IsSAW]

theorem IsSAW.map {d' : ℕ} (φ : LatticeMap d d') {p : Pt d} {γ : List (Pt d)}
    (h : IsSAW p γ) : IsSAW (φ.toFun p) (γ.map φ.toFun) := by
  obtain ⟨hh, hc, hn⟩ := h
  refine ⟨by simp [hh], ?_, hn.map φ.inj⟩
  exact List.isChain_map_of_isChain _ φ.adj hc

/-- Reversal of a walk. -/
theorem isChain_reverse_adj {γ : List (Pt d)} (h : γ.IsChain Adj) : γ.reverse.IsChain Adj := by
  rw [List.isChain_reverse]
  exact h.imp fun a b h => h.symm

theorem IsSAW.reverse {p q : Pt d} {γ : List (Pt d)} (h : IsSAW p γ)
    (hq : γ.getLast? = some q) : IsSAW q γ.reverse := by
  obtain ⟨-, hc, hn⟩ := h
  refine ⟨by simpa [List.head?_reverse] using hq, isChain_reverse_adj hc, List.nodup_reverse.mpr hn⟩

/-- Concatenation of two self-avoiding walks across an edge. -/
theorem IsSAW.append {p q r : Pt d} {α β : List (Pt d)} (hα : IsSAW p α) (hβ : IsSAW r β)
    (hq : α.getLast? = some q) (hadj : Adj q r) (hdisj : ∀ x ∈ α, x ∉ β) :
    IsSAW p (α ++ β) := by
  obtain ⟨ha1, ha2, ha3⟩ := hα
  obtain ⟨hb1, hb2, hb3⟩ := hβ
  refine ⟨?_, ?_, ?_⟩
  · cases α with
    | nil => simp at ha1
    | cons a t => simpa using ha1
  · refine ha2.append hb2 ?_
    intro x hx y hy
    rw [hq] at hx; rw [hb1] at hy
    simp at hx hy; subst hx; subst hy; exact hadj
  · exact List.nodup_append.mpr ⟨ha3, hb3, fun x hx y hy hxy => hdisj x hx (hxy ▸ hy)⟩

theorem len_append {α β : List (Pt d)} (hα : α ≠ []) (hβ : β ≠ []) :
    len (α ++ β) = len α + len β + 1 := by
  unfold len
  have := List.length_pos_of_ne_nil hα
  have := List.length_pos_of_ne_nil hβ
  simp; omega

/-! ## Finite regions and counts -/

/-- The box `a + {0,…,m-1}^d`. -/
def box (a : Pt d) (m : ℕ) : Finset (Pt d) :=
  Fintype.piFinset fun i => Finset.Ico (a i) (a i + m)

theorem mem_box {a x : Pt d} {m : ℕ} : x ∈ box a m ↔ ∀ i, a i ≤ x i ∧ x i < a i + m := by
  simp [box]

theorem card_box (a : Pt d) (m : ℕ) : (box a m).card = m ^ d := by
  simp [box]

/-- Self-avoiding walks from `p` (of any length) that stay in the finite set `S`. -/
noncomputable def sawsIn (S : Finset (Pt d)) (p : Pt d) : Finset (List (Pt d)) := by
  classical
  exact (range S.card).biUnion fun n => (saws p n).filter fun γ => ∀ v ∈ γ, v ∈ S

theorem IsSAW.length_le {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) {S : Finset (Pt d)}
    (hS : ∀ v ∈ γ, v ∈ S) : γ.length ≤ S.card := by
  classical
  have : γ.toFinset ⊆ S := fun v hv => hS v (List.mem_toFinset.mp hv)
  have h2 := card_le_card this
  rwa [List.toFinset_card_of_nodup h.2.2] at h2

theorem mem_sawsIn {S : Finset (Pt d)} {p : Pt d} {γ : List (Pt d)} :
    γ ∈ sawsIn S p ↔ IsSAW p γ ∧ ∀ v ∈ γ, v ∈ S := by
  classical
  simp only [sawsIn, mem_biUnion, mem_range, mem_filter, mem_saws]
  constructor
  · rintro ⟨n, -, ⟨h, -⟩, hS⟩; exact ⟨h, hS⟩
  · rintro ⟨h, hS⟩
    have h1 := h.length_le hS
    have h2 := h.length_pos
    exact ⟨γ.length - 1, by omega, ⟨h, by omega⟩, hS⟩

/-- Weight `z^{len γ}` of a walk. -/
def wt (z : ℝ) (γ : List (Pt d)) : ℝ := z ^ len γ

theorem wt_nonneg {z : ℝ} (hz : 0 ≤ z) (γ : List (Pt d)) : 0 ≤ wt z γ := pow_nonneg hz _

/-- Comparison of sums along an injection. -/
theorem sum_le_sum_of_injOn' {α β : Type*} {s : Finset α} {t : Finset β} (g : α → β)
    (f : α → ℝ) (f' : β → ℝ) (hg : Set.InjOn g s) (hmap : ∀ a ∈ s, g a ∈ t)
    (hf : ∀ a ∈ s, f a ≤ f' (g a)) (hf' : ∀ b ∈ t, 0 ≤ f' b) :
    ∑ a ∈ s, f a ≤ ∑ b ∈ t, f' b := by
  classical
  calc ∑ a ∈ s, f a ≤ ∑ a ∈ s, f' (g a) := sum_le_sum hf
    _ = ∑ b ∈ s.image g, f' b := (sum_image hg).symm
    _ ≤ ∑ b ∈ t, f' b := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro b hb; obtain ⟨a, ha, rfl⟩ := mem_image.mp hb; exact hmap a ha
      · intro b hb _; exact hf' b hb

/-! ## Splitting a walk -/

theorem IsSAW.take {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) (k : ℕ) (hk : 0 < k) :
    IsSAW p (γ.take k) := by
  obtain ⟨t, rfl⟩ := h.eq_cons
  obtain ⟨-, hc, hn⟩ := h
  obtain ⟨k, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  exact ⟨by simp, hc.take _, hn.sublist (List.take_sublist _ _)⟩

theorem IsSAW.drop {p : Pt d} {γ : List (Pt d)} (h : IsSAW p γ) (k : ℕ) (hk : k < γ.length) :
    IsSAW (γ[k]) (γ.drop k) := by
  obtain ⟨-, hc, hn⟩ := h
  refine ⟨?_, hc.drop _, hn.sublist (List.drop_sublist _ _)⟩
  rw [List.head?_drop, List.getElem?_eq_getElem hk]

end SquareLatticeSaw
