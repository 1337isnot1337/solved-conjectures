module

public import Conjectures.MajorityTournament.RepairCheck

/-!
# Soundness of the row comparisons

Only certified wins contribute to a threshold. In particular, if the
orientation of an edge to a new row is unknown, its column may be zero in
both directions. Equality in the entrant bound forces the win or loss on
each row entering or leaving that colour.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Repair
open Finset
open scoped Classical

def tally (xs : List Row) (p : Row → Bool) := (xs.filter p).length

private theorem tally_cons (x : Row) (xs : List Row) (p : Row → Bool) :
    tally (x :: xs) p = tally xs p + (p x).toNat := by
  unfold tally
  rw [List.filter_cons]
  cases p x <;> simp

private theorem balance (xs : List Row) (p q r s t : Row → Bool)
    (h : ∀ y ∈ xs, (p y).toNat + (q y).toNat + (r y).toNat ≤ (s y).toNat + (t y).toNat) :
    tally xs p + tally xs q + tally xs r ≤ tally xs s + tally xs t ∧
    (tally xs s + tally xs t ≤ tally xs p + tally xs q + tally xs r →
      ∀ y ∈ xs, (p y).toNat + (q y).toNat + (r y).toNat = (s y).toNat + (t y).toNat) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    specialize ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    have hx := h x (by simp)
    simp only [tally_cons]
    refine ⟨by omega, ?_⟩
    intro he y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    exact ih.2 (by omega) y hy

private theorem row_balance : ∀ w ok p q f g : Bool, (w = true → ok = true) →
    (ok = true → f = true → w = true) → (ok = true → g = true → w = false) →
    (w && q).toNat + (f && (ok && p && !q)).toNat + (g && (ok && q && !p)).toNat ≤
      (w && p).toNat + (ok && q && !p).toNat := by decide

private theorem entrant_balance : ∀ w p q : Bool,
    (w && q).toNat ≤ (w && p).toNat + (!p && q).toNat ∧
    ((w && q).toNat = (w && p).toNat + (!p && q).toNat →
      ((!p && q) = true → w = true) ∧ ((p && !q) = true → w = false)) := by decide

theorem entrant_bound (xs : List Row) (w : Row → Bool) (a : ℕ) (j : Color) :
    tally xs (fun y => w y && paint a y == j) ≤
      tally xs (fun y => w y && y.old == j) + tally xs (enters a j) ∧
    (tally xs (fun y => w y && y.old == j) + tally xs (enters a j) ≤
      tally xs (fun y => w y && paint a y == j) →
      ∀ y ∈ xs, (enters a j y = true → w y = true) ∧ (exits a j y = true → w y = false)) := by
  have h := balance xs (fun y => w y && paint a y == j) (fun _ => false) (fun _ => false)
    (fun y => w y && y.old == j) (enters a j) (by
      intro y _
      simpa only [Bool.toNat_false, Nat.add_zero, enters, bne] using
        (entrant_balance (w y) (y.old == j) (paint a y == j)).1)
  have zero : tally xs (fun _ => false) = 0 := by simp [tally]
  simp only [zero, Nat.add_zero, Bool.toNat_false] at h
  exact ⟨h.1, fun he y hy => (entrant_balance (w y) (y.old == j) (paint a y == j)).2 (h.2 he y hy)⟩

variable {α : Type*} {V : Finset α} {G : α → α → Prop} {c : α → Color}
  {f : ℕ → α} {z : ℕ} {b : Board}

def vertex (f : ℕ → α) (x : Row) := f x.idx

def shown (b : Board) (f : ℕ → α) := (b.cells.map (vertex f)).toFinset

def sees (G : α → α → Prop) (f : ℕ → α) (v : α) (y : Row) := decide (G v (vertex f y))

def count (b : Board) (G : α → α → Prop) (f : ℕ → α) (v : α) (p : Row → Bool) :=
  tally b.cells (fun y => sees G f v y && p y)

structure Sound (V : Finset α) (G : α → α → Prop) (c : α → Color)
    (f : ℕ → α) (z : ℕ) (b : Board) : Prop where
  top : b.top.testBit z = true
  nd : (b.cells.map (vertex f)).Nodup
  mem : ∀ x ∈ b.cells, vertex f x ∈ V
  old : ∀ x ∈ b.cells, c (vertex f x) = x.old
  tier : ∀ x ∈ b.cells, (x.tier : ℤ) = max 0 (slack V G c (vertex f x) + 2)
  outside : ∀ u ∈ V, u ∉ shown b f → 1 ≤ slack V G c u
  arc : ∀ x ∈ b.cells, ∀ y ∈ b.cells,
    x.idx ≠ y.idx → (b.arc x y).testBit z = true → G (vertex f x) (vertex f y)
  sure : ∀ x ∈ b.cells, ∀ j, b.sure x j = true →
    hits V G c (vertex f x) j ≤ deg V G (vertex f x) / 2
  near : ∀ x ∈ b.cells, b.near x = true → ∀ j, j ≠ x.old →
    hits V G c (vertex f x) j ≤ deg V G (vertex f x) / 2 + 1

theorem Sound.fit_ok (hb : Sound V G c f z b) (ht : Tournament V G)
    {x : Row} (hx : x ∈ b.cells) {p q : Row → Bool} {d k : ℕ}
    (h : (fit b x p q d k).testBit z = true) :
    count b G f (vertex f x) q + d ≤ count b G f (vertex f x) p + k := by
  unfold fit at h
  rw [bit_atLeast hb.top, List.filter_append, List.length_append,
    List.filter_map, List.filter_map, List.length_map, List.length_map,
    List.filter_filter, List.filter_filter] at h
  let v := vertex f x
  let w := sees G f v
  let yes (y : Row) := (b.arc x y).testBit z
  let no (y : Row) := (b.arc y x).testBit z
  have aux := (balance b.cells (fun y => w y && q y)
    (fun y => yes y && diff x p q y) (fun y => no y && diff x q p y)
    (fun y => w y && p y) (diff x q p) (by
      intro y hy
      apply row_balance (w y) (y.idx != x.idx) (p y) (q y) (yes y) (no y)
      · intro he
        have hg : G v (vertex f y) := of_decide_eq_true he
        refine bne_iff_ne.mpr fun hidx => ht.loopless v (hb.mem x hx) ?_
        simpa [vertex,hidx,v] using hg
      · exact fun e he => decide_eq_true (hb.arc x hx y hy (bne_iff_ne.mp e).symm he)
      · intro e he
        have hg := hb.arc y hy x hx (bne_iff_ne.mp e) he
        have hn : vertex f y ≠ v := by
          intro e
          rw [e] at hg
          exact ht.loopless v (hb.mem x hx) hg
        exact decide_eq_false ((ht.pair _ (hb.mem y hy) _ (hb.mem x hx) hn).mp hg))).1
  change tally b.cells (diff x q p) + d - k ≤
    tally b.cells (fun y => yes y && diff x p q y) +
    tally b.cells (fun y => no y && diff x q p y) at h
  change tally b.cells (fun y => w y && q y) + d ≤ tally b.cells (fun y => w y && p y) + k
  omega

end MajorityTournament.Repair
