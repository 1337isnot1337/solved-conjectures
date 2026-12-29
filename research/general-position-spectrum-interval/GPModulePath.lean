import GPModuleDefs

/-! # Orienting two paths with one exceptional crossing

Shift the ranks so that the last vertex h of B lies one step below
the first contact w of A. Between adjacent vertices the higher rank
receives the arc when the difference is one and sends it otherwise.
The only arc entering A from B is then h to w.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {A B : Finset V} {r s : V → ℕ}
    {L R w f h x y : V} {n : ℕ}

/-- A bound on the rise along a single arc gives a lower bound on
the length of every walk, including walks that cross the cut. -/
private theorem rise_bound (ρ : V → ℕ) (step : ∀ a b, D a b → ρ b ≤ ρ a + 1)
    (walk : Walk D n x y) : ρ y ≤ ρ x + n := by
  induction n generalizing x with
  | zero => rw [show x = y from walk, Nat.add_zero]
  | succ n ih =>
    obtain ⟨z, xz, tail⟩ := walk
    have := step x z xz
    have := ih tail
    omega

private theorem forward_walk (ord : PathOrder U A r)
    (next : ∀ a ∈ A, ∀ b ∈ A, r a + 1 = r b → D a b)
    (hx : x ∈ A) (hy : y ∈ A) (le : r x ≤ r y) : Walk D (r y - r x) x y := by
  induction eq : r y - r x generalizing x with
  | zero => exact ord.inj x hx y hy (by omega)
  | succ n ih =>
    have := ord.lt y hy
    obtain ⟨z, hz, rank⟩ := ord.onto (r x + 1) (by omega)
    exact ⟨z, next x hx z hz rank.symm, ih hz (by omega) (by omega)⟩

variable [Fintype V] [DecidableEq V]

private theorem in_side (c : ModuleCut U A B) (x : V) : x ∈ A ∨ x ∈ B :=
  mem_union.mp (by rw [c.cover]; exact mem_univ _)

private def height (A B : Finset V) (r s : V → ℕ) (w x : V) : ℕ :=
  if x ∈ A then B.card + r x else s x + r w

private theorem heights (c : ModuleCut U A B) (r s : V → ℕ) (w : V) :
    (∀ x ∈ A, height A B r s w x = B.card + r x) ∧
    (∀ x ∈ B, height A B r s w x = s x + r w) := by
  constructor
  · intro x hx
    simp [height, hx]
  intro x hx
  have left : x ∉ A := fun hl => disjoint_left.mp c.dis hl hx
  simp [height, left]

/-- Both paths run forwards. All cross edges except h to w point into B. -/
theorem module_arc (o : ModuleOrder U A B r s L R w f h) :
    ∃ D, ModuleArc U D A B r s L R w f h := by
  let ρ := height A B r s w
  obtain ⟨ra, rb⟩ := heights o.toModuleCut r s w
  have cross (a) (ha : a ∈ A) (b) (hb : b ∈ B) (ab : U a b) : ρ b < ρ a := by
    have := o.first a ha b hb ab
    have := o.right.lt b hb
    unfold ρ
    rw [ra a ha, rb b hb]
    omega
  have diff (a b) (ab : U a b) : ρ a ≠ ρ b := by
    rcases in_side o.toModuleCut a with ha|ha <;> rcases in_side o.toModuleCut b with hb|hb
    · intro eq
      unfold ρ at eq
      rw [ra a ha, ra b hb] at eq
      exact o.loopless b (o.left.inj a ha b hb (by omega) ▸ ab)
    · exact (cross a ha b hb ab).ne'
    · exact (cross b hb a ha ((o.sym a b).mp ab)).ne
    · intro eq
      unfold ρ at eq
      rw [rb a ha, rb b hb] at eq
      exact o.loopless b (o.right.inj a ha b hb (by omega) ▸ ab)
  let D : Arcs V := fun a b => U a b ∧ (ρ a + 1 = ρ b ∨ ρ b + 1 < ρ a)
  have orient : Orients U D := by
    intro a b
    refine ⟨fun arc => arc.1, ?_, ?_⟩
    · intro ab ba
      have := ab.2
      have := ba.2
      omega
    intro ab
    have := diff a b ab
    have ba := (o.sym a b).mp ab
    simp only [D, ab, ba, true_and]
    omega
  refine ⟨D, o, orient, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    have rise := ab.2
    unfold ρ at rise
    rw [ra a ha, ra b hb] at rise
    omega
  · intro a ha b hb ab
    have rise := ab.2
    unfold ρ at rise
    rw [rb a ha, rb b hb] at rise
    omega
  · intro a ha b hb eq
    refine ⟨o.left.next a ha b hb eq, .inl ?_⟩
    unfold ρ
    rw [ra a ha, ra b hb]
    omega
  · intro a ha b hb eq
    refine ⟨o.right.next a ha b hb eq, .inl ?_⟩
    unfold ρ
    rw [rb a ha, rb b hb]
    omega
  · refine ⟨(o.sym w h).mp (o.contact h o.hh), .inl ?_⟩
    unfold ρ
    rw [rb h o.hh, ra w o.hw]
    have := o.sh
    omega
  intro b hb a ha ba
  have ab := (o.sym b a).mp ba.1
  have rise := ba.2
  unfold ρ at rise
  rw [rb b hb, ra a ha] at rise
  have := o.right.lt b hb
  have := o.first a ha b hb ab
  have := o.sh
  exact ⟨o.right.inj b hb h o.hh (by omega), o.left.inj a ha w o.hw (by omega)⟩

section

variable (d : ModuleArc U D A B r s L R w f h)

include d

/-- Every crossing into A is the step h to w. The other crossings
decrease the height, as the contacts all occur at or beyond w. -/
private theorem ModuleArc.height_walk (walk : Walk D n x y) :
    height A B r s w y ≤ height A B r s w x + n := by
  obtain ⟨ra, rb⟩ := heights d.toModuleCut r s w
  refine rise_bound _ ?_ walk
  intro a b ab
  rcases in_side d.toModuleCut a with ha|ha <;> rcases in_side d.toModuleCut b with hb|hb
  · rw [ra a ha, ra b hb]
    have := d.stepA a ha b hb ab
    omega
  · rw [ra a ha, rb b hb]
    have := d.first a ha b hb ((d.o a b).1 ab)
    have := d.right.lt b hb
    omega
  · rw [rb a ha, ra b hb]
    obtain ⟨rfl, rfl⟩ := d.only a ha b hb ab
    have := d.sh
    omega
  · rw [rb a ha, rb b hb]
    have := d.stepB a ha b hb ab
    omega

theorem ModuleArc.geoA (hx : x ∈ A) (hy : y ∈ A) (le : r x ≤ r y) :
    Two.Geo D x y (r y - r x) := by
  refine ⟨forward_walk d.left d.nextA hx hy le, ?_⟩
  intro k short walk
  have bound := d.height_walk walk
  have ra := (heights d.toModuleCut r s w).1
  rw [ra x hx, ra y hy] at bound
  omega

theorem ModuleArc.geoB (hx : x ∈ B) (hy : y ∈ B) (le : s x ≤ s y) :
    Two.Geo D x y (s y - s x) := by
  refine ⟨forward_walk d.right d.nextB hx hy le, ?_⟩
  intro k short walk
  have bound := d.height_walk walk
  have rb := (heights d.toModuleCut r s w).2
  rw [rb x hx, rb y hy] at bound
  omega

theorem ModuleArc.boundBA (hx : x ∈ B) (hy : y ∈ A) (walk : Walk D n x y) :
    B.card + r y ≤ s x + r w + n := by
  obtain ⟨ra, rb⟩ := heights d.toModuleCut r s w
  have bound := d.height_walk walk
  rwa [ra y hy, rb x hx] at bound

theorem ModuleArc.toB (ha : x ∈ A) (hb : y ∈ B) (u : U x y) (ne : y ≠ h) : D x y :=
  ((d.o x y).2.2 u).resolve_right fun back => ne (d.only y hb x ha back).1

/-- A contact can enter B in one step. Entering at h from w would
use the exceptional arc backwards, so reaching h costs one more. -/
theorem ModuleArc.boundAB (hx : x ∈ A) (hy : y ∈ B) (walk : Walk D n x y) :
    r w + (if y = h then 2 else 1) ≤ r x + n := by
  let ρ (v : V) := if v ∈ A then r v else r w + (if v = h then 2 else 1)
  have ra (a) (ha : a ∈ A) : ρ a = r a := by simp [ρ, ha]
  have rb (b) (hb : b ∈ B) : ρ b = r w + (if b = h then 2 else 1) := by
    have out : b ∉ A := fun ha => disjoint_left.mp d.dis ha hb
    simp [ρ, out]
  rw [← ra x hx, ← rb y hy]
  refine rise_bound ρ ?_ walk
  intro a b ab
  rcases in_side d.toModuleCut a with ha|ha <;> rcases in_side d.toModuleCut b with hb|hb
  · rw [ra a ha, ra b hb]
    exact d.stepA a ha b hb ab
  · rw [ra a ha, rb b hb]
    have le := d.first a ha b hb ((d.o a b).1 ab)
    split
    · rename_i eq
      have ne : r a ≠ r w := by
        intro same
        have aw := d.left.inj a ha w d.hw same
        exact (d.o h w).2.1 d.back (by rwa [← aw, ← eq])
      omega
    omega
  · rw [rb a ha, ra b hb]
    obtain ⟨rfl, rfl⟩ := d.only a ha b hb ab
    omega
  · rw [rb a ha, rb b hb]
    split_ifs <;> omega

end

end GPInterval.Rank.Pair.Top
