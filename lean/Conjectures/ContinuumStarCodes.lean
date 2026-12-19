import Conjectures.ContinuumStarTemplate
import Mathlib.SetTheory.Cardinal.Continuum

/-!
Each potential center reserves one label it would like to miss. A vertex
in another fiber stores one representative of each color, together with
that representative's reserved label. A further coordinate provides as
many copies of each instruction as there are labels.
-/
namespace ContinuumStar
noncomputable section
open Cardinal
open scoped Classical

universe u
variable {C : Type u}

abbrev Code (C : Type u) := C → V C × P C

theorem palette_card (C : Type u) [Infinite C] : #(P C) = 2 ^ #C := by
  rw [P, mk_arrow, lift_uzero, mk_finset_of_infinite, mk_nat, lift_aleph0]
  refine le_antisymm ?_ (power_le_power_right ofNat_lt_aleph0.le)
  calc
    _ ≤ 𝔠 ^ #C := power_le_power_right aleph0_le_continuum
    _ = _ := by rw [← two_power_aleph0, ← power_mul, aleph0_mul_eq (aleph0_le_mk C)]

theorem vertex_card (C : Type u) [Infinite C] : #(V C) = 2 ^ #C := by
  rw [V, X, mk_prod, lift_id, lift_id, mk_arrow, lift_uzero, mk_nat, lift_aleph0,
    palette_card, ← power_mul, mul_aleph0_eq (aleph0_le_mk C)]
  exact mul_eq_self ((aleph0_le_mk C).trans (cantor _).le)

theorem sequences (C : Type u) [Infinite C] : Nonempty ((C → P C) ≃ P C) := by
  apply Cardinal.eq.mp
  rw [mk_arrow, lift_id, lift_id, palette_card, ← power_mul, mul_eq_self (aleph0_le_mk C)]

theorem codes (C : Type u) [Infinite C] : Nonempty ((Code C × P C) ≃ P C) := by
  apply Cardinal.eq.mp
  have h := (aleph0_le_mk C).trans (cantor _).le
  rw [mk_prod (Code C) (P C), lift_id, lift_id, Code, mk_arrow C (V C × P C), lift_id,
    lift_id, mk_prod (V C) (P C), lift_id, lift_id, vertex_card, palette_card]
  rw [mul_eq_self h, ← power_mul, mul_eq_self (aleph0_le_mk C), mul_eq_self h]

/-- A diagonal proof of the large fiber property, with no regularity
assumption on the continuum. -/
theorem many [Infinite C] (a : P C → C) :
    ∃ c, ∃ e : P C ↪ P C, ∀ p, a (e p) = c := by
  obtain ⟨f⟩ := sequences C
  have good : ∃ c, ∀ p : P C, ∃ x, a x = c ∧ f.symm x c = p := by
    by_contra! h
    choose g hg using h
    have hh := hg (a (f g)) (f g) rfl
    exact hh (by rw [f.symm_apply_apply])
  obtain ⟨c,hc⟩ := good
  choose e he he' using hc
  have h : Function.Injective e := by
    intro p q heq
    rw [← he' p, ← he' q, heq]
  exact ⟨c,⟨e,h⟩,he⟩

def request (f : Code C) (x : V C) : P C :=
  if h : ∃ i, (f i).1 = x then (f h.choose).2 else fun _ => 0

theorem request_at (g : C → V C) (r : V C → P C) (i : C) :
    request (fun j => (g j,r (g j))) (g i) = r (g i) := by
  have h : ∃ j, g j = g i := ⟨i,rfl⟩
  change (if h : ∃ j, g j = g i then r (g h.choose) else fun _ => 0) = _
  rw [dite_eq_left h, h.choose_spec]

variable (f : (Code C × P C) ≃ P C) (s : ℕ)

def direct (x y : V C) : P C :=
  if Link s x.1 y.1 then request (f.symm y.2).1 x
  else if Link s y.1 x.1 then request (f.symm x.2).1 y else fun _ => 0

def label : Sym2 (V C) → P C := Sym2.lift ⟨direct f s, by
  intro x y
  by_cases h : Link s x.1 y.1
  · simp only [direct, h, h.asymm, ite_true, ite_false]
  simp only [direct, h, ite_false]⟩

theorem read (x : V C) (y : X C) (g : Code C) (p : P C) (h : Link s x.1 y) :
    label f s s(x,(y,f (g,p))) = request g x := by
  rw [label, Sym2.lift_mk]
  change direct f s x (y,f (g,p)) = _
  simp [direct,h]

theorem profiles (s : ℕ) (a : V C → C) :
    ∃ y : X C, ∃ g : C → V C, ∀ p : P C,
      Link s (g (a (y,p))).1 y ∧ a (g (a (y,p))) = a (y,p) := by
  have good : ∃ y : X C, ∀ p : P C, ∃ x : V C, Link s x.1 y ∧ a x = a (y,p) := by
    by_contra! h
    choose b hb using h
    obtain ⟨x,y,hxy,he⟩ := monochrome s (fun x => a (x,b x))
    exact hb y (x,b x) hxy he
  obtain ⟨y,hy⟩ := good
  have hh (c : C) : ∃ x : V C, (∃ p, a (y,p) = c) → Link s x.1 y ∧ a x = c := by
    by_cases hc : ∃ p, a (y,p) = c
    · obtain ⟨p,rfl⟩ := hc
      obtain ⟨x,hx⟩ := hy p
      exact ⟨x,fun _ => hx⟩
    exact ⟨(y,fun _ => 0), fun h => (hc h).elim⟩
  choose g hg using hh
  exact ⟨y,g,fun p => hg _ ⟨p,rfl⟩⟩

end
end ContinuumStar
