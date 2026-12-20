import Conjectures.UlamMomentRaw
import Conjectures.UlamMomentProper

namespace Ulam.Moment
open Finset Function
open scoped Classical
noncomputable section

variable {n r : ℕ} {a : Fin r → Option (Fin r)} {x y : Fin r → Fin n}

def tagged (x y : Fin r → Fin n) (j : Fin r) :=
  if h : ∃ i, y j = x i then some h.choose else none

def Coincide (a : Fin r → Option (Fin r)) (x y : Fin r → Fin n) :=
  ∀ j i, a j = some i ↔ y j = x i

theorem tagged_good (hx : Injective x) (y : Fin r → Fin n) : Coincide (tagged x y) x y := by
  intro j i
  unfold tagged
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun eq => eq ▸ h.choose_spec,fun eq => hx (h.choose_spec.symm.trans eq)⟩
  · next h =>
    exact iff_of_false (by simp) (fun e => h ⟨i,e⟩)

theorem Coincide.proper (c : Coincide a x y) (hy : Injective y) : Distinct a := by
  intro i j k ei ej
  exact hy (((c i k).mp ei).trans ((c j k).mp ej).symm)

theorem Coincide.new (c : Coincide a x y) (j : ↥(fresh a)) (i : Fin r) :
    y j ≠ x i := by
  intro e
  have t : a j = none := (mem_filter.mp j.property).2
  rw [(c j i).mpr e] at t
  contradiction

def merge (a : Fin r → Option (Fin r)) (x y : Fin r → Fin n) :
    Fin r ⊕ ↥(fresh a) → Fin n :=
  Sum.elim x (fun j => y j)

theorem Coincide.merge_inj (c : Coincide a x y) (hx : Injective x) (hy : Injective y) :
    Injective (merge a x y) := by
  rintro (i|i) (j|j) h
  · exact congrArg Sum.inl (hx h)
  · exact False.elim (c.new j i h.symm)
  · exact False.elim (c.new i j h)
  exact congrArg Sum.inr (Subtype.ext (hy h))

def left (s : Sample n r) (j : Fin r) := (s j).1
def right (s : Sample n r) (j : Fin r) := (s j).2

def record (s t : Sample n r) : Pattern r :=
  fun j => (tagged (left s) (left t) j,tagged (right s) (right t) j)

def Exact (p : Pattern r) (s t : Sample n r) : Prop :=
  Coincide (fun j => (p j).1) (left s) (left t) ∧
  Coincide (fun j => (p j).2) (right s) (right t)

variable {p : Pattern r} {s t : Sample n r}

theorem record_exact (hs : Ordered s) (t : Sample n r) : Exact (record s t) s t :=
  ⟨tagged_good hs.1 _,tagged_good hs.2 _⟩

theorem Exact.proper (h : Exact p s t) (ht : Ordered t) : Proper p :=
  ⟨h.1.proper ht.1,h.2.proper ht.2⟩

theorem Exact.move (h : Exact p s t) (σ : Move n) :
    Exact p (pushed σ s) (pushed σ t) := by
  constructor
  · intro j i
    exact (h.1 j i).trans σ.1.injective.eq_iff.symm
  intro j i
  exact (h.2 j i).trans σ.2.injective.eq_iff.symm

end
end Ulam.Moment
