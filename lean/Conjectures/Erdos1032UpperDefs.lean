import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Upper bound for the minimum degree of four-critical graphs

Ethan Yang proved the upper bound used by the written solution, in
*Sparse certificates for non-three-colorability and the minimum degree
of critical graphs*, Corollary 2.3.
https://github.com/ethn-y/erdos-1032/blob/2349e96aaf0e7e1cb1c1780e79df27e521c659b1/paper/Erdos-1032-Sparse-Coloring-Certificates.pdf

Here we prove the order bound directly by counting colorings indexed by
oriented edges. At a fixed edge all but two of these colorings are proper.
A forced color can therefore be propagated at a cost of two indices per step.
-/

namespace Erdos1032.Upper
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {n d k : ℕ} {G : SimpleGraph (Fin n)}

abbrev ID (n : ℕ) := Fin n × Fin n
abbrev Paint (n : ℕ) := Fin n → Fin 3

def Errors (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n) :=
  ∀ x y, G.Adj x y → (I.filter fun i => f i x = f i y).card ≤ 2

def palette (I : Finset (ID n)) (f : ID n → Paint n) (x : Fin n) :=
  I.image (fun i => f i x)

def mass (I : Finset (ID n)) (f : ID n → Paint n) := ∑ x, (palette I f x).card

def fiber (I : Finset (ID n)) (f : ID n → Paint n) (x : Fin n) (a : Fin 3) :=
  I.filter fun i => f i x = a

def Valid (G : SimpleGraph (Fin n)) (I : Finset (ID n)) (f : ID n → Paint n)
    (S : Finset (Fin n)) (p : Paint n) : Prop :=
  (∀ x ∈ S, p x ∈ palette I f x) ∧ ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → p x ≠ p y

variable {I J K : Finset (ID n)} {f : ID n → Paint n}
    {S A : Finset (Fin n)} {p : Paint n} {x y : Fin n}
    {D : Finset (ID n) → Prop}

theorem Errors.sub (h : Errors G I f) (s : J ⊆ I) : Errors G J f := fun x y e =>
  (card_le_card (filter_subset_filter _ s)).trans (h x y e)

theorem avail {i : ID n} (h : i ∈ I) (f : ID n → Paint n) (x : Fin n) :
    f i x ∈ palette I f x := mem_image_of_mem _ h

theorem palette_mono (s : J ⊆ I) : palette J f x ⊆ palette I f x :=
  image_mono _ s

theorem at_most (X : Finset (Fin n)) : X.card ≤ n := by
  simpa only [Fintype.card_fin] using card_le_univ X

theorem palette_size (I : Finset (ID n)) (f : ID n → Paint n) (x : Fin n) :
    (palette I f x).card ≤ 3 := at_most _

theorem mass_size (I : Finset (ID n)) (f : ID n → Paint n) : mass I f ≤ 3*n := by
  have h := sum_le_sum (s:=univ) fun x _ => palette_size I f x
  simpa only [mass,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_comm n] using h

end
end Erdos1032.Upper
