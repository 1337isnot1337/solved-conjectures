import Conjectures.MooreRoutePair

namespace MooreGap.Route
open Finset SimpleGraph Walk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def pool (x : V) : Finset ((V × V) × V) :=
  univ.filter fun p => p.1 ∈ Trip G x p.2 ∧ 2 ≤ w G x p.2

def first (x a : V) := (pool G x).filter fun p => p.1.1 = a
def second (x b : V) := (pool G x).filter fun p => p.1.2 = b

def L (t : ℕ) (x : V) := univ.filter fun a => t^2 ≤ (first G x a).card
def R (t : ℕ) (x : V) := univ.filter fun b => t ≤ (second G x b).card

def forbid (a y : V) :=
  if h : ∃ b, G.Adj a b ∧ G.Adj b y then h.choose else a

def heavy (t : ℕ) (x y : V) (p : V × V) :=
  ((Trip G x y).erase p).filter fun q => t < w G p.2 q.1

def light (t : ℕ) (x y : V) (p : V × V) :=
  ((Trip G x y).erase p).filter fun q => w G p.2 q.1 ≤ t

def hit (t : ℕ) (x y : V) :=
  (Trip G x y).filter fun p => x ∈ L G t p.1 ∧ y ∈ R G t p.1

def misses (t : ℕ) (x y : V) := (Trip G x y) \ hit G t x y

variable {G} {t : ℕ} {x y a b : V}

theorem mem_pool : ((a,b),y) ∈ pool G x ↔ (a,b) ∈ Trip G x y ∧ 2 ≤ w G x y := by
  simp [pool]

theorem mem_L : a ∈ L G t x ↔ t^2 ≤ (first G x a).card := by simp [L]
theorem mem_R : b ∈ R G t x ↔ t ≤ (second G x b).card := by simp [R]

theorem Thin.forbid_eq (h : Thin G) (p : (a,b) ∈ Trip G x y) :
    forbid G a y = b := by
  obtain ⟨_,ab,by',_,ne⟩ := mem_trip.mp p
  have hab : ∃ b, G.Adj a b ∧ G.Adj b y := ⟨b,ab,by'⟩
  rw [forbid,dite_eq_left hab]
  exact h.middle hab.choose_spec.1 hab.choose_spec.2 ab by' ne

end
end MooreGap.Route
