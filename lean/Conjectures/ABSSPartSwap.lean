import Conjectures.ABSSPartLLL

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]

def exchange (x y : V) (σ : Perm V) : Perm V := (Equiv.swap x y).trans σ

omit [Fintype V] in
@[simp] theorem exchange_left (x y : V) (σ : Perm V) : exchange x y σ x = σ y := by
  simp [exchange]

omit [Fintype V] in
@[simp] theorem exchange_right (x y : V) (σ : Perm V) : exchange x y σ y = σ x := by
  simp [exchange]

omit [Fintype V] in
theorem exchange_other {z x y : V} (hx : z ≠ x) (hy : z ≠ y) (σ : Perm V) :
    exchange x y σ z = σ z := by
  simp [exchange,swap_apply_of_ne_of_ne hx hy]

omit [Fintype V] in
@[simp] theorem exchange_twice (x y : V) (σ : Perm V) :
    exchange x y (exchange x y σ) = σ := by
  ext z
  simp [exchange]

def block (S : Finset V) (τ : Perm V) : Finset (Perm V) :=
  univ.filter fun σ => ∀ x ∈ S, σ x = τ x

theorem mem_block {S : Finset V} {σ τ : Perm V} :
    σ ∈ block S τ ↔ ∀ x ∈ S, σ x = τ x :=
  mem_filter.trans (and_iff_right (mem_univ _))

theorem block_self (S : Finset V) (τ : Perm V) : τ ∈ block S τ :=
  mem_block.mpr fun _ _ => rfl

theorem block_eq {S : Finset V} {σ τ : Perm V} (h : σ ∈ block S τ) :
    block S σ = block S τ := by
  ext ω
  simp only [mem_block]
  exact forall_congr' fun x => forall_congr' fun m => by rw [mem_block.mp h _ m]

def release (x : V) (z : Perm V × V) := exchange x z.2 z.1

omit [Fintype V] in
theorem release_inj (x c : V) (W : Finset (Perm V)) (S : Finset V)
    (fixed : ∀ σ ∈ W, σ x = c) :
    Set.InjOn (release x) ↑(W ×ˢ S) := by
  rintro ⟨σ,y⟩ u ⟨τ,z⟩ v eq
  change exchange x y σ = exchange x z τ at eq
  have a := fixed σ (mem_product.mp u).1
  have b := fixed τ (mem_product.mp v).1
  have same : y = z := by
    apply (exchange x y σ).injective
    rw [exchange_right,a,eq,exchange_right,b]
  subst z
  have h := congrArg (exchange x y) eq
  rw [exchange_twice,exchange_twice] at h
  exact Prod.ext h rfl

theorem release_size (x c : V) (W : Finset (Perm V)) (S : Finset V)
    (fixed : ∀ σ ∈ W, σ x = c) :
    vol ((W ×ˢ S).image (release x)) = vol W * vol S := by
  rw [vol,card_image_of_injOn (release_inj x c W S fixed),card_product,Nat.cast_mul]
  rfl
end
end ABSS.Part
