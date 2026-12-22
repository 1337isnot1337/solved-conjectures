import Conjectures.ABSSPartPermutation

namespace ABSS.Part
open Finset Function Equiv
open scoped Classical
noncomputable section

variable {V ι : Type} [Fintype V] [DecidableEq V]
    {L : V → V → Prop} {x u z : V} {S : Finset V} {T : Finset (Perm V)} {q : ℝ}

def nbr (L : V → V → Prop) (x : V) := univ.filter fun y => L x y

def cap (L : V → V → Prop) (q : ℝ) :=
  ∀ x, vol (nbr L x) ≤ q * Fintype.card V / 10

def partners (L : V → V → Prop) (x : V) (S : Finset V) (σ : Perm V) :=
  S.filter fun y => L (σ x) (σ y)

def hit (L : V → V → Prop) (x : V) (S : Finset V) (T : Finset (Perm V)) :=
  T.filter fun σ => ∀ y ∈ S, L (σ x) (σ y)

/-- The law may have conditioned on the label of one slot u. -/
def Holds (u : V) (T : Finset (Perm V)) :=
  ∀ σ ∈ T, ∀ z y : V, z ≠ u → y ≠ u → exchange z y σ ∈ T

def free (x u : V) (S : Finset V) := univ \ insert x (insert u S)

def shift (z : V) (p : Perm V × V) : Perm V × V :=
  (exchange z p.2 p.1,p.1 z)

omit [Fintype V] in
theorem shift_inj (z : V) : Injective (shift z) := by
  rintro ⟨σ,y⟩ ⟨π,l⟩ eq
  have a : exchange z y σ = exchange z l π := congrArg Prod.fst eq
  have b : σ z = π z := congrArg Prod.snd eq
  have same : y = l := by
    apply (exchange z y σ).injective
    rw [exchange_right,a,exchange_right,b]
  subst l
  have h := congrArg (exchange z y) a
  rw [exchange_twice,exchange_twice] at h
  exact Prod.ext h rfl

theorem shift_cover (h : Holds u T) (zx : z ≠ x) (zu : z ≠ u) (out : z ∉ S) :
    ((hit L x (insert z S) T) ×ˢ free x u S).image (shift z) ⊆
      (hit L x S T).biUnion (fun σ => (nbr L (σ x)).image (Prod.mk σ)) := by
  intro p hp
  obtain ⟨⟨σ,y⟩,m,rfl⟩ := mem_image.mp hp
  obtain ⟨n,v⟩ := mem_product.mp m
  obtain ⟨d,e⟩ := mem_filter.mp n
  have fresh : y ≠ x ∧ y ≠ u ∧ y ∉ S := by
    simpa only [free,mem_sdiff,mem_univ,true_and,mem_insert,not_or] using v
  have same := exchange_other zx.symm fresh.1.symm σ
  refine mem_biUnion.mpr ⟨exchange z y σ,mem_filter.mpr
    ⟨h _ d _ _ zu fresh.2.1,?_⟩,mem_image.mpr ⟨σ z,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩⟩
  · intro v hv
    have vz : v ≠ z := fun a => out (a ▸ hv)
    have vy : v ≠ y := fun a => fresh.2.2 (a ▸ hv)
    rw [exchange_other vz vy σ,same]
    exact e v (mem_insert_of_mem hv)
  rw [same]
  exact e z (mem_insert_self ..)
end
end ABSS.Part
