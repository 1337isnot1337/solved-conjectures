import Conjectures.ErdosFaudreeOrdmanLift
import Conjectures.ErdosFaudreeOrdmanTransversal
import Conjectures.ErdosFaudreeOrdmanBlowup

/-! A finite family of cliques covering each base edge p times,
where p is a sufficiently large prime, gives partitions at all
the allowed scales. The error for internal edges is at most
one clique per base vertex. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {V A F : Type} [Fintype V] [LinearOrder V] [Fintype A] [Field F] [Fintype F]

abbrev Clone (V F : Type) [Fintype V] (k : ℕ) := (V → F) × ZMod (factor V k)

def pick (node : Sym2 V ↪ F) (K : A → Finset V) (k : ℕ)
    (b : (A × Seed V F) × Line V k) (u : V) : Clone V F k :=
  (copy node K b.1.1 b.1.2 u,point k b.2 u)

theorem pick_pair (node : Sym2 V ↪ F) (K : A → Finset V) (k : ℕ)
    {u v : V} (ne : u ≠ v) (size : (fibre K u v).card = Fintype.card F)
    (x y : Clone V F k) :
    ∃! b : (A × Seed V F) × Line V k, (u ∈ K b.1.1 ∧ v ∈ K b.1.1) ∧
      pick node K k b u = x ∧ pick node K k b v = y := by
  obtain ⟨t,⟨h,hu,hv⟩,uniq⟩ := lift_pair node K ne size x.1 y.1
  obtain ⟨l,⟨hl,hr⟩,only⟩ := line_pair k ne x.2 y.2
  refine ⟨(t,l),⟨h,Prod.ext hu hl,Prod.ext hv hr⟩,?_⟩
  rintro ⟨s,m⟩ ⟨hs,hx,hy⟩
  exact Prod.ext (uniq s ⟨hs,congrArg Prod.fst hx,congrArg Prod.fst hy⟩)
    (only m ⟨congrArg Prod.snd hx,congrArg Prod.snd hy⟩)

theorem copies {W : Type} [Fintype W] [DecidableEq W] [Nontrivial V]
    (G : SimpleGraph W) (R : V → V → Prop)
    (node : Sym2 V ↪ F) (K : A → Finset V) (k : ℕ)
    (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R i j)
    (size : ∀ i j, i ≠ j → R i j → (fibre K i j).card = Fintype.card F)
    (u : W → V) (x : W → Clone V F k)
    (inj : Function.Injective fun i => (u i,x i))
    (adj : ∀ i j, i ≠ j → (G.Adj i j ↔ R (u i) (u j))) :
    Fintype.card F * cp G ≤ Fintype.card F * Fintype.card V +
      Fintype.card A * Fintype.card (Clone V F k) ^ 2 := by
  obtain ⟨a,b,ne⟩ := exists_pair_ne V
  obtain ⟨inst,eq⟩ := seed_size node ne
  have h := blowup G R u x inj adj (fun t => K t.1.1) (pick node K k)
    (fun t => valid t.1.1) (fun i j diff r => pick_pair node K k diff (size i j diff r))
  apply (Nat.mul_le_mul_left (Fintype.card F) h).trans
  unfold Clone Line
  rw [mul_add,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,
    mul_pow]
  simp only [Fintype.card_fun] at eq ⊢
  rw [← eq]
  exact le_of_eq (by ring)

end
end ErdosFaudreeOrdmanRectangle.Lift
