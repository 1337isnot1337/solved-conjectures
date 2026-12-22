import Conjectures.PostageBuckets

namespace Postage.Place.Stage
open Finset
noncomputable section

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  (G : Stage pos h n m S T X)


/-- A second bucket that contains all vertices of one edge. -/
structure Net (ω : G.Ω) (e : G.Edge) where
  a : ℕ
  other : a ≠ G.bucket ω e
  F : Fin h → G.Edge
  loc : Fin h → Fin h
  fits : ∀ i, G.bucket ω (F i) = a
  alone : ∀ i, G.Alone ω (F i)
  links : ∀ i, G.vertex e i = G.vertex (F i) (loc i)

def Clean (ω : G.Ω) (e : G.Edge) := G.Alone ω e ∧ ¬Nonempty (G.Net ω e)

theorem not_covered (ω : G.Ω) (e : G.Edge) (he : G.Clean ω e) (a : ℕ)
    (ha : a ≠ G.bucket ω e) :
    ∃ i, ∀ f, G.Clean ω f → G.bucket ω f = a →
      ∀ j, G.vertex e i ≠ G.vertex f j := by
  by_contra! ht
  choose F hF hb j hj using ht
  exact he.2 ⟨⟨a,ha,F,j,hb,fun i => (hF i).1,hj⟩⟩

namespace Net

open scoped Classical

variable {h n m k t s Q : ℕ} {pos : Bool}
  {S T X : Type} [Fintype S] [Fintype X]
  {G : Stage pos h n m S T X} {ω : G.Ω} {e f g : G.Edge}
  (N : G.Net ω e)


def family := univ.image N.F
theorem mem (i : Fin h) : N.F i ∈ N.family := mem_image_of_mem _ (mem_univ _)

theorem same_bucket (hf : f ∈ N.family) : G.bucket ω f = N.a := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact N.fits i

theorem isolated (hf : f ∈ N.family) : G.Alone ω f := by
  obtain ⟨i,_,rfl⟩ := mem_image.mp hf
  exact N.alone i

theorem distinct (hf : f ∈ N.family) (hg : g ∈ N.family)
    {i j : Fin h} (he : G.lab f i = G.lab g j) : f = g :=
  N.isolated hf _ ((N.same_bucket hg).trans (N.same_bucket hf).symm) ⟨i,j,he⟩

theorem misses (hf : f ∈ N.family) : ∃ i, N.F i ≠ f := by
  by_contra! ht
  have he : ∀ i, ∃ j, G.vertex e i = G.vertex f j :=
    fun i => ⟨N.loc i,by rw [N.links,ht]⟩
  have hv := same_sum (G.vertex_inj e) he (G.mark ω)
  rw [G.sum_mark,G.sum_mark] at hv
  apply N.other
  rw [← N.same_bucket hf,bucket,bucket,Int.ofNat_inj.mp hv]

theorem many (hh : 0 < h) : 2 ≤ N.family.card := by
  let i : Fin h := ⟨0,hh⟩
  obtain ⟨j,hj⟩ := N.misses (N.mem i)
  by_contra! hl
  exact hj (card_le_one.mp (by omega : N.family.card ≤ 1) _ (N.mem j) _ (N.mem i))

end Net

end
end Postage.Place.Stage
