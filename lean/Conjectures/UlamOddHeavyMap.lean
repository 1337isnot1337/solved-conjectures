import Conjectures.UlamOddHeavyDefs

namespace Ulam.Odd.Align.Heavy
open Finset Function Real PCF
open scoped Classical
noncomputable section

variable {d K n j : ℕ} {C t z N : ℝ}

variable {V Ω : Type} [DecidableEq V] {R Q F : System V}
    {P : Batch V} {l : Finset V → Finset V} {b : Ω → Finset V}
    {p : Finset V × Finset V} {L : ℝ}

/-- Extend the independently assigned core images to a single map. -/
theorem core_map (a : Prepared Q P d j) (T : Finset V → Finset V)
    (size : ∀ c ∈ cores P, (T c).card = j) :
    ∃ v : V → V, ∀ c ∈ cores P, c.image v = T c := by
  have w (c) (hc : c ∈ cores P) : ∃ σ : Equiv.Perm V, c.image σ = T c := by
    apply permute
    rw [size c hc]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hc
    exact (a.sizes _ hp).1
  choose σ hσ using w
  have ex (x : V) : ∃ y : V, ∀ c (h : c ∈ cores P), x ∈ c → y = σ c h x := by
    by_cases p : ∃ c ∈ cores P, x ∈ c
    · obtain ⟨c,hc,hx⟩ := p
      refine ⟨σ c hc x,?_⟩
      intro b hb h
      have e : c = b := by
        by_contra ne
        exact disjoint_left.mp (a.cover hc hb ne) hx h
      subst b
      rfl
    exact ⟨x,fun c h v => False.elim (p ⟨c,h,v⟩)⟩
  choose v q using ex
  refine ⟨v,fun c h => ?_⟩
  rw [← hσ c h]
  exact image_congr (fun x hx => q x c h hx)

theorem place (r : Uniform (d+1) R) (hi : j ≤ d) (size : ∀ i, (b i).card = j)
    (a : Prepared Q P d j) (w : (Finset V → Ω) × (V → V)) (l : Finset V → Finset V) :
    ∃ v : V → V, Placement Q R l (P.filter (success R l P b w)) v w.2 := by
  obtain ⟨v,hv⟩ := core_map a (fun c => b (w.1 c)) (fun _ _ => size _)
  have eq (p) (hp : p ∈ P) : p.1.image v = b (w.1 p.1) := hv _ (core_mem hp)
  have sz (p) (hp : p ∈ P) : (b (w.1 p.1)).card + p.2.card = d+1 := by
    rw [size,(a.sizes _ hp).2]
    omega
  refine ⟨v,fun _ hp => a.src _ (mem_filter.mp hp).1,
    fun _ hp => a.dis _ (mem_filter.mp hp).1,?_,?_,?_,?_,?_⟩
  · intro p hp
    rw [output,eq _ (mem_filter.mp hp).1]
    exact (mem_filter.mp hp).2.1
  · intro p hp
    obtain ⟨h,k,_⟩ := mem_filter.mp hp
    rw [eq _ h]
    exact (hit.full r (sz _ h) k).1
  · intro p hp x hx q hq y hy e
    obtain ⟨hp',_,c,_⟩ := mem_filter.mp hp
    have hq' := (mem_filter.mp hq).1
    by_cases t : q.1 = p.1
    · have same : (p.1.image v).card = p.1.card := by rw [eq p hp',size,(a.sizes p hp').1]
      exact (card_image_iff.mp same) hx (t ▸ hy) e
    apply False.elim
    apply c _ (core_mem hq') t
    left
    rw [← eq p hp',← eq q hq']
    exact not_disjoint_iff.mpr ⟨v x,mem_image_of_mem _ hx,mem_image.mpr ⟨y,hy,e.symm⟩⟩
  · intro p hp x hx q hq y hy e
    exact (mem_filter.mp hp).2.2.2.1 _ hx _
      (mem_biUnion.mpr ⟨q,(mem_filter.mp hq).1,hy⟩) e
  intro p hp q hq ne
  obtain ⟨hp',_,c,g⟩ := mem_filter.mp hp
  obtain ⟨hq',k,_⟩ := mem_filter.mp hq
  change Disjoint (l (output v w.2 p)) (l (output v w.2 q))
  rw [output,output,eq p hp',eq q hq']
  by_contra dis
  by_cases t : q.2 = p.2
  · have z : q.1 ≠ p.1 := fun e => ne (Prod.ext e t).symm
    rw [t] at dis
    unfold hit at k
    rw [t] at k
    exact c _ (core_mem hq') z (Or.inr ⟨k,dis⟩)
  exact g.2 _ hq' t ⟨k,dis⟩

end
end Ulam.Odd.Align.Heavy
