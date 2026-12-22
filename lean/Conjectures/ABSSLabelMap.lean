import Conjectures.ABSSLabelFamily

/-! Each outcome in the support partitions the labels by the images of the row blocks. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}
  {ω : V → V → V}

def J (S : State G) (g : V → V) (ω : V → V → V) (z : V) :=
  (Y S g z).image (ω (G.g z))

def Live (S : State G) (ω : V → V → V) :=
  ∀ A, Set.BijOn (ω A) ↑(S.part false A) ↑(S.part true A)

theorem Law.live (draw : Law S π) (pos : ∀ A, π A (ω A) ≠ 0) : Live S ω :=
  fun A => (draw A).bij _ (pos A)

theorem Rows.sub (r : Rows S g b C e) (z) : Y S g z ⊆ S.part false (G.g z) := by
  intro x hx
  obtain ⟨a,eq⟩ := mem_fiber.mp hx
  exact G.mem_pool.mpr ⟨a,by rw [← eq,r.parent x a]⟩

theorem Rows.Jsub (r : Rows S g b C e) (live : Live S ω) (z) :
    J S g ω z ⊆ S.part true (G.g z) := by
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (live _).mapsTo (r.sub _ hx)

theorem Rows.inj (r : Rows S g b C e) (live : Live S ω) (z) :
    Set.InjOn (ω (G.g z)) ↑(Y S g z) :=
  (live _).injOn.mono (r.sub z)

theorem Rows.card (r : Rows S g b C e) (live : Live S ω) (z) :
    (J S g ω z).card = (Y S g z).card := card_image_of_injOn (r.inj live z)

theorem Rows.labels (r : Rows S g b C e) (live : Live S ω) :
    ∃ h : V → V, ∀ z, fiber S.I h z = J S g ω z := by
  have witness (i : V) : ∃ x, i ∈ S.I →
      x ∈ S.part false (G.g i) ∧ ω (G.g i) x = i := by
    by_cases hi : i ∈ S.I
    · obtain ⟨x,hx,e⟩ := (live (G.g i)).surjOn (show i ∈ S.part true (G.g i)
        from G.mem_pool.mpr ⟨hi,rfl⟩)
      exact ⟨x,fun _ => ⟨hx,e⟩⟩
    exact ⟨i,fun h => False.elim (hi h)⟩
  choose t ht using witness
  refine ⟨fun i => g (t i),?_⟩
  intro z
  ext i
  rw [mem_fiber]
  constructor
  · rintro ⟨hi,eq⟩
    obtain ⟨x,xi⟩ := ht i hi
    have a : t i ∈ Y S g z := mem_fiber.mpr ⟨(G.mem_pool.mp x).1,eq⟩
    have agree : G.g z = G.g i :=
      ((G.mem_pool.mp (r.sub z a)).2.symm).trans (G.mem_pool.mp x).2
    exact mem_image.mpr ⟨t i,a,by rwa [agree]⟩
  intro hi
  obtain ⟨mem,eq⟩ := G.mem_pool.mp (r.Jsub live z hi)
  obtain ⟨a,h⟩ := ht i mem
  rw [eq] at a h
  obtain ⟨x,hx,q⟩ := mem_image.mp hi
  have same : t i = x := (live _).injOn a (r.sub z hx) (h.trans q.symm)
  exact ⟨mem,by rw [same]; exact (mem_fiber.mp hx).2⟩

end
end ABSS.Label
