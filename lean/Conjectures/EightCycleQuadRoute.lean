import Conjectures.EightCycleQuadClosed

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

def step (R : A → B → Prop) (b : B) (z : A) : A × B :=
  if h : ∃ p : A × B, R p.1 b ∧ R p.1 p.2 ∧ R z p.2 then h.choose else (z,b)

theorem step_eq (u : GraphBounds R h) (no : ¬R z b)
    (e : R x b) (f : R x c) (i : R z c) : step R b z = (x,c) := by
  have ex : ∃ p : A × B, R p.1 b ∧ R p.1 p.2 ∧ R z p.2 := ⟨(x,c),e,f,i⟩
  rw [step,dite_eq_left ex]
  obtain ⟨a,d,k⟩ := ex.choose_spec
  obtain ⟨p,q⟩ := u.three no k d a i f e
  exact Prod.ext q p

def candidates (R : A → B → Prop) (a z : A) :=
  (fourPaths R a z).image Prod.fst

theorem candidates_card (u : GraphBounds R h) (ne : a ≠ z) :
    (candidates R a z).card ≤ h :=
  card_image_le.trans (u.left _ _ ne)

theorem Closed.full (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (p : S a c) (q : S z b) (e : R a b) :
    S a b := by
  by_contra n
  obtain ⟨d,x,r,s,t⟩ := g.step p q n
  have ne : a ≠ x := by rintro rfl; contradiction
  have eq := u.two ne (sub r) (sub s) e (sub t)
  exact n (eq ▸ r)

theorem Closed.route (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (hb : b ∈ links S a) (hz : z ∈ farSet S a) :
    (b,Quad.step R b z) ∈ fourPaths S a z := by
  obtain ⟨⟨d,hz⟩,_,n⟩ := far_iff.mp hz
  have p := link_iff.mp hb
  have no : ¬ S z b := fun h => n ⟨b,p,h⟩
  obtain ⟨c,x,i,f,e⟩ := g.step hz p no
  have nr : ¬ R z b := fun h => no (g.full u sub hz p h)
  rw [step_eq u nr (sub e) (sub f) (sub i)]
  exact four_iff.mpr ⟨(show b ≠ c from fun m => no (m.symm ▸ i)),(show x ≠ a from fun m => n ⟨c,m ▸ f,i⟩),
    (show x ≠ z from fun m => no (m ▸ e)),p,e,f,i⟩

theorem Closed.candidates (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (hz : z ∈ farSet S a) :
    links S a ⊆ candidates R a z := by
  intro b hb
  obtain ⟨l,m,n,p,q,r,s⟩ := four_iff.mp (g.route u sub hb hz)
  exact mem_image.mpr ⟨(b,Quad.step R b z),four_iff.mpr
    ⟨l,m,n,sub p,sub q,sub r,sub s⟩,rfl⟩

theorem Closed.last (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (hb : b ∈ links S a) (hz : z ∈ farSet S a) :
    S z (Quad.step R b z).2 :=
  (four_iff.mp (g.route u sub hb hz)).2.2.2.2.2.2

theorem Closed.inj (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) (hz : z ∈ farSet S a) :
    Set.InjOn (fun b => (Quad.step R b z).2) ↑(links S a) := by
  intro b hb c hc eq
  change (Quad.step R b z).2 = (Quad.step R c z).2 at eq
  obtain ⟨l,m,_,p,q,r,_⟩ := four_iff.mp (g.route u sub hb hz)
  obtain ⟨_,_,_,s,t,v,_⟩ := four_iff.mp (g.route u sub hc hz)
  have no : ¬ R a (Quad.step R b z).2 :=
    fun h => l (u.two m (sub q) (sub p) (sub r) h)
  have w : R (Quad.step R c z).1 (Quad.step R b z).2 := by rw [eq]; exact sub v
  exact (u.three no (sub p) (sub q) (sub r) (sub s) (sub t) w).1

end
end EightCycle.Quad
