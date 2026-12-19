import Conjectures.Asides.Xkcd2529Reflect

/-! # The successive spans form a strictly decreasing sequence -/

namespace MarbleWalk.Bridges
open Finset

/-- The part of w still being unfolded lies strictly above row z and reaches
row y. All earlier vertices lie at or below z. -/
def Front (w : Path) (z y : ℕ) :=
  ∃ a b : Path, w = a ++ b ∧
    (∀ q ∈ a, (z:ℤ) < q.2 ∧ q.2 ≤ y) ∧ (∃ q ∈ a, q.2 = y) ∧ (∀ q ∈ b, q.2 ≤ z)

variable {z y n : ℕ} {w a b : Path}

theorem Front.pos (hf : Front w z y) : z < y := by
  obtain ⟨a,_,_,h,⟨q,hq,eq⟩,_⟩ := hf
  have := (h q hq).1
  omega

theorem Front.bounds (hf : Front w z y) :
    (∀ p ∈ w, p.2 ≤ y) ∧ (∃ p ∈ w, p.2 = y) := by
  have := hf.pos
  obtain ⟨a,b,rfl,h,⟨q,hq,eq⟩,hb⟩ := hf
  refine ⟨?_,q,List.mem_append_left _ hq,eq⟩
  intro p hp
  rcases List.mem_append.mp hp with hp|hp
  · exact (h _ hp).2
  · have := hb _ hp; omega

theorem Front.mk (ha : a ≠ []) (hi : ∀ p ∈ a, (z:ℤ) < p.2)
    (lo : ∀ p ∈ b, p.2 ≤ z) : ∃ y, Front (a ++ b) z y := by
  have e : a.toFinset.Nonempty := by
    cases a with
    | nil => contradiction
    | cons p _ => exact ⟨p,List.mem_toFinset.mpr List.mem_cons_self⟩
  obtain ⟨q,hq,mx⟩ := a.toFinset.exists_max_image Prod.snd e
  have hq' := List.mem_toFinset.mp hq
  have := hi q hq'
  refine ⟨q.2.toNat,a,b,rfl,?_,⟨q,hq',by omega⟩,lo⟩
  intro p hp
  have := mx p (List.mem_toFinset.mpr hp)
  exact ⟨hi p hp,by omega⟩

theorem first_front (hw : SAW n w) (hn : 0 < n) (hh : Half w) :
    ∃ y ≤ n, Front w 0 y := by
  have he : w.dropLast ≠ [] := by
    intro e
    have := hw.body_length
    rw [e,List.length_nil] at this
    omega
  have high (p : Point) (hp : p ∈ w.dropLast) : (↑(0:ℕ):ℤ) < p.2 := by
    have h : p ∈ w := by rw [← hw.recover]; exact List.mem_append_left _ hp
    exact hh p h (fun e => hw.no_origin (e ▸ hp))
  obtain ⟨y,hf⟩ := Front.mk (b := [origin]) he high (by simp [origin])
  rw [hw.recover] at hf
  obtain ⟨q,hq,eq⟩ := hf.bounds.2
  have := hw.high q hq
  exact ⟨y,by omega,hf⟩

theorem Front.next (hw : SAW n w) (hh : Half w) (hf : Front w z y)
    (no : ¬Bridge w) : SAW n (fold y w) ∧ Half (fold y w) ∧
      ∃ x, Front (fold y w) y x ∧ x-y < y-z := by
  have bounds := hf.bounds.1
  obtain ⟨a,b,rfl,h,att,_⟩ := hf
  obtain ⟨c,p,t,rfl,low,eq⟩ := first_peak (fun q hq => (h q hq).2) att
  simp only [List.append_assoc,List.cons_append] at *
  have hc : c ≠ [] := by
    intro e
    apply no
    refine ⟨hh,?_⟩
    rw [e,List.nil_append] at bounds ⊢
    intro q hq
    change q.2 ≤ p.2
    exact (bounds q hq).trans_eq eq.symm
  have rest : ∀ q ∈ p :: (t ++ b), q.2 ≤ y := fun q hq =>
    bounds q (List.mem_append_right _ hq)
  obtain ⟨h₁,h₂⟩ := fold_safe low eq rest hw hh
  refine ⟨h₁,h₂,?_⟩
  rw [fold_prefix low eq]
  have above : ∀ q ∈ c.map (mirror y), (y:ℤ) < q.2 := by
    intro q hq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have := low r hr
    simp only [mirror]
    omega
  obtain ⟨x,hx⟩ := Front.mk (by simpa using hc) above rest
  refine ⟨x,hx,?_⟩
  obtain ⟨q,hq,hxq⟩ := hx.bounds.2
  have := hx.pos
  rcases List.mem_append.mp hq with hq|hq
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
    have := (h r (List.mem_append_left _ hr)).1
    simp only [mirror] at hxq
    omega
  · have := rest q hq
    omega

end MarbleWalk.Bridges
