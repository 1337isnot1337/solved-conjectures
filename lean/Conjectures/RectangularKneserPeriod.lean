import Conjectures.RectangularKneserDensity

/-!
Every period produces many disagreements. Move holes of the first
block of an antidiagonal back by multiples of the two periods into
the full square preceding that scale. One of each pair must disagree.
-/

namespace RectangularKneser
open Finset Filter Classical
noncomputable section

def Forward (E : Set Point) (q : ℕ) : Prop :=
  ∀ p ∈ E, ∀ i j : ℕ, (p.1 + q*i, p.2 + q*j) ∈ E

def errors (E : Set Point) : Set Point :=
  {p | p ∈ E ∧ p ∉ sums A A ∨ p ∈ sums A A ∧ p ∉ E}

def shift (q x : ℕ) := q*(x/q)

def moved (q n : ℕ) (p : Point) : Point :=
  (p.1 - shift q (500*scale n),p.2 - shift q (1000*scale n))

def base (n : ℕ) := range (7 * scale n) ×ˢ range (14 * scale n)

theorem base_hole {n : ℕ} {t : Point} (h : t ∈ base n) : (0,t) ∈ indices n :=
  mem_product.mpr ⟨mem_range.mpr (by dsimp; decide),h⟩

theorem shifted {q n : ℕ} (hq : 0 < q) (hn : q ≤ scale (n+1)) {t : Point}
    (ht : t ∈ base (n+1)) :
    let p := hole (n+1) (0,t)
    let w := moved q (n+1) p
    w ∈ box (1024 * scale (n+1)) (1024 * scale (n+1)) ∧ w ∈ sums A A ∧
    w.1 + shift q (500 * scale (n+1)) = p.1 ∧ w.2 + shift q (1000 * scale (n+1)) = p.2 := by
  intro p w
  have hx : 514*scale (n+1) < p.1 ∧ p.1 ≤ 528*scale (n+1) ∧
      1010*scale (n+1) < p.2 ∧ p.2 ≤ 1024*scale (n+1) := by
    simp only [base,mem_product,mem_range] at ht
    simp only [p,hole,Nat.zero_mul]
    omega
  have h (x : ℕ) : shift q x ≤ x ∧ x < shift q x + q := by
    unfold shift
    have := Nat.mod_lt x hq
    have := Nat.mod_add_div x q
    omega
  have := h (500*scale (n+1))
  have := h (1000*scale (n+1))
  have := growth n
  refine ⟨?_,between (n := n) ?_ ?_ ?_,?_,?_⟩ <;>
    simp only [box,mem_product,mem_Icc,w,moved] <;> omega

def errorImage (E : Set Point) (q n : ℕ) (t : Point) : ℕ × Point :=
  let p := hole n (0,t)
  if p ∈ E then (0,p) else (1,moved q n p)

theorem error_count {E : Set Point} {q : ℕ} (hq : 0 < q) (hp : Forward E q)
    (n : ℕ) (hn : q ≤ scale (n+1)) :
    49 * ((1024 * scale (n+1)) * (1024 * scale (n+1))) ≤
    1048576 * (points (errors E) (1024 * scale (n+1)) (1024 * scale (n+1))).card := by
  let u := 1024 * scale (n+1)
  have card : (base (n+1)).card ≤ (range 2 ×ˢ points (errors E) u u).card := by
    refine card_le_card_of_injOn (errorImage E q (n+1)) ?_ ?_
    · intro t ht
      have a := mem_filter.mp (hole_disjoint (base_hole ht))
      obtain ⟨b,c,d,e⟩ := shifted hq hn ht
      simp only [errorImage]
      split
      next h =>
        exact mem_product.mpr ⟨mem_range.mpr (by dsimp; decide),mem_filter.mpr
          ⟨a.1,Or.inl ⟨h,a.2⟩⟩⟩
      next h =>
        refine mem_product.mpr ⟨mem_range.mpr (by dsimp; decide),mem_filter.mpr
          ⟨b,Or.inr ⟨c,fun he => h ?_⟩⟩⟩
        have hh := hp _ he (500 * scale (n+1) / q) (1000 * scale (n+1) / q)
        unfold shift at d e
        rwa [d,e,Prod.mk.eta] at hh
    · intro t ht z hz he
      have inj : hole (n+1) (0,t) = hole (n+1) (0,z) → t = z :=
        fun e => congrArg Prod.snd (hole_inj _ (base_hole ht) (base_hole hz) e)
      simp only [errorImage] at he
      split at he <;> split at he
      · exact inj (congrArg Prod.snd he)
      · simp at he
      · simp at he
      · have e : moved q (n+1) (hole (n+1) (0,t)) =
            moved q (n+1) (hole (n+1) (0,z)) := congrArg Prod.snd he
        obtain ⟨_,_,x,y⟩ := shifted hq hn ht
        obtain ⟨_,_,x',y'⟩ := shifted hq hn hz
        rw [e] at x y
        exact inj (Prod.ext (x.symm.trans x') (y.symm.trans y'))
  simp only [base,card_product,card_range] at card
  change _ ≤ 1048576 * (points (errors E) u u).card
  have eq : 49 * ((1024 * scale (n+1)) * (1024 * scale (n+1))) =
      524288 * (7 * scale (n+1) * (14 * scale (n+1))) := by ring
  omega

theorem periodic_errors {E : Set Point} {q : ℕ} (hq : 0 < q) (hp : Forward E q) :
    49/1048576 ≤ upper (errors E) := by
  refine le_limsup_of_frequently_le ?_ (above _)
  apply frequently_atTop.mpr
  intro p
  let n := p.1+p.2+q
  let u := 1024 * scale (n+1)
  have g : p.1+p.2+q+1 < scale (n+1) := large (n+1)
  have h : (0:ℝ) < u := by exact_mod_cast (show 0 < u by unfold u; omega)
  have e : 49 * ((u:ℝ)*u) ≤ 1048576 * ((points (errors E) u u).card:ℝ) := by
    exact_mod_cast error_count hq hp n (by omega)
  refine ⟨(u,u),⟨by dsimp [u]; omega,by dsimp [u]; omega⟩,?_⟩
  exact (le_div_iff₀ (mul_pos h h)).mpr (by linarith)

end
end RectangularKneser
