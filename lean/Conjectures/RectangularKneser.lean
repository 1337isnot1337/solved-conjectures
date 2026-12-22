import Conjectures.RectangularKneserPeriod

/-!
# Ackelsberg and Richter, Question 16.4

We use positive lattice points in the ambient natural grid. A period in
each direction suffices. In particular, the triangular lattice with
basis (a,0),(b,c) has the common period ac. Integer translates are
allowed, and even an infinite union of translates cannot agree with the
sumset up to an error of zero upper rectangular density.
-/

namespace RectangularKneser
open Finset
noncomputable section

def quadrant (a b c : ℕ) : Set Point :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ ∃ n m : ℤ,
    (p.1 : ℤ) = a*n+b*m ∧ (p.2 : ℤ) = c*m}

def translates (T : Set (ℤ × ℤ)) (H : Set Point) : Set Point :=
  {p | ∃ t ∈ T, ∃ h ∈ H, (p.1 : ℤ) = t.1 + h.1 ∧ (p.2 : ℤ) = t.2 + h.2}

theorem periods (a b c : ℕ) : Forward (quadrant a b c) (a*c) := by
  rintro p ⟨hx,hy,n,m,e,d⟩ i j
  refine ⟨by dsimp; omega,by dsimp; omega,n+c*i-b*j,m+a*j,?_,?_⟩ <;>
    push_cast
  · rw [e]; ring
  · rw [d]; ring

theorem translate_period {q : ℕ} {H : Set Point} (h : Forward H q) (T : Set (ℤ × ℤ)) :
    Forward (translates T H) q := by
  rintro p ⟨t,ht,z,hz,e,d⟩ i j
  refine ⟨t,ht,_,h _ hz i j,?_,?_⟩
  · push_cast
    rw [e]
    ring
  · push_cast
    rw [d]
    ring

theorem contains_grid {a c : ℕ} (b : ℕ) (ha : 0 < a) (hc : 0 < c) {i j : ℕ}
    (hi : 0 < i) (hj : 0 < j) : (a*c*i,a*c*j) ∈ quadrant a b c := by
  refine ⟨by dsimp; positivity,by dsimp; positivity,
    (c:ℤ)*i-(b:ℤ)*j,(a:ℤ)*j,?_,?_⟩ <;> push_cast <;> ring

theorem saturation {q : ℕ} (hq : 0 < q) {H : Set Point}
    (h : ∀ i j : ℕ, 0 < i → 0 < j → (q*i,q*j) ∈ H) :
    lower (sums A H) = 1 := by
  obtain ⟨x,y,c⟩ := thick q
  refine lower_full (b := x+y+q) ?_
  intro p hx hy
  have h1 := Nat.mod_lt (p.1-x) hq
  have h2 := Nat.mod_lt (p.2-y) hq
  have hx' := Nat.mod_add_div (p.1-x) q
  have hy' := Nat.mod_add_div (p.2-y) q
  have ix : 0 < (p.1-x)/q := Nat.div_pos (by omega) hq
  have iy : 0 < (p.2-y)/q := Nat.div_pos (by omega) hq
  refine ⟨_,c _ _ h1 h2,_,h _ _ ix iy,?_⟩
  ext <;> simp only [Prod.fst_add,Prod.snd_add] <;> omega

theorem numerical_conclusions :
    65472/65536 ≤ 2*lower A ∧ lower (sums A A) ≤ 65409/65536 ∧ upper (sums A A) = 1 :=
  ⟨lower_A,lower_sums.trans (by norm_num),upper_sums⟩

theorem rectangular_counterexample :
    ∃ S : Set Point, S.Nonempty ∧ (∀ p ∈ S, 0 < p.1 ∧ 0 < p.2) ∧
      lower (sums S S) < lower S + lower S ∧
      ∀ a b c : ℕ, 0 < a → 0 < c → b < a →
        (let H := quadrant a b c
         lower (sums S H) = 1 ∧
         lower (sums S S) < lower (sums S H) + lower (sums S H) - lower H ∧
         ∀ T : Set (ℤ × ℤ), 0 < upper {p |
           (p ∈ translates T H ∧ p ∉ sums S S) ∨ (p ∈ sums S S ∧ p ∉ translates T H)}) := by
  refine ⟨A,⟨(2,1),origin_even⟩,fun _ hp => coordinate_pos hp,?_,?_⟩
  · linarith [lower_A,lower_sums]
  intro a b c ha hc _
  have hq := Nat.mul_pos ha hc
  have e := saturation hq (H := quadrant a b c) (fun _ _ => contains_grid b ha hc)
  refine ⟨e,?_,fun T => ?_⟩
  · linarith [lower_bound (quadrant a b c),lower_sums]
  · exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 49 / 1048576)
      (periodic_errors hq (translate_period (periods a b c) T))

end
end RectangularKneser
