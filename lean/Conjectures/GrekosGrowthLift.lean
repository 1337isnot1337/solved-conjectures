import Conjectures.GrekosGrowthDigits

/-! Lift a modular representation by one digit after reducing all
representatives. The correction accounts for their carries. For the
exact tail choose a strict prefix whose next two places suffice. -/

namespace GrekosOrderGrowth
open Finset
noncomputable section

namespace Block
variable {P : Set ℕ} {h m n R X M L i j a b V : ℕ} {B : Finset ℕ}

theorem lift_one (s : Alphabet h M B)
    (old : Ordinary (strict P X M B i) h (place X M i)) :
    Ordinary (strict P X M B (i+1)) h (place X M (i+1)) := by
  let V := place X M i
  have hv : 0 < V := old.pos
  have hm : 0 < M := s.pos
  have dv : V ∣ place X M (i+1) := place_dvd (Nat.le_succ _)
  refine ⟨by rw [place_succ]; exact Nat.mul_pos hv hm,⟨old.zero.1,fun _ _ => ?_⟩,?_,?_⟩
  · simpa only [digit,Nat.zero_div,Nat.zero_mod] using s.zero
  · intro x y e
    have he := old.periodic x y (e.of_dvd dv)
    constructor
    · intro u
      refine ⟨((he.mp ⟨u.1,fun j hj => u.2 j (by omega)⟩).1),fun j hj => ?_⟩
      rw [← digit_congruent hj e]
      exact u.2 j hj
    intro u
    refine ⟨((he.mpr ⟨u.1,fun j hj => u.2 j (by omega)⟩).1),fun j hj => ?_⟩
    rw [digit_congruent hj e]
    exact u.2 j hj
  intro n
  obtain ⟨x,hx,hs⟩ := old.full n
  let y (j) := x j % V
  have hy (j) : y j ≡ x j [MOD V] := Nat.mod_modEq _ _
  have hsum : (∑ j, y j) ≡ n [MOD V] := (sum_congruent hy).trans hs
  obtain ⟨t,ht⟩ := adjust (Nat.mul_pos hv hm) (dvd_mul_right V M) hsum
  obtain ⟨z,hz,ht'⟩ := s.full t
  refine ⟨fun j => y j + V*z j,?_,?_⟩
  · intro j
    have h1 : y j + V*z j ≡ x j [MOD V] := Nat.add_modulus_mul_modEq_iff.mpr (hy j)
    have h2 := (old.periodic _ _ h1).mpr (hx j)
    refine ⟨h2.1,fun l hl => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|rfl
    · exact h2.2 l lt
    rw [digit_add old.pos (Nat.mod_lt _ hv) (s.lt _ (hz j))]
    exact hz j
  rw [place_succ,sum_add_distrib,← mul_sum]
  exact ((ht'.mul_left' V).add_left _).trans ht

theorem strict_full (op : Ordinary P h m) (hh : 2 ≤ h) (hx : 0 < X) (hd : m ∣ X)
    (s : Alphabet h M B) (i : ℕ) : Ordinary (strict P X M B i) h (place X M i) := by
  induction i with
  | zero =>
    rw [place_zero,show strict P X M B 0 = P by ext; simp [strict]]
    exact multiple op hh hx hd
  | succ i ih => exact lift_one s ih

theorem ordinary_full (op : Ordinary P h m) (hh : 2 ≤ h) (hx : 0 < X) (hd : m ∣ X)
    (s : Alphabet h M B) (L : ℕ) : Ordinary (ordinary P X M B L) h (place X M L) := by
  have old := strict_full op hh hx hd s L
  have sub := strict_subset P X M B L
  refine ⟨old.pos,sub old.zero,?_,?_⟩
  · intro a b e
    change (a ∈ P ∧ (bad X M B L a).card ≤ 2) ↔ (b ∈ P ∧ (bad X M B L b).card ≤ 2)
    rw [bad_periodic e,op.periodic a b (e.of_dvd (hd.trans (start_dvd _)))]
  intro n
  obtain ⟨x,he,hs⟩ := old.full n
  exact ⟨x,fun i => sub (he i),hs⟩

theorem cover (op : Ordinary P h m) (hh : 2 ≤ h) (hd : m ∣ X)
    (high : R < X) (wide : h*(R+m) ≤ X) (s : Alphabet h M B) (L : ℕ)
    (hn : X ≤ n) : Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n := by
  have lift (i : ℕ) (bound : i = L ∨ n < place X M (i+2))
      (e : Rep {x | R < x ∧ x ∈ strict P X M B i} h n) :
      Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n := by
    obtain ⟨x,he,hs⟩ := e
    refine ⟨x,fun j => ⟨(he j).1,?_⟩,hs⟩
    rcases bound with rfl|lt
    · exact strict_subset _ _ _ _ _ (he j).2
    have hle : x j ≤ n := (single_le_sum (f:=x) (fun _ _ => Nat.zero_le _) (mem_univ j)).trans_eq hs
    exact two_extra s (he j).2 (hle.trans_lt lt) _
  suffices ∀ i, (i = L ∨ n < place X M (i+2)) →
      Rep {x | R < x ∧ x ∈ ordinary P X M B L} h n from this L (Or.inl rfl)
  intro i bound
  induction i with
  | zero =>
    apply lift 0 bound
    rw [show strict P X M B 0 = P by ext; simp [strict]]
    exact op.tail (by omega) R (wide.trans hn)
  | succ i ih =>
    by_cases e : h*(R+place X M (i+1)) ≤ n
    · exact lift (i+1) bound ((strict_full op hh (by omega) hd s _).tail (by omega) R e)
    apply ih
    right
    have hR := high.le.trans (start_le (X:=X) s.pos (i+1))
    have hM : 2*h ≤ M := by have := s.large; omega
    rw [show i+2 = (i+1)+1 from rfl,place_succ X M (i+1)]
    exact (lt_of_not_ge e).trans_le (by
      linarith only [Nat.mul_le_mul_left h hR,Nat.mul_le_mul_left (place X M (i+1)) hM])

end Block
end
end GrekosOrderGrowth
