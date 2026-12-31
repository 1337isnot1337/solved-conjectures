import HookBuild

/-!
# Adjoining a form and taking weighted components
-/

namespace HookAudit.Forms
open MvPolynomial

noncomputable section
variable {ι : Type} {w : ι → ℕ} {d n : ℕ} {f : Poly ι} {I : Ideal (Poly ι)}

abbrev part (w : ι → ℕ) (n : ℕ) := weightedHomogeneousComponent (R := ℚ) w n

theorem part_mul (hf : f ∈ space w d) (y : Poly ι) (n : ℕ) :
    part w n (f*y) = if d ≤ n then f * part w (n-d) y else 0 := by
  induction y using MvPolynomial.induction_on' with
  | add p q h g =>
    rw [mul_add,map_add,h,g,map_add,mul_add]
    split <;> simp
  | monomial m a =>
    have hm := isWeightedHomogeneous_monomial w m a rfl
    have prod := IsWeightedHomogeneous.mul hf hm
    by_cases eq : n = d + Finsupp.weight w m
    · rw [ite_eq_left (by omega),eq,Nat.add_sub_cancel_left]
      exact prod.weightedHomogeneousComponent_same.trans
        (congrArg (f * ·) hm.weightedHomogeneousComponent_same.symm)
    rw [show part w n _ = 0 from prod.weightedHomogeneousComponent_ne _ eq]
    split
    · rw [show part w (n-d) _ = 0 from hm.weightedHomogeneousComponent_ne _ (by omega),
        mul_zero]
    rfl

def Graded (w : ι → ℕ) (I : Ideal (Poly ι)) :=
  ∀ y ∈ I, ∀ n, part w n y ∈ I

def adjoin (I : Ideal (Poly ι)) (f : Poly ι) := I ⊔ Ideal.span {f}

theorem mem_adjoin {y : Poly ι} :
    y ∈ adjoin I f ↔ ∃ a ∈ I, ∃ b, a+f*b = y := by
  rw [adjoin,Submodule.mem_sup]
  constructor
  · rintro ⟨a,ha,z,hz,e⟩
    obtain ⟨b,rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact ⟨a,ha,b,e⟩
  rintro ⟨a,ha,b,e⟩
  exact ⟨a,ha,f*b,Ideal.mem_span_singleton.mpr (dvd_mul_right f b),e⟩

theorem graded_adjoin (g : Graded w I) (hf : f ∈ space w d) : Graded w (adjoin I f) := by
  intro y hy n
  obtain ⟨a,ha,b,rfl⟩ := mem_adjoin.mp hy
  rw [map_add,part_mul hf]
  refine mem_adjoin.mpr ⟨_,g _ ha n,?_⟩
  split
  · exact ⟨_,rfl⟩
  exact ⟨0,by rw [mul_zero]⟩

def piece (w : ι → ℕ) (I : Ideal (Poly ι)) (n : ℕ) : Submodule ℚ (Poly ι) :=
  space w n ⊓ I.restrictScalars ℚ

theorem mem_piece {y : Poly ι} : y ∈ piece w I n ↔ y ∈ space w n ∧ y ∈ I := Iff.rfl

theorem piece_lt (g : Graded w I) (hf : f ∈ space w d) (lt : n < d) :
    piece w (adjoin I f) n = piece w I n := by
  ext y
  rw [mem_piece,mem_piece]
  refine and_congr_right fun h => ?_
  constructor
  · intro hy
    obtain ⟨a,ha,b,e⟩ := mem_adjoin.mp hy
    have eq := congrArg (part w n) e
    rw [map_add,part_mul hf,ite_eq_right (by omega),add_zero,
      show part w n y = y from IsWeightedHomogeneous.weightedHomogeneousComponent_same h] at eq
    exact eq ▸ g _ ha n
  exact fun hy => mem_adjoin.mpr ⟨y,hy,0,by simp⟩

theorem piece_ge (g : Graded w I) (hf : f ∈ space w d) (le : d ≤ n) :
    piece w (adjoin I f) n =
      piece w I n ⊔ (space w (n-d)).map (LinearMap.mulLeft ℚ f) := by
  ext y
  rw [mem_piece,Submodule.mem_sup]
  constructor
  · rintro ⟨h,hy⟩
    obtain ⟨a,ha,b,e⟩ := mem_adjoin.mp hy
    have eq := congrArg (part w n) e
    rw [map_add,part_mul hf,ite_eq_left le,
      show part w n y = y from IsWeightedHomogeneous.weightedHomogeneousComponent_same h] at eq
    exact ⟨_,mem_piece.mpr ⟨weightedHomogeneousComponent_mem w a n,g _ ha n⟩,_,
      Submodule.mem_map.mpr ⟨_,weightedHomogeneousComponent_mem w b (n-d),rfl⟩,eq⟩
  rintro ⟨a,ha,z,hz,rfl⟩
  obtain ⟨b,hb,rfl⟩ := Submodule.mem_map.mp hz
  have prod := IsWeightedHomogeneous.mul hf hb
  rw [Nat.add_sub_of_le le] at prod
  exact ⟨(space w n).add_mem (mem_piece.mp ha).1 prod,
    mem_adjoin.mpr ⟨_,(mem_piece.mp ha).2,b,rfl⟩⟩

theorem piece_inf (reg : RegularMod I f) (hf : f ∈ space w d) (le : d ≤ n) :
    piece w I n ⊓ (space w (n-d)).map (LinearMap.mulLeft ℚ f) =
      (piece w I (n-d)).map (LinearMap.mulLeft ℚ f) := by
  ext y
  rw [Submodule.mem_inf,Submodule.mem_map,Submodule.mem_map]
  constructor
  · rintro ⟨h,b,hb,rfl⟩
    exact ⟨b,mem_piece.mpr ⟨hb,reg _ (mem_piece.mp h).2⟩,rfl⟩
  rintro ⟨b,hb,rfl⟩
  obtain ⟨h,m⟩ := mem_piece.mp hb
  have prod := IsWeightedHomogeneous.mul hf h
  rw [Nat.add_sub_of_le le] at prod
  exact ⟨mem_piece.mpr ⟨prod,I.mul_mem_left _ m⟩,b,h,rfl⟩

end
end HookAudit.Forms
