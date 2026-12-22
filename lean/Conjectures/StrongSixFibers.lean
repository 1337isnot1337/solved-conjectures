import Conjectures.StrongSixRandom
import Conjectures.StrongSixIncidence

/-!
# From single-row probabilities to incidence bounds

Each equation on the projected slope fixes one target per parameter
row. We count the permitted tuples of row parameters independently and
leave the free tail unrestricted.
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

variable {M H S U F K Z : Type} [Field F] [Fintype F] [Fintype U]
    [Fintype M] [Fintype H] [Fintype Z] [Fintype S] [Fintype K]

attribute [-instance] Fintype.decidablePiFintype in
/-- The measure of a fiber for the entire slope is at most the m-th
power of the largest one-row probability, with m the number of rows
chosen from the table. -/
theorem slope_fiber {φ : Z → S ⊕ U → F} (hφ : Function.Injective φ)
    {C : Finset (Matrix (M ⊕ Option H) (S ⊕ U) F)} (hc : (C : Set _) = rowSlopes M H φ)
    (L : Matrix K (S ⊕ U) F) {θ : ℝ}
    (bound : ∀ w : K → F, ((univ.filter fun z => L *ᵥ φ z = w).card : ℝ) ≤
      Fintype.card Z * θ)
    (Y : Matrix K (M ⊕ Option H) F) :
    ((C.filter fun X => L*Xᵀ = Y).card : ℝ) ≤ C.card * θ^Fintype.card M := by
  let build (t : (M → Z) × (Option H → U → F)) := (assemble φ t).val
  have inj : Function.Injective build := fun _ _ he =>
    (assemble_bijective hφ).1 (Subtype.ext he)
  have all : C = univ.image build := by
    ext X
    rw [← Finset.mem_coe,hc]
    constructor
    · intro hx
      obtain ⟨t,ht⟩ := (assemble_bijective hφ).2 (⟨X,hx⟩ : rowSlopes M H φ)
      exact mem_image.mpr ⟨t,mem_univ _,congrArg Subtype.val ht⟩
    · intro hx
      obtain ⟨t,_,rfl⟩ := mem_image.mp hx
      exact (assemble φ t).property
  let options (i : M) := univ.filter fun z => L *ᵥ φ z = (fun k => Y k (.inl i))
  let G := Fintype.piFinset options ×ˢ (univ : Finset (Option H → U → F))
  have cover : (C.filter fun X => L*Xᵀ = Y) ⊆ G.image build := by
    intro X hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    rw [all] at hx
    obtain ⟨t,_,rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨t,mem_product.mpr ⟨Fintype.mem_piFinset.mpr ?_,mem_univ _⟩,rfl⟩
    intro i
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    funext k
    exact congrArg (fun Y : Matrix K (M ⊕ Option H) F => Y k (.inl i)) he
  have prod : ((Fintype.piFinset options).card : ℝ) ≤
      (Fintype.card Z * θ)^Fintype.card M := by
    rw [Fintype.card_piFinset,Nat.cast_prod]
    calc
      _ ≤ ∏ _i : M, ((Fintype.card Z : ℝ)*θ) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => bound (fun k => Y k (.inl i)))
      _ = _ := by rw [prod_const,card_univ]
  have size : C.card = Fintype.card Z ^ Fintype.card M *
      Fintype.card (Option H → U → F) := by
    rw [all,card_image_of_injective _ inj,card_univ,Fintype.card_prod,Fintype.card_fun]
  refine (Nat.cast_le.mpr ((card_le_card cover).trans card_image_le)).trans ?_
  unfold G
  rw [size,card_product,card_univ,Nat.cast_mul,Nat.cast_mul,Nat.cast_pow]
  exact (mul_le_mul_of_nonneg_right prod (Nat.cast_nonneg _)).trans_eq (by rw [mul_pow]; ring)

/-- Cardinality of a full matrix space. -/
def matrixSize (K I F : Type) [Fintype K] [Fintype I] [Fintype F] :=
  Fintype.card (Matrix K I F)

theorem matrixSize_eq (K I F : Type) [Fintype K] [Fintype I] [Fintype F] :
    matrixSize K I F = Fintype.card F ^ (Fintype.card K * Fintype.card I) := by
  change Fintype.card (K → I → F) = _
  rw [Fintype.card_fun,Fintype.card_fun,← pow_mul,mul_comm]

/-- The frequency sum over nonzero projections. -/
def projectionSum {K J F : Type} [Field F] [Fintype K] [Fintype J] [Fintype F]
    (μ : Matrix K J F → ℝ) := ∑ L ∈ univ.erase 0, Real.sqrt (μ L)

attribute [-instance] Fintype.decidablePiFintype in
/-- Apply the incidence estimate with the m-th powers of the single-row
rates as the projection bounds. -/
theorem row_incidence {p : ℕ} [CharP F p] (hp : Fintype.card F = p)
    {φ : Z → S ⊕ U → F} (hφ : Function.Injective φ)
    {C : Finset (Matrix (M ⊕ Option H) (S ⊕ U) F)} (hc : (C : Set _) = rowSlopes M H φ)
    (θ : Matrix K (S ⊕ U) F → ℝ) (hθ : ∀ L ≠ 0, 0 ≤ θ L)
    (bound : ∀ L : Matrix K (S ⊕ U) F, L ≠ 0 → ∀ w : K → F,
      ((univ.filter fun z => L *ᵥ φ z = w).card : ℝ) ≤
      Fintype.card Z * θ L)
    (small : projectionSum (fun L => θ L ^ Fintype.card M) ≤ 1 / (p : ℝ))
    (hC : C.card ≤ matrixSize K (M ⊕ Option H) F)
    (f : Matrix K (M ⊕ Option H) F → Matrix K (S ⊕ U) F)
    (g : Matrix (M ⊕ Option H) (S ⊕ U) F → Matrix K (S ⊕ U) F)
    (A : Finset (Matrix K (M ⊕ Option H) F))
    (B : Finset (Matrix (M ⊕ Option H) (S ⊕ U) F)) (hB : B ⊆ C) :
    |(incidences f g A B : ℝ) - (A.card : ℝ)*B.card / matrixSize K (S ⊕ U) F| ≤
      (matrixSize K (M ⊕ Option H) F : ℝ)^2 /
        (p * (matrixSize K (S ⊕ U) F : ℝ)) := by
  exact prime_incidence f g hp A B C hB hC (fun L => θ L ^ Fintype.card M)
    (fun L hl => pow_nonneg (hθ L hl) _) (fun L hl => slope_fiber hφ hc L (bound L hl)) small

private theorem fits_table {D : Type} [Fintype D] {a b h : ℕ}
    (hc : (a : ℤ) ≤ (b : ℤ)^h)
    (he : (Fintype.card D : ℤ)*(a : ℤ)^2 < (b : ℤ)^(2*h))
    (z : D → Fin a) (j : Option D) :
    0 ≤ encoded (coordinates z) j ∧
      encoded (coordinates z) j < (b : ℤ)^blockLength h j := by
  cases j with
  | some i =>
    exact ⟨Int.natCast_nonneg _,(Int.ofNat_lt.mpr (z i).isLt).trans_le hc⟩
  | none =>
    have hle (i : D) : (coordinates z i)^2 ≤ (a : ℤ)^2 :=
      pow_le_pow_left₀ (Int.natCast_nonneg _) (Int.ofNat_le.mpr (z i).isLt.le) _
    refine ⟨sum_nonneg (fun _ _ => sq_nonneg _),lt_of_le_of_lt ?_ he⟩
    simpa [encoded] using sum_le_sum (s := univ) (fun i _ => hle i)

attribute [-instance] Fintype.decidablePiFintype in
set_option maxHeartbeats 500000 in
/-- Given the finite size tests for selecting the table and the sum
bound for its rates, choose a family with both separation and the
incidence estimate. The same family works for all labels and subsets. -/
theorem choose_family (M H U F : Type) [Field F] [Fintype F] [Fintype U]
    [Fintype M] [Nonempty M] [Fintype H] [Nonempty H] [DecidableEq H]
    {a b h p : ℕ} [CharP F p] (hp : Fintype.card F = p) (hf : 16 ≤ p)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (ha : 0 < a) (hap : a ≤ p)
    (hb : 0 < b) (hbp : b ≤ p) (hh : 0 < h)
    (hcoord : 2 ≤ a*ρ) (hcarry : 4 ≤ b*ρ)
    (hc : (a : ℤ) ≤ (b : ℤ)^h)
    (he : (Fintype.card H : ℤ)*(a : ℤ)^2 < (b : ℤ)^(2*h))
    (nowrap : 2 * (Fintype.card M : ℤ) * (a*(b : ℤ)^2) < p)
    (size : (p : ℝ) ^
        (Fintype.card (Option H) * Fintype.card (Blocks H h ⊕ U) + Fintype.card (Option H)) ≤
      Real.exp ((Fintype.card (H → Fin a) : ℝ) *
        min ρ (1 / Real.sqrt ((p : ℝ)^Fintype.card (Option H))) / 2))
    (count : a^(Fintype.card H * Fintype.card M) * p^((Fintype.card H+1)*Fintype.card U) ≤
      matrixSize (Option H) (M ⊕ Option H) F)
    (small : projectionSum (fun L : Matrix (Option H) (Blocks H h ⊕ U) F =>
      rate ρ L ^ Fintype.card M) ≤ 1 / (p : ℝ)) :
    ∃ C : Finset (Matrix (M ⊕ Option H) (Blocks H h ⊕ U) F),
      Separates (Option H) (C : Set (Matrix (M ⊕ Option H) (Blocks H h ⊕ U) F)) ∧
      C.card = a^(Fintype.card H * Fintype.card M) * p^((Fintype.card H+1)*Fintype.card U) ∧
      ∀ (f : Matrix (Option H) (M ⊕ Option H) F → Matrix (Option H) (Blocks H h ⊕ U) F)
        (g : Matrix (M ⊕ Option H) (Blocks H h ⊕ U) F → Matrix (Option H) (Blocks H h ⊕ U) F)
        (A : Finset (Matrix (Option H) (M ⊕ Option H) F)) (B : Finset _), B ⊆ C →
        |(incidences f g A B : ℝ) -
          (A.card : ℝ)*B.card / matrixSize (Option H) (Blocks H h ⊕ U) F| ≤
        (matrixSize (Option H) (M ⊕ Option H) F : ℝ)^2 /
          (p * (matrixSize (Option H) (Blocks H h ⊕ U) F : ℝ)) := by
  obtain ⟨c,aux,bound⟩ := choose_table (Option H) H U F (by rw [hp]; exact hf) ρ ha hap hb hbp hh
    hcoord hcarry (fits_table hc he) (by rw [hp]; exact size)
  let φ := slopeTable c aux
  have hchar : 2 * (b : ℤ)^2 < p := by
    have h₁ : (1:ℤ) ≤ (Fintype.card M : ℤ)*a := by
      exact_mod_cast (Nat.mul_pos (Fintype.card_pos (α := M)) ha)
    refine lt_of_le_of_lt ?_ nowrap
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show (0:ℤ) ≤ 2*(b : ℤ)^2 by positivity)
    rw [one_mul] at h₂
    exact h₂.trans_eq (by ring)
  have inj : Function.Injective φ := slopeTable_injective c aux hb hc hchar
  let C := (rowSlopes M H φ).toFinset
  have hC : (C : Set _) = rowSlopes M H φ := Set.coe_toFinset _
  obtain ⟨sep,card⟩ := slopeTable_count M c aux ha hb hc he nowrap
  have eq : C.card = a^(Fintype.card H * Fintype.card M) *
      p^((Fintype.card H+1)*Fintype.card U) := by
    unfold C
    rw [Set.toFinset_card,← Nat.card_eq_fintype_card,← hp]
    exact card
  refine ⟨C,by rw [hC]; exact sep,eq,?_⟩
  have nn (L : Matrix (Option H) (Blocks H h ⊕ U) F) (_ : L ≠ 0) : 0 ≤ rate ρ L := by
    unfold rate
    split
    · exact hρ
    exact div_nonneg zero_le_one (Real.sqrt_nonneg _)
  exact row_incidence hp inj hC (rate ρ) nn bound small (eq.trans_le count)

end
end StrongSixShift
