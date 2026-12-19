import Conjectures.StrongSixFibers
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Summing projection bounds by image

Every subspace of the k-dimensional target is the image of a linear
projection. Thus there are at most p^(k²) possible images. For an image
of size D the u columns of the tail admit at most D^u choices, whereas
the contribution of each nonzero tail decays as D^(-m/4).
-/

namespace StrongSixShift
open Finset Matrix
open scoped Classical
noncomputable section

variable {H K U F : Type} {h : ℕ} [Field F] [Fintype F] [Fintype U] [Fintype K]

private def endImage (P : Matrix K K F) := univ.image (fun x => P *ᵥ x)

private theorem represent_image (L : Matrix K (Blocks H h ⊕ U) F) :
    ∃ P : Matrix K K F, endImage P = tailImage L := by
  let A : Matrix K U F := Matrix.of fun i u => L i (.inr u)
  let W := LinearMap.range (Matrix.toLin' A)
  obtain ⟨Q,hq⟩ := Submodule.exists_isCompl W
  let f := W.projection Q hq
  have hw : LinearMap.range f = W := Submodule.range_projection hq
  refine ⟨LinearMap.toMatrix' f,?_⟩
  ext y
  simp only [endImage,tailImage,mem_image,mem_univ,true_and,LinearMap.toMatrix'_mulVec]
  change y ∈ LinearMap.range f ↔ y ∈ W
  rw [hw]

/-- The number of distinct images is bounded by the number of square
matrices on the target. -/
theorem image_count (S : Finset (Matrix K (Blocks H h ⊕ U) F)) :
    (S.image tailImage).card ≤ Fintype.card F ^ (Fintype.card K * Fintype.card K) := by
  have hsub : S.image tailImage ⊆ (univ : Finset (Matrix K K F)).image endImage := by
    intro D hd
    obtain ⟨L,_,rfl⟩ := mem_image.mp hd
    obtain ⟨P,hp⟩ := represent_image L
    exact mem_image.mpr ⟨P,mem_univ _,hp⟩
  refine ((card_le_card hsub).trans card_image_le).trans_eq ?_
  rw [card_univ]
  exact matrixSize_eq K K F

variable [Fintype H]

omit [Field F] in
/-- A matrix with a specified tail image D has freely chosen initial
columns and all remaining columns in D. -/
private theorem column_count (S : Finset (Matrix K (Blocks H h ⊕ U) F))
    (D : Finset (K → F)) (hs : ∀ L ∈ S, ∀ u : U, (fun k => L k (.inr u)) ∈ D) :
    S.card ≤ Fintype.card F ^ (Fintype.card K * Fintype.card (Blocks H h)) *
      D.card ^ Fintype.card U := by
  let f (L : Matrix K (Blocks H h ⊕ U) F) :=
    (Matrix.of (fun k (i : Blocks H h) => L k (.inl i)),fun (u : U) k => L k (.inr u))
  let T := (univ : Finset (Matrix K (Blocks H h) F)) ×ˢ
    Fintype.piFinset (fun _ : U => D)
  have bound : S.card ≤ T.card := by
    refine card_le_card_of_injOn f ?_ ?_
    · exact fun L hL => mem_product.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr (hs L hL)⟩
    intro L _ R _ e
    ext k t
    cases t with
    | inl i => exact congrArg (fun a => a k i) (congrArg Prod.fst e)
    | inr u => exact congrArg (fun a => a u k) (congrArg Prod.snd e)
  refine bound.trans_eq ?_
  unfold T
  rw [card_product,card_univ,Fintype.card_piFinset,prod_const,card_univ]
  congr 1
  change Fintype.card (K → Blocks H h → F) = _
  rw [Fintype.card_fun,Fintype.card_fun,← pow_mul,mul_comm]

theorem count_by_image (S : Finset (Matrix K (Blocks H h ⊕ U) F)) (D : Finset (K → F)) :
    (S.filter fun L => tailImage L = D).card ≤
      Fintype.card F ^ (Fintype.card K * Fintype.card (Blocks H h)) *
      D.card ^ Fintype.card U := by
  apply column_count
  intro L hl u
  rw [← (mem_filter.mp hl).2]
  simp only [tailImage,mem_image,mem_univ,true_and]
  refine ⟨fun v => if v = u then 1 else 0,?_⟩
  funext k
  simp [tailMap,mul_ite]

private theorem count_zero (S : Finset (Matrix K (Blocks H h ⊕ U) F)) :
    (S.filter zeroTail).card ≤ Fintype.card F ^ (Fintype.card K * Fintype.card (Blocks H h)) := by
  have h := column_count (S.filter zeroTail) {0} (fun L hl u =>
    mem_singleton.mpr (funext fun k => (mem_filter.mp hl).2 k u))
  simpa using h

private theorem decay {q θ : ℝ} {m e t : ℕ} (hq : 0 ≤ q)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hb : q*θ^t ≤ 1) (hm : t*(e*2) ≤ m) :
    q^e * Real.sqrt (θ^m) ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [mul_pow,Real.sq_sqrt (pow_nonneg hθ _),one_pow,← pow_mul]
  calc
    _ ≤ q^(e*2)*(θ^t)^(e*2) := by
      rw [← pow_mul]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hθ hθ' hm) (pow_nonneg hq _)
    _ ≤ 1 := by
      rw [← mul_pow]
      exact pow_le_one₀ (mul_nonneg hq (pow_nonneg hθ _)) hb

private theorem image_decay {p D : ℝ} {v u w m : ℕ}
    (hp : 1 ≤ p) (hd : p ≤ D) (hm : 4*(v+u+w+2) ≤ m) :
    p^v * D^u * Real.sqrt ((1 / Real.sqrt D)^m) ≤ 1 / p^(w+2) := by
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have hD : 0 < D := hp'.trans_le hd
  have hs : 1 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by rw [one_pow]; exact hp.trans hd)
  have hθ : 1 / Real.sqrt D ≤ 1 := (div_le_one (zero_lt_one.trans_le hs)).mpr hs
  have hb : D*(1 / Real.sqrt D)^2 ≤ 1 := by
    rw [div_pow,one_pow,Real.sq_sqrt hD.le,mul_div_cancel₀ _ hD.ne']
  have hd' := decay hD.le (by positivity) hθ hb (e := v+u+(w+2)) (m := m) (by omega)
  rw [le_div_iff₀ (pow_pos hp' _)]
  refine le_trans ?_ hd'
  rw [mul_right_comm,pow_add D (v+u),pow_add D v]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp'.le hd _) (by positivity))
    (pow_le_pow_left₀ hp'.le hd _) (by positivity) (by positivity)

private theorem nonzero_sum (S : Finset (Matrix K (Blocks H h ⊕ U) F))
    (hs : ∀ L ∈ S, ¬ zeroTail L) (ρ : ℝ) (m : ℕ)
    (hm : 4*(Fintype.card K * Fintype.card (Blocks H h) + Fintype.card U +
      Fintype.card K * Fintype.card K + 2) ≤ m) :
    ∑ L ∈ S, Real.sqrt (rate ρ L ^ m) ≤ 1 / (Fintype.card F : ℝ)^2 := by
  let p := (Fintype.card F : ℝ)
  let w := Fintype.card K * Fintype.card K
  let v := Fintype.card K * Fintype.card (Blocks H h)
  have hp : 1 ≤ p := Nat.one_le_cast.mpr Fintype.card_pos
  have hp' : 0 < p := zero_lt_one.trans_le hp
  have per (D : Finset (K → F)) (hd : D ∈ S.image tailImage) :
      ∑ L ∈ S.filter (fun L => tailImage L = D), Real.sqrt (rate ρ L ^ m) ≤
        1 / p^(w+2) := by
    have large : p ≤ (D.card : ℝ) := by
      obtain ⟨L,hl,rfl⟩ := mem_image.mp hd
      exact Nat.cast_le.mpr (tailImage_large (hs L hl))
    have count : ((S.filter fun L => tailImage L = D).card : ℝ) ≤
        p^v * (D.card : ℝ)^Fintype.card U := by
      unfold p v
      exact_mod_cast count_by_image S D
    refine le_trans ?_ (image_decay (w := w) (v := v) (u := Fintype.card U) hp large hm)
    have eq (L) (hl : L ∈ S.filter (fun L => tailImage L = D)) :
        Real.sqrt (rate ρ L ^ m) = Real.sqrt ((1 / Real.sqrt D.card)^m) := by
      obtain ⟨hl,he⟩ := mem_filter.mp hl
      rw [rate,ite_eq_right (hs L hl),he]
    rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right count (Real.sqrt_nonneg _)
  rw [← sum_fiberwise_of_maps_to (g := tailImage) (t := S.image tailImage)
    (fun L hl => mem_image_of_mem _ hl)]
  refine (sum_le_sum per).trans ?_
  rw [sum_const,nsmul_eq_mul]
  have count : ((S.image tailImage).card : ℝ) ≤ p^w := by
    unfold p w
    exact_mod_cast image_count S
  refine (mul_le_mul_of_nonneg_right count (by positivity)).trans_eq ?_
  rw [pow_add,mul_comm (p^w) (p^2),← div_div,mul_div_cancel₀ _ (pow_pos hp' _).ne']

private theorem zero_sum (S : Finset (Matrix K (Blocks H h ⊕ U) F))
    (ρ : ℝ) (t m : ℕ) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1)
    (hb : Fintype.card F * ρ^t ≤ 1)
    (hm : t*((Fintype.card K * Fintype.card (Blocks H h) + 2)*2) ≤ m) :
    ∑ L ∈ S.filter zeroTail, Real.sqrt (rate ρ L ^ m) ≤ 1 / (Fintype.card F : ℝ)^2 := by
  let p := (Fintype.card F : ℝ)
  let v := Fintype.card K * Fintype.card (Blocks H h)
  have hp : 0 < p := Nat.cast_pos.mpr Fintype.card_pos
  have count : ((S.filter zeroTail).card : ℝ) ≤ p^v := by
    unfold p v
    exact_mod_cast count_zero S
  have eq (L) (hl : L ∈ S.filter zeroTail) : Real.sqrt (rate ρ L ^ m) = Real.sqrt (ρ^m) := by
    rw [rate,ite_eq_left (mem_filter.mp hl).2]
  rw [sum_congr rfl eq,sum_const,nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right count (Real.sqrt_nonneg _)).trans ?_
  rw [le_div_iff₀ (pow_pos hp _),mul_right_comm,← pow_add]
  exact decay hp.le hρ hρ' hb hm

/-- A sufficient pair of dimension inequalities for the frequency
sum. For the stated construction t is 8k and ρ is p^(-1/t). -/
theorem projection_sum_bound (K H U F : Type) [Field F] [Fintype F] [Fintype U]
    [Fintype K] [Fintype H] (h t m : ℕ) (ρ : ℝ)
    (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 1) (hb : Fintype.card F * ρ^t ≤ 1)
    (hzero : t*((Fintype.card K * Fintype.card (Blocks H h) + 2)*2) ≤ m)
    (hpos : 4*(Fintype.card K * Fintype.card (Blocks H h) + Fintype.card U +
      Fintype.card K * Fintype.card K + 2) ≤ m) :
    projectionSum (fun L : Matrix K (Blocks H h ⊕ U) F => rate ρ L ^ m) ≤
      1 / (Fintype.card F : ℝ) := by
  suffices all : ∀ S : Finset (Matrix K (Blocks H h ⊕ U) F),
      ∑ L ∈ S, Real.sqrt (rate ρ L ^ m) ≤ 1 / (Fintype.card F : ℝ) by
    unfold projectionSum
    exact all _
  intro S
  have ht := zero_sum S ρ t m hρ hρ' hb hzero
  have hn := nonzero_sum (S.filter fun L => ¬zeroTail L) (fun _ h => (mem_filter.mp h).2) ρ m hpos
  have hp : (2 : ℝ) ≤ Fintype.card F := by
    exact_mod_cast (show 2 ≤ Fintype.card F from Fintype.one_lt_card)
  have hp' : (0:ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  rw [← sum_filter_add_sum_filter_not S zeroTail]
  refine (add_le_add ht hn).trans ?_
  rw [← add_div,div_le_div_iff₀ (pow_pos hp' _) hp']
  nlinarith

theorem block_count (H : Type) [Fintype H] (h : ℕ) :
    Fintype.card (Blocks H h) = (Fintype.card (Option H)+1)*h := by
  unfold Blocks
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  rw [Fintype.sum_option]
  simp [blockLength]
  ring

private theorem dimensions {k u : ℕ} (hk : 32 ≤ k) (hu : u = (2*k-1)*k^4+k) :
    (8*k)*((k*((k+1)*(4*k))+2)*2) ≤ k^6 ∧
    4*(k*((k+1)*(4*k))+u+k*k+2) ≤ k^6 := by
  have h : u ≤ (2*k)*k^4+k := hu.le.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _)
  constructor
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega
  · refine le_trans (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _)) ?_
    obtain ⟨n,rfl⟩ := Nat.exists_eq_add_of_le hk
    ring_nf
    omega

/-- The frequency sum for the parameters in Lemma 2. This estimate
holds for every finite field once the number of rows k is at least 32. -/
theorem signed_projection_sum (H U F : Type) [Field F] [Fintype F] [Fintype H] [Fintype U]
    {k : ℕ} (hk : 32 ≤ k) (hk' : Fintype.card (Option H) = k)
    (hu : Fintype.card U = (2*k-1)*k^4+k) :
    projectionSum (fun L : Matrix (Option H) (Blocks H (4*k) ⊕ U) F =>
      rate ((Fintype.card F : ℝ)^((-1:ℝ)/((8*k : ℕ) : ℝ))) L ^ (k^6)) ≤
        1 / (Fintype.card F : ℝ) := by
  have hp : (1:ℝ) ≤ Fintype.card F := Nat.one_le_cast.mpr Fintype.card_pos
  have ht : (0:ℝ) < ((8*k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hp' := zero_lt_one.trans_le hp
  obtain ⟨h₁,h₂⟩ := dimensions hk hu
  apply projection_sum_bound (Option H) H U F (4*k) (8*k) (k^6)
  · exact Real.rpow_nonneg hp'.le _
  · exact Real.rpow_le_one_of_one_le_of_nonpos hp
      (div_nonpos_of_nonpos_of_nonneg (by norm_num) ht.le)
  · rw [← Real.rpow_mul_natCast hp'.le,div_mul_cancel₀ _ ht.ne',Real.rpow_neg_one,
      mul_inv_cancel₀ hp'.ne']
  · rw [block_count,hk']
    exact h₁
  · rw [block_count,hk']
    exact h₂

end
end StrongSixShift
