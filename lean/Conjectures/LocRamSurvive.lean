import Conjectures.LocRamPairs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Sym.Card

/-!
# The noise

Conditional on the tree colouring, many common neighbours survive the
independent noise, and large homogeneous sets are unlikely.
-/

namespace LocRam

open Finset

variable {T : ℕ} {p w : ℝ}

/-- The coins at the last level. -/
def noise (T : ℕ) : Finset (Coin T) := univ.filter fun k => k.1.1 = T

theorem col_mix_noise (x y : Coin T → Bool) (a b : Leaf T) :
    col T (mix (noise T) x y) a b = col T y a b :=
  col_congr fun i hi => ite_eq_right fun h => by
    have := (mem_filter.mp h).2
    rw [key_val hi.le] at this; omega

theorem key_noise (a b : Leaf T) : key T a b = (Fin.ofNat (T+1) T, s(a, b)) := by
  rw [key, pre_self (by omega), pre_self (by omega)]

theorem noise_mem (a b : Leaf T) : key T a b ∈ noise T :=
  mem_filter.mpr ⟨mem_univ _, key_val le_rfl a b⟩

theorem bias_noise (a b : Leaf T) : bias T p w (key T a b) = w :=
  ite_eq_left (key_val le_rfl a b)

/-- The chance that a fixed configuration violates `Survive`. -/
theorem survive_prob (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (w0 : 0 ≤ w) (w1 : w ≤ 1) (c : Bool)
    {a D H : ℕ} (Y : Finset (Leaf T)) (A : Fin D → Finset (Leaf T))
    (hA : ∀ i, #(A i) = a) (hAd : ∀ i i', i ≠ i' → Disjoint (A i) (A i'))
    (hAY : ∀ i, Disjoint (A i) Y) :
    ex (bias T p w) (fun x => if (∀ i, H ≤ 2*#{y ∈ Y | ∀ u ∈ A i, col T x u y = c}) ∧
      ∀ i, (4*#{y ∈ Y | ∀ u ∈ A i, col (T+1) x u y = c} : ℝ) < (1-w)^a*H then 1 else 0) ≤
      Real.exp (-((1-w)^a*H*D/16)) := by
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 w1 k).2
  set β := (1-w)^a
  have β0 : 0 ≤ β := pow_nonneg (by linarith) _
  rw [resample (noise T)]
  refine (ex_mono b0 b1 (g := fun _ => Real.exp (-(β*H*D/16))) fun y => ?_).trans
    (ex_const _).le
  let N (i : Fin D) := {v ∈ Y | ∀ u ∈ A i, col T y u v = c}
  by_cases hN : ∀ i, H ≤ 2*#(N i)
  swap
  · refine (ex_mono b0 b1 (g := fun _ => 0) fun x => le_of_eq (ite_eq_right fun h => hN ?_)).trans
      ((ex_const 0).le.trans (Real.exp_nonneg _))
    simpa only [col_mix_noise] using h.1
  let E : Finset (Fin D × Leaf T) := univ.biUnion fun i => (N i).image fun v => (i, v)
  have hE (e) : e ∈ E ↔ e.2 ∈ N e.1 := by
    simp only [E, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨i, v, hv, rfl⟩; exact hv
    · exact fun h => ⟨e.1, e.2, h, rfl⟩
  have cE : (H*D:ℝ) ≤ 2*#E := by
    have h1 : #E = ∑ i, #(N i) := by
      rw [card_biUnion]
      · exact sum_congr rfl fun i _ => card_image_of_injective _ fun v v' h => (Prod.mk.inj h).2
      · intro i _ i' _ hne
        refine disjoint_left.mpr fun e he he' => hne ?_
        obtain ⟨v, -, rfl⟩ := mem_image.mp he
        obtain ⟨v', -, h⟩ := mem_image.mp he'
        exact (Prod.mk.inj h).1.symm
    have h2 := card_nsmul_le_sum univ _ _ fun i _ => hN i
    rw [card_univ, Fintype.card_fin, smul_eq_mul, ← mul_sum, ← h1] at h2
    have : D*H ≤ 2*#E := h2
    have : (D*H:ℝ) ≤ 2*#E := by exact_mod_cast this
    linarith
  let Z (e : Fin D × Leaf T) : Finset (Coin T) := (A e.1).image fun u => key T u e.2
  let f (e : Fin D × Leaf T) (x : Coin T → Bool) : ℝ :=
    if ∀ k ∈ Z e, x k = false then Real.exp (-1) else 1
  have f0 (e x) : 0 < f e x := by simp only [f]; split <;> positivity
  have hZ (e : Fin D × Leaf T) : #(Z e) = a := by
    rw [← hA e.1]
    refine card_image_of_injOn fun u _ u' _ h => ?_
    simp only [key_noise, Prod.mk.injEq, true_and, Sym2.eq_iff] at h
    rcases h with h | h
    · exact h.1
    · exact h.1.trans h.2
  have hf (e) : ex (bias T p w) (f e) = 1+(Real.exp (-1)-1)*β := by
    have h1 := ex_cylinder (p := bias T p w) (Z e) fun _ => false
    have h2 : ∏ k ∈ Z e, (if false = true then bias T p w k else 1-bias T p w k) = β := by
      rw [show β = (1-w)^a from rfl, ← hZ e, ← prod_const]
      refine prod_congr rfl fun k hk => ?_
      obtain ⟨u, -, rfl⟩ := mem_image.mp hk
      rw [bias_noise]; rfl
    rw [h2] at h1
    rw [← h1, ← ex_mul_left, ← ex_const (p := bias T p w) 1, ← ex_add, ex_const]
    congr 1; funext x
    simp only [f]; split_ifs <;> ring
  have hprod : ex (bias T p w) (fun x => ∏ e ∈ E, f e x) = (1+(Real.exp (-1)-1)*β)^#E := by
    rw [ex_prod_blocks E Z, prod_congr rfl fun e _ => hf e, prod_const]
    · intro e he e' he' hne
      have h1 := (mem_filter.mp ((hE e).mp he)).1
      have h1' := (mem_filter.mp ((hE e').mp he')).1
      refine disjoint_left.mpr fun k hk hk' => ?_
      obtain ⟨u, hu, rfl⟩ := mem_image.mp hk
      obtain ⟨u', hu', h⟩ := mem_image.mp hk'
      simp only [key_noise, Prod.mk.injEq, true_and, Sym2.eq_iff] at h
      rcases h with ⟨h, h2⟩ | ⟨h, h2⟩
      · refine hne (Prod.ext ?_ h2.symm)
        by_contra hi
        exact disjoint_left.mp (hAd _ _ hi) hu (h ▸ hu')
      · exact disjoint_left.mp (hAY e'.1) hu' (h ▸ h1)
    · intro e _ x y hxy
      simp only [f]
      refine if_congr (forall₂_congr fun k hk => by rw [hxy k hk]) rfl rfl
  -- a violation makes the total number of survivors small
  have key1 (x : Coin T → Bool) :
      (if (∀ i, H ≤ 2*#{v ∈ Y | ∀ u ∈ A i, col T (mix (noise T) x y) u v = c}) ∧
        ∀ i, (4*#{v ∈ Y | ∀ u ∈ A i, col (T+1) (mix (noise T) x y) u v = c} : ℝ) < β*H
          then (1:ℝ) else 0) ≤ Real.exp (β*H*D/4)*∏ e ∈ E, f e x := by
    split_ifs with h
    swap
    · exact mul_nonneg (Real.exp_nonneg _) (prod_nonneg fun e _ => (f0 e x).le)
    let G := {e ∈ E | ∀ k ∈ Z e, x k = false}
    have e1 : ∏ e ∈ E, f e x = Real.exp (-#G) := by
      simp only [f]
      rw [prod_ite, prod_const, prod_const_one, mul_one, ← Real.exp_nat_mul]
      congr 1; ring
    have e2 : #G ≤ ∑ i, #{v ∈ Y | ∀ u ∈ A i, col (T+1) (mix (noise T) x y) u v = c} := by
      rw [← card_sigma]
      refine card_le_card_of_injOn (fun e => ⟨e.1, e.2⟩) (fun e he => ?_) fun e _ e' _ h => ?_
      · obtain ⟨he, hk⟩ := mem_filter.mp he
        obtain ⟨h1, h2⟩ := mem_filter.mp ((hE e).mp he)
        refine mem_sigma.mpr ⟨mem_univ _, mem_filter.mpr ⟨h1, fun u hu => ?_⟩⟩
        rw [col, col_mix_noise, h2 u hu, mix, ite_eq_left (noise_mem _ _),
          hk _ (mem_image.mpr ⟨u, hu, rfl⟩), Bool.xor_false]
      · simp only [Sigma.mk.injEq, heq_eq_eq] at h
        exact Prod.ext h.1 h.2
    have e3 : (4*#G:ℝ) ≤ D*(β*H) := by
      have h3 : (#G:ℝ) ≤ ∑ i, (#{v ∈ Y | ∀ u ∈ A i,
          col (T+1) (mix (noise T) x y) u v = c} : ℝ) := by exact_mod_cast e2
      have h4 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin D))) => (h.2 i).le
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum] at h4
      linarith
    rw [e1, ← Real.exp_add]
    exact Real.one_le_exp (by linarith)
  refine (ex_mono b0 b1 key1).trans ?_
  rw [ex_mul_left, hprod]
  have he := Real.exp_neg_one_lt_d9
  have β1 : β ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have h1 : (1+(Real.exp (-1)-1)*β)^#E ≤ Real.exp (-(63/100*β*#E)) := by
    rw [show -(63/100*β*#E) = #E*(-(63/100*β)) by ring, Real.exp_nat_mul]
    have h3 := Real.exp_pos (-1)
    refine pow_le_pow_left₀ (by nlinarith) ?_ _
    have := Real.add_one_le_exp (-(63/100*β))
    nlinarith
  refine (mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg _)).trans ?_
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h2 := mul_le_mul_of_nonneg_left cE β0
  have h3 : 0 ≤ β*(H*D) := by positivity
  nlinarith

/-- The chance that a fixed set has only one colour. -/
theorem mono_prob (p0 : 0 ≤ p) (p1 : p ≤ 1/2) (w0 : 0 ≤ w) (w1 : w ≤ 1/2) (c : Bool)
    (S : Finset (Leaf T)) :
    ex (bias T p w) (fun x => if Mono (T+1) x c S then 1 else 0) ≤ (1-w)^(#S).choose 2 := by
  classical
  have b0 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).1
  have b1 (k) := (bias_mem (T := T) p0 p1 w0 (by linarith) k).2
  rw [resample (noise T)]
  refine (ex_mono b0 b1 (g := fun _ => (1-w)^(#S).choose 2) fun y => ?_).trans (ex_const _).le
  let pair (e : Sym2 (Leaf T)) : Coin T := (Fin.ofNat (T+1) T, e)
  let Z := (S.offDiag.image fun e => s(e.1, e.2)).image pair
  let v (k : Coin T) : Bool := xor (col T y (Quot.out k.2).1 (Quot.out k.2).2) c
  have hv (a b : Leaf T) : v (key T a b) = xor (col T y a b) c := by
    have h : s((Quot.out (key T a b).2).1, (Quot.out (key T a b).2).2) = s(a, b) := by
      rw [key_noise]; exact Quot.out_eq _
    simp only [v]
    rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, col_symm]
  have cZ : #Z = (#S).choose 2 := by
    rw [card_image_of_injective _ fun e e' h => (Prod.mk.inj h).2]
    exact Sym2.card_image_offDiag S
  refine (ex_mono b0 b1 (g := fun x => if ∀ k ∈ Z, x k = v k then 1 else 0) fun x => ?_).trans ?_
  · split_ifs with h1 h2 h2
    · exact le_rfl
    · refine absurd (fun k hk => ?_) h2
      obtain ⟨e, he, rfl⟩ := mem_image.mp hk
      obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.mp he
      have hab' := mem_offDiag.mp hab
      have h3 := h1 a hab'.1 b hab'.2.1 hab'.2.2
      rw [col, col_mix_noise, mix, ite_eq_left (noise_mem _ _)] at h3
      have h4 : pair s(a, b) = key T a b := (key_noise a b).symm
      change x (pair s(a, b)) = v (pair s(a, b))
      rw [h4, hv, ← h3]
      cases col T y a b <;> cases x (key T a b) <;> rfl
    · exact zero_le_one
    · exact le_rfl
  · rw [ex_cylinder, ← cZ, ← prod_const]
    refine prod_le_prod₀ (fun k _ => ?_) fun k hk => ?_
    · split
      · exact b0 k
      · exact sub_nonneg.mpr (b1 k)
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hk
      have : bias T p w (pair e) = w :=
        ite_eq_left (Nat.mod_eq_of_lt (Nat.lt_succ_self T))
      rw [this]; split <;> linarith

end LocRam
