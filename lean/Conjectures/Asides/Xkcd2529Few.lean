import Conjectures.Asides.Xkcd2529AllZig

/-! # Endpoint records for bridges with few zigzags -/

namespace MarbleWalk.Bridges
open Finset
open scoped Classical
noncomputable section

def sparseSets (n : ℕ) (ε : ℝ) :=
  (range (n+1)).powerset.filter fun S => (S.card:ℝ) ≤ ε*n

theorem record_bound {δ : ℝ} (hd : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ n : ℕ, 1 ≤ n → ((sparseSets n ε).card:ℝ) ≤ Real.exp (δ*n) := by
  let A := 4/δ
  let ε := δ/2/A
  have hA : 0 < A := by unfold A; positivity
  have he : 0 < ε := by unfold ε; positivity
  have h₁ : A*ε = δ/2 := by unfold ε; field_simp
  have h₂ : Real.exp (-A) ≤ δ/4 := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hA' : A*(δ/4) = 1 := by unfold A; field_simp
    linarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp A) (by positivity : 0 ≤ δ/4)]
  refine ⟨ε,he,fun n hn => ?_⟩
  let z := Real.exp (-A)
  have hp : 0 < z := Real.exp_pos _
  have hb : ((sparseSets n ε).card:ℝ) * Real.exp (-A*(ε*n)) ≤ Real.exp (z*(n+1)) := by
    calc
      _ ≤ ∑ S ∈ sparseSets n ε, ∏ _ ∈ S, z := by
        rw [← nsmul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun S hS => ?_
        rw [prod_const,show z = Real.exp (-A) from rfl,← Real.exp_nat_mul,Real.exp_le_exp,mul_comm (S.card:ℝ)]
        exact mul_le_mul_of_nonpos_left (mem_filter.mp hS).2 (neg_nonpos.mpr hA.le)
      _ ≤ ∑ S ∈ (range (n+1)).powerset, ∏ _ ∈ S, z :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => prod_nonneg fun _ _ => hp.le
      _ = (z+1)^(n+1) := by rw [← prod_add_one,prod_const,card_range]
      _ ≤ Real.exp (z*(n+1)) := by
        have g := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp z) (n+1)
        rw [← Real.exp_nat_mul,Nat.cast_succ,mul_comm] at g
        exact g
  apply le_of_mul_le_mul_right _ (Real.exp_pos (-A*(ε*n)))
  apply hb.trans
  rw [← Real.exp_add,Real.exp_le_exp]
  have g : (1:ℝ) ≤ n := by exact_mod_cast hn
  have e : z ≤ δ/4 := h₂
  linarith [mul_le_mul_of_nonneg_right e (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_le_mul_of_nonneg_left g hd.le,congrArg (· * (n:ℝ)) h₁]

def fast (v : ℝ) (n : ℕ) (w : Path) := Bridge w ∧ v*n ≤ ((tip w).2:ℝ)

def few (v ε : ℝ) (n : ℕ) (w : Path) :=
  fast v n w ∧ ((renew w).card:ℝ) ≤ (v/2)*n ∧ ((zig w).card:ℝ) ≤ ε*n

theorem unfold_weight (n : ℕ) (v ε : ℝ) :
    weight n (few v ε n) ≤ weight n (fast (2*v) n) * ((sparseSets n ε).card:ℝ)^2 := by
  let S := (space n).filter (few v ε n)
  let T := (space n).filter (fast (2*v) n)
  have ex (w : ↥S) : ∃ z ∈ T, restore n (zig w.val) z = w.val := by
    obtain ⟨hw,⟨hb,hv⟩,hr,_⟩ := mem_filter.mp w.property
    have hs := mem_space.mp hw
    obtain ⟨z,hz,hl,hg,he⟩ := unfold_all ⟨valid hs,hb⟩
    rw [len_eq hs] at hl he
    have h' : (3:ℝ)*(tip w.val).2 ≤ (tip z).2 + 2*((renew w.val).card:ℝ) := by exact_mod_cast hg
    exact ⟨z,mem_filter.mpr ⟨mem_space.mpr (hl ▸ hz.1.walk),hz.2,by linarith⟩,he⟩
  choose F hF using ex
  have code (w : ↥S) : endpoints w.val ∈ sparseSets n ε ×ˢ sparseSets n ε := by
    obtain ⟨hw,_,_,hg⟩ := mem_filter.mp w.property
    have e := len_eq (mem_space.mp hw)
    have hc (f : Interval → ℕ) (h : ∀ p, Zig w.val p → f p ≤ n) :
        (zig w.val).image f ∈ sparseSets n ε := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (image_subset_iff.mpr ?_),
        (Nat.cast_le.mpr card_image_le).trans hg⟩
      exact fun p hp => mem_range.mpr (Nat.lt_succ_of_le (h p (mem_zig.mp hp)))
    exact mem_product.mpr ⟨hc _ (fun p hp => (hp.lt.le.trans hp.le).trans_eq e),
      hc _ (fun p hp => hp.le.trans_eq e)⟩
  let U := T ×ˢ sparseSets n ε ×ˢ sparseSets n ε
  let G : ↥S → ↥U := fun w => ⟨(F w,endpoints w.val),mem_product.mpr ⟨(hF w).1,code w⟩⟩
  have inj : Function.Injective G := by
    intro w z eq
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj (congrArg Subtype.val eq :
      (F w,endpoints w.val) = (F z,endpoints z.val))
    apply Subtype.ext
    exact (hF w).2.symm.trans ((congrArg₂ (restore n) (endpoints_inj e₂) e₁).trans (hF z).2)
  have h := card_le_card_of_injective inj
  unfold U at h
  rw [card_product,card_product,← sq] at h
  rw [weight,weight,mul_assoc,volume_eq,volume_eq]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (Real.exp_pos _).le

end
end MarbleWalk.Bridges
