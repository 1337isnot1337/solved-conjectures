module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsFinite.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsCost
public import Conjectures.Erdos66AlgebraParameters

/-! From the independent planar and arithmetic inputs to the full
integer construction. The numerator Q can stop anywhere in the last
copy. All thresholds are chosen before any prefix shift or hash. -/

@[expose] public section
open Finset Filter Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit
open Plane Remote Encoding

theorem prime_le_outer {m : Fin 16 → ℕ} {p B Q : ℕ} [Fact p.Prime]
    {E : Encoding m p} (hB : 0 < B) (hQ : B*E.q ≤ Q) : p ≤ Q := by
  apply le_trans _ ((Nat.le_mul_of_pos_left E.q hB).trans hQ)
  rw [E.q_eq]
  exact (Nat.le_self_pow (by decide : 32 ≠ 0) p).trans
    (Nat.le_mul_of_pos_left _ (Nat.mul_pos E.I_pos (Nat.pow_pos E.f_pos)))

theorem lengths_small (m : Fin 16 → ℕ) {θ : ℝ} (hθ : 0 < θ) :
    ∀ᶠ p : ℕ in atTop, ∀ i, (m i:ℝ)-2 ≤ θ*p := by
  apply eventually_all.mpr
  intro i
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (((m i:ℝ)-2)/θ)] with p hp
  exact (div_le_iff₀' hθ).mp hp

theorem wordInput : WordInput := by
  intro δ hδ hδ'
  let θ := δ/1000
  have hθ : 0 < θ := by unfold θ; positivity
  have hθ' : θ ≤ 1 := by unfold θ; linarith
  obtain ⟨m,k,a,hm,hk,ha,hch⟩ := chosen_charts hθ (show 0 < δ/2^36 by positivity)
  obtain ⟨f,hf⟩ := exists_nat_gt (max 2 (1/θ))
  have hf₁ : 2 ≤ f := by
    exact_mod_cast (le_max_left (2:ℝ) _).trans hf.le
  have hf₂ : 1 ≤ θ*f := (div_le_iff₀' hθ).mp ((le_max_right _ _).trans hf.le)
  have hf₀ : 0 < f := by omega
  have hm₀ : ∀ i, 0 < m i := fun i ↦ lt_of_lt_of_le (by decide) (hm i)
  refine ⟨θ,hθ,m,f,f,k,a,hm₀,hf₁,hf₀,hk,ha,?_⟩
  intro K hK
  obtain ⟨C,hC,hr⟩ := record_control m f K
  have hI : 0 < I m := prod_pos fun i _ ↦ hm₀ i
  have hl : 1 ≤ 4*K*(I m:ℝ)*(f:ℝ)^33 := by
    exact_mod_cast (show 1 ≤ 4*K*I m*f^33 by
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) hK) hI) (Nat.pow_pos hf₀))
  refine ⟨_,hl,?_⟩
  obtain ⟨Q₀,hcost⟩ := eventually_atTop.1 (aux_cost hm hf₀ hK hδ hC)
  filter_upwards [hch, lengths_small m hθ, eventually_ge_atTop Q₀] with p hch' hp hp₀
  intro inst hpa
  obtain ⟨A,hA,hlog⟩ := hch' hpa
  refine ⟨A,hA,?_⟩
  intro Q hQ hQ' E hef hea hsh g
  have he : E.q = (∏ i, m i)*f^33*p^32 := by rw [E.q_eq,hef]
  rw [← he] at hQ hQ'
  have hpQ := prime_le_outer hf₀ hQ
  have qpos := inst.out.pos.trans_le hpQ
  let Z : E.Labeling Q K (hashSize Q^2) := ⟨qpos,hK,hQ',g⟩
  have hA' : ∀ i, (E.A i).Good θ := by rw [hea]; exact hA
  have hest := E.estimates hδ hδ' rfl hm (by rw [hef]; exact hf₂) hp hf₂ hQ hQ' hA' hsh
  have hd := hr Z hef hm hA' hsh hθ' hδ' hest
  have hterm := alphabet_bound hA' hm hδ hpQ (by rw [hea]; exact hlog)
  have hsmall := hcost Q (hp₀.trans hpQ)
  have hrow : log #(Z.tile.table Z.tile).rows ≤ δ * log Q := by
    rw [hef] at hd
    linarith only [hd,hterm,hsmall]
  have hgood := Z.good hest hA' hsh hθ.le hrow
  rw [hef] at hgood
  refine ⟨Z.tile,rfl,hgood,?_⟩
  intro x hx y hy hxy
  exact Z.hash_eq (Z.tile.lt _ hx) (Z.tile.lt _ hy) hxy

end Erdos66.Digit
