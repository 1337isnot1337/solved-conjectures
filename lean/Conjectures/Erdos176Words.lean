import Conjectures.Erdos176Expansion

/-!
At fixed length B and dimension D, the joint set of label words on
*all* progressions has size at most B raised to 484 D squared.
-/
namespace E176
noncomputable section
open Finset Module
open scoped Classical

variable {B D : ℕ}

private theorem obsBound (hb : 10 ≤ B) (hdb : D ≤ B) (θ : Fin D → ℝ) (a : ℤ) (d : ℕ)
    (p : Test B D) :
    |obsMap (record B θ a d) p (params B θ a d)| ≤ (K B:ℝ) := by
  obtain ⟨i,j,e⟩ := p
  rw [obsEval]
  let v := params B θ a d
  have hc (t : Fin 3) : v (.inl ((j,e),t)) ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hi : (i.val:ℝ) ≤ B := by exact_mod_cast i.isLt.le
  have hi0 : (0:ℝ) ≤ i.val := by positivity
  have h1 : (1:ℝ) ≤ B := by exact_mod_cast (show 1 ≤ B by omega)
  have u : 0 ≤ ∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r := by
    refine sum_nonneg (fun r _ => mul_nonneg ?_ (Lbounds θ a d i _ r).1)
    have hx : 0 ≤ (record B θ a d (i,j,r)).1 := Int.floor_nonneg.mpr (Lbounds θ a d i j.val r).1
    exact_mod_cast hx
  have w : (∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r) ≤ (B:ℝ)^3 := by
    calc
      _ ≤ ∑ _ : Fin D, (B:ℝ) * B := by
        refine sum_le_sum (fun r _ => mul_le_mul ?_ (Lbounds θ a d i _ r).2
          (Lbounds θ a d i _ r).1 (by positivity))
        exact (Int.floor_le _).trans (Lbounds θ a d i _ r).2
      _ = (D:ℝ) * (B*B:ℝ) := by simp
      _ ≤ (B:ℝ) * (B*B:ℝ) := by gcongr
      _ = (B:ℝ)^3 := by ring
  have hi1 := mul_le_of_le_one_right hi0 (hc 1).2
  have hi2 := mul_le_of_le_one_right (sq_nonneg (i.val:ℝ)) (hc 2).2
  have h3 : (B:ℝ)^2 ≤ (B:ℝ)^3 := pow_le_pow_right₀ h1 (by decide)
  have h2 : (B:ℝ) ≤ (B:ℝ)^2 := le_self_pow₀ h1 (by decide)
  change |v (.inl ((j,e),0)) + (i.val:ℝ)*v (.inl ((j,e),1)) +
      (i.val:ℝ)^2*v (.inl ((j,e),2)) -
      2*∑ r, ((record B θ a d (i,j,r)).1:ℝ) * L B θ a d i.val (level e) r| ≤ _
  rw [abs_le]
  unfold K
  push_cast
  constructor
  · linarith [(hc 0).1, mul_nonneg hi0 (hc 1).1,
      mul_nonneg (sq_nonneg (i.val:ℝ)) (hc 2).1]
  · linarith [(hc 0).2, pow_le_pow_left₀ hi0 hi 2]

private def decode (T : Track B D) (f : Test B D → ℤ × ℤ) : Fin B → Label D :=
  fun i => (fun p => (T (i,p)).2,
    fun p => if p.1.val ≤ level p.2 then (f (i,p)).2 else 0)

private theorem decode_actual (θ : Fin D → ℝ) (a : ℤ) (d : ℕ) :
    decode (record B θ a d)
      (fun p => readout B (obsMap (record B θ a d) p (params B θ a d))) = word B θ a d := by
  funext i
  apply Prod.ext
  · funext p
    simp only [decode, record, readout, word, lab, exactFrac]
  funext p
  simp only [decode, word, lab, readout]
  split
  · next h => rw [(obsCorrect θ a d i p.1 p.2 h).frac]
  rfl

theorem words (hb : 10 ≤ B) (hd : 0 < D) (hdb : D ≤ B) (θ : Fin D → ℝ) :
    ∃ W : Finset (Fin B → Label D), W.card ≤ B^(484*D^2) ∧ ∀ a d, word B θ a d ∈ W := by
  have hn : Fintype.card (Test B D) ≤ 2*B^3 := by
    simp only [Test, Obs, Scale, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
    calc
      _ ≤ B * (B * (B+B)) := by gcongr
      _ = _ := by ring
  have hr : Fintype.card (Param D) ≤ 10*D^2 := by
    simp only [Param, Obs, Scale, Fintype.card_prod, Fintype.card_sum, Fintype.card_bool,
      Fintype.card_fin]
    exact le_of_eq (by ring)
  obtain ⟨W, hw, hm⟩ := tracks hb hd hdb θ
  choose M hM h using fun T : Track B D => measurements hb hd hn hr (obsMap T)
  refine ⟨W.biUnion (fun T => (M T).image (decode T)), ?_, fun a d => ?_⟩
  · refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ W, budget B D := sum_le_sum (fun T _ => card_image_le.trans (hM T))
      _ = W.card * budget B D := by simp
      _ ≤ budget B D * budget B D := Nat.mul_le_mul_right _ hw
      _ = _ := by rw [budget, ← pow_add]; ring
  refine mem_biUnion.mpr ⟨_, hm a d, mem_image.mpr ⟨_, ?_, decode_actual θ a d⟩⟩
  exact h _ _ (obsBound hb hdb θ a d)

end
end E176
