import Conjectures.CompoundTraceMonomers

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable {a b : J ↪ I} {s t : Finset J} {j₀ : J}


theorem fill_new (a : J ↪ I) (hj : j₀ ∉ s) (u : I → ℝ) (h0 : u (a j₀) = 0)
    (z w : J → ℝ) (he : ∀ k ∈ s, w k = z k) :
    u + fill a (insert j₀ s) w = put u (a j₀) (w j₀) + fill a s z := by
  rw [fill_insert a w hj,fill_eq a he]
  funext i
  by_cases hi : i = a j₀
  · rw [hi,Pi.add_apply,Pi.add_apply,put_self,put_self,fill_miss _ _ hj,h0,zero_add,add_zero]
  simp [put,hi]

theorem unfurl (hE : Positive E) (a b : J ↪ I) (s : Finset J)
    (ha : ∀ j ∈ s, a j ∈ R) (hb : ∀ j ∈ s, b j ∈ C)
    (hr : ∀ i, 0 ≤ r i) (hc : ∀ i, 0 ≤ c i)
    (hr0 : ∀ j ∈ s, r (a j) = 0) (hc0 : ∀ j ∈ s, c (b j) = 0)
    {ε : ℝ} (he : 0 < ε) :
    ∃ z : J → ℝ, (∀ j, 0 < z j) ∧
      Z E (r + fill a s z) (c + fill b s z⁻¹) R C ≤
        2^s.card * Z (wires E a b s) r c R C + ε := by
  induction s using Finset.induction_on generalizing r c ε with
  | empty =>
    refine ⟨fun _ => 1,fun _ => one_pos,?_⟩
    simp [fill_none,wires_nil,he.le]
  | @insert j s hj ih =>
    have h₁ := hr0 _ (mem_insert_self _ _)
    have h₂ := hc0 _ (mem_insert_self _ _)
    have hp : (0:ℝ) < 2^s.card := pow_pos (by norm_num) _
    have hg : (0:ℝ) < 2^s.card+1 := by linarith
    have hδ := div_pos he hg
    obtain ⟨x,hx,hu⟩ := open_wire (wires_pos hE a b s) hr hc
      (ha _ (mem_insert_self _ _)) (hb _ (mem_insert_self _ _)) h₁ h₂ hδ
    have hr' : ∀ i, 0 ≤ put r (a j) x i := fun i => by
      by_cases hi : i = a j
      · simpa [hi,put] using hx.le
      simpa [put,hi] using hr i
    have hc' : ∀ i, 0 ≤ put c (b j) x⁻¹ i := fun i => by
      by_cases hi : i = b j
      · simpa [hi,put] using (inv_pos.mpr hx).le
      simpa [put,hi] using hc i
    obtain ⟨z,hz,hw⟩ := ih (fun _ h => ha _ (mem_insert_of_mem h))
      (fun _ h => hb _ (mem_insert_of_mem h)) hr' hc'
      (fun k hk => (put_else _ _ _ _ (fun ha' : a k = a j => hj (a.injective ha' ▸ hk))).trans
        (hr0 _ (mem_insert_of_mem hk)))
      (fun k hk => (put_else _ _ _ _ (fun hb' : b k = b j => hj (b.injective hb' ▸ hk))).trans
        (hc0 _ (mem_insert_of_mem hk))) hδ
    let w := put z j x
    have hwe (k : J) (hk : k ∈ s) : w k = z k :=
      put_else _ _ _ _ (by rintro rfl;exact hj hk)
    refine ⟨w,fun k => ?_,?_⟩
    · unfold w put
      split
      · exact hx
      exact hz _
    rw [fill_new a hj _ h₁ z w hwe,fill_new b hj _ h₂ z⁻¹ w⁻¹
      (fun k hk => congrArg Inv.inv (hwe k hk)),Pi.inv_apply,show w j = x from put_self _ _ _,
      wires_cons E a b hj,card_insert_of_notMem hj,pow_succ]
    refine hw.trans ((add_le_add_left (mul_le_mul_of_nonneg_left hu hp.le) _).trans_eq ?_)
    have hd := div_mul_cancel₀ ε hg.ne'
    linarith only [hd]

end
end CompoundTrace
