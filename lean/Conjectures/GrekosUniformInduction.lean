import Conjectures.GrekosUniformStep
import Conjectures.GrekosUniformSides

/-! Constructing uniform arrays. Each application of a reflection
or extension specifies the pool size it needs. Reusing elements in
later steps lets us take a maximum of these thresholds. -/

namespace GrekosOrderGrowth.Uniform
open GrekosGroupOrders (Sums ent npos Wseq Wseq_card)
open Pointwise
universe u
noncomputable section

variable {m n d j : ℕ} {σ : Fin n → ℤ}

theorem Avail.base (m d : ℕ) : Avail.{u} m (fun _ : Fin m => 1) d 0 := by
  intro N
  refine ⟨max (m*N) (m*N^m+1), ?_⟩
  intro G _ _ T A pool H size D _ _
  obtain ⟨S,hS⟩ := H.sides m N (max_le_iff.mp size).1
  have lim : m*(Fintype.piFinset S).card < pool.card := by
    rw [hS.size]
    exact (max_le_iff.mp size).2
  refine ⟨S, hS, fun F hF => ?_⟩
  have h0 : ∀ τ ∈ Fintype.piFinset S, ∑ i, τ i ∈ Sums A m := by
    intro τ hτ
    refine ⟨Finset.univ.val.map τ, by simp, fun x hx => ?_, rfl⟩
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
    exact (hS.2.1 i _ (Fintype.mem_piFinset.1 hτ i)).1
  obtain ⟨z0, -, hz0⟩ := H.reflect _ _ h0 Set.finite_empty lim
  obtain ⟨z, hz, hz'⟩ := H.reflect _ _ hz0 (hF.image (fun x => x + z0)) lim
  refine ⟨z - z0, fun hmem => hz ⟨_, hmem, by abel⟩, fun τ hτ w hw => ?_⟩
  rw [Wseq, Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp only [ent, one_smul, add_zero]
  abel

theorem Avail.neg (hav : Avail.{u} m σ d 0) (hm : 1 ≤ m) (hpos : m ≤ npos σ 1) :
    Avail.{u} m (Fin.cons (-1) σ) d 0 := by
  intro N
  have pos : (m-1)*d^0 < npos σ 1 := by simp; omega
  obtain ⟨B,hB⟩ := hav.step pos N N
  refine ⟨max B ((n+1)*N), ?_⟩
  intro G _ _ T A pool H size D hd ha
  obtain ⟨S,hS,hz⟩ := hB H (max_le_iff.mp size).1 D hd ha
  obtain ⟨V,hV⟩ := hS.extend H (max_le_iff.mp size).2
  have sz : V.card = N := by simpa using hV.1 0
  have hVb : ∀ x ∈ V, x ∈ A := fun x hx => (hV.2.1 0 x (by simpa using hx)).1
  refine ⟨_,hV,fun F hF => ?_⟩
  obtain ⟨z, hzF, hz'⟩ := hz V sz.le hVb F hF
  simp only [Wseq] at hz' ⊢
  refine ⟨z, hzF, fun τ hτ w hw => ?_⟩
  rw [Finset.mem_singleton] at hw
  subst hw
  rw [← Fin.cons_self_tail τ] at hτ ⊢
  rw [Fin.cons_mem_piFinset_cons] at hτ
  have := hz' (Fin.tail τ) hτ.2 0 (Finset.mem_singleton_self 0) (τ 0) hτ.1
  convert this using 1
  simp only [ent, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.tail, add_zero,
    neg_smul, one_smul]
  abel

theorem Avail.flip (hav : Avail.{u} m σ d 0) : Avail.{u} m (fun i => -σ i) d 0 := by
  intro N
  obtain ⟨B,hB⟩ := hav N
  refine ⟨max B (m*N^n+1), ?_⟩
  intro G _ _ T A pool H size D hd ha
  obtain ⟨S,hS,hz⟩ := hB H (max_le_iff.mp size).1 D hd ha
  have lim : m*(Fintype.piFinset S).card < pool.card := by
    rw [hS.size]
    exact (max_le_iff.mp size).2
  simp only [Wseq] at hz
  refine ⟨S, hS, fun F hF => ?_⟩
  obtain ⟨z0, -, hz0⟩ := hz ∅ Set.finite_empty
  obtain ⟨z, hzF, hz'⟩ := H.reflect (Fintype.piFinset S) (fun τ => z0 + ent σ τ 0)
    (fun τ hτ => hz0 τ hτ 0 (Finset.mem_singleton_self 0)) (hF.image (fun x => x + z0)) lim
  refine ⟨z - z0, fun hmem => hzF ⟨_, hmem, by abel⟩, fun τ hτ w hw => ?_⟩
  rw [Wseq, Finset.mem_singleton] at hw
  subst hw
  have := hz' τ hτ
  convert this using 1
  simp only [ent, neg_smul, Finset.sum_neg_distrib, add_zero]
  abel

theorem Avail.sub (hav : Avail.{u} m σ d j) (pos : (m-1)*d^j < npos σ 1) :
    Avail.{u} m σ d (j+1) := by
  intro N
  obtain ⟨B,hB⟩ := hav.step pos N d
  refine ⟨B, ?_⟩
  intro G _ _ T A pool H size D hd ha
  obtain ⟨S,hS,hz⟩ := hB H size D hd ha
  refine ⟨S,hS,fun F hF => ?_⟩
  obtain ⟨z,hzF,hz'⟩ := hz D hd ha F hF
  simp only [Wseq]
  refine ⟨z, hzF, fun τ hτ u hu => ?_⟩
  obtain ⟨w, hw, v, hv, rfl⟩ := Finset.mem_sub.1 hu
  have := hz' τ hτ w hw v hv
  convert this using 1
  simp only [ent]
  abel

end
end GrekosOrderGrowth.Uniform
