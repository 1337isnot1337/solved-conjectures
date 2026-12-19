import Conjectures.FastJLRound

/-! A single finite net for all supports, with support-preserving approximation. -/
namespace FastJL
open Finset Real
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] {k : ℕ} {x : V I}

structure Net (k : ℕ) (S : Finset (V I)) : Prop where
  size : (S.card:ℝ) ≤ exp (budget (Fintype.card I) k)
  ball : ∀ y ∈ S, Ball k y
  approx : ∀ x : V I, Ball k x → ∃ y ∈ S, (∀ i, x i = 0 → y i = 0) ∧ len (x-y) ≤ 1/4

theorem exist_net (hk : 0 < k) (h : k ≤ Fintype.card I) :
    ∃ S : Finset (V I), Net k S := by
  let L := log (Fintype.card I/(k:ℝ))
  have hL : 0 ≤ L := log_nonneg ((one_le_div (by positivity)).mpr (by exact_mod_cast h))
  let readWord (z : I → Digit k) : V I := fun i => readDigit (z i)
  let S := univ.filter fun (z : I → Digit k) =>
    (∑ i, charge L (z i)) ≤ k*(4+L) ∧ Ball k (readWord z)
  refine ⟨S.image readWord,?_,?_,?_⟩
  · exact le_trans (Nat.cast_le.mpr card_image_le)
      (code_bound hk h S fun _ hz => (mem_filter.mp hz).2.1)
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    exact (mem_filter.mp hz).2.2
  intro x hx
  choose z h₁ h₂ h₃ using fun i => round_digit hk (x i) L ((coord_le x _).trans hx.2)
  have h₄ : ∀ i, x i = 0 → readWord z i = 0 := by
    intro i hi
    exact abs_nonpos_iff.mp ((h₁ i).trans_eq (by rw [hi,abs_zero]))
  have hy : len (readWord z) ≤ 1 :=
    (len_mono (sum_le_sum (fun i _ => sq_le_sq.mpr (h₁ i)))).trans hx.2
  have hz : z ∈ S := mem_filter.mpr ⟨mem_univ _,
    (sum_le_sum fun i _ => h₃ i).trans (sum_fee hL hx),hx.1.of_zero h₄,hy⟩
  refine ⟨readWord z,mem_image_of_mem _ hz,h₄,?_⟩
  obtain ⟨s,hs,ho⟩ := hx.1
  exact mesh_en hs (ho.sub (ho.of_zero h₄)) hk h₂

theorem Net.near {S : Finset (V I)} (h : Net k S) (hx : Ball k x) :
    ∃ y ∈ S, ∃ z : V I, Ball k z ∧ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1/4 ∧ x = y + t • z := by
  obtain ⟨y,hy,hz,he⟩ := h.approx x hx
  obtain ⟨z,hz₁,he₁,hz₂⟩ := unit_form (x-y)
  have hd : Sparse k (x-y) :=
    hx.1.of_zero fun i hi => by simp [hi,hz i hi]
  exact ⟨y,hy,z,⟨hd.of_zero hz₂,hz₁⟩,len (x-y),len_nn _,he,by rw [← he₁,add_sub_cancel]⟩

end
end FastJL
