import Conjectures.PathPairRepair

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

open Price
variable [Fintype V] [Fintype X]

theorem repaired (L : V → Fin r → Fin M) (few : (excluded L J).card ≤ k)
    (expand : ∀ a, 0 < a → a ≤ k → ¬trapped a L)
    (size : k ≤ M) (enough : M+k ≤ Fintype.card X) (hr : 1 ≤ r) (hj : 1 ≤ J) :
    Available V X k r J := by
  have cnt : Fintype.card (Fin M ⊕ ↥(excluded L J)) ≤ Fintype.card X := by
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
    omega
  let f := Function.Embedding.nonempty_of_card_le cnt |>.some
  refine ⟨repair L J f,?_,incoming L f hj,?_⟩
  · intro v
    unfold repair
    split
    · exact (card_singleton _).le.trans hr
    exact card_image_le.trans_eq (card_univ.trans (Fintype.card_fin _))
  intro I _ z inj sm
  obtain ⟨w,iw,p⟩ := port_hall L size expand z inj sm
  let g (i : I) : Fin M ⊕ ↥(excluded L J) :=
    if e : z i ∈ excluded L J then .inr ⟨z i,e⟩ else .inl (w i)
  have ig : Injective g := by
    intro i j eq
    unfold g at eq
    split at eq <;> split at eq
    · exact inj (congrArg Subtype.val (Sum.inr.inj eq))
    · contradiction
    · contradiction
    · exact iw (Sum.inl.inj eq)
  refine ⟨f ∘ g,f.injective.comp ig,?_⟩
  intro i
  by_cases e : z i ∈ excluded L J
  · simp [repair,g,e,-mem_excluded]
  simpa [repair,g,e,-mem_excluded] using p i

def cap (h : ℕ) := 64+(h+2)^2

theorem available (pk : 0 < k) (wide : 72*Fintype.card V ≤ h*(2*k))
    (enough : 3*k ≤ Fintype.card X) : Available V X k (h+2) (cap h) := by
  let _ : NeZero (2*k) := ⟨by omega⟩
  have mean : 8*(Fintype.card V:ℝ)*↑(h+2 : ℕ) ≤ (cap h:ℝ)*↑(2*k : ℕ) := by
    have l : 8*Fintype.card V ≤ h*(2*k) := by omega
    have m : h*(h+2) ≤ cap h := by unfold cap; nlinarith
    exact_mod_cast ((Nat.mul_le_mul_right (h+2) l).trans (by
      rw [mul_right_comm h]
      exact Nat.mul_le_mul_right _ m))
  have tail : 2*(↑(2*k : ℕ):ℝ)*exp (-(cap h:ℝ)/4) ≤ k/4 := by
    have big : 64 ≤ (cap h:ℝ) := by exact_mod_cast (show 64 ≤ cap h by unfold cap; omega)
    rw [neg_div,exp_neg,← div_eq_mul_inv,div_le_div_iff₀ (exp_pos _) (by norm_num)]
    push_cast
    have p : 16 ≤ exp ((cap h:ℝ)/4) := by linarith [add_one_le_exp ((cap h:ℝ)/4)]
    linarith only [mul_le_mul_of_nonneg_left p (Nat.cast_nonneg k)]
  obtain ⟨L,a,b⟩ := choice pk le_rfl wide mean tail
  exact repaired L a b (by omega) (by omega) (by omega) (by unfold cap; omega)

end Reserve

end
end PathPair
