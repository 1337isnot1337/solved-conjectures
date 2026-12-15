import Conjectures.JointWordReduction

/-! Independent row blocks. Swapping the coordinates of one embedding
with a fresh list preserves uniform measure and leaves every test on
the other disjoint blocks unchanged. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {I J K V : Type*} [Fintype I] [Fintype K] [Fintype V] [Nonempty V]

theorem mean_block (e : K ↪ I) (f : (K → V) → ℝ) (g : (I → V) → ℝ)
    (hg : ∀ x y, g (Function.extend e y x) = g x) :
    uniformMean (fun x => f (x ∘ e) * g x) = uniformMean f * uniformMean g := by
  let E := Function.Involutive.toPerm _ (refresh_twice (V := V) e)
  have he := mean_equiv E (fun p => f p.2 * g p.1)
  rw [mean_product,mean_product] at he
  simp only [E, Function.Involutive.coe_toPerm,refresh,hg,mean_const] at he
  rw [he,mean_comm]
  simp only [mean_smul]
  rw [mul_comm (uniformMean f),← mean_smul]
  exact congrArg (uniformMean (X := K → V)) (funext fun _ => mul_comm _ _)

theorem pair_block (e : K ↪ I) (f : (K → V) → (K → V) → ℝ)
    (g : (I → V) → (I → V) → ℝ)
    (h₁ : ∀ x y u, g (Function.extend e u x) y = g x y)
    (h₂ : ∀ x y u, g x (Function.extend e u y) = g x y) :
    pairMean (fun x y => f (x ∘ e) (y ∘ e) * g x y) = pairMean f * pairMean g := by
  have he (x : I → V) := mean_block e (f (x ∘ e)) (g x) (h₂ x)
  unfold pairMean
  simp_rw [he]
  exact mean_block e (fun u => uniformMean (f u)) (fun x => uniformMean (g x))
    (fun x u => congrArg uniformMean (funext fun y => h₁ x y u))

variable {L : J → Type*} [∀ j, Fintype (L j)]

theorem disjoint_blocks (S : Finset J) (e : ∀ j, L j ↪ I)
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → ∀ k l, e i k ≠ e j l)
    (F : ∀ j, (L j → V) → (L j → V) → ℝ) :
    pairMean (fun x y => ∏ j ∈ S, F j (x ∘ e j) (y ∘ e j)) = ∏ j ∈ S, pairMean (F j) := by
  induction S using Finset.induction_on with
  | empty => simp [pairMean,mean_const]
  | @insert i S hi ih =>
    have hsub := subset_insert i S
    have ha (j : J) (hj : j ∈ S) (x : I → V) (u : L i → V) :
        Function.extend (e i) u x ∘ e j = x ∘ e j := by
      funext l
      have hx : ¬ ∃ k, e i k = e j l := by
        rintro ⟨k,hk⟩
        exact hd i (mem_insert_self _ _) j (hsub hj) (by rintro rfl; contradiction) k l hk
      simp [Function.extend,hx]
    have hd' := fun j hj k hk => hd j (hsub hj) k (hsub hk)
    simp only [prod_insert hi]
    rw [← ih hd']
    refine pair_block (e i) (F i) _ ?_ ?_
    · intro x y u
      exact prod_congr rfl fun j hj => by rw [ha j hj]
    · intro x y u
      exact prod_congr rfl fun j hj => by rw [ha j hj]


end
end FerayNonpower.Joint
