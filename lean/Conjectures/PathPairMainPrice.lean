import Conjectures.PathPairMainLists

namespace PathPair.Main
open Finset Real Price
open scoped Classical
noncomputable section

variable {V P : Type} [Fintype V] [Fintype P] {d b r J : ℕ} {q : Fin d → ℕ}
    {L K : V → Fin r → Port q b} {x y : P → V} {t κ ρ δ : ℝ}

def loss (Z : Finset V) (q : Fin d → ℕ) (b : ℕ) (δ t κ : ℝ) :=
  2*(Z.card:ℝ) + 8*δ*Fintype.card V +
    2*((d:ℝ)+3)*b^2*Fintype.card (Word q)*exp (-(t*κ)*b)

def Choices (Z : Finset V) (J : ℕ) (L K : V → Fin r → Port q b)
    (δ t κ : ℝ) (x y : P → V) : Prop :=
  ∃ T : Finset P, ∃ a c : ↥T → Port q b,
    (Fintype.card P:ℝ) - T.card ≤ loss Z q b δ t κ ∧
    Cap a b ∧ Cap c b ∧ (∀ j ≤ d, Cap (fun i => splice j (a i).1 (c i).1) (b*b)) ∧
    ∀ i : ↥T, Entry Z J L (x i) (a i) ∧ Entry Z J K (y i) (c i)

theorem choose [Nonempty (Word q)] [NeZero b] [NeZero r]
    (ht : 0 < t) (hk : 0 < κ) (hd : 0 < δ) (he : ρ * exp t ≤ 1 - κ)
    (size : (Fintype.card V:ℝ) ≤ 2*ρ*b^2*Fintype.card (Word q))
    (good : Good uses capacity (b^2) t δ L K)
    (l : ((excluded L J).card:ℝ) ≤ δ*Fintype.card V)
    (k : ((excluded K J).card:ℝ) ≤ δ*Fintype.card V)
    (Z : Finset V) (inj : Function.Injective (Sum.elim x y)) :
    Choices Z J L K δ t κ x y := by
  let S := accepted Z J L K x y
  obtain ⟨hx,hy⟩ := injective_ends inj
  obtain ⟨T,hT,u,v,short,bound⟩ := Price.select ht hk hd he limits good
    hx.injOn hy.injOn (uniform inj size S)
  let a (p : P) := L (x p) (u p)
  let c (p : P) := K (y p) (v p)
  have loads : ∀ i, (T.filter fun p => i ∈ uses (a p) (c p)).card ≤ capacity i := by
    intro i
    convert bound i using 1
    apply congrArg Finset.card
    ext p
    simp only [mem_filter,a,c]
  obtain ⟨ha,hc,hj⟩ := capacities (T:=T) (a:=a) (c:=c) loads
  refine ⟨T,fun i => a i,fun i => c i,?_,ha,hc,hj,?_⟩
  · rw [sum_capacity] at short
    have h := accepted_size inj l k Z
    unfold S at short
    unfold loss
    linarith only [short,h]
  intro i
  have m := (mem_filter.mp (hT i.property)).2
  exact ⟨⟨m.1.1,m.1.2,u i,rfl⟩,m.2.1,m.2.2,v i,rfl⟩

end
end PathPair.Main
