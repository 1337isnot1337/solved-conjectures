import Conjectures.ABSSRowsEvent

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
    {g : V → V} {R : V → V → Prop} {b d K : ℝ} {x y z : V}

def around (R : V → V → Prop) (S : Finset V) := S.biUnion (nbr R)

@[simp] theorem mem_around {S : Finset V} : x ∈ around R S ↔ ∃ y ∈ S, R y x := by
  simp [around,nbr]

theorem around_size {S : Finset V} (a : Sparse R d) :
    vol (around R S) ≤ vol S*d := by
  refine (vol_cover (show around R S ⊆ S.biUnion (nbr R) from Subset.refl _)).trans
    ((sum_le_sum (fun i _ => a.deg i)).trans_eq ?_)
  rw [sum_const,nsmul_eq_mul]
  rfl

theorem names_size (g : V → V) : vol (names g) ≤ Fintype.card V :=
  Nat.cast_le.mpr (card_le_univ _)

theorem cross_price (a : Sparse R d) (l : Layout g b) :
    Priced (4*b) ((Fintype.card V:ℝ)^2 * rowCost b d (Fintype.card V))
      (fun σ => ∀ p ∈ (names g).offDiag,
        ((tile g p.1).image σ ∩ around R ((tile g p.2).image σ)).card < 40) := by
  have n := a.big
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  refine crowded_price (names g).offDiag (fun p => tile g p.1) (fun p => tile g p.2)
    (fun p σ => around R ((tile g p.2).image σ))
    (by linarith [l.positive]) a.nonneg l.room ?_ ?_ ?_ ?_ ?_
  · intro p m
    exact ⟨active.mp (mem_offDiag.mp m).1,l.high _,l.high _⟩
  · intro p m
    exact disjoint_left.mpr fun _ r s =>
      (mem_offDiag.mp m).2.2 ((mem_tile.mp s).symm.trans (mem_tile.mp r))
  · intro p _ σ τ eq
    exact congrArg (around R) (agrees eq)
  · intro p _ σ
    exact around_size a |>.trans (mul_le_mul_of_nonneg_right
      ((Nat.cast_le.mpr card_image_le).trans (l.high _)) a.nonneg)
  apply mul_le_mul_of_nonneg_right _ (by unfold rowCost; positivity)
  have h := card_le_univ (names g).offDiag
  simpa only [vol,Fintype.card_prod,Nat.cast_mul,sq] using (Nat.cast_le (α:=ℝ)).mpr h

theorem external_price (l : Layout g b) (hd : 0 ≤ d) {Z : Finset (Finset V)}
    (size : ∀ z ∈ Z, vol z ≤ 2*b*d)
    (count : vol Z ≤ 2*Fintype.card V*d) [Nonempty V] :
    Priced (4*b) (2*(Fintype.card V:ℝ)^2*d * rowCost b d (Fintype.card V))
      (fun σ => ∀ p ∈ names g ×ˢ Z, ((tile g p.1).image σ ∩ p.2).card < 40) := by
  have p : 0 ≤ b := by linarith [l.positive]
  refine crowded_price (names g ×ˢ Z) (fun a => tile g a.1) (fun _ => ∅) (fun a _ => a.2)
    p hd l.room ?_ (fun _ _ => disjoint_empty_left _) (fun _ _ _ _ _ => rfl)
    (fun _ m _ => size _ (mem_product.mp m).2) ?_
  · exact fun _ m => ⟨active.mp (mem_product.mp m).1,l.high _,by simp [vol,p]⟩
  apply mul_le_mul_of_nonneg_right _ (by unfold rowCost; positivity)
  have hi := mul_le_mul (names_size g) count (vol_nonneg Z)
    (Nat.cast_nonneg (Fintype.card V))
  rw [vol,card_product,Nat.cast_mul]
  exact hi.trans_eq (by ring)
end
end ABSS.Rows
