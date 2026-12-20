import Conjectures.ErdosFaudreeOrdmanCapacity

/-! A balanced finite list of base cliques gives a bound for all
large graphs whose empirical type frequencies fit the template.
It is enough to choose one such template per neighbourhood of a
limiting distribution. -/

namespace ErdosFaudreeOrdmanRectangle.Lift
open Filter Finset ErdosFaudreeOrdmanCliqueRatio
open scoped Classical
noncomputable section

variable {I V A F : Type} [Fintype V] [LinearOrder V] [Nontrivial V]
  [Fintype A] [Field F] [Fintype F]

theorem transfer (R : I → I → Prop) (node : Sym2 V ↪ F)
    (K : A → Finset V) (g : V → I)
    (valid : ∀ a, ∀ i ∈ K a, ∀ j ∈ K a, i ≠ j → R (g i) (g j))
    (size : ∀ i j, i ≠ j → R (g i) (g j) → (fibre K i j).card = Fintype.card F)
    {d : ℕ} (hd : 0 < d) {z : ℝ}
    (small : (Fintype.card A:ℝ) / (Fintype.card F * d^2 : ℝ) < z) :
    ∀ᶠ n : ℕ in atTop, ∀ (G : SimpleGraph (Fin n)) (f : Fin n → I),
      (∀ i j, i ≠ j → (G.Adj i j ↔ R (f i) (f j))) →
      (∀ i, d * (bucket f i).card ≤ n * (bucket g i).card) → (cp G:ℝ) < z*n^2 := by
  let c := Fintype.card (V → F)
  let r := (Fintype.card V).factorial
  let M := d*c*(r+1)
  have hp : 0 < Fintype.card F := Fintype.card_pos
  filter_upwards [cost_window (v := Fintype.card V) (M := M) hp hd small] with n cost
  intro G f adj freq
  obtain ⟨k,lo,hi⟩ := factor_window d c r hd Fintype.card_pos (Nat.factorial_pos _) n
  have eq : Fintype.card (Clone V F k) = c * (r*k+1) := by
    unfold Clone
    rw [Fintype.card_prod,ZMod.card]
    rfl
  have room (i : I) : (bucket f i).card ≤ (bucket g i).card * Fintype.card (Clone V F k) := by
    rw [eq]
    apply Nat.le_of_mul_le_mul_left _ hd
    exact (freq i).trans ((Nat.mul_le_mul_right _ lo).trans_eq (by ring))
  exact cost _ _ (by rw [eq]; exact hi) (capacity G R node K k f g valid size adj room)

end
end ErdosFaudreeOrdmanRectangle.Lift
