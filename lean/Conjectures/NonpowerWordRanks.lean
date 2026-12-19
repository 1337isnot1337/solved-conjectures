import Conjectures.NonpowerWordVariance

/-! Order statistics of a finite partition. A positive threshold is reached
by rank k exactly when k+1 distinct blocks reach it. The formulation uses
only the relation, so sampled ranks do not need ambient class names. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

variable {U V C J : Type*} [Fintype U] [Fintype V] [Fintype J]

def blockLevels (R : V → V → Prop) (k : ℕ) : Set ℝ :=
  {t | t = 0 ∨ 0 < t ∧ ∃ a : Fin (k+1) → V,
    (∀ i j, R (a i) (a j) → i = j) ∧ ∀ i, t ≤ fraction (R (a i))}

def blockRanks (R : V → V → Prop) (k : ℕ) : ℝ := sSup (blockLevels R k)

theorem blockLevels_bdd (R : V → V → Prop) (k : ℕ) :
    (1 : ℝ) ∈ upperBounds (blockLevels R k) := by
  rintro t (rfl | ⟨_,a,_,ht⟩)
  · exact zero_le_one
  · refine (ht 0).trans ?_
    have : Nonempty V := ⟨a 0⟩
    unfold fraction
    apply (div_le_iff₀ (by positivity)).mpr
    rw [one_mul]
    exact Nat.cast_le.mpr (Fintype.card_subtype_le _)

theorem blockRanks_bounds (R : V → V → Prop) (k : ℕ) :
    blockRanks R k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_csSup ⟨1,blockLevels_bdd R k⟩ (show (0 : ℝ) ∈ blockLevels R k from Or.inl rfl),
    csSup_le ⟨0,Or.inl rfl⟩ fun _ ht => blockLevels_bdd R k ht⟩

def byLabel (c : V → C) (x y : V) : Prop := c x = c y

theorem label_size (c : V → C) (x : V) :
    fraction (byLabel c x) = frequency c (c x) := by
  unfold frequency
  apply congrArg fraction
  funext y
  exact propext eq_comm

theorem frequency_witness (c : V → C) (z : C) (h : 0 < frequency c z) :
    ∃ x, c x = z := by
  by_contra! hn
  simp [frequency, fraction, hn] at h

/-- When the block labels are aligned, sorting and padding are nonexpansive
even for partitions of different finite sets. -/
theorem blockRanks_upper (c : U → C) (d : V → C) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ z, frequency c z ≤ frequency d z + δ) (k : ℕ) :
    blockRanks (byLabel c) k ≤ blockRanks (byLabel d) k + δ := by
  refine csSup_le ⟨0,Or.inl rfl⟩ ?_
  intro t ht
  by_cases hsmall : t ≤ δ
  · exact hsmall.trans (le_add_of_nonneg_left (blockRanks_bounds _ _).1)
  rcases ht with e | ⟨_,a,ha,ht⟩
  · exact (hsmall (e ▸ hδ)).elim
  have hp : 0 < t - δ := sub_pos.mpr (lt_of_not_ge hsmall)
  have hx (i) : t - δ ≤ frequency d (c (a i)) := by
    rw [sub_le_iff_le_add]
    exact (ht i).trans ((label_size c _).le.trans (h _))
  choose b hb using fun i => frequency_witness d _ (hp.trans_le (hx i))
  rw [← sub_le_iff_le_add]
  refine le_csSup ⟨1,blockLevels_bdd _ _⟩ (Or.inr ⟨hp,b,?_,?_⟩)
  · intro i j he
    exact ha i j ((hb i).symm.trans (he.trans (hb j)))
  · intro i
    rw [label_size, hb]
    exact hx i

variable [Fintype C]

theorem sampled_ranks (c : V → C) (p : J → V) (k : ℕ) :
    |blockRanks (byLabel (c ∘ p)) k - blockRanks (byLabel c) k| ≤
      Real.sqrt (squareError c p) := by
  have h (z) : |frequency (c ∘ p) z - frequency c z| ≤ Real.sqrt (squareError c p) := by
    apply Real.le_sqrt_of_sq_le
    rw [sq_abs]
    exact single_le_sum (f := fun z => (frequency (c ∘ p) z - frequency c z)^2)
      (fun _ _ => sq_nonneg _) (mem_univ z)
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    exact blockRanks_upper _ _ (Real.sqrt_nonneg _) (fun z =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h z)).1) k
  · rw [sub_le_iff_le_add']
    exact blockRanks_upper _ _ (Real.sqrt_nonneg _) (fun z =>
      sub_le_iff_le_add'.mp (abs_sub_le_iff.mp (h z)).2) k

end
end FerayNonpower
