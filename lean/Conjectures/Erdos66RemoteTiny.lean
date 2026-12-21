module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteTiny.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteAggregate
public import Conjectures.Erdos66Blocks

/-! The very small earlier summands of §7. No selection probability at the
earlier end is used. A fixed later variable identifies a single low value
or one class satisfying the extra interval test. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section

namespace Erdos66.Remote

variable {α β V Ω : Type*}

theorem mem_sumPairs {X Y : Finset ℕ} {n : ℕ} {p : ℕ × ℕ} :
    p ∈ sumPairs X Y n ↔ (p.1 ∈ X ∧ p.2 ∈ Y) ∧ p.1+p.2 = n := by
  rw [sumPairs, mem_filter, mem_product]

theorem sumPairs_card_le (X Y : Finset ℕ) (n : ℕ) : (sumPairs X Y n).card ≤ X.card := by
  refine card_le_card_of_injOn Prod.fst (fun _ h ↦ (mem_sumPairs.mp h).1.1) ?_
  rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
  have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
  have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
  change x = x' at he
  exact Prod.ext he (show y = y' by omega)

theorem sumPairs_mono {X Y X' Y' : Finset ℕ} (hx : X ⊆ X') (hy : Y ⊆ Y') (n : ℕ) :
    sumPairs X Y n ⊆ sumPairs X' Y' n :=
  filter_subset_filter _ (product_subset_product hx hy)

/-- Reduction of the later word modulo q does not multiply the number
of actual representations: its full value is n minus the old argument. -/
theorem lowest_digit_bound {q : ℕ} (hq : 0 < q) {X Y D : Finset ℕ}
    (hy : ∀ y ∈ Y, y % q ∈ D) {P : ℝ} (h : CyclicBound q X D P) (n : ℕ) :
    ((sumPairs X Y n).card : ℝ) ≤ P := by
  let low := fun p : ℕ × ℕ ↦ (p.1, p.2 % q)
  refine (Nat.cast_le.mpr (card_le_card_of_injOn low ?_ ?_)).trans (h _ (Nat.mod_lt n hq))
  · intro p hp
    obtain ⟨⟨hx, hy'⟩, he⟩ := mem_sumPairs.mp hp
    refine mem_cyclicPairs.mpr ⟨⟨hx, hy _ hy'⟩, ?_⟩
    change (p.1 + p.2 % q) % q = n % q
    rw [Nat.add_mod_mod, he]
  · rintro ⟨x,y⟩ h₁ ⟨x',y'⟩ h₂ he
    have h₁' : x + y = n := (mem_sumPairs.mp h₁).2
    have h₂' : x' + y' = n := (mem_sumPairs.mp h₂).2
    have hx : x = x' := congrArg Prod.fst he
    exact Prod.ext hx (show y = y' by omega)

theorem lowest_free {q Z : ℕ} (hq : 0 < q) (hz : Z ≤ q)
    {Y : Finset ℕ} {a : ℕ} (hy : ∀ y ∈ Y, y % q = a) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ 1 := by
  refine lowest_digit_bound hq (D := {a}) (fun y h ↦ mem_singleton.mpr (hy y h)) ?_ n
  exact (cyclicBound_right {a} (fun x hx ↦ (mem_range.mp hx).trans_le hz)).weaken (by simp)

theorem lowest_restricted {q Z M : ℕ} (hq : 0 < q) (hz : Z ≤ M)
    {Y D : Finset ℕ} (hy : ∀ y ∈ Y, y % q ∈ D)
    {H T : ℝ} (hT : 1 ≤ T) (hm : (M : ℝ) ≤ √(q : ℝ))
    (h : CyclicBound q (range M) D (H + 20 * ((M : ℝ) / √(q : ℝ) / T))) (n : ℕ) :
    ((sumPairs (range Z) Y n).card : ℝ) ≤ H + 20 := by
  apply lowest_digit_bound hq hy _ n
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq
  have h1 := (div_le_one (Real.sqrt_pos.mpr hq')).mpr hm
  have h2 := (div_le_one (zero_lt_one.trans_le hT)).mpr (h1.trans hT)
  exact (h.subsets (range_mono hz) (Subset.refl _)).weaken
    (add_le_add le_rfl (mul_le_of_le_one_right (by norm_num) h2))

def tinyLabels (D : Finset β) (Y : β → Finset ℕ) (Z n : ℕ) : Finset β :=
  D.filter fun b ↦ (sumPairs (range Z) (Y b) n).Nonempty

def tinyVertices (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) : Finset V :=
  (tinyLabels A.right Y Z n).image A.r

theorem tinyLabels_card {D : Finset β} {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (D : Set β) Y) (Z n : ℕ) :
    (tinyLabels D Y Z n).card ≤ Z := by
  calc
    _ = ∑ _b ∈ tinyLabels D Y Z n, 1 := card_eq_sum_ones _
    _ ≤ ∑ b ∈ tinyLabels D Y Z n, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum fun _ hb ↦ card_pos.mpr (mem_filter.mp hb).2
    _ ≤ ∑ b ∈ D, (sumPairs (range Z) (Y b) n).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ ↦ Nat.zero_le _)
    _ ≤ Z := by
      rw [sumPairs_card_biUnion_right _ hy]
      exact (sumPairs_card_le _ _ _).trans_eq (card_range _)

theorem tinyVertices_sub (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (Z n : ℕ) :
    tinyVertices A Y Z n ⊆ A.vertices := by
  intro v hv
  obtain ⟨b, hb, rfl⟩ := mem_image.mp hv
  exact A.r_mem (mem_filter.mp hb).1

theorem tinyVertices_card (A : BipartiteLabels α β V) {Y : β → Finset ℕ}
    (hy : Set.PairwiseDisjoint (A.right : Set β) Y) (Z n : ℕ) :
    (tinyVertices A Y Z n).card ≤ Z :=
  card_image_le.trans (tinyLabels_card hy Z n)

/-- All selected later arguments in the stage are read from their actual labels. -/
def ReadRight (A : BipartiteLabels α β V) (Y : β → Finset ℕ) (C : Finset V)
    (M : Set ℕ) (u v : ℕ) : Prop :=
  ∀ y ∈ M, u ≤ y → y < v → ∃ b ∈ A.right, y ∈ Y b ∧ A.r b ∈ C

def cutPairs (M : Set ℕ) (t Z u v n : ℕ) :=
  (antidiagonal n).filter (fun a ↦
    a.1 ∈ M ∩ Set.Ico t Z ∧ a.2 ∈ M ∩ Set.Ico u v)

theorem conv_cut_eq_card (M : Set ℕ) (t Z u v n : ℕ) :
    conv (cut (memWeight M) t Z) (cut (memWeight M) u v) n =
      ((cutPairs M t Z u v n).card : ℝ) := by
  rw [cut_memWeight, cut_memWeight, conv_memWeight]
  unfold cutPairs
  congr 2
  ext
  simp only [mem_filter]

theorem tiny_conv_le {A : BipartiteLabels α β V} {Y : β → Finset ℕ}
    {M : Set ℕ} {C : Finset V} {u v Z n : ℕ} (hr : ReadRight A Y C M u v)
    {P : ℝ} (hp : 0 ≤ P) (hc : ∀ b ∈ A.right, ((sumPairs (range Z) (Y b) n).card : ℝ) ≤ P) :
    conv (cut (memWeight M) 0 Z) (cut (memWeight M) u v) n ≤
      ((tinyVertices A Y Z n ∩ C).card : ℝ) * P := by
  let S := (tinyLabels A.right Y Z n).filter (fun b ↦ A.r b ∈ C)
  have hS : S ⊆ A.right := (filter_subset _ _).trans (filter_subset _ _)
  have hs : S.card ≤ (tinyVertices A Y Z n ∩ C).card := by
    refine card_le_card_of_injOn A.r ?_ (A.r_inj.mono (coe_subset.mpr hS))
    intro b hb
    obtain ⟨hb', hc'⟩ := mem_filter.mp hb
    exact mem_inter.mpr ⟨mem_image_of_mem _ hb', hc'⟩
  rw [conv_cut_eq_card]
  let Q := fun b ↦ sumPairs (range Z) (Y b) n
  have hsub : cutPairs M 0 Z u v n ⊆ S.biUnion Q := by
    intro a ha
    obtain ⟨he, ⟨_, _, hx⟩, hy, hu, hv⟩ := mem_filter.mp ha
    obtain ⟨b, hb, hby, hbc⟩ := hr _ hy hu hv
    have hmem : a ∈ Q b := mem_sumPairs.mpr
      ⟨⟨mem_range.mpr hx, hby⟩, mem_antidiagonal.mp he⟩
    exact mem_biUnion.mpr ⟨b, mem_filter.mpr ⟨mem_filter.mpr ⟨hb, a, hmem⟩, hbc⟩, hmem⟩
  calc
    _ ≤ (↑(∑ b ∈ S, (Q b).card) : ℝ) :=
      Nat.cast_le.mpr ((card_le_card hsub).trans card_biUnion_le)
    _ ≤ (S.card : ℝ) * P := by
      rw [Nat.cast_sum, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum fun b hb ↦ hc b (hS hb)
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs) hp

end Erdos66.Remote
