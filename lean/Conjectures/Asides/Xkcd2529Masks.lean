import Conjectures.Asides.Xkcd2529Compute
import Mathlib.Tactic.IrreducibleDef

/-! # Reading the right half-walk masks as finite predicates -/

namespace MarbleWalk.Example

open Radix

irreducible_def vec (f : Pair → ℕ) := pack pairs f

noncomputable irreducible_def mask (P : Pair → Prop) : ℕ := by
  classical
  exact bits pairs fun r => decide (P r)

theorem vec_congr {f g : Pair → ℕ} (h : ∀ r ∈ pairs, f r = g r) : vec f = vec g := by
  rw [vec_def, vec_def]
  exact encode_congr h

theorem mask_congr {P Q : Pair → Prop} (h : ∀ r ∈ pairs, P r ↔ Q r) : mask P = mask Q := by
  rw [mask_def, mask_def]
  unfold bits pack
  apply encode_congr
  intro r hr
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp [h r hr])

theorem mask_and (P Q : Pair → Prop) : mask P &&& mask Q = mask (fun r => P r ∧ Q r) := by
  simp only [mask_def]
  rw [bits_and]
  unfold bits pack
  apply encode_congr
  intro r _
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp)

theorem mask_or (P Q : Pair → Prop) : mask P ||| mask Q = mask (fun r => P r ∨ Q r) := by
  simp only [mask_def]
  rw [bits_or]
  unfold bits pack
  apply encode_congr
  intro r _
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp)

theorem mask_pop (P : Pair → Prop) [DecidablePred P] :
    mask P % 16383 = (pairs.toFinset.filter P).card := by
  simp only [mask_def]
  have h : pairs.length < 16383 := by rw [pairs_length]; decide
  have hn : pairs.Nodup := (walks_nodup 4).product (walks_nodup 4)
  rw [population h, ← List.toFinset_card_of_nodup (hn.filter _), List.toFinset_filter]
  refine congrArg Finset.card (Finset.filter_congr ?_)
  intro r _
  simp

theorem outer_vec (f g : Path → ℕ) : outer f g = vec (fun r => f r.1 * g r.2) := by
  rw [vec_def]
  unfold outer
  rw [← blocks_length, encode_product]
  rfl

theorem v1_vec (f : Path → ℕ) : v1 f = vec (fun r => f r.1) := by
  simp only [v1, outer_vec, mul_one]

theorem v2_vec (g : Path → ℕ) : v2 g = vec (fun r => g r.2) := by
  simp only [v2, outer_vec, one_mul]

theorem ones_vec : ones = vec fun _ => 1 := v1_vec _

theorem mask_not (P : Pair → Prop) : ones - mask P = mask (fun r => ¬ P r) := by
  simp only [mask_def,ones_vec,vec_def]
  rw [bits_not]
  unfold bits pack
  apply encode_congr
  intro r _
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp)

theorem vec_mul (c : ℕ) (f : Pair → ℕ) : c * vec f = vec (fun r => c * f r) := by
  rw [vec_def, vec_def]
  exact encode_mul _ _ _ _

theorem vec_add (f g : Pair → ℕ) : vec f + vec g = vec (fun r => f r + g r) := by
  rw [vec_def, vec_def, vec_def]
  exact encode_add _ _ _ _

theorem nz_mask {f g : Pair → ℕ} (hf : ∀ r ∈ pairs, f r < 8192)
    (hg : ∀ r ∈ pairs, g r < 8192) : nz (vec f) (vec g) = mask (fun r => f r ≠ g r) := by
  rw [nz, ones_vec]
  simp only [vec_def, mask_def]
  rw [unequal_pack hf hg]
  unfold bits pack
  apply encode_congr
  intro r _
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp)

theorem same_mask {f g : Pair → ℕ} (hf : ∀ r ∈ pairs, f r < 8192)
    (hg : ∀ r ∈ pairs, g r < 8192) : same (vec f) (vec g) = mask (fun r => f r = g r) := by
  rw [same, nz_mask hf hg, ones_vec]
  simp only [vec_def, mask_def]
  rw [bits_not]
  unfold bits pack
  apply encode_congr
  intro r _
  apply congrArg Bool.toNat
  exact Bool.eq_iff_iff.mpr (by simp)

theorem all_four (P : ℕ → Prop) :
    (∀ i < 4, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 := by
  refine ⟨fun h => ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩, ?_⟩
  rintro ⟨h₀,h₁,h₂,h₃⟩ i hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl|rfl|rfl|rfl <;> assumption

theorem check4_iff (f : ℕ → Bool) : check4 f = true ↔ ∀ i < 4, f i = true := by
  simp [check4, all_four, and_assoc]

theorem and4_mask (P : ℕ → Pair → Prop) :
    and4 (fun i => mask (P i)) = mask (fun r => ∀ i < 4, P i r) := by
  unfold and4
  rw [mask_and, mask_and, mask_and]
  exact mask_congr fun r _ => by simp [all_four, and_assoc]

theorem va_vec (i : ℕ) : va i = vec (fun r => site (one r i)) := by
  simp only [va, ones_vec, v1_vec, vec_mul, vec_add, mul_one]
  exact vec_congr fun _ hr => (site_one hr _).symm

theorem vb_vec (i : ℕ) : vb i = vec (fun r => site (two r i)) := by
  simp only [vb, v1_vec, v2_vec, vec_add]
  exact vec_congr fun _ hr => (site_two hr _).symm

theorem nz_site {f g : Pair → Point} (hf : ∀ r ∈ pairs, Box 8 (f r))
    (hg : ∀ r ∈ pairs, Box 8 (g r)) :
    nz (vec fun r => site (f r)) (vec fun r => site (g r)) = mask (fun r => f r ≠ g r) := by
  rw [nz_mask (fun r hr => (site_lt (hf r hr)).trans (by decide))
    (fun r hr => (site_lt (hg r hr)).trans (by decide))]
  exact mask_congr fun r hr => not_congr (site_inj (hf r hr) (hg r hr))

end MarbleWalk.Example
