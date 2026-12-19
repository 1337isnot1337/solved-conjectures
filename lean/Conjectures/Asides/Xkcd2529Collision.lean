import Conjectures.Asides.Xkcd2529Masks

/-! # Exact exclusion of self-intersections and collisions between the two halves -/

namespace MarbleWalk.Example

theorem origin_box : Box 8 origin := ⟨by decide, by decide⟩

private theorem avoids_block {a : Path} (ha : SAW 4 a) (p : Point) :
    p ∉ a ↔ origin ≠ p ∧ ∀ i < 4, vertex a i ≠ p := by
  conv => lhs; rw [← ha.recover, block_body ha]
  simp [all_four, eq_comm, and_comm, and_left_comm]

private theorem avoids_second {l : Pair} (hl : l ∈ pairs) (P : Point → Prop) :
    (∀ p ∈ shift (tip l.1) l.2.dropLast, P p) ↔ ∀ i < 4, P (two l i) := by
  rw [block_body (mem_pairs.mp hl).2]
  simp [all_four, shift, two]

theorem inside_iff {l : Pair} (hl : l ∈ pairs) :
    inside l ↔ ∀ j < 4, origin ≠ two l j ∧ ∀ i < 4, one l i ≠ two l j := by
  rw [inside, avoids_second hl]
  exact forall_congr' fun j => forall_congr' fun _ => avoids_block (mem_pairs.mp hl).1 (two l j)

theorem self_iff {a b : Path} (hl : (a,b) ∈ pairs) : self a b = true ↔ inside (a,b) := by
  simp only [self, check4_iff, Bool.and_eq_true, bne_iff_ne, inside_iff hl]
  refine forall_congr' fun j => forall_congr' fun _ => and_congr ?_ ?_
  · rw [← site_two hl j, show 144 = site origin by rfl]
    exact not_congr (site_inj origin_box (two_box hl j))
  · refine forall_congr' fun i => forall_congr' fun _ => ?_
    rw [← site_one hl i, ← site_two hl j]
    exact not_congr (site_inj (one_box hl i) (two_box hl j))

theorem valid_eq : valid = mask inside := by
  have h₀ (j : ℕ) : nz (144 * ones) (vb j) = mask (fun r => origin ≠ two r j) := by
    rw [ones_vec, vec_mul, vb_vec]
    exact nz_site (f := fun _ => origin) (g := fun r => two r j)
      (fun _ _ => origin_box) (fun _ hr => two_box hr j)
  have h (i j : ℕ) : nz (va i) (vb j) = mask (fun r => one r i ≠ two r j) := by
    rw [va_vec, vb_vec]
    exact nz_site (f := fun r => one r i) (g := fun r => two r j)
      (fun _ hr => one_box hr i) (fun _ hr => two_box hr j)
  simp only [valid, h₀, h, and4_mask, mask_and]
  exact mask_congr fun _ hr => (inside_iff hr).symm

theorem leg_body {l : Pair} (hl : l ∈ pairs) :
    (leg l).dropLast = shift (tip l.1) l.2.dropLast ++ l.1.dropLast := by
  have hn : l.1 ≠ [] := by
    intro h
    have e := (mem_pairs.mp hl).1.1
    rw [h] at e
    contradiction
  exact List.dropLast_append_of_ne_nil hn

theorem body_iff {l : Pair} (hl : l ∈ pairs) (P : Point → Prop) :
    (∀ p ∈ (leg l).dropLast, P p) ↔
    (∀ i < 4, P (one l i)) ∧ (∀ j < 4, P (two l j)) := by
  rw [leg_body hl, List.forall_mem_append, avoids_second hl, block_body (mem_pairs.mp hl).1]
  rw [and_comm]
  simp [one, all_four]

theorem lookup_eq {p : Point} (hp : Box 8 p) :
    lookup (site p) = mask fun r => p ∉ (leg r).dropLast := by
  have e : lookup (site p) = okAt (site p) := rfl
  have h₁ (i : ℕ) : nz (site p * ones) (va i) = mask (fun r => p ≠ one r i) := by
    rw [ones_vec, vec_mul, va_vec]
    simp only [mul_one]
    exact nz_site (f := fun _ => p) (g := fun r => one r i)
      (fun _ _ => hp) (fun _ hr => one_box hr i)
  have h₂ (i : ℕ) : nz (site p * ones) (vb i) = mask (fun r => p ≠ two r i) := by
    rw [ones_vec, vec_mul, vb_vec]
    simp only [mul_one]
    exact nz_site (f := fun _ => p) (g := fun r => two r i)
      (fun _ _ => hp) (fun _ hr => two_box hr i)
  simp only [e, okAt, h₁, h₂, mask_and, and4_mask]
  apply mask_congr
  intro r hr
  rw [show (p ∉ (leg r).dropLast) ↔ (∀ q ∈ (leg r).dropLast, p ≠ q) from
    ⟨fun h q hq eq => h (eq.symm ▸ hq), fun h hp' => h p hp' rfl⟩, body_iff hr]
  exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩,
    fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩

theorem compatible {a b : Path} (hl : (a,b) ∈ pairs) :
    firstOk a &&& secondOk a b = mask (fun r => inside r ∧ apart (a,b) r) := by
  have h₁ (i : ℕ) : lookup (pt i a + 72) =
      mask fun r => one (a,b) i ∉ (leg r).dropLast := by
    rw [← site_one hl i, lookup_eq (one_box hl i)]
  have h₂ (i : ℕ) : lookup (pt 0 a + pt i b) =
      mask fun r => two (a,b) i ∉ (leg r).dropLast := by
    rw [← site_two hl i, lookup_eq (two_box hl i)]
  simp only [firstOk, secondOk, valid_eq, h₁, h₂, and4_mask, mask_and]
  apply mask_congr
  intro r _
  rw [and_assoc, apart, body_iff hl]

end MarbleWalk.Example
