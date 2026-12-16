import Conjectures.Asides.Xkcd2529Collision

/-! # The four parallel area tests are the geometric predicates -/

namespace MarbleWalk.Example

theorem t1_mask {a : Path} (ha : SAW 4 a) :
    t1 a = mask (fun r => col origin (tip a) (tip r.1)) := by
  simp only [t1, X, Y, ones_vec, v1_vec, vec_mul, vec_add, mul_one]
  refine (same_mask ?_ ?_).trans (mask_congr ?_)
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    have := Nat.mul_le_mul h₁ h₄
    omega
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    have := Nat.mul_le_mul h₂ h₃
    omega
  · intro r hr
    have hc := (mem_pairs.mp hr).1
    rw [← Int.ofNat_inj]
    push_cast
    rw [x_eq ha, y_eq ha, x_eq hc, y_eq hc]
    simp only [col, origin, sub_zero]
    constructor <;> intro h <;> linear_combination h

theorem t2_mask {a : Path} (ha : SAW 4 a) :
    t2 a = mask (fun r => col origin (tip a) (tip r.1 + tip r.2)) := by
  simp only [t2, X, Y, U, V, ones_vec, v1_vec, v2_vec, vec_mul, vec_add, mul_one]
  refine (same_mask ?_ ?_).trans (mask_congr ?_)
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have := Nat.mul_le_mul h₁ (Nat.add_le_add h₄ h₆)
    omega
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have := Nat.mul_le_mul h₂ (Nat.add_le_add h₃ h₅)
    omega
  · intro r hr
    obtain ⟨hc,hd⟩ := mem_pairs.mp hr
    rw [← Int.ofNat_inj]
    push_cast
    rw [x_eq ha, y_eq ha, x_eq hc, y_eq hc, x_eq hd, y_eq hd]
    simp only [col, origin, sub_zero, Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> linear_combination h

theorem t3_mask :
    t3 = mask (fun r => col origin (tip r.1) (tip r.1 + tip r.2)) := by
  simp only [t3, X, Y, U, V, XV, YU, v1_vec, v2_vec, outer_vec, vec_mul, vec_add]
  refine (same_mask ?_ ?_).trans (mask_congr ?_)
  · intro r hr
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have := Nat.mul_le_mul h₃ h₆
    omega
  · intro r hr
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have := Nat.mul_le_mul h₄ h₅
    omega
  · intro r hr
    obtain ⟨hc,hd⟩ := mem_pairs.mp hr
    rw [← Int.ofNat_inj]
    push_cast
    rw [x_eq hc, y_eq hc, x_eq hd, y_eq hd]
    simp only [col, origin, sub_zero, Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> linear_combination h

theorem t4_mask {a : Path} (ha : SAW 4 a) :
    t4 a = mask (fun r => col (tip a) (tip r.1) (tip r.1 + tip r.2)) := by
  simp only [t4, X, Y, U, V, XV, YU, ones_vec, v1_vec, v2_vec, outer_vec, vec_mul, vec_add, mul_one]
  refine (same_mask ?_ ?_).trans (mask_congr ?_)
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have m := Nat.mul_le_mul h₃ h₆
    have := Nat.mul_le_mul h₂ h₅
    omega
  · intro r hr
    obtain ⟨h₁,h₂⟩ := digits_le ha
    obtain ⟨h₃,h₄⟩ := digits_le (mem_pairs.mp hr).1
    obtain ⟨h₅,h₆⟩ := digits_le (mem_pairs.mp hr).2
    have m := Nat.mul_le_mul h₄ h₅
    have := Nat.mul_le_mul h₁ h₆
    omega
  · intro r hr
    obtain ⟨hc,hd⟩ := mem_pairs.mp hr
    rw [← Int.ofNat_inj]
    push_cast
    rw [x_eq ha, y_eq ha, x_eq hc, y_eq hc, x_eq hd, y_eq hd]
    simp only [col, Prod.fst_add, Prod.snd_add]
    constructor <;> intro h <;> linear_combination h

def hasThree (a : Path) (r : Pair) : Prop :=
  col origin (tip a) (tip r.1) ∨ col origin (tip a) (tip r.1 + tip r.2) ∨
  col origin (tip r.1) (tip r.1 + tip r.2) ∨ col (tip a) (tip r.1) (tip r.1 + tip r.2)

def hasFour (a : Path) (r : Pair) : Prop :=
  col origin (tip a) (tip r.1) ∧ col origin (tip a) (tip r.1 + tip r.2)

theorem three_mask {a : Path} (ha : SAW 4 a) : three a = mask (hasThree a) := by
  rw [three, t1_mask ha, t2_mask ha, t3_mask, t4_mask ha, mask_or, mask_or, mask_or]
  exact mask_congr fun r _ => by simp [hasThree, or_assoc]

theorem four_mask {a : Path} (ha : SAW 4 a) : four a = mask (hasFour a) := by
  rw [four, t1_mask ha, t2_mask ha, mask_and]
  rfl

theorem alignment {q : Quad} (hq : q ∈ admissible) :
    (hasThree q.1.1 q.2 ↔ 3 ≤ maximum 4 4 (assemble q)) ∧
    (hasFour q.1.1 q.2 ↔ 4 ≤ maximum 4 4 (assemble q)) := by
  obtain ⟨hl,hr,_⟩ := mem_admissible.mp hq
  have h := marked_sites (q := q) (List.mem_product.mpr ⟨hl,hr⟩)
  have hs := assemble_saw hq
  have nd : (marks 4 4 (assemble q)).Nodup :=
    hs.2.2.sublist (marks_sublist (by decide) hs.1)
  let p := -(tip q.1.1 + tip q.1.2)
  let A := p + tip q.1.1
  let C := p + tip q.2.1
  let D := p + (tip q.2.1 + tip q.2.2)
  let O := p + origin
  change marks 4 4 (assemble q) = [D,C,O,A] at h
  rw [h] at nd
  have nd' : [O,A,C,D].Nodup := by simp at nd ⊢; grind
  have e : beads 4 4 (assemble q) = {O,A,C,D} := by
    rw [beads,h]
    ext x
    simp [or_comm, or_assoc]
  rw [maximum, e, three_iff nd', four_iff nd']
  simp only [hasThree, hasFour, A, C, D, O, col_shift, and_self]

/-- Chronological indices 1 through 4. -/
def atMark (w : Path) (i : ℕ) := ((marks 4 4 w)[4-i]?).getD origin

private theorem flip (a b c : Point) : col a b c ↔ col b a c := by
  unfold col
  constructor <;> intro h <;> linear_combination -h

theorem triples {l r : Pair} (hq : (l,r) ∈ admissible) :
    let z := atMark (assemble (l,r))
    (col (z 1) (z 2) (z 3) ↔ col origin (tip l.1) (tip r.1)) ∧
    (col (z 1) (z 2) (z 4) ↔ col origin (tip l.1) (tip r.1 + tip r.2)) ∧
    (col (z 1) (z 3) (z 4) ↔ col (tip l.1) (tip r.1) (tip r.1 + tip r.2)) ∧
    (col (z 2) (z 3) (z 4) ↔ col origin (tip r.1) (tip r.1 + tip r.2)) := by
  obtain ⟨hl,hr,_⟩ := mem_admissible.mp hq
  have h := marked_sites (q := (l,r)) (List.mem_product.mpr ⟨hl,hr⟩)
  let p := -(tip l.1 + tip l.2)
  change marks 4 4 (assemble (l,r)) =
    [p + (tip r.1 + tip r.2),p + tip r.1,p + origin,p + tip l.1] at h
  dsimp only [atMark]
  rw [h]
  change (col (p+tip l.1) (p+origin) (p+tip r.1) ↔ _) ∧
    (col (p+tip l.1) (p+origin) (p+(tip r.1+tip r.2)) ↔ _) ∧
    (col (p+tip l.1) (p+tip r.1) (p+(tip r.1+tip r.2)) ↔ _) ∧
    (col (p+origin) (p+tip r.1) (p+(tip r.1+tip r.2)) ↔ _)
  simp only [col_shift,iff_self,and_true]
  exact ⟨flip _ _ _,flip _ _ _⟩

end MarbleWalk.Example
