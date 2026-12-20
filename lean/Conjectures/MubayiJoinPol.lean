import Conjectures.MubayiJoin

/-! Disjointness and the polynomial contribution of the edges through a parent. -/

namespace LiuMubayiNonjump.Canopy

open Finset

variable (A B : Rooted)

theorem apart : Disjoint (A.edges.map (liftE (leftIn A B)))
    (B.edges.map (liftE (rightIn A B))) := by
  rw [disjoint_left]
  intro e a b
  obtain ⟨l, hl, rfl⟩ := mem_map.mp a
  obtain ⟨r, _, eq⟩ := mem_map.mp b
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < l.card by rw [A.uniform l hl]; decide)
  have mem : leftIn A B x ∈ liftE (rightIn A B) r := by
    rw [eq]
    exact mem_map.mpr ⟨x, hx, rfl⟩
  obtain ⟨y, _, h⟩ := mem_map.mp mem
  cases Option.some.inj h

theorem apart_crown : Disjoint
    (A.edges.map (liftE (leftIn A B)) ∪ B.edges.map (liftE (rightIn A B))) (crown A B) := by
  rw [disjoint_left]
  intro e a b
  have present : none ∈ e := by
    obtain ⟨p, _, rfl⟩ := mem_image.mp b
    simp
  rcases mem_union.mp a with ha|hb
  · obtain ⟨l, _, rfl⟩ := mem_map.mp ha
    simp [liftE, leftIn] at present
  · obtain ⟨r, _, rfl⟩ := mem_map.mp hb
    simp [liftE, rightIn] at present

private theorem rest (R : Rooted) (x : R.V → ℝ) :
    (∑ i : {j : R.V // j ≠ R.top}, x i.val) = (∑ i, x i) - x R.top := by
  rw [← subtype_univ (fun j : R.V => j ≠ R.top), sum_subtype_eq_sum_filter]
  have eq : (univ.filter fun j : R.V => j ≠ R.top) = univ.erase R.top := by ext; simp
  rw [eq]
  exact eq_sub_of_add_eq (sum_erase_add _ x (mem_univ R.top))

theorem crown_pol (w : Fork A B → ℝ) :
    Pol (crown A B) w =
      let x := fun i => w (leftIn A B i)
      let y := fun j => w (rightIn A B j)
      let a := ∑ i, x i
      let b := ∑ j, y j
      w none * (a*b + x A.top * (a - x A.top) + y B.top * (b - y B.top)) := by
  rw [crown, Pol_image_triple univ (fun _ => none) (firstEnd A B) (lastEnd A B) w
    (fun p _ => first_some A B p) (fun p _ => last_some A B p)
    (fun p _ => ends_ne A B p) (fun i _ j _ => edge_inj A B i j)]
  let x := fun i => w (leftIn A B i)
  let y := fun j => w (rightIn A B j)
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i, ∑ j, w none * x i * y j) +
      ((∑ i : {j : A.V // j ≠ A.top}, w none * x A.top * x i.val) +
       (∑ i : {j : B.V // j ≠ B.top}, w none * y B.top * y i.val)) =
      w none * ((∑ i, x i)*(∑ j, y j) + x A.top * ((∑ i, x i) - x A.top) +
        y B.top * ((∑ j, y j) - y B.top))
  simp_rw [← mul_sum, ← sum_mul, ← mul_sum]
  rw [rest A x, rest B y]
  ring

end LiuMubayiNonjump.Canopy
