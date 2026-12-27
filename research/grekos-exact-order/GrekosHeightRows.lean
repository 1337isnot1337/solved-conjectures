import GrekosHeightDigits

/-!
# Two guarded rows cover the clipped interval

The anchors of both rows are inputs. The capacities are chosen before
the two digit selectors. Containment applies to arbitrary independent
choices of the tops within each completed row.
-/

namespace GrekosHeight
open Finset
open scoped Pointwise

variable {m H w B d : ℕ}

/-- After reserving space for the digits and rounding each slot down,
the available top capacity is still sufficient. -/
theorem capacities (pos : 0 < H) (wide : 4*m*H ≤ w) (room : Fin m → ℕ)
    (reserve : ∀ i, H-1 ≤ room i) (total : w ≤ ∑ i, room i) :
    ∃ t : Fin m → ℕ, (∑ i, t i) = w/(2*H) ∧ ∀ i, t i * H + (H-1) ≤ room i := by
  let cap := fun i => (room i - (H-1)) / H
  have loss (i) (_ : i ∈ univ) : room i ≤ cap i * H + 2*H := by
    have step := Nat.lt_mul_div_succ (room i - (H-1)) pos
    rw [Nat.mul_comm, Nat.succ_mul] at step
    unfold cap
    omega
  have budget := total.trans (sum_le_sum loss)
  rw [sum_add_distrib, ← sum_mul, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, Nat.mul_left_comm m] at budget
  rw [mul_assoc] at wide
  have half := Nat.div_mul_le_self w (2*H)
  rw [Nat.mul_left_comm] at half
  have fits : w/(2*H) ≤ ∑ i, cap i := Nat.le_of_mul_le_mul_right (by omega) pos
  obtain ⟨t,small,eq⟩ := distribute cap fits
  refine ⟨t,eq,fun i => ?_⟩
  have top := (Nat.mul_le_mul_right H (small i)).trans (Nat.div_mul_le_self _ _)
  have avail := reserve i
  omega

private theorem reach (pos : 0 < H) (wide : 2*H ≤ w) :
    let n := (w/(2*H)+1)*H-1
    n ≤ w ∧ w ≤ 2*n+1 := by
  have lo := Nat.div_mul_le_self w (2*H)
  have hi := Nat.lt_mul_div_succ w (show 0 < 2*H by omega)
  rw [Nat.mul_left_comm] at lo
  rw [Nat.mul_comm, Nat.mul_left_comm, Nat.succ_mul (w/(2*H)) H] at hi
  rw [Nat.succ_mul]
  omega

/-- The lower row adds displacements to its anchors. -/
def lowerRow (B d : ℕ) (z t : Fin m → ℕ) (sel : ℕ → Fin m) (i : Fin m) : Set ℕ :=
  (fun n => z i + n) '' slot B d sel t i

/-- The upper row subtracts displacements from its anchors. -/
def upperRow (B d : ℕ) (z t : Fin m → ℕ) (sel : ℕ → Fin m) (i : Fin m) : Set ℕ :=
  (fun n => z i - n) '' slot B d sel t i

private theorem lower_sum (pos : 0 < B) (d : ℕ) (z t : Fin m → ℕ) (sel : ℕ → Fin m) (n : ℕ) :
    n ∈ ∑ i, lowerRow B d z t sel i ↔
    ∃ x ≤ ((∑ i, t i)+1)*B^d-1, (∑ i, z i)+x = n := by
  have eq := displacement_range pos d sel t
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨g,hg,rfl⟩
    unfold lowerRow at hg
    choose f hf fg using hg
    have mem := (Set.mem_fintype_sum (slot B d sel t) (∑ i, f i)).mpr ⟨f,hf,rfl⟩
    rw [eq] at mem
    exact ⟨_, mem.2, by rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => fg i⟩
  rintro ⟨x,hx,rfl⟩
  have mem : x ∈ ∑ i, slot B d sel t i := eq.symm ▸ (show x ∈ Set.Icc _ _ from ⟨Nat.zero_le x,hx⟩)
  obtain ⟨f,hf,rfl⟩ := (Set.mem_fintype_sum _ _).mp mem
  exact ⟨fun i => z i + f i, fun i => ⟨_,hf i,rfl⟩, sum_add_distrib⟩

private theorem upper_sum (pos : 0 < B) (d : ℕ) (z t : Fin m → ℕ) (sel : ℕ → Fin m)
    (fits : ∀ i, t i * B^d + (B^d-1) ≤ z i) (n : ℕ) :
    n ∈ ∑ i, upperRow B d z t sel i ↔
    ∃ x ≤ ((∑ i, t i)+1)*B^d-1, n+x = ∑ i, z i := by
  have eq := displacement_range pos d sel t
  have exactSum (f : Fin m → ℕ) (hf : ∀ i, f i ∈ slot B d sel t i) :
      (∑ i, (z i - f i)) + (∑ i, f i) = ∑ i, z i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun i _ => Nat.sub_add_cancel ((slot_bound (hf i)).trans (fits i))
  rw [Set.mem_fintype_sum]
  constructor
  · rintro ⟨g,hg,rfl⟩
    unfold upperRow at hg
    choose f hf fg using hg
    have mem := (Set.mem_fintype_sum (slot B d sel t) (∑ i, f i)).mpr ⟨f,hf,rfl⟩
    rw [eq] at mem
    exact ⟨_, mem.2, by rw [← funext fg]; exact exactSum f hf⟩
  rintro ⟨x,hx,hn⟩
  have mem : x ∈ ∑ i, slot B d sel t i := eq.symm ▸ (show x ∈ Set.Icc _ _ from ⟨Nat.zero_le x,hx⟩)
  obtain ⟨f,hf,rfl⟩ := (Set.mem_fintype_sum _ _).mp mem
  exact ⟨fun i => z i - f i, fun i => ⟨_,hf i,rfl⟩,
    Nat.add_right_cancel ((exactSum f hf).trans hn.symm)⟩

/-- Two anchored rows suffice. The per-position assumptions only
reserve the final digit range on the side used by that row. -/
theorem guarded_rows (order : 3 ≤ m) (pos : 0 < B) (d : ℕ)
    (l u z v : Fin m → ℕ) (a b : ℕ)
    (low : ∑ i, z i = a) (high : ∑ i, v i = b)
    (left : ∀ i, l i ≤ z i ∧ z i + (B^d-1) ≤ u i)
    (right : ∀ i, l i + (B^d-1) ≤ v i ∧ v i ≤ u i)
    (wide : a + 4*m*B^d ≤ b) :
    ∃ t r : Fin m → ℕ,
      (∑ i, t i) = (b-a)/(2*B^d) ∧ (∑ i, r i) = (b-a)/(2*B^d) ∧
      ∀ sel sel' : ℕ → Fin m,
        (∀ i, lowerRow B d z t sel i ⊆ Set.Icc (l i) (u i) ∧
          upperRow B d v r sel' i ⊆ Set.Icc (l i) (u i)) ∧
        (∑ i, lowerRow B d z t sel i) ∪ (∑ i, upperRow B d v r sel' i) = Set.Icc a b := by
  have hp := Nat.pow_pos (n := d) pos
  have width : 4*m*B^d ≤ b-a := by omega
  have room₁ : b-a ≤ ∑ i, (u i - z i) := by
    have le : ∑ i, v i ≤ ∑ i, u i := sum_le_sum fun i _ => (right i).2
    rw [sum_tsub_distrib _ (fun i _ => by have := left i; omega), low]
    omega
  have room₂ : b-a ≤ ∑ i, (v i - l i) := by
    have le : ∑ i, l i ≤ ∑ i, z i := sum_le_sum fun i _ => (left i).1
    rw [sum_tsub_distrib _ (fun i _ => by have := right i; omega), high]
    omega
  obtain ⟨t,tot,fit⟩ := capacities hp width (fun i => u i - z i)
    (fun i => by have := left i; omega) room₁
  obtain ⟨r,tot',fit'⟩ := capacities hp width (fun i => v i - l i)
    (fun i => by have := right i; omega) room₂
  refine ⟨t,r,tot,tot',fun sel sel' => ⟨?_,?_⟩⟩
  · intro i
    have li := left i
    have ri := right i
    constructor
    · rintro _ ⟨x,hx,rfl⟩
      have le := (slot_bound hx).trans (fit i)
      change l i ≤ z i + x ∧ z i + x ≤ u i
      omega
    rintro _ ⟨x,hx,rfl⟩
    have le := (slot_bound hx).trans (fit' i)
    change l i ≤ v i - x ∧ v i - x ≤ u i
    omega
  have room : ∀ i, r i * B^d + (B^d-1) ≤ v i :=
    fun i => (fit' i).trans (Nat.sub_le _ _)
  have half := reach hp ((Nat.mul_le_mul_right _ (show 2 ≤ 4*m by omega)).trans width)
  ext n
  rw [Set.mem_union, lower_sum pos, upper_sum pos _ _ _ _ room, tot, tot', low, high, Set.mem_Icc]
  constructor
  · rintro (⟨x,hx,e⟩ | ⟨x,hx,e⟩) <;> omega
  intro h
  by_cases le : n-a ≤ ((b-a)/(2*B^d)+1)*B^d-1
  · exact .inl ⟨n-a,le,by omega⟩
  exact .inr ⟨b-n,by omega,by omega⟩

end GrekosHeight
