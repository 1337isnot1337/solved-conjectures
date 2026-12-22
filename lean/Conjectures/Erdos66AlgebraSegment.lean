module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraSegment.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWindow
public import Conjectures.Erdos66DigitsRead

/-!
Section 4.2. At a fixed ordinary sum each inner pair lifts once for every
allowed first summand in its residue class. A subfamily of pairs can only
decrease that fiber size.
-/

@[expose] public section

namespace Erdos66.Digit

open Finset Remote

namespace Cut

def Segment (Q s a l : ℕ) : Prop :=
  ∀ x : ℕ, a ≤ x ∧ x < a + l ↔ x < Q ∧ x ≤ s ∧ s - x < Q

theorem left_segment {n Q : ℕ} (hn : n < Q) : Segment Q n 0 (n + 1) := by
  intro x
  omega

theorem right_segment {n Q : ℕ} (hn : n < Q) : Segment Q (n + Q) (n + 1) (Q - (n + 1)) := by
  intro x
  omega

theorem window_bound (q a l u : ℕ) (hq : 0 < q) :
    ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  refine le_trans (Nat.cast_le.mpr (window_upper q a l u)) ?_
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left (quotient_bounds hq l).2 _

def reduce (q : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (w.1 % q, w.2 % q)

theorem mem_sum {S : Finset ℕ} {s : ℕ} {x : ℕ × ℕ} :
    x ∈ sumPairs S S s ↔ (x.1 ∈ S ∧ x.2 ∈ S) ∧ x.1 + x.2 = s := by
  rw [sumPairs, mem_filter, mem_product]

end Cut

namespace Encoding

open Cut

variable {m : Fin 16 → ℕ} {p Q n s a l : ℕ} [Fact p.Prime] (E : Encoding m p)

theorem outer_card (Q : ℕ) :
    ((Q : ℝ) / E.q - 1) * (E.D E.q).card ≤ ((E.D Q).card : ℝ) ∧
      ((E.D Q).card : ℝ) ≤ ((Q : ℝ) / E.q + 1) * (E.D E.q).card := by
  have hs : Set.MapsTo (fun x ↦ x % E.q) (E.D Q) (E.D E.q) :=
    fun x hx ↦ ((E.mem_D_mod _ _).mp hx).2
  have hwin (u : ℕ) (hu : u ∈ E.D E.q) :
      ((E.D Q).filter fun x ↦ x % E.q = u) = window E.q 0 Q u := by
    ext x
    rw [mem_filter, E.mem_D_mod, mem_window, zero_add]
    exact ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun h ↦ ⟨⟨h.1, h.2.symm ▸ hu⟩, h.2⟩⟩
  constructor
  · apply lower_fibers hs
    intro u hu
    rw [hwin u hu]
    exact (window_bounds E.q_pos (E.mem_D.mp hu).1 0 Q).1
  · apply upper_fibers hs
    intro u hu
    rw [hwin u hu]
    exact window_bound _ _ _ _ E.q_pos

theorem reduce_sum :
    Set.MapsTo (reduce E.q) (sumPairs (E.D Q) (E.D Q) s) (E.outer_pairs E.q (s % E.q)) := by
  intro w hw
  obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp hw
  refine mem_outer_pairs.mpr ⟨⟨((E.mem_D_mod _ _).mp hx).2,
    ((E.mem_D_mod _ _).mp hy).2⟩, ?_⟩
  exact (Nat.add_mod _ _ _).symm.trans (congrArg (· % E.q) he)

theorem lift_sum (hs : Segment Q s a l) {b : ℕ × ℕ} (hb : b ∈ E.outer_pairs E.q (s % E.q))
    {j : ℕ} (hj : j ∈ window E.q a l b.1) :
    (a + j, s - (a + j)) ∈ sumPairs (E.D Q) (E.D Q) s ∧
      reduce E.q (a + j, s - (a + j)) = b := by
  obtain ⟨⟨h1, h2⟩, he⟩ := mem_outer_pairs.mp hb
  obtain ⟨hj, hx⟩ := mem_window.mp hj
  obtain ⟨hxQ, hxs, hyQ⟩ := (hs (a + j)).mp ⟨by omega, by omega⟩
  have hxy : a + j + (s - (a + j)) = s := Nat.add_sub_of_le hxs
  have hy : (s - (a + j)) % E.q = b.2 := by
    have h : b.1 + (s - (a + j)) ≡ b.1 + b.2 [MOD E.q] := by
      change (b.1 + (s - (a + j))) % E.q = (b.1 + b.2) % E.q
      rw [he, ← hx, Nat.mod_add_mod, hxy]
    have h' : (s - (a + j)) % E.q = b.2 % E.q := Nat.ModEq.add_left_cancel' _ h
    rwa [Nat.mod_eq_of_lt (E.mem_D.mp h2).1] at h'
  exact ⟨mem_sum.mpr ⟨⟨(E.mem_D_mod _ _).mpr ⟨hxQ, hx.symm ▸ h1⟩,
    (E.mem_D_mod _ _).mpr ⟨hyQ, hy.symm ▸ h2⟩⟩, hxy⟩, Prod.ext hx hy⟩

theorem segment_lower (hs : Segment Q s a l) {L : ℝ} (h0 : 0 ≤ L)
    (h : L ≤ ((E.outer_pairs E.q (s % E.q)).card : ℝ)) :
    ((l : ℝ) / E.q - 1) * L ≤ ((sumPairs (E.D Q) (E.D Q) s).card : ℝ) := by
  refine le_trans (mul_le_mul (quotient_bounds E.q_pos l).1 h h0 (Nat.cast_nonneg _))
    (lower_fibers E.reduce_sum ?_)
  intro b hb
  apply Nat.cast_le.mpr
  refine (window_lower E.q_pos (E.mem_D.mp (mem_outer_pairs.mp hb).1.1).1 a l).trans ?_
  apply card_le_card_of_injOn (fun j ↦ (a + j, s - (a + j)))
  · intro j hj
    exact mem_filter.mpr (E.lift_sum hs hb hj)
  · intro i _ j _ hij
    exact Nat.add_left_cancel (congrArg Prod.fst hij)

theorem segment_upper (hs : Segment Q s a l) (T Y : Finset (ℕ × ℕ))
    (hT : T ⊆ sumPairs (E.D Q) (E.D Q) s) (hm : Set.MapsTo (reduce E.q) T Y)
    {U : ℝ} (hu : (Y.card : ℝ) ≤ U) :
    (T.card : ℝ) ≤ ((l : ℝ) / E.q + 1) * U := by
  refine le_trans (upper_fibers hm ?_) (mul_le_mul_of_nonneg_left hu (by positivity))
  intro b _
  have hb (w : ℕ × ℕ) (hw : w ∈ T) : a ≤ w.1 ∧ w.1 < a + l ∧ w.1 + w.2 = s := by
    obtain ⟨⟨hx, hy⟩, he⟩ := mem_sum.mp (hT hw)
    have hxQ := (E.mem_D.mp hx).1
    have hyQ := (E.mem_D.mp hy).1
    have hh := (hs w.1).mpr ⟨hxQ, by omega, by omega⟩
    exact ⟨hh.1, hh.2, he⟩
  refine le_trans (Nat.cast_le.mpr ?_) (window_bound E.q a l b.1 E.q_pos)
  apply card_le_card_of_injOn (fun w ↦ w.1 - a)
  · intro w hw
    obtain ⟨hw, he⟩ := mem_filter.mp hw
    obtain ⟨h1, h2, _⟩ := hb w hw
    change w.1 - a ∈ window E.q a l b.1
    exact mem_window.mpr ⟨by omega, by rw [Nat.add_sub_of_le h1]; exact congrArg Prod.fst he⟩
  · intro v hv w hw he
    have hv' := hb v (mem_filter.mp hv).1
    have hw' := hb w (mem_filter.mp hw).1
    change v.1 - a = w.1 - a at he
    exact Prod.ext (by omega) (by omega)

end Encoding

end Erdos66.Digit
