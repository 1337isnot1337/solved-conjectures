import Conjectures.Erdos1158AffineBoxes
import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# The binary case of the paired rank obstruction for Erdős 1158

The rank theorem is from #1566. We use Farzan Ahmed Hossain's Latin and
plane lemmas and rank reduction (#2598). A sum of three offset functions
gives a counting proof of the binary step in §3 of paired.md.
-/

namespace Erdos1158AffineBoxes
open Finset

variable {k R C : Type*} [Field k] [Fintype k] [Fintype R] [Fintype C]

/-- A product of three translations returning each point to itself
gives a two-valued function changing under all but four translations. -/
theorem binary_translation_bound (hq : Fintype.card k = 2) (o : R)
    (T : R → C → C) (f : R → C → k)
    (trans : ∀ x, Function.Bijective (fun i => T i x))
    (idT : ∀ x, T o x = x) (inv : ∀ i x, T i (T i x) = x)
    (commute : ∀ i j x, T i (T j x) = T j (T i x))
    (diff : ∀ i j, i ≠ o → j ≠ o → i ≠ j → ∀ x,
      (f i (T j x) - f i x) - (f j (T i x) - f j x) = 1) :
    Fintype.card C ≤ 8 := by
  classical
  by_contra! large
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card C by omega)
  have size := Fintype.card_le_of_surjective _ (trans x₀).2
  obtain ⟨i,hi⟩ := Fintype.exists_ne_of_one_lt_card (by omega) o
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card
    (show ({o,i} : Finset R).card < (univ : Finset R).card from
      card_le_two.trans_lt (by rw [card_univ]; omega))
  simp only [mem_insert, mem_singleton, not_or] at hj
  obtain ⟨r,hr⟩ := (trans x₀).2 (T j (T i x₀))
  change T r x₀ = _ at hr
  have hr0 : r ≠ o := by
    intro he
    rw [he, idT] at hr
    have h := congrArg (T j) hr
    rw [inv] at h
    exact hj.2 ((trans x₀).1 h)
  have comp (x : C) : T r x = T j (T i x) := by
    obtain ⟨s,rfl⟩ := (trans x₀).2 x
    change T r (T s x₀) = T j (T i (T s x₀))
    rw [commute r s, hr, commute s j, commute s i]
  let z (x : C) := f i x + f j (T i x) - f r x
  have flip (s : R) (hs : s ∉ ({o,i,j,r} : Finset R)) (x : C) : z (T s x) - z x = 1 := by
    simp only [mem_insert, mem_singleton, not_or] at hs
    have a := diff i s hi hs.1 (Ne.symm hs.2.1) x
    have b := diff j s hj.1 hs.1 (Ne.symm hs.2.2.1) (T i x)
    have c := diff r s hr0 hs.1 (Ne.symm hs.2.2.2) x
    rw [comp] at c
    unfold z
    rw [commute i s]
    linear_combination a + b - c
  have bound : (univ : Finset C).card ≤ 4 * (univ : Finset k).card := by
    apply card_le_mul_card_image_of_maps_to (f := z) (fun _ _ => mem_univ _) 4
    intro b _
    let B := univ.filter (fun x => z x = b)
    rcases B.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · change B.card ≤ 4
      simp [h]
    have sub : B ⊆ ({o,i,j,r} : Finset R).image (fun s => T s x) := by
      intro y hy
      obtain ⟨s,hs⟩ := (trans x).2 y
      change T s x = y at hs
      refine mem_image.mpr ⟨s,?_,hs⟩
      by_contra he
      have h := flip s he x
      rw [hs, (mem_filter.mp hy).2, (mem_filter.mp hx).2, sub_self] at h
      exact zero_ne_one h
    exact (card_le_card sub).trans (card_image_le.trans card_le_four)
  rw [card_univ, card_univ, hq] at bound
  omega

/-- In a Latin square where equal diagonal symbols force equal opposite
symbols, a binary offset with every such rectangle odd has order at most 8. -/
theorem binary_latin_bound {W : Type*} (hq : Fintype.card k = 2)
    [Nonempty R] (A : R → C → W) (E : R → C → k)
    (row : ∀ i, Function.Bijective (A i))
    (col : ∀ x, Function.Bijective (fun i => A i x))
    (diag : ∀ i j x y, i ≠ j → x ≠ y → A i x = A j y →
      A i y = A j x ∧ E i x - E i y - E j x + E j y ≠ 0) :
    Fintype.card C ≤ 8 := by
  classical
  by_contra! big
  let o : R := Classical.arbitrary R
  let base := Equiv.ofBijective _ (row o)
  let T (i : R) (x : C) := base.symm (A i x)
  let f (i : R) (x : C) := E i x - E o x
  have trans (x : C) : Function.Bijective (fun i => T i x) :=
    base.symm.bijective.comp (col x)
  have idT (x : C) : T o x = x := base.symm_apply_apply x
  have act (i : R) (x : C) : A o (T i x) = A i x := base.apply_symm_apply _
  have ret (i : R) (x : C) : A i (T i x) = A o x := by
    by_cases h : i = o
    · rw [h, idT]
    exact (diag i o x _ h (fun he => h ((trans x).1 (he.symm.trans (idT x).symm)))
      (act i x).symm).1
  have inv (i : R) (x : C) : T i (T i x) = x :=
    (row o).1 ((act i (T i x)).trans (ret i x))
  have cross (i j : R) (h : i ≠ j) (x : C) :=
    diag i j (T i x) (T j x) h (fun he => h ((trans x).1 he)) ((ret i x).trans (ret j x).symm)
  have commT (i j : R) (x : C) : T i (T j x) = T j (T i x) := by
    by_cases h : i = j
    · rw [h]
    exact (row o).1 ((act i _).trans ((cross _ _ h x).1.trans (act j _).symm))
  have unit (z : k) (hz : z ≠ 0) : z = 1 := by
    by_contra h
    have s : ({z,0,1} : Finset k).card ≤ Fintype.card k := card_le_univ _
    rw [card_insert_of_notMem (by simp [hz,h]), card_pair zero_ne_one, hq] at s
    omega
  have h2 : (2 : k) = 0 := by
    have hc : ringChar k = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [hq])
    simpa only [hc, Nat.cast_ofNat] using (show (↑(ringChar k) : k) = 0 from ringChar.Nat.cast_ringChar)
  apply (not_le_of_gt big)
  apply binary_translation_bound hq o T f trans idT inv commT
  intro i j hi hj hij x
  have one (r : R) (hr : r ≠ o) := unit _ (diag r o x (T r x) hr
    (fun he => hr ((trans x).1 (he.symm.trans (idT x).symm))) (act r x).symm).2
  have a := one i hi
  have b := one j hj
  have c := unit _ (cross i j hij x).2
  dsimp [f]
  linear_combination a + b + c + (E i (T j x) - E o (T j x) - E i x + E o x + 1) * h2

section Four
variable [DecidableEq k] {d : ℕ}
variable {X1 X2 X3 X4 : Type*} [Fintype X1] [Fintype X2] [Fintype X3] [Fintype X4]
  [DecidableEq X1] [DecidableEq X2] [DecidableEq X3] [DecidableEq X4]

/-- The missing order-two case of the paired theorem, including d = 6, 7. -/
theorem paired_hasBox_binary (hd : 6 ≤ d) (hq : Fintype.card k = 2)
    (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (A : X1 → X2 → Fin d → k) (B : X3 → X4 → Fin d → k) (E : X1 → X2 → k) (F : X3 → X4 → k) :
    HasBox4 (pairedRel A B E F) := by
  by_contra hbf
  obtain ⟨hcol, hrow, -, -⟩ := latin_squares hd h1 h2 h3 h4 A B E F hbf
  have hbig : 8 < Fintype.card X2 := by
    rw [h2, hq]
    exact lt_of_lt_of_le (show 8 < 2^6 by decide) (Nat.pow_le_pow_right (by decide) hd)
  have : Nonempty X1 := Fintype.card_pos_iff.mp (by omega)
  apply (not_le_of_gt hbig)
  apply binary_latin_bound hq A E hrow hcol
  intro r s c c' hrs hcc heq
  have hK : Fintype.card k ^ d ≤ Fintype.card k ^ 2 *
      (annF (A r c) (A r c') (A s c) (A s c')).card := by
    refine (card_common_kernel_two (A r c' - A r c) (A s c - A r c)).trans ?_
    refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
    intro z hz
    simp only [mem_filter, mem_univ, true_and] at hz
    simp only [mem_annF, annP]
    refine ⟨hz.1, hz.2, ?_⟩
    rw [← heq, sub_self, zero_dotProduct]
  obtain ⟨hA, hE⟩ := plane_condition hd h1 h2 h3 h4 A B E F hbf hrs hcc 2 (by omega) hK
  have dbl (x : Fin d → k) : x + x = 0 := by
    have hc : ringChar k = 2 := FiniteField.even_card_iff_char_two.mpr (by rw [hq])
    rw [← two_nsmul, ← hc, ← Nat.cast_smul_eq_nsmul k, ringChar.Nat.cast_ringChar, zero_smul]
  rw [← heq] at hA
  refine ⟨?_, hE⟩
  calc
    A r c' = (A r c + A r c) - (A r c - A r c' - A s c + A r c) - A s c := by abel
    _ = A s c := by rw [dbl, hA, sub_zero, zero_sub, neg_eq_iff_add_eq_zero.mpr (dbl _)]

/-- Each of the three centered flattenings has rank at least d+1. -/
theorem rank_binary (hd : 6 ≤ d) (hq : Fintype.card k = 2)
    (h1 : Fintype.card X1 = Fintype.card k ^ d)
    (h2 : Fintype.card X2 = Fintype.card k ^ d) (h3 : Fintype.card X3 = Fintype.card k ^ d)
    (h4 : Fintype.card X4 = Fintype.card k ^ d)
    (T : X1 → X2 → X3 → X4 → k) (hbf : ¬ HasBox4 (tableRel T)) :
    (∀ p0 z0, d + 1 ≤ (centered12 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered13 T p0 z0).rank) ∧
    (∀ p0 z0, d + 1 ≤ (centered14 T p0 z0).rank) :=
  rank_ge_all_splits_of_paired (paired_hasBox_binary hd hq h1 h2 h3 h4)
    (paired_hasBox_binary hd hq h1 h3 h2 h4) (paired_hasBox_binary hd hq h1 h4 h2 h3) T hbf

end Four

private def octetEquiv : BitVec 3 ≃ Fin 8 :=
  ⟨fun x => x.toFin, fun i => BitVec.ofFin i, fun _ => rfl, fun _ => rfl⟩

local instance : Fintype (BitVec 3) := Fintype.ofEquiv (Fin 8) octetEquiv.symm

/-- The Latin bound itself is sharp. These are the eight dot-product
masks for a binary offset on the XOR square of order eight. -/
def octet (i x : BitVec 3) : ZMod 2 :=
  let a : BitVec 3 := match i.toNat with
    | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 6 | 4 => 7 | 5 => 4 | 6 => 5 | _ => 2
  let z := a &&& x
  ((z.getLsbD 0).toNat + (z.getLsbD 1).toNat + (z.getLsbD 2).toNat : ℕ)

theorem octet_parity : ∀ i j x : BitVec 3, i ≠ j →
    octet i x - octet i (j ^^^ (i ^^^ x)) - octet j x + octet j (j ^^^ (i ^^^ x)) ≠ 0 := by
  decide +kernel

/-- Attainment for the abstract Latin-square hypotheses only. -/
theorem binary_latin_attained :
    Fintype.card (BitVec 3) = 8 ∧
    (∀ i : BitVec 3, Function.Bijective (fun x => i ^^^ x)) ∧
    (∀ x : BitVec 3, Function.Bijective (fun i => i ^^^ x)) ∧
    (∀ i j x y : BitVec 3, i ≠ j → x ≠ y → i ^^^ x = j ^^^ y →
      i ^^^ y = j ^^^ x ∧ octet i x - octet i y - octet j x + octet j y ≠ 0) := by
  refine ⟨Fintype.card_congr octetEquiv |>.trans (Fintype.card_fin _), fun i => ?_, fun x => ?_, ?_⟩
  · exact Finite.injective_iff_bijective.mp fun _ _ => (BitVec.xor_right_inj i).mp
  · exact Finite.injective_iff_bijective.mp fun _ _ => (BitVec.xor_left_inj x).mp
  · intro i j x y hij _ h
    have eq : j ^^^ (i ^^^ x) = y := by rw [h, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [← eq]
    refine ⟨?_, octet_parity i j x hij⟩
    rw [← BitVec.xor_assoc i j, BitVec.xor_comm i j, BitVec.xor_assoc,
      ← BitVec.xor_assoc i i, BitVec.xor_self, BitVec.zero_xor]

end Erdos1158AffineBoxes
