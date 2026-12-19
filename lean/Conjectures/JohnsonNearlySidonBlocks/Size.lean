import Conjectures.JohnsonNearlySidonBlocks.Count

/-!
# Sizes in the construction

The cardinality of `A` (each coarse point contributes its digit set), the effect of the padding
set, an upper bound for the unpadded size, and the block, run and size estimates for `rA - sA`
that follow from the interval identity.
-/

namespace JohnsonNearlySidonBlocks

open Finset

variable (h q m : ℕ)

lemma ypt_bounds (hh : 1 ≤ h) (hq : 1 ≤ q) {i : ℕ} (hi : i < q) {x : ℤ} (hx0 : 0 ≤ x)
    (hx1 : x < m) :
    Wc h q m * 3 ^ i ≤ ypt (Wc h q m) (Pc h q m) i x ∧
      ypt (Wc h q m) (Pc h q m) i x < Wc h q m * 3 ^ i + Wc h q m := by
  have hP1 := Pc_pos h q m hh hq hi
  have hP2 := Pc_le_Pmax h q m hh hq hi
  unfold ypt
  have h1 : 0 ≤ Pc h q m i * x := mul_nonneg (by omega) hx0
  have h2 : Pc h q m i * x ≤ Pmax h q m * (m - 1) := by
    have : x ≤ (m : ℤ) - 1 := by omega
    calc Pc h q m i * x ≤ Pmax h q m * x := mul_le_mul_of_nonneg_right hP2 hx0
      _ ≤ Pmax h q m * (m - 1) := mul_le_mul_of_nonneg_left this (by omega)
  have h3 : Pmax h q m * (m - 1) < Wc h q m := by
    unfold Wc
    have : 0 ≤ Pmax h q m := by omega
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    nlinarith
  constructor <;> linarith

lemma ypt_inj (hh : 1 ≤ h) (hq : 1 ≤ q) {i i' : ℕ} (hi : i < q) (hi' : i' < q) {x x' : ℤ}
    (hx0 : 0 ≤ x) (hx1 : x < m) (hx0' : 0 ≤ x') (hx1' : x' < m)
    (heq : ypt (Wc h q m) (Pc h q m) i x = ypt (Wc h q m) (Pc h q m) i' x') : i = i' ∧ x = x' := by
  have b := ypt_bounds h q m hh hq hi hx0 hx1
  have b' := ypt_bounds h q m hh hq hi' hx0' hx1'
  have hW : 0 < Wc h q m := by
    have := (ypt_bounds h q m hh hq hi hx0 hx1); nlinarith [pow_pos (show (0 : ℤ) < 3 by norm_num) i]
  have hii : i = i' := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have : (3 : ℤ) ^ i + 1 ≤ 3 ^ i' := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 3 by norm_num) (show i + 1 ≤ i' by omega)
        rw [pow_succ] at this
        have := pow_pos (show (0 : ℤ) < 3 by norm_num) i
        linarith
      have : Wc h q m * (3 ^ i + 1) ≤ Wc h q m * 3 ^ i' := mul_le_mul_of_nonneg_left this hW.le
      linarith
    · have : (3 : ℤ) ^ i' + 1 ≤ 3 ^ i := by
        have := pow_le_pow_right₀ (show (1 : ℤ) ≤ 3 by norm_num) (show i' + 1 ≤ i by omega)
        rw [pow_succ] at this
        have := pow_pos (show (0 : ℤ) < 3 by norm_num) i'
        linarith
      have : Wc h q m * (3 ^ i' + 1) ≤ Wc h q m * 3 ^ i := mul_le_mul_of_nonneg_left this hW.le
      linarith
  subst hii
  refine ⟨rfl, ?_⟩
  unfold ypt at heq
  have hP := Pc_pos h q m hh hq hi
  have : Pc h q m i * (x - x') = 0 := by linarith
  rcases mul_eq_zero.1 this with h0 | h0
  · omega
  · omega

variable (κ : ℤ)

lemma card_Aset (hh : 1 ≤ h) (hq : 1 ≤ q) {T : Finset ℤ} {L : ℤ}
    (hEsub : ∀ i x, ∀ e ∈ Edig h q m κ T i x, 0 ≤ e ∧ e ≤ L - 1) (hL : L = Lval h q κ) :
    ((Aset h q m κ T).card : ℤ) = ∑ ix ∈ idx q m, ((Edig h q m κ T ix.1 ix.2).card : ℤ) := by
  classical
  unfold Aset bigSet
  rw [card_biUnion]
  · push_cast
    refine sum_congr rfl fun ix _ => ?_
    rw [card_image_of_injective _ (add_right_injective _)]
  · intro ix hix ix' hix' hne
    rw [Function.onFun, disjoint_left]
    intro v hv hv'
    simp only [mem_image] at hv hv'
    obtain ⟨e, he, rfl⟩ := hv
    obtain ⟨e', he', heq⟩ := hv'
    simp only [idx, coe_product, Set.mem_prod, mem_coe, mem_range, mem_Ico] at hix hix'
    have b1 := hEsub _ _ e he
    have b2 := hEsub _ _ e' he'
    rw [← hL] at heq
    have hy : ypt (Wc h q m) (Pc h q m) ix.1 ix.2 = ypt (Wc h q m) (Pc h q m) ix'.1 ix'.2 := by
      by_contra hne'
      rcases lt_or_gt_of_ne hne' with hlt | hlt
      · have : L * ypt (Wc h q m) (Pc h q m) ix.1 ix.2 + L ≤ L * ypt (Wc h q m) (Pc h q m) ix'.1 ix'.2 := by
          nlinarith
        omega
      · have : L * ypt (Wc h q m) (Pc h q m) ix'.1 ix'.2 + L ≤ L * ypt (Wc h q m) (Pc h q m) ix.1 ix.2 := by
          nlinarith
        omega
    obtain ⟨h1, h2⟩ := ypt_inj h q m hh hq hix.1 hix'.1 hix.2.1 hix.2.2 hix'.2.1 hix'.2.2 hy
    exact hne (Prod.ext h1 h2)

lemma Edig_pad (T : Finset ℤ) (i : ℕ) (x : ℤ) :
    Edig h q m κ T i x = Edig h q m κ ∅ i x ∪ (if i = 0 ∧ x = 0 then T else ∅) := by
  unfold Edig
  split_ifs <;> simp

lemma card_Aset_pad (hh : 1 ≤ h) (hq : 2 ≤ q) (hm : 1 ≤ m) (hκ : 1 ≤ κ) {T : Finset ℤ}
    (hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) (hdisj : Disjoint (Edig h q m κ ∅ 0 0) T) :
    ((Aset h q m κ T).card : ℤ) = (Aset h q m κ ∅).card + T.card := by
  have hE := Edig_bounds h q m hh hq hκ hT
  have hE0 := Edig_bounds h q m hh hq hκ (T := ∅) (by simp)
  rw [card_Aset h q m κ hh (by omega) hE rfl, card_Aset h q m κ hh (by omega) hE0 rfl]
  have hmem : ((0 : ℕ), (0 : ℤ)) ∈ idx q m := by simp [idx]; omega
  rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem]
  have hrest : ∑ ix ∈ (idx q m).erase (0, 0), ((Edig h q m κ T ix.1 ix.2).card : ℤ) =
      ∑ ix ∈ (idx q m).erase (0, 0), ((Edig h q m κ ∅ ix.1 ix.2).card : ℤ) := by
    refine sum_congr rfl fun ix hix => ?_
    have hne : ¬ (ix.1 = 0 ∧ ix.2 = 0) := fun h => (mem_erase.1 hix).1 (Prod.ext h.1 h.2)
    rw [Edig_pad]; simp only [hne, ↓reduceIte, union_empty]
  rw [hrest, Edig_pad h q m κ T 0 0]
  simp only [and_self, ↓reduceIte]
  rw [card_union_of_disjoint hdisj]
  push_cast; ring

lemma card_Yset_le (L c n : ℤ) (hn : 0 ≤ n) : ((Yset L c n).card : ℤ) ≤ 2 * n := by
  unfold Yset
  have h1 := card_union_le ((Ico 0 n).image (c * ·)) (((Ico 0 n).image (c * ·)).image
    (fun x => L - 1 - x))
  have h2 := card_image_le (s := Ico 0 n) (f := (c * ·))
  have h3 := card_image_le (s := (Ico 0 n).image (c * ·)) (f := fun x => L - 1 - x)
  have h4 : ((Ico 0 n).card : ℤ) = n := by rw [Int.card_Ico]; omega
  have : ((Yset L c n).card : ℕ) ≤ 2 * (Ico 0 n).card := by unfold Yset; omega
  unfold Yset at this
  have := (show (((Yset L c n).card : ℕ) : ℤ) ≤ 2 * (Ico 0 n).card by unfold Yset; exact_mod_cast this)
  unfold Yset at this
  linarith

lemma card_Gset_le (L b : ℤ) (N : ℕ) (hb : 0 ≤ b) : ((Gset L b N).card : ℤ) ≤ N * (2 * b) := by
  unfold Gset
  have := card_biUnion_le_card_mul (range N) (fun j => Yset L (b ^ j) b) (2 * b).toNat
    (fun j _ => by have := card_Yset_le L (b ^ j) b hb; omega)
  have h2 : (((range N).biUnion fun j => Yset L (b ^ j) b).card : ℤ) ≤ N * (2 * b).toNat := by
    exact_mod_cast (by simpa using this)
  rw [Int.toNat_of_nonneg (by omega)] at h2
  exact h2

lemma card_special_le (m R : ℤ) (hR : 0 ≤ R) :
    (((Ico (0 : ℤ) m).filter fun x => x < R ∨ m - R ≤ x).card : ℤ) ≤ 2 * R := by
  have hsub : (Ico (0 : ℤ) m).filter (fun x => x < R ∨ m - R ≤ x) ⊆ Ico 0 R ∪ Ico (m - R) m := by
    intro x hx
    simp only [mem_filter, mem_Ico] at hx
    simp only [mem_union, mem_Ico]
    omega
  have h1 := card_le_card hsub
  have h2 := card_union_le (Ico 0 R) (Ico (m - R) m)
  have h3 : ((Ico (0 : ℤ) R).card : ℤ) = R := by rw [Int.card_Ico]; omega
  have h4 : ((Ico (m - R) m).card : ℤ) = R := by rw [Int.card_Ico]; omega
  have : (((Ico (0 : ℤ) m).filter fun x => x < R ∨ m - R ≤ x).card : ℤ) ≤
      (Ico 0 R).card + (Ico (m - R) m).card := by exact_mod_cast h1.trans h2
  linarith

/-- **Upper bound for the unpadded size**: `|A_0| ≤ qm(p + 2H + 2(h-1)b) + 4qRt`. -/
lemma card_Aset_empty_le (hh : 1 ≤ h) (hq : 2 ≤ q) (hκ : 1 ≤ κ) :
    ((Aset h q m κ ∅).card : ℤ) ≤ q * m * (pval h q κ + 2 * Hval h q + 2 * ((h : ℤ) - 1) * bc h q κ)
      + 4 * q * Rc h q * tc h q κ := by
  have hE0 := Edig_bounds h q m hh hq hκ (T := ∅) (by simp)
  rw [card_Aset h q m κ hh (by omega) hE0 rfl]
  set Sp := Sset (Lval h q κ) (bc h q κ) (tc h q κ) (h - 1)
  have hb := bc_pos h q (κ := κ) (by omega)
  have ht : 1 ≤ tc h q κ := by
    unfold tc
    have : 0 ≤ (Lval h q κ - 1) / bc h q κ ^ (h - 1) :=
      Int.ediv_nonneg (by have := Lval_pos h q (show (0 : ℤ) ≤ κ by omega); omega)
        (pow_nonneg (by omega) _)
    omega
  have hS : (Sp.card : ℤ) ≤ 2 * tc h q κ := card_Yset_le _ _ _ (by omega)
  have hG : ((Gset (Lval h q κ) (bc h q κ) (h - 1)).card : ℤ) ≤ ((h : ℤ) - 1) * (2 * bc h q κ) := by
    have := card_Gset_le (Lval h q κ) (bc h q κ) (h - 1) (by omega)
    push_cast [Nat.cast_sub hh] at this
    exact this
  have hpt : ∀ ix ∈ idx q m, ((Edig h q m κ ∅ ix.1 ix.2).card : ℤ) ≤
      (pval h q κ + 2 * Hval h q + ((h : ℤ) - 1) * (2 * bc h q κ)) +
        (if ix.2 < Rc h q ∨ (m : ℤ) - Rc h q ≤ ix.2 then (Sp.card : ℤ) else 0) := by
    intro ix _
    have hC := card_Cset_le h q (show (0 : ℤ) ≤ κ by omega) ix.1
    unfold Edig
    simp only [ite_self, union_empty]
    split_ifs with hsp
    · have := card_union_le (Cset h q κ ix.1 ∪ Gset (Lval h q κ) (bc h q κ) (h - 1)) Sp
      have := card_union_le (Cset h q κ ix.1) (Gset (Lval h q κ) (bc h q κ) (h - 1))
      have : ((Cset h q κ ix.1 ∪ Gset (Lval h q κ) (bc h q κ) (h - 1) ∪ Sp).card : ℤ) ≤
          (Cset h q κ ix.1).card + (Gset (Lval h q κ) (bc h q κ) (h - 1)).card + Sp.card := by
        exact_mod_cast (by omega)
      linarith
    · rw [union_empty]
      have := card_union_le (Cset h q κ ix.1) (Gset (Lval h q κ) (bc h q κ) (h - 1))
      have : ((Cset h q κ ix.1 ∪ Gset (Lval h q κ) (bc h q κ) (h - 1)).card : ℤ) ≤
          (Cset h q κ ix.1).card + (Gset (Lval h q κ) (bc h q κ) (h - 1)).card := by
        exact_mod_cast this
      linarith
  refine (sum_le_sum hpt).trans ?_
  have hcard : (idx q m).card = q * m := by simp [idx]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, hcard]
  have hsp : ∑ ix ∈ idx q m, (if ix.2 < Rc h q ∨ (m : ℤ) - Rc h q ≤ ix.2 then (Sp.card : ℤ) else 0)
      ≤ q * (2 * Rc h q) * Sp.card := by
    unfold idx
    have inner : ∑ y ∈ Ico (0 : ℤ) m, (if y < Rc h q ∨ (m : ℤ) - Rc h q ≤ y then (Sp.card : ℤ) else 0)
        = (((Ico (0 : ℤ) m).filter fun x => x < Rc h q ∨ (m : ℤ) - Rc h q ≤ x).card : ℤ) * Sp.card := by
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
    rw [sum_product, sum_congr rfl (fun _ _ => inner), sum_const, card_range, nsmul_eq_mul]
    have := card_special_le m (Rc h q) (by have := one_le_Rc h q hh; omega)
    have hS0 : (0 : ℤ) ≤ Sp.card := by positivity
    have : (((Ico (0 : ℤ) m).filter fun x => x < Rc h q ∨ (m : ℤ) - Rc h q ≤ x).card : ℤ) * Sp.card
        ≤ 2 * Rc h q * Sp.card := mul_le_mul_of_nonneg_right this hS0
    have hq0 : (0 : ℤ) ≤ q := by positivity
    nlinarith
  have hR := one_le_Rc h q hh
  have : q * (2 * Rc h q) * (Sp.card : ℤ) ≤ q * (2 * Rc h q) * (2 * tc h q κ) :=
    mul_le_mul_of_nonneg_left hS (by positivity)
  push_cast
  nlinarith

lemma RunsAtLeast.mono {S : Finset ℤ} {ℓ ℓ' : ℝ} (hS : RunsAtLeast S ℓ') (hle : ℓ ≤ ℓ') :
    RunsAtLeast S ℓ := by
  intro x hx
  obtain ⟨a, k, hk, h1, h2, h3⟩ := hS x hx
  exact ⟨a, k, hle.trans hk, h1, h2, h3⟩

lemma card_Bset_le : (Bset h q m).card ≤ q * m := by
  unfold Bset coarseSet
  exact card_image_le.trans (by simp [idx])

/-- **Block, run and size estimates for `rA - sA`.** -/
theorem sumset_props (hh : 1 ≤ h) (hq : 2 ≤ q) (hκ : 1 ≤ κ) {T : Finset ℤ}
    (hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) {r s : ℕ} (hrs : r + s = h) :
    blockCount (signedSumset (Aset h q m κ T) r s) 1 ≤ (q * m) ^ h ∧
      RunsAtLeast (signedSumset (Aset h q m κ T) r s) (Lval h q κ : ℝ) ∧
      Lval h q κ * (signedSumset (Bset h q m) r s).card ≤
        ((signedSumset (Aset h q m κ T) r s).card : ℤ) := by
  have hid := Aset_identity h q m hh hq hκ hT hrs
  set L := Lval h q κ with hL
  have hL0 : 0 < L := Lval_pos h q (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [hid]
    refine (blockCount_biUnion_le _ (fun d => L * d - s * (L - 1)) (h * (L - 1))).trans ?_
    calc (signedSumset (Bset h q m) r s).card ≤ (Bset h q m).card ^ (r + s) :=
          card_signedSumset_le_pow _ _ _
      _ ≤ (q * m) ^ h := by rw [hrs]; exact Nat.pow_le_pow_left (card_Bset_le h q m) _
  · rw [hid]
    refine (runsAtLeast_biUnion _ (fun d => L * d - s * (L - 1)) (h * (L - 1))).mono ?_
    have : (1 : ℤ) ≤ h := by exact_mod_cast hh
    have : L ≤ h * (L - 1) + 1 := by nlinarith
    exact_mod_cast this
  · rw [hid]
    have hsub : ((signedSumset (Bset h q m) r s).biUnion fun d =>
        Ico (L * d + -(s * (L - 1))) (L * d + -(s * (L - 1)) + L)) ⊆
        (signedSumset (Bset h q m) r s).biUnion fun d =>
          Icc (L * d - s * (L - 1)) (L * d - s * (L - 1) + h * (L - 1)) := by
      intro v hv
      simp only [mem_biUnion, mem_Ico, mem_Icc] at hv ⊢
      obtain ⟨d, hd, h1, h2⟩ := hv
      have : (1 : ℤ) ≤ h := by exact_mod_cast hh
      refine ⟨d, hd, by linarith, ?_⟩
      nlinarith
    have := card_le_card hsub
    rw [← card_biUnion_Ico _ L _ hL0]
    exact_mod_cast this

lemma Aset_pos {T : Finset ℤ} (hh : 1 ≤ h) (hq : 2 ≤ q) (hκ : 1 ≤ κ)
    (hT : ∀ e ∈ T, 0 ≤ e ∧ e ≤ Lval h q κ - 1) : ∀ a ∈ Aset h q m κ T, 0 < a := by
  intro a ha
  simp only [Aset, bigSet, mem_biUnion, mem_image, idx, mem_product, mem_range, mem_Ico] at ha
  obtain ⟨ix, ⟨hi, hx0, hx1⟩, e, he, rfl⟩ := ha
  have hE := Edig_bounds h q m hh hq hκ hT _ _ e he
  have hb := ypt_bounds h q m hh (by omega) hi hx0 hx1
  have hL0 : 0 < Lval h q κ := Lval_pos h q (by omega)
  have hW : 1 ≤ Wc h q m := by
    unfold Wc
    have := Pc_le_Pmax h q m hh (by omega) (show 0 < q by omega)
    have := Pc_pos h q m hh (by omega) (show 0 < q by omega)
    have : (0 : ℤ) ≤ (h : ℤ) * m * Pmax h q m := mul_nonneg (by positivity) (by omega)
    linarith
  have : 1 ≤ ypt (Wc h q m) (Pc h q m) ix.1 ix.2 := by
    have : (1 : ℤ) ≤ 3 ^ ix.1 := one_le_pow₀ (by norm_num)
    nlinarith
  nlinarith

end JohnsonNearlySidonBlocks
