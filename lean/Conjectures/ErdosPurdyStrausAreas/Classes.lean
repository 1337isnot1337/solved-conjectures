import Conjectures.ErdosPurdyStrausAreas.Affine
import Conjectures.ErdosPurdyStrausAreas.Lines

/-!
# The affine classes of the two-row sets

With `k + 1` points on the second row there is one affine class. With `k ≥ 3` points on it,
two sets are affinely equivalent exactly when the second rows agree up to a translation and
a reflection of the line, that is, when their gap lists agree up to reversal.
-/

namespace ErdosPurdyStrausAreas

private lemma image_rows (f : Pt ≃ᵃ[ℝ] Pt) (k : ℕ) (X : Finset ℝ) :
    (rows k X).image f =
      (Finset.range (k + 1)).image (fun i : ℕ => f ((i : ℝ), 0)) ∪
        X.image (fun x => f (x, 1)) := by
  rw [rows, Finset.image_union, Finset.image_image, Finset.image_image]
  rfl

private lemma map_shear (k : ℕ) (X : Finset ℝ) (c : ℝ) :
    ∃ f : Pt ≃ᵃ[ℝ] Pt, (rows k X).image f = rows k (X.image (· + c)) := by
  refine ⟨mkAff 1 c 0 1 0 0 (by norm_num), ?_⟩
  rw [image_rows]
  unfold rows
  rw [Finset.image_image]
  congr 1
  · refine Finset.image_congr fun i _ => ?_
    simp
  · refine Finset.image_congr fun x _ => ?_
    simp

private lemma map_reflect (k : ℕ) (X : Finset ℝ) (c : ℝ) :
    ∃ f : Pt ≃ᵃ[ℝ] Pt, (rows k X).image f = rows k (X.image (c - ·)) := by
  refine ⟨mkAff (-1) (c - k) 0 1 k 0 (by norm_num), ?_⟩
  have e1 : (Finset.range (k + 1)).image
        (fun i : ℕ => mkAff (-1) (c - k) 0 1 k 0 (by norm_num) ((i : ℝ), 0))
      = (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ))) := by
    ext p
    simp only [Finset.mem_image, Finset.mem_range, mkAff_apply]
    constructor <;> rintro ⟨i, hi, rfl⟩ <;> refine ⟨k - i, by omega, ?_⟩ <;>
      rw [Nat.cast_sub (by omega : i ≤ k)] <;> ext <;> simp
    all_goals ring
  rw [image_rows, e1]
  unfold rows
  rw [Finset.image_image]
  congr 1
  refine Finset.image_congr fun x _ => ?_
  simp only [mkAff_apply, Function.comp]
  ext <;> simp; ring

/-- A second row with `k + 1` points has unit gaps. -/
lemma eq_unitRow_add {k : ℕ} {X : Finset ℝ} (hX : X.card = k + 1) (hg : RowGaps k X) :
    ∃ c : ℝ, X = (unitRow (k + 1)).image (· + c) := by
  obtain ⟨lo, hlo, hi, hhi, hsp, hap⟩ :=
    spread hX (g := 1) (fun x hx y hy h => (hg x hx y hy h).1)
  have le : hi - lo ≤ (k : ℝ) * 1 := by
    rw [mul_one] at hsp ⊢
    rcases lt_trichotomy lo hi with h | h | h
    · exact (hg lo hlo hi hhi h).2
    · subst h; simp
    · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      linarith
  refine ⟨lo, (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm⟩
  · simp only [unitRow, Finset.mem_image, Finset.mem_range] at hy
    obtain ⟨_, ⟨i, hi', rfl⟩, rfl⟩ := hy
    have := hap le i (by omega)
    rwa [mul_one, add_comm] at this
  · rw [hX, Finset.card_image_of_injective _ (add_left_injective lo), card_unitRow]

/-- **One affine class for even orders**: any two sets with `k + 1` points on each row are
affinely equivalent. -/
theorem rows_even_equivalent {k : ℕ} {X : Finset ℝ} (hX : X.card = k + 1)
    (hg : RowGaps k X) : ∃ f : Pt ≃ᵃ[ℝ] Pt, (rows k (unitRow (k + 1))).image f = rows k X := by
  obtain ⟨c, e⟩ := eq_unitRow_add hX hg
  obtain ⟨f, hf⟩ := map_shear k (unitRow (k + 1)) c
  exact ⟨f, by rw [hf, ← e]⟩

private lemma expand (f : Pt ≃ᵃ[ℝ] Pt) (x y : ℝ) :
    f (x, y) = f (0, 0) + x • (f (1, 0) - f (0, 0)) + y • (f (0, 1) - f (0, 0)) := by
  have hv : ∀ p : Pt, f p - f (0, 0) = f.linear p := fun p => by
    have := f.toAffineMap.linear_apply_vsub p (0, 0)
    rw [show (p -ᵥ ((0, 0) : Pt)) = p by rw [Prod.mk_zero_zero]; simp] at this
    exact this.symm
  have : f.linear (x, y) = x • f.linear (1, 0) + y • f.linear (0, 1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  rw [← hv, ← hv, ← hv] at this
  rw [add_assoc, ← this]
  abel

/-- **Affine classes for odd orders**: for `k ≥ 3` and second rows of `k` points, the sets are
affinely equivalent exactly when the second rows agree up to translation and reversal. -/
theorem rows_odd_equivalent_iff {k : ℕ} (hk : 3 ≤ k) {X Y : Finset ℝ} (hX : X.card = k)
    (hY : Y.card = k) :
    (∃ f : Pt ≃ᵃ[ℝ] Pt, (rows k X).image f = rows k Y) ↔
      ∃ c : ℝ, Y = X.image (· + c) ∨ Y = X.image (c - ·) := by
  constructor
  swap
  · rintro ⟨c, rfl | rfl⟩
    exacts [map_shear k X c, map_reflect k X c]
  rintro ⟨f, hf⟩
  have mem0 : ∀ i : ℕ, i ≤ k → f ((i : ℝ), 0) ∈ rows k Y := fun i hi => hf ▸
    Finset.mem_image_of_mem _ (mem_rows.2 (Or.inl ⟨i, hi, rfl⟩))
  have mem1 : ∀ x ∈ X, f (x, 1) ∈ rows k Y := fun x hx => hf ▸
    Finset.mem_image_of_mem _ (mem_rows.2 (Or.inr ⟨x, hx, rfl⟩))
  set p0 := f (0, 0) with hp0
  set v := f (1, 0) - f (0, 0) with hv
  have on : ∀ t : ℝ, f (t, 0) = p0 + t • v := fun t => by
    rw [expand f t 0, zero_smul, add_zero]
  -- the image of the long row is horizontal
  have flat : v.2 = 0 := by
    by_contra hv2
    have inj : Function.Injective fun i : ℕ => f ((i : ℝ), 0) := fun i j e =>
      Nat.cast_injective (R := ℝ) (Prod.ext_iff.1 (f.injective e)).1
    set L := (Finset.range (k + 1)).image fun i : ℕ => f ((i : ℝ), 0) with hL
    have Lcard : L.card = k + 1 := by
      rw [hL, Finset.card_image_of_injective _ inj, Finset.card_range]
    have Lsub : L ⊆ rows k Y := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
      exact mem0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
    have Lline : ∀ p ∈ L, ∃ t : ℝ, p = p0 + t • v := by
      intro p hp
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.1 hp
      exact ⟨i, on i⟩
    have height : ∀ p ∈ L, ∀ q ∈ L, p.2 = q.2 → p = q := by
      intro p hp q hq e
      obtain ⟨s, rfl⟩ := Lline p hp
      obtain ⟨t, rfl⟩ := Lline q hq
      simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, add_right_inj] at e
      rw [mul_right_cancel₀ hv2 e]
    have small : L.card ≤ 2 := by
      have : (L.image Prod.snd) ⊆ {0, 1} := by
        intro y hy
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hy
        rcases mem_rows.1 (Lsub hp) with ⟨i, _, rfl⟩ | ⟨x, _, rfl⟩ <;> simp
      have h := (Finset.card_le_card this).trans Finset.card_le_two
      rwa [Finset.card_image_of_injOn (fun p hp q hq e => height p hp q hq e)] at h
    omega
  have v1 : v.1 ≠ 0 := by
    intro h
    have : f (1, 0) = f (0, 0) := by
      have : v = 0 := Prod.ext h flat
      exact sub_eq_zero.1 this
    exact one_ne_zero (Prod.ext_iff.1 (f.injective this)).1
  have h0 : p0.2 = 0 := by
    have e0 : f ((0 : ℕ), (0 : ℝ)) = p0 := by simp [hp0]
    rcases mem_rows.1 (mem0 0 (Nat.zero_le _)) with ⟨i, _, e⟩ | ⟨y, hy, e⟩
    · rw [e0] at e; rw [e]
    exfalso
    -- the long row cannot lie on the second row, which has only `k` points
    have h1 : p0.2 = 1 := by rw [e0] at e; rw [e]
    have inj : Function.Injective fun i : ℕ => (f ((i : ℝ), 0)).1 := by
      intro i j e
      simp only [on, Prod.fst_add, Prod.smul_fst, smul_eq_mul, add_right_inj] at e
      exact Nat.cast_injective (mul_right_cancel₀ v1 e)
    have sub : (Finset.range (k + 1)).image (fun i : ℕ => (f ((i : ℝ), 0)).1) ⊆ Y := by
      intro t ht
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
      rcases mem_rows.1 (mem0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) with
        ⟨j, _, e'⟩ | ⟨y', hy', e'⟩
      · have := congrArg Prod.snd e'
        rw [on] at this
        simp [h1, flat] at this
      · rw [e']; exact hy'
    have := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ inj, Finset.card_range, hY] at this
    omega
  have row0 : ∀ i : ℕ, i ≤ k → ∃ j : ℕ, j ≤ k ∧ p0.1 + i * v.1 = j := by
    intro i hi
    have e2 : (f ((i : ℝ), 0)).2 = 0 := by rw [on]; simp [h0, flat]
    have e1 : (f ((i : ℝ), 0)).1 = p0.1 + i * v.1 := by rw [on]; simp
    rcases mem_rows.1 (mem0 i hi) with ⟨j, hj, e⟩ | ⟨y, _, e⟩
    · exact ⟨j, hj, by rw [← e1, e]⟩
    · rw [e] at e2; exact absurd e2 one_ne_zero
  have slope : |v.1| = 1 := by
    obtain ⟨j0, hj0, e0⟩ := row0 0 (Nat.zero_le _)
    obtain ⟨j1, hj1, e1⟩ := row0 1 (by omega)
    obtain ⟨jk, hjk, ek⟩ := row0 k le_rfl
    rw [Nat.cast_zero, zero_mul, add_zero] at e0
    rw [Nat.cast_one, one_mul] at e1
    have a : v.1 = (j1 : ℝ) - j0 := by linarith
    have low : 1 ≤ |v.1| := by
      rw [a]
      exact (index_gap hj0 hj1).2 (a ▸ v1)
    have high : (k : ℝ) * |v.1| ≤ k * 1 := by
      have := (index_gap hj0 hjk).1
      rw [show (jk : ℝ) - j0 = k * v.1 by linarith, abs_mul, Nat.abs_cast] at this
      rwa [mul_one]
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    exact le_antisymm (le_of_mul_le_mul_left high hk0) low
  set w := f (0, 1) - f (0, 0) with hw
  have up : ∀ x ∈ X, f (x, 1) = (p0.1 + x * v.1 + w.1, 1) ∧ p0.1 + x * v.1 + w.1 ∈ Y := by
    intro x hx
    have e : f (x, 1) = (p0.1 + x * v.1 + w.1, w.2) := by
      rw [expand f x 1, ← hp0, ← hv, ← hw, one_smul]
      ext <;> simp [h0, flat]
    rcases mem_rows.1 (mem1 x hx) with ⟨j, hj, e'⟩ | ⟨y, hy, e'⟩
    · exfalso
      obtain ⟨i, hi, hi'⟩ : ∃ i : ℕ, i ≤ k ∧ f ((i : ℝ), 0) = ((j : ℝ), 0) := by
        have inj : Function.Injective fun i : ℕ => f ((i : ℝ), 0) := fun i j e =>
          Nat.cast_injective (R := ℝ) (Prod.ext_iff.1 (f.injective e)).1
        have eq : (Finset.range (k + 1)).image (fun i : ℕ => f ((i : ℝ), 0))
            = (Finset.range (k + 1)).image (fun i : ℕ => ((i : ℝ), (0 : ℝ))) := by
          refine Finset.eq_of_subset_of_card_le (fun p hp => ?_) ?_
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hp
            obtain ⟨j', hj', e''⟩ := row0 i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
            refine Finset.mem_image.2 ⟨j', Finset.mem_range.2 (Nat.lt_succ_iff.2 hj'), ?_⟩
            rw [on]; ext <;> simp [h0, flat, e'']
          · rw [Finset.card_image_of_injective _ inj, Finset.card_image_of_injective]
            intro a b e
            exact Nat.cast_injective (R := ℝ) (Prod.ext_iff.1 e).1
        have : ((j : ℝ), (0 : ℝ)) ∈ (Finset.range (k + 1)).image
            (fun i : ℕ => f ((i : ℝ), 0)) :=
          eq ▸ Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_iff.2 hj), rfl⟩
        obtain ⟨i, hi, e''⟩ := Finset.mem_image.1 this
        exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), e''⟩
      exact zero_ne_one (Prod.ext_iff.1 (f.injective (hi'.trans e'.symm))).2
    · have hw2 : w.2 = 1 := by
        have := congrArg Prod.snd (e.symm.trans e')
        exact this
      rw [hw2] at e
      refine ⟨e, ?_⟩
      have := congrArg Prod.fst (e.symm.trans e')
      rw [show p0.1 + x * v.1 + w.1 = y from this]; exact hy
  have image : ∀ g : ℝ → ℝ, Function.Injective g → (∀ x ∈ X, g x ∈ Y) → Y = X.image g := by
    intro g hg h
    refine (Finset.eq_of_subset_of_card_le (fun y hy => ?_) ?_).symm
    · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      exact h x hx
    · rw [Finset.card_image_of_injective _ hg, hX, hY]
  refine ⟨p0.1 + w.1, ?_⟩
  rcases (abs_eq (zero_le_one' ℝ)).1 slope with s | s
  · refine Or.inl (image _ (add_left_injective _) fun x hx => ?_)
    have := (up x hx).2
    rw [s] at this
    convert this using 1; ring
  · refine Or.inr (image _ (sub_right_injective) fun x hx => ?_)
    have := (up x hx).2
    rw [s] at this
    convert this using 1; ring

end ErdosPurdyStrausAreas
