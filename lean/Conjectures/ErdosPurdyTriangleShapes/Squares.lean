import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Coset.Card
import Conjectures.ErdosPurdyTriangleShapes.Angles

/-!
# Squares and triangles in a finite subset of a commutative group

`q` has order four and `w` order three.  A set of `m` points has at most `orthogonalPairs m`
translates by `q`; if it attains this number, it has at most `3 * internalEquilaterals m` points
in full orbits of `w`.  Both bounds are attained by consecutive points of twelve-point orbits.
-/

namespace ErdosPurdyTriangleShapes

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

/-- The largest number of pairs at a right angle among `m` points of a circle. -/
def orthogonalPairs (m : ℕ) : ℕ := if 4 ∣ m then m else m - 1

/-- The number of inscribed equilateral triangles in the extremal configurations. -/
def internalEquilaterals (m : ℕ) : ℕ := 4 * (m / 12) + (m % 12 - 8)

variable {G : Type*} [AddCommGroup G]

/-- A finite set stable under a finite subgroup has size divisible by its order. -/
lemma card_dvd_of_stable (H : AddSubgroup G) [Finite H] {X : Finset G}
    (h : ∀ t ∈ H, ∀ y ∈ X, t + y ∈ X) : Nat.card H ∣ #X := by
  have := Fintype.ofFinite H
  rw [card_eq_sum_card_image (fun x : G => (x : G ⧸ H)) X]
  refine dvd_sum fun q hq => ?_
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hq
  refine dvd_of_eq ?_
  rw [Nat.card_eq_fintype_card, ← card_univ (α := H)]
  refine card_bij (fun t _ => (t : G) + x) ?_ ?_ ?_
  · intro t _
    refine mem_filter.2 ⟨h t t.2 x hx, ?_⟩
    rw [QuotientAddGroup.eq]
    have : -((t : G) + x) + x = -(t : G) := by abel
    rw [this]; exact neg_mem t.2
  · intro a _ b _ hab
    exact Subtype.ext (add_right_cancel hab)
  · intro y hy
    obtain ⟨hy, hyx⟩ := mem_filter.1 hy
    refine ⟨⟨y - x, ?_⟩, mem_univ _, by simp⟩
    have := QuotientAddGroup.eq.1 hyx.symm
    rwa [sub_eq_neg_add]

lemma dvd_of_translate {θ : G} (hθ : 0 < addOrderOf θ) {X : Finset G} (h : ∀ y ∈ X, y + θ ∈ X) :
    addOrderOf θ ∣ #X := by
  have hfin : Finite (AddSubgroup.zmultiples θ) := by
    rw [← Nat.card_zmultiples] at hθ
    exact (Nat.card_pos_iff.1 hθ).2
  rw [← Nat.card_zmultiples]
  refine card_dvd_of_stable _ fun t ht y hy => ?_
  obtain ⟨k, rfl⟩ := ((addOrderOf_pos_iff.1 hθ).mem_multiples_iff_mem_zmultiples.2 ht)
  change k • θ + y ∈ X
  induction k with
  | zero => simpa using hy
  | succ k ih =>
    have : (k + 1) • θ + y = (k • θ + y) + θ := by rw [succ_nsmul]; abel
    rw [this]; exact h _ (ih (nsmul_mem (AddSubgroup.mem_zmultiples θ) k))

/-- The number of points whose translate is missing. -/
noncomputable def defect (θ : G) (F : Finset G) : ℕ := #{x ∈ F | x + θ ∉ F}

lemma sh_add_defect (θ : G) (F : Finset G) : sh θ F + defect θ F = #F :=
  card_filter_add_card_filter_not _

lemma dvd_of_defect {θ : G} (hθ : 0 < addOrderOf θ) {F : Finset G} (h : defect θ F = 0) :
    addOrderOf θ ∣ #F :=
  dvd_of_translate hθ fun y hy => by
    by_contra hno
    have h1 : y ∈ {x ∈ F | x + θ ∉ F} := mem_filter.2 ⟨hy, hno⟩
    have := card_pos.2 ⟨y, h1⟩
    unfold defect at h; omega

lemma addOrderOf_four {q : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) : addOrderOf q = 4 :=
  addOrderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using h2) (by simpa using h4)

lemma sh_le_orthogonalPairs {q : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (F : Finset G) :
    sh q F ≤ orthogonalPairs #F := by
  have h1 := sh_add_defect q F
  unfold orthogonalPairs
  split_ifs with h
  · omega
  · have : defect q F ≠ 0 := fun h0 => h (by
      have := dvd_of_defect (by rw [addOrderOf_four h4 h2]; norm_num) h0
      rwa [addOrderOf_four h4 h2] at this)
    omega

/-- The points in full squares. -/
noncomputable def squares (q : G) (F : Finset G) : Finset G :=
  {x ∈ F | x + q ∈ F ∧ x + q + q ∈ F ∧ x + q + q + q ∈ F}

/-- The points in full twelve-point orbits. -/
noncomputable def twelves (q w : G) (F : Finset G) : Finset G :=
  {x ∈ squares q F | x + w ∈ squares q F ∧ x - w ∈ squares q F}

/-- The numbers of points in full squares, in full twelve-point orbits and in the partial square. -/
structure Rows (q w : G) (F : Finset G) : Prop where
  four : 4 ∣ #(squares q F)
  total : #(squares q F) + #(F \ squares q F) = #F
  rest : #(F \ squares q F) ≤ 3
  order : ∀ b ∈ F \ squares q F, ∀ b' ∈ F \ squares q F, 4 • (b' - b) = 0
  apart : ∀ b ∈ F \ squares q F, b + w ∉ F \ squares q F ∧ b - w ∉ F \ squares q F
  twelve : 12 ∣ #(twelves q w F)
  ctr_le : ctr w F ≤ #(twelves q w F) + 3 * #((F \ squares q F) ∩ {x ∈ F | x + w ∈ F ∧ x - w ∈ F})
  gap : #((F \ squares q F) ∩ {x ∈ F | x + w ∈ F ∧ x - w ∈ F}) = 0 ∨
    #(twelves q w F) + 8 ≤ #(squares q F)

lemma rows {q w : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (h3 : 3 • w = 0) (hw : w ≠ 0)
    (F : Finset G) (h : sh q F = orthogonalPairs #F) : Rows q w F := by
  have h1 := sh_add_defect q F
  have hd : defect q F ≤ 1 := by unfold orthogonalPairs at h; split_ifs at h <;> omega
  have hord := addOrderOf_four h4 h2
  have h4' : q + q + q + q = 0 := by rw [← h4]; abel
  -- full squares, full orbits of twelve points, and the rest
  set A := squares q F with hA
  set B := F \ A with hB
  have hAF : A ⊆ F := filter_subset _ _
  have hAq : ∀ y ∈ A, y + q ∈ A := by
    intro y hy
    obtain ⟨a0, a1, a2, a3⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨a1, a2, a3, ?_⟩
    have : y + q + q + q + q = y + (q + q + q + q) := by abel
    rw [h4', add_zero] at this
    rw [this]; exact a0
  have hA4 : 4 ∣ #A := by
    have := dvd_of_translate (by rw [hord]; norm_num) hAq
    rwa [hord] at this
  have hBA : #A + #B = #F := by
    have h5 : #B + #A = #F := card_sdiff_add_card_eq_card hAF
    omega
  have hloc : ∃ x0, ∀ b ∈ B, b = x0 ∨ b + q = x0 ∨ b + q + q = x0 := by
    by_cases he : ∃ x0, x0 ∈ F ∧ x0 + q ∉ F
    · obtain ⟨x0, hx0, hx0'⟩ := he
      have huniq : ∀ x ∈ F, x + q ∉ F → x = x0 := fun x hx hx' =>
        card_le_one.1 hd x (mem_filter.2 ⟨hx, hx'⟩) x0 (mem_filter.2 ⟨hx0, hx0'⟩)
      refine ⟨x0, fun b hb => ?_⟩
      obtain ⟨hbF, hbA⟩ := mem_sdiff.1 hb
      by_cases b1 : b + q ∈ F
      · by_cases b2 : b + q + q ∈ F
        · by_cases b3 : b + q + q + q ∈ F
          · exact absurd (mem_filter.2 ⟨hbF, b1, b2, b3⟩) hbA
          · exact Or.inr (Or.inr (huniq _ b2 b3))
        · exact Or.inr (Or.inl (huniq _ b1 b2))
      · exact Or.inl (huniq _ hbF b1)
    · push Not at he
      refine ⟨0, fun b hb => ?_⟩
      obtain ⟨hbF, hbA⟩ := mem_sdiff.1 hb
      exact absurd (mem_filter.2 ⟨hbF, he _ hbF, he _ (he _ hbF), he _ (he _ (he _ hbF))⟩) hbA
  obtain ⟨x0, hx0⟩ := hloc
  have hB3 : #B ≤ 3 := by
    have : B ⊆ {x0, x0 - q, x0 - q - q} := by
      intro b hb
      rcases hx0 b hb with h | h | h <;> rw [← h] <;> simp
    exact (card_le_card this).trans card_le_three
  have hBw : ∀ b ∈ B, ∀ b' ∈ B, 4 • (b' - b) = 0 := by
    intro b hb b' hb'
    have e1 : ∀ b ∈ B, 4 • b = 4 • x0 := by
      intro b hb
      rcases hx0 b hb with h | h | h <;> rw [← h] <;> simp only [smul_add, h4, add_zero]
    rw [smul_sub, e1 b hb, e1 b' hb', sub_self]
  have hwB : ∀ b ∈ B, b + w ∉ B ∧ b - w ∉ B := by
    have h5 : 4 • w ≠ 0 := by
      have : 4 • w = 3 • w + w := by rw [← succ_nsmul]
      rw [this, h3, zero_add]; exact hw
    intro b hb
    constructor
    · intro hb'
      have := hBw b hb _ hb'
      rw [add_sub_cancel_left] at this; exact h5 this
    · intro hb'
      have := hBw _ hb' b hb
      rw [sub_sub_cancel] at this; exact h5 this
  have h3' : w + w + w = 0 := by rw [← h3]; abel
  set V := twelves q w F with hV
  have hVA : V ⊆ A := filter_subset _ _
  have hVs : ∀ y ∈ V, y + (q + w) ∈ V := by
    intro y hy
    obtain ⟨a0, a1, a2⟩ := mem_filter.1 hy
    refine mem_filter.2 ⟨?_, ?_, ?_⟩
    · have : y + (q + w) = y + w + q := by abel
      rw [this]; exact hAq _ a1
    · have : y + (q + w) + w = y - w + q := by
        rw [← sub_eq_zero]; rw [← h3']; abel
      rw [this]; exact hAq _ a2
    · have : y + (q + w) - w = y + q := by abel
      rw [this]; exact hAq _ a0
  have hV12 : 12 ∣ #V := by
    have hcop : addOrderOf (q + w) = 12 := by
      have hw3 : addOrderOf w = 3 := addOrderOf_eq_prime h3 hw
      rw [AddCommute.addOrderOf_add_eq_mul_addOrderOf_of_coprime (AddCommute.all q w)
        (by rw [hord, hw3]; norm_num), hord, hw3]
    have := dvd_of_translate (by rw [hcop]; norm_num) hVs
    rwa [hcop] at this
  set T := {x ∈ F | x + w ∈ F ∧ x - w ∈ F} with hT
  have hTw : ∀ x ∈ T, x + w ∈ T ∧ x - w ∈ T := by
    intro x hx
    obtain ⟨a0, a1, a2⟩ := mem_filter.1 hx
    have e1 : x + w + w = x - w := by rw [← sub_eq_zero, ← h3']; abel
    have e2 : x - w - w = x + w := by rw [← sub_eq_zero, ← neg_eq_zero, ← h3']; abel
    exact ⟨mem_filter.2 ⟨a1, by rw [e1]; exact a2, by rw [add_sub_cancel_right]; exact a0⟩,
      mem_filter.2 ⟨a2, by rw [sub_add_cancel]; exact a0, by rw [e2]; exact a1⟩⟩
  have hsub : T ⊆ V ∪ ((B ∩ T) ∪ ((B ∩ T).image (· + w) ∪ (B ∩ T).image (· - w))) := by
    intro x hx
    obtain ⟨a0, a1, a2⟩ := mem_filter.1 hx
    obtain ⟨t1, t2⟩ := hTw x hx
    simp only [mem_union, mem_image, mem_inter]
    by_cases b0 : x ∈ B
    · exact Or.inr (Or.inl ⟨b0, hx⟩)
    by_cases b1 : x + w ∈ B
    · exact Or.inr (Or.inr (Or.inr ⟨x + w, ⟨b1, t1⟩, by abel⟩))
    by_cases b2 : x - w ∈ B
    · exact Or.inr (Or.inr (Or.inl ⟨x - w, ⟨b2, t2⟩, by abel⟩))
    · refine Or.inl (mem_filter.2 ?_)
      simp only [hB, mem_sdiff, a0, a1, a2, true_and, not_not] at b0 b1 b2
      exact ⟨b0, b1, b2⟩
  have hctr : ctr w F ≤ #V + 3 * #(B ∩ T) := by
    have c1 := card_le_card hsub
    have c2 := card_union_le V ((B ∩ T) ∪ ((B ∩ T).image (· + w) ∪ (B ∩ T).image (· - w)))
    have c3 := card_union_le (B ∩ T) ((B ∩ T).image (· + w) ∪ (B ∩ T).image (· - w))
    have c4 := card_union_le ((B ∩ T).image (· + w)) ((B ∩ T).image (· - w))
    have c5 : #((B ∩ T).image (· + w)) ≤ _ := card_image_le
    have c6 : #((B ∩ T).image (· - w)) ≤ _ := card_image_le
    have c7 : ctr w F = #T := rfl
    omega
  have hVAc := card_le_card hVA
  have hBT : #(B ∩ T) ≤ #B := card_le_card inter_subset_left
  have hmain : #(B ∩ T) = 0 ∨ #V + 8 ≤ #A := by
    by_cases he : (B ∩ T).Nonempty
    · right
      obtain ⟨b, hb⟩ := he
      obtain ⟨hbB, hbT⟩ := mem_inter.1 hb
      obtain ⟨t0, t1, t2⟩ := mem_filter.1 hbT
      obtain ⟨n1, n2⟩ := hwB b hbB
      have a1 : b + w ∈ A := by
        by_contra hno; exact n1 (mem_sdiff.2 ⟨t1, hno⟩)
      have a2 : b - w ∈ A := by
        by_contra hno; exact n2 (mem_sdiff.2 ⟨t2, hno⟩)
      have hbA : b ∉ A := (mem_sdiff.1 hbB).2
      -- the two squares
      have hAk : ∀ y ∈ A, ∀ k : ℕ, y + k • q ∈ A := by
        intro y hy k
        induction k with
        | zero => simpa using hy
        | succ k ih => rw [succ_nsmul, ← add_assoc]; exact hAq _ ih
      have hVk : ∀ (y : G) (k : ℕ), y + k • q ∈ V → y ∈ V := by
        intro y k hk
        obtain ⟨c0, c1, c2⟩ := mem_filter.1 hk
        have hk4 : k • q + (3 * k) • q = 0 := by
          rw [← add_nsmul, show k + 3 * k = k * 4 by ring, mul_nsmul', h4, smul_zero]
        have hkk : ∀ z : G, z + k • q + (3 * k) • q = z := fun z => by rw [add_assoc, hk4, add_zero]
        refine mem_filter.2 ⟨?_, ?_, ?_⟩
        · rw [← hkk y]; exact hAk _ c0 _
        · rw [← hkk (y + w)]
          have : y + w + k • q = y + k • q + w := by abel
          rw [this]; exact hAk _ c1 _
        · rw [← hkk (y - w)]
          have : y - w + k • q = y + k • q - w := by abel
          rw [this]; exact hAk _ c2 _
      have v1 : b + w ∉ V := fun hv => hbA (by
        have := (mem_filter.1 hv).2.2; rwa [add_sub_cancel_right] at this)
      have v2 : b - w ∉ V := fun hv => hbA (by
        have := (mem_filter.1 hv).2.1; rwa [sub_add_cancel] at this)
      have hinj : ∀ k l : ℕ, k < 4 → l < 4 → k • q = l • q → k = l := by
        intro k l hk hl hkl
        have := (nsmul_inj_mod).1 hkl
        rw [hord, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hl] at this
        exact this
      let f : Bool × Fin 4 → G := fun p => (if p.1 then b + w else b - w) + (p.2 : ℕ) • q
      have hf : Function.Injective f := by
        rintro ⟨s, k⟩ ⟨s', k'⟩ he
        have hss : s = s' := by
          by_contra hne
          have h5 : ∀ p : Bool × Fin 4, 4 • f p = 4 • (if p.1 then b + w else b - w) := fun p => by
            change 4 • ((if p.1 then b + w else b - w) + (p.2 : ℕ) • q) = _
            rw [smul_add, ← mul_nsmul, mul_nsmul', h4, smul_zero, add_zero]
          have e4 : 4 • f (s, k) = 4 • f (s', k') := by rw [he]
          rw [h5, h5] at e4
          have e5 : 4 • (b + w) = 4 • (b - w) := by
            cases s <;> cases s' <;> simp only [Bool.false_eq_true, ite_true, ite_false,
              not_true_eq_false] at hne e4
            · exact e4.symm
            · exact e4
          have e6 : 4 • (b + w) - 4 • (b - w) = 0 := sub_eq_zero.2 e5
          have e7 : 4 • (b + w) - 4 • (b - w) = 3 • w + 3 • w + (w + w) := by abel
          rw [e7, h3, zero_add, zero_add] at e6
          have : w = w + w + w := by rw [e6, zero_add]
          exact hw (this.trans h3')
        subst hss
        have := hinj k k' k.2 k'.2 (by simpa [f] using he)
        rw [Fin.ext this]
      have hsubA : univ.image f ⊆ A \ V := by
        intro z hz
        obtain ⟨⟨s, k⟩, -, rfl⟩ := mem_image.1 hz
        refine mem_sdiff.2 ⟨?_, fun hv => ?_⟩
        · cases s
          · exact hAk _ a2 _
          · exact hAk _ a1 _
        · have := hVk _ _ hv
          cases s
          · exact v2 this
          · exact v1 this
      have c1 := card_le_card hsubA
      rw [card_image_of_injective _ hf] at c1
      have c2 := card_sdiff_add_card_eq_card hVA
      simp at c1
      omega
    · left; rw [card_eq_zero]; exact not_nonempty_iff_eq_empty.1 he
  exact ⟨hA4, hBA, hB3, hBw, hwB, hV12, hctr, hmain⟩

/-- Few points in full orbits of `w` when the number of translates by `q` is maximal. -/
lemma ctr_le_of_sh {q w : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (h3 : 3 • w = 0) (hw : w ≠ 0)
    (F : Finset G) (h : sh q F = orthogonalPairs #F) : ctr w F ≤ 3 * internalEquilaterals #F := by
  have R := rows h4 h2 h3 hw F h
  have hVA : #(twelves q w F) ≤ #(squares q F) := card_filter_le _ _
  have hBT := card_le_card (inter_subset_left (s₁ := F \ squares q F)
    (s₂ := {x ∈ F | x + w ∈ F ∧ x - w ∈ F}))
  obtain ⟨a1, a2, a3, -, -, a4, a5, a6⟩ := R
  unfold internalEquilaterals
  omega

/-! ### The extremal sets -/

/-- Consecutive points of twelve-point orbits; `η` separates the orbits. -/
def pos (η w q : G) (p : ℕ) : G := (p / 12) • η + ((p % 12 / 4) • w + (p % 4) • q)

section Extremal

variable {η w q : G} (h4 : 4 • q = 0) (h2 : 2 • q ≠ 0) (h3 : 3 • w = 0) (hw : w ≠ 0)
  (hη : ∀ k : ℕ, k • η = 0 → k = 0)
include h4 h2 h3 hw hη

lemma pos_injective : Function.Injective (pos η w q) := by
  have hη' : Function.Injective fun k : ℕ => k • η := by
    intro k l hkl
    wlog h : k ≤ l generalizing k l
    · exact (this hkl.symm (by omega)).symm
    have : (l - k) • η = 0 := by
      have e : l • η = k • η + (l - k) • η := by rw [← add_nsmul]; congr 1; omega
      have hkl : k • η = l • η := hkl
      rw [← hkl] at e
      exact (left_eq_add.1 e)
    have := hη _ this; omega
  have h12w : 12 • w = 0 := by rw [show 12 = 3 * 4 by norm_num, mul_nsmul, h3, smul_zero]
  have h12q : 12 • q = 0 := by rw [show 12 = 4 * 3 by norm_num, mul_nsmul, h4, smul_zero]
  have hs : ∀ (c k : ℕ) (x : G), c • (k • x) = k • (c • x) := fun c k x => by
    rw [← mul_nsmul, mul_comm, mul_nsmul]
  intro p p' h
  unfold pos at h
  have e1 : p / 12 = p' / 12 := by
    have := congrArg (fun z => 12 • z) h
    simp only [smul_add, hs 12, h12w, h12q, smul_zero, add_zero] at this
    rw [← hs 12, ← hs 12, ← mul_nsmul, ← mul_nsmul] at this
    have := hη' this; omega
  rw [e1] at h
  have h := add_left_cancel h
  have e2 : p % 12 / 4 = p' % 12 / 4 := by
    have h' := congrArg (fun z => 4 • z) h
    have h4w : 4 • w = w := by
      rw [show 4 = 3 + 1 by norm_num, add_nsmul, h3, zero_add, one_nsmul]
    simp only [smul_add, hs 4, h4, h4w, smul_zero, add_zero] at h'
    have hw3 : addOrderOf w = 3 := addOrderOf_eq_prime h3 hw
    have := (nsmul_inj_mod).1 h'
    rw [hw3] at this; omega
  rw [e2] at h
  have h := add_left_cancel h
  have := (nsmul_inj_mod).1 h
  rw [addOrderOf_four h4 h2] at this
  omega

/-- The set of the first `m` positions. -/
noncomputable def block (η w q : G) (m : ℕ) : Finset G := (range m).image (pos η w q)

lemma card_block (m : ℕ) : #(block η w q m) = m := by
  unfold block
  rw [card_image_of_injective _ (pos_injective h4 h2 h3 hw hη), card_range]

omit h2 hw hη h3 in
lemma pos_add_q (p : ℕ) : pos η w q p + q = pos η w q (4 * (p / 4) + (p + 1) % 4) := by
  unfold pos
  have e1 : (4 * (p / 4) + (p + 1) % 4) / 12 = p / 12 := by omega
  have e2 : (4 * (p / 4) + (p + 1) % 4) % 12 / 4 = p % 12 / 4 := by omega
  have e3 : (4 * (p / 4) + (p + 1) % 4) % 4 = (p + 1) % 4 := by omega
  rw [e1, e2, e3, add_assoc, add_assoc]
  congr 2
  rcases (show p % 4 = 0 ∨ p % 4 = 1 ∨ p % 4 = 2 ∨ p % 4 = 3 by omega) with h | h | h | h
  · rw [h, show (p + 1) % 4 = 1 by omega]; simp
  · rw [h, show (p + 1) % 4 = 2 by omega]; simp [two_nsmul]
  · rw [h, show (p + 1) % 4 = 3 by omega, ← succ_nsmul]
  · rw [h, show (p + 1) % 4 = 0 by omega, ← succ_nsmul, h4, zero_nsmul]

omit h4 h2 hw hη in
lemma pos_add_w (p : ℕ) : pos η w q p + w = pos η w q (12 * (p / 12) + (p % 12 + 4) % 12) := by
  unfold pos
  have e1 : (12 * (p / 12) + (p % 12 + 4) % 12) / 12 = p / 12 := by omega
  have e3 : (12 * (p / 12) + (p % 12 + 4) % 12) % 4 = p % 4 := by omega
  have e2 : (12 * (p / 12) + (p % 12 + 4) % 12) % 12 / 4 = (p % 12 / 4 + 1) % 3 := by omega
  rw [e1, e2, e3, add_assoc, add_right_comm]
  congr 2
  rcases (show p % 12 / 4 = 0 ∨ p % 12 / 4 = 1 ∨ p % 12 / 4 = 2 by omega) with h | h | h
  · rw [h]; simp
  · rw [h]; simp [two_nsmul]
  · rw [h, ← succ_nsmul, h3]; simp

lemma sh_block (m : ℕ) : sh q (block η w q m) = orthogonalPairs m := by
  have hinj := pos_injective h4 h2 h3 hw hη
  have hc := card_block h4 h2 h3 hw hη m
  refine le_antisymm (by have := sh_le_orthogonalPairs h4 h2 (block η w q m); rwa [hc] at this) ?_
  have h1 := sh_add_defect q (block η w q m)
  rw [hc] at h1
  have hd : defect q (block η w q m) ≤ if 4 ∣ m then 0 else 1 := by
    have hsub : {x ∈ block η w q m | x + q ∉ block η w q m} ⊆
        if 4 ∣ m then ∅ else {pos η w q (m - 1)} := by
      intro x hx
      obtain ⟨hx, hx'⟩ := mem_filter.1 hx
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
      rw [pos_add_q h4] at hx'
      have h5 : ¬ 4 * (p / 4) + (p + 1) % 4 < m := fun h =>
        hx' (mem_image_of_mem _ (mem_range.2 h))
      rw [mem_range] at hp
      split_ifs with hm
      · omega
      · rw [mem_singleton]; congr 1; omega
    unfold defect
    refine (card_le_card hsub).trans ?_
    split_ifs <;> simp
  unfold orthogonalPairs
  split_ifs at hd ⊢ <;> omega

lemma ctr_block (m : ℕ) : 3 * internalEquilaterals m ≤ ctr w (block η w q m) := by
  have hinj := pos_injective h4 h2 h3 hw hη
  set I := range (12 * (m / 12)) ∪ (range 3 ×ˢ range (m % 12 - 8)).image
    (fun t => 12 * (m / 12) + (4 * t.1 + t.2)) with hI
  have hIc : #I = 3 * internalEquilaterals m := by
    rw [hI, card_union_of_disjoint, card_image_of_injOn, card_product, card_range, card_range,
      card_range]
    · unfold internalEquilaterals; ring
    · rintro ⟨a, b⟩ h ⟨a', b'⟩ h' he
      simp only [coe_product, Set.mem_prod, mem_coe, mem_range] at h h' he
      rw [Prod.mk.injEq]; omega
    · rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨t, -, rfl⟩ := mem_image.1 hx'
      rw [mem_range] at hx; omega
  have key : ∀ p ∈ I, p < m ∧ 12 * (p / 12) + (p % 12 + 4) % 12 ∈ I := by
    intro p hp
    rcases mem_union.1 hp with hp | hp
    · rw [mem_range] at hp
      exact ⟨by omega, mem_union_left _ (mem_range.2 (by omega))⟩
    · obtain ⟨⟨a, b⟩, h, rfl⟩ := mem_image.1 hp
      simp only [mem_product, mem_range] at h
      refine ⟨by dsimp only; omega, mem_union_right _ (mem_image.2 ⟨((a + 1) % 3, b), ?_, ?_⟩)⟩
      · simp only [mem_product, mem_range]; omega
      · dsimp only; omega
  rw [← hIc, ← card_image_of_injective I hinj]
  refine card_le_card fun x hx => ?_
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨p1, p2⟩ := key p hp
  obtain ⟨p3, p4⟩ := key _ p2
  obtain ⟨p5, -⟩ := key _ p4
  have mem : ∀ {p}, p < m → pos η w q p ∈ block η w q m := fun h =>
    mem_image_of_mem _ (mem_range.2 h)
  refine mem_filter.2 ⟨mem p1, ?_, ?_⟩
  · rw [pos_add_w h3]; exact mem p3
  · have : pos η w q p - w = pos η w q p + w + w := by
      rw [← sub_eq_zero, ← neg_eq_zero, ← h3]; abel
    rw [this, pos_add_w h3, pos_add_w h3]
    exact mem p5

end Extremal

end ErdosPurdyTriangleShapes
