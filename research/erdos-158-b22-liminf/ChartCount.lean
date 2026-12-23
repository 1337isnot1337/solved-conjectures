import RectangleCopies

/-! Adapted from Farzan Ahmed Hossain’s sum_good_le (#2753), keeping the
chart coordinate of both ends of the bottom edge to exclude a third start. -/
namespace Erdos158TwoRepresentations.Boxes

theorem sum_good_of_chart_bound {A : Set ℕ} {C : ℕ}
    (bound : ∀ {Z : Finset ℕ} {d e : ℕ}, 0 < d → d < e → ∀ (u : ℕ → ℕ → ℤ),
      (∀ z ∈ Z, CopyAt A d e z ∧ ∃ i, 1 ≤ i ∧ z ∈ blk A i ∧ z + d ∈ blk A i ∧
        0 ≤ u i z ∧ u i (z+d) = u i z + d ∧ u i (z+d) < e) → Z.card ≤ C)
    (G : Finset ℕ) (hG : ∀ i ∈ G, 1 ≤ i)
    (M s : ℕ → ℕ) (t : ℕ → ℤ) {S H₁ H₂ : ℕ} (hS : 0 < S) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hMs : ∀ i ∈ G, M i * s i = S) :
    ∑ i ∈ G, (good A i (M i) (t i) (s i) H₁ H₂).card ≤ 4 * C * ((H₁ - 1) * (H₂ - 1)) := by
  classical
  rw [← Finset.card_sigma]
  let f : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) → (ℕ × ℕ) × (Bool × Bool) := fun r =>
    (((r.2.1.2 - r.2.1.1).natAbs, (r.2.2.2 - r.2.2.1).natAbs / s r.1),
      (decide (r.2.1.1 ≤ r.2.1.2), decide (r.2.2.1 ≤ r.2.2.2)))
  let g : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ)) → ℕ := fun r =>
    (min r.2.1.1 r.2.1.2 + M r.1 * min r.2.2.1 r.2.2.2 - t r.1).toNat
  -- properties of one surviving rectangle
  have key : ∀ i ∈ G, ∀ x x' y y' : ℤ, ((x, x'), (y, y')) ∈ good A i (M i) (t i) (s i) H₁ H₂ →
      (x' - x).natAbs < H₁ ∧ (y' - y).natAbs / s i < H₂ ∧
      s i * ((y' - y).natAbs / s i) = (y' - y).natAbs ∧ 0 < (x' - x).natAbs ∧
      (x' - x).natAbs < S * ((y' - y).natAbs / s i) ∧
      g ⟨i, ((x, x'), (y, y'))⟩ ∈ blk A i ∧
      chart (M i) (t i) (g ⟨i, ((x, x'), (y, y'))⟩) = (min x x', min y y') ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + (x' - x).natAbs ∈ A ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + S * ((y' - y).natAbs / s i) ∈ A ∧
      g ⟨i, ((x, x'), (y, y'))⟩ + (x' - x).natAbs + S * ((y' - y).natAbs / s i) ∈ A ∧
      let z := g ⟨i, ((x, x'), (y, y'))⟩
      z + (x' - x).natAbs ∈ blk A i ∧ 0 ≤ (chart (M i) (t i) z).1 ∧
      (chart (M i) (t i) (z + (x' - x).natAbs)).1 = (chart (M i) (t i) z).1 + (x' - x).natAbs ∧
      (chart (M i) (t i) (z + (x' - x).natAbs)).1 < (S * ((y' - y).natAbs / s i) : ℕ) := by
    intro i hi x x' y y' hr
    obtain ⟨hr, ⟨hx, hy⟩, hne, hne'⟩ := Finset.mem_filter.1 hr
    simp only at hx hy hne hne'
    have hM0 : 0 < M i := Nat.pos_of_ne_zero fun h => by
      have := hMs i hi; rw [h, zero_mul] at this; omega
    have hs0 : 0 < s i := Nat.pos_of_ne_zero fun h => by
      have := hMs i hi; rw [h, mul_zero] at this; omega
    obtain ⟨v1, v2⟩ := vertical_step hs0 h₂ hy
    obtain ⟨c1, c2, c3, c4⟩ := sorted_corners hr
    obtain ⟨n1, m1, e1⟩ := mem_cells.1 c1
    obtain ⟨n2, m2, e2⟩ := mem_cells.1 c2
    obtain ⟨n3, m3, e3⟩ := mem_cells.1 c3
    obtain ⟨n4, m4, e4⟩ := mem_cells.1 c4
    have q1 := chart_eq e1
    have q2 := chart_eq e2
    have q3 := chart_eq e3
    have q4 := chart_eq e4
    have hg : g ⟨i, ((x, x'), (y, y'))⟩ = n1 := by
      simp only [g]; rw [← q1]; exact Int.toNat_natCast n1
    have hSk : S * ((y' - y).natAbs / s i) = M i * (y' - y).natAbs := by
      rw [← hMs i hi, mul_assoc, v1]
    have hdx : ((x' - x).natAbs : ℤ) = max x x' - min x x' := by omega
    have hdy : ((y' - y).natAbs : ℤ) = max y y' - min y y' := by omega
    have p2 : n1 + (x' - x).natAbs = n2 := by
      have : ((n1 + (x' - x).natAbs : ℕ) : ℤ) = n2 := by rw [Nat.cast_add, hdx, q1, q2]; ring
      exact_mod_cast this
    have p3 : n1 + M i * (y' - y).natAbs = n3 := by
      have : ((n1 + M i * (y' - y).natAbs : ℕ) : ℤ) = n3 := by
        rw [Nat.cast_add, Nat.cast_mul, hdy, q1, q3]; ring
      exact_mod_cast this
    have p4 : n1 + (x' - x).natAbs + M i * (y' - y).natAbs = n4 := by
      have : ((n1 + (x' - x).natAbs + M i * (y' - y).natAbs : ℕ) : ℤ) = n4 := by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, hdx, hdy, q1, q4]; ring
      exact_mod_cast this
    have hM' : (0 : ℤ) < M i := by exact_mod_cast hM0
    have a1 : 0 ≤ min x x' := by
      have : ((n1 : ℤ) + t i) % M i = min x x' := congrArg Prod.fst e1
      rw [← this]; exact Int.emod_nonneg _ hM'.ne'
    have a2 : max x x' < M i := by
      have : ((n2 : ℤ) + t i) % M i = max x x' := congrArg Prod.fst e2
      rw [← this]; exact Int.emod_lt_of_pos _ hM'
    have hxM : (x' - x).natAbs < M i := by omega
    have hmle : M i ≤ M i * (y' - y).natAbs := Nat.le_mul_of_pos_right _ (by omega)
    dsimp only
    rw [hg, hSk, p2, p3]
    refine ⟨dist_lt_of_div_eq h₁ hx, v2, v1, by omega, ?_, m1, e1, (mem_blk.1 m2).2,
      (mem_blk.1 m3).2, ?_, m2, ?_, ?_, ?_⟩
    · exact hxM.trans_le (Nat.le_mul_of_pos_right _ (by omega))
    · rw [← p2, p4]; exact (mem_blk.1 m4).2
    · rw [e1]; exact a1
    · rw [e2, e1]; dsimp; omega
    · rw [e2]; exact a2.trans_le (by exact_mod_cast hmle)
  have hT : (((Finset.Ico 1 H₁ ×ˢ Finset.Ico 1 H₂) ×ˢ (Finset.univ : Finset (Bool × Bool))).card)
      = (H₁ - 1) * (H₂ - 1) * 4 := by
    simp [Finset.card_product]
  refine (Finset.card_le_mul_card_image_of_maps_to (f := f)
    (t := (Finset.Ico 1 H₁ ×ˢ Finset.Ico 1 H₂) ×ˢ (Finset.univ : Finset (Bool × Bool)))
    ?_ C ?_).trans (by rw [hT]; exact le_of_eq (by ring))
  · rintro ⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩ hr
    obtain ⟨hi, hr⟩ := Finset.mem_sigma.1 hr
    have k := key i hi x x' y y' hr
    have hk : 0 < (y' - y).natAbs / s i := by
      by_contra! h
      have ht := k.2.2.2.2.1
      rw [Nat.eq_zero_of_le_zero h, mul_zero] at ht
      omega
    exact Finset.mem_product.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_Ico.2 ⟨k.2.2.2.1, k.1⟩, Finset.mem_Ico.2 ⟨hk, k.2.1⟩⟩, Finset.mem_univ _⟩
  · rintro ⟨⟨d, k⟩, ⟨u, v⟩⟩ -
    set R := (G.sigma fun i => good A i (M i) (t i) (s i) H₁ H₂).filter
      fun r => f r = ((d, k), (u, v)) with hR
    have hmem : ∀ i x x' y y', (⟨i, ((x, x'), (y, y'))⟩ : (_ : ℕ) × ((ℤ × ℤ) × (ℤ × ℤ))) ∈ R →
        i ∈ G ∧ ((x, x'), (y, y')) ∈ good A i (M i) (t i) (s i) H₁ H₂ ∧
        (x' - x).natAbs = d ∧ (y' - y).natAbs / s i = k ∧ decide (x ≤ x') = u ∧
          decide (y ≤ y') = v := by
      intro i x x' y y' hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hr
      obtain ⟨hi, h1⟩ := Finset.mem_sigma.1 h1
      simp only [f, Prod.mk.injEq] at h2
      exact ⟨hi, h1, h2.1.1, h2.1.2, h2.2.1, h2.2.2⟩
    rw [← Finset.card_image_of_injOn (f := g) (s := R)]
    · rcases R.eq_empty_or_nonempty with h0 | ⟨⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩, h0⟩
      · rw [h0]; simp
      · obtain ⟨hi, hr, hd, hk, -, -⟩ := hmem _ _ _ _ _ h0
        have K := key i hi x x' y y' hr
        rw [hd, hk] at K
        refine bound (d := d) (e := S * k) K.2.2.2.1 K.2.2.2.2.1
          (fun j z => (chart (M j) (t j) z).1) fun z hz => ?_
        obtain ⟨⟨j, ⟨a, a'⟩, ⟨c, c'⟩⟩, hzR, rfl⟩ := Finset.mem_image.1 hz
        obtain ⟨hj, hr, hd, hk, -, -⟩ := hmem _ _ _ _ _ hzR
        have K := key j hj a a' c c' hr
        rw [hd, hk] at K
        obtain ⟨_, _, _, _, _, hb, _, h₁', h₂', h₃', hrest⟩ := K
        exact ⟨⟨(mem_blk.1 hb).2, h₁', h₂', h₃'⟩, j, hG j hj, hb, hrest⟩
    · rintro ⟨i, ⟨x, x'⟩, ⟨y, y'⟩⟩ hr ⟨j, ⟨a, a'⟩, ⟨c, c'⟩⟩ hr' h
      obtain ⟨hi, hr, hd, hk, hu, hv⟩ := hmem _ _ _ _ _ (Finset.mem_coe.1 hr)
      obtain ⟨hj, hr', hd', hk', hu', hv'⟩ := hmem _ _ _ _ _ (Finset.mem_coe.1 hr')
      have K := key i hi x x' y y' hr
      have K' := key j hj a a' c c' hr'
      rw [← h] at K'
      obtain rfl := blk_index (hG i hi) (hG j hj) K.2.2.2.2.2.1 K'.2.2.2.2.2.1
      have hc := K.2.2.2.2.2.2.1.symm.trans K'.2.2.2.2.2.2.1
      obtain ⟨hc1, hc2⟩ := Prod.mk.inj hc
      have e1 : (x ≤ x') ↔ (a ≤ a') := decide_eq_decide.1 (hu.trans hu'.symm)
      have e2 : (y ≤ y') ↔ (c ≤ c') := decide_eq_decide.1 (hv.trans hv'.symm)
      have e3 : (y' - y).natAbs = (c' - c).natAbs := by
        rw [← K.2.2.1, ← K'.2.2.1, hk, hk']
      have e4 : (x' - x).natAbs = (a' - a).natAbs := hd.trans hd'.symm
      have f1 : x = a := by omega
      have f2 : x' = a' := by omega
      have f3 : y = c := by omega
      have f4 : y' = c' := by omega
      rw [f1, f2, f3, f4]

theorem sum_good_le_eight {A : Set ℕ} (hA : AtMost 3 A) (G : Finset ℕ) (hG : ∀ i ∈ G, 1 ≤ i)
    (M s : ℕ → ℕ) (t : ℕ → ℤ) {S H₁ H₂ : ℕ} (hS : 0 < S) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hMs : ∀ i ∈ G, M i * s i = S) :
    ∑ i ∈ G, (good A i (M i) (t i) (s i) H₁ H₂).card ≤ 8 * ((H₁ - 1) * (H₂ - 1)) := by
  exact sum_good_of_chart_bound (C := 2) (fun hd hde => hA.chart_bound hd hde)
    G hG M s t hS h₁ h₂ hMs

theorem sum_good_le_four {A : Set ℕ} (hA : AtMost 2 A) (G : Finset ℕ) (hG : ∀ i ∈ G, 1 ≤ i)
    (M s : ℕ → ℕ) (t : ℕ → ℤ) {S H₁ H₂ : ℕ} (hS : 0 < S) (h₁ : 0 < H₁) (h₂ : 0 < H₂)
    (hMs : ∀ i ∈ G, M i * s i = S) :
    ∑ i ∈ G, (good A i (M i) (t i) (s i) H₁ H₂).card ≤ 4 * ((H₁ - 1) * (H₂ - 1)) := by
  exact sum_good_of_chart_bound (C := 1)
    (fun hd hde _ hz => hA.unique_copy hd hde (fun z h => (hz z h).1))
    G hG M s t hS h₁ h₂ hMs

/-- The coefficient 4 on (H₁−1)(H₂−1) is best possible for B₂[2].
The block [8,16) contains a whole 2 × 2 cell square. -/
theorem four_attained :
    ∃ A : Set ℕ, AtMost 2 A ∧ (good A 4 2 0 1 2 2).card = 4 := by
  let B : Finset ℕ := {8,9,10,11}
  let A : Set ℕ := B
  have hA : AtMost 2 A := atMost_of_card_le_twice B (by decide)
  refine ⟨A, hA, le_antisymm ?_ ?_⟩
  · have h := sum_good_le_four hA {4} (by simp) (fun _ => 2) (fun _ => 1)
      (fun _ => 0) (S := 2) (H₁ := 2) (H₂ := 2) (by decide) (by decide) (by decide)
      (by simp)
    simpa using h
  · have c₀ : (0,4) ∈ cells A 4 2 0 := mem_cells.mpr
      ⟨8, mem_blk.mpr ⟨by decide, show 8 ∈ B by decide⟩, by decide⟩
    have c₁ : (1,4) ∈ cells A 4 2 0 := mem_cells.mpr
      ⟨9, mem_blk.mpr ⟨by decide, show 9 ∈ B by decide⟩, by decide⟩
    have c₂ : (0,5) ∈ cells A 4 2 0 := mem_cells.mpr
      ⟨10, mem_blk.mpr ⟨by decide, show 10 ∈ B by decide⟩, by decide⟩
    have c₃ : (1,5) ∈ cells A 4 2 0 := mem_cells.mpr
      ⟨11, mem_blk.mpr ⟨by decide, show 11 ∈ B by decide⟩, by decide⟩
    let R : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
      {((0,1),(4,5)), ((0,1),(5,4)), ((1,0),(4,5)), ((1,0),(5,4))}
    have hc : R.card = 4 := by decide
    refine hc.ge.trans (Finset.card_le_card ?_)
    intro x hx
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;>
      exact Finset.mem_filter.mpr ⟨mem_rects.mpr (by simp only [c₀,c₁,c₂,c₃,and_self]), by decide⟩

end Erdos158TwoRepresentations.Boxes
