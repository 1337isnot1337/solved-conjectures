import Conjectures.DeepIntersectingShadows.Star

/-!
# Partial edits at the last coordinate

Some pivotal traces are made present and some are dropped, while the last coordinate stays. The
families are closed under replacing the last coordinate by a smaller one, which every such edit
preserves.
-/

open Finset

namespace DeepIntersectingShadows

/-- Shifting below the last coordinate preserves closure under replacing it. -/
lemma Last.shift {m : ℕ} {T : Finset (Finset ℕ)} (hl : Last m T)
    {p q : ℕ} (hpq : p < q) (hq : q < m) : Last m (shift p q T) := by
  have key : ∀ {X : Finset ℕ}, X ∈ T → m ∈ X → ∀ x < m, x ∉ X → insert x (X.erase m) ∈ T := by
    intro X hX hm x hx h
    have := hl X hX hm x hx h
    rwa [sw_eq_insert hm h] at this
  have hm' : ∀ {X : Finset ℕ}, m ∈ X → m ∈ sw p q X := fun h =>
    (mem_sw_of_ne (by omega) (by omega)).2 h
  -- exchanging the points commutes with the replacement of the last coordinate
  have hcomm : ∀ {X : Finset ℕ} {x}, x ≠ p → x ≠ q →
      sw p q (insert x (X.erase m)) = insert x ((sw p q X).erase m) := by
    intro X x h1 h2
    ext y
    by_cases h3 : y = p
    · subst h3; simp only [left_mem_sw, mem_insert, mem_erase]
      simp [h1.symm, h2.symm, hq.ne, (hpq.trans hq).ne]
    by_cases h4 : y = q
    · subst h4; simp only [right_mem_sw, mem_insert, mem_erase]
      simp [h1.symm, h2.symm, hq.ne, (hpq.trans hq).ne]
    simp [mem_sw_of_ne h3 h4]
  have hswap : ∀ {X : Finset ℕ}, p ∈ X → q ∉ X →
      insert p ((sw p q X).erase m) = insert q (X.erase m) := by
    intro X h1 h2
    ext y
    by_cases h3 : y = p
    · subst h3; simp [h1, (hpq.trans hq).ne]
    by_cases h4 : y = q
    · subst h4; simp [right_mem_sw, h1, hq.ne]
    simp [mem_sw_of_ne h3 h4, h3, h4]
  have hswap' : ∀ {X : Finset ℕ}, p ∉ X → q ∉ X →
      sw p q (insert q (X.erase m)) = insert p (X.erase m) := by
    intro X h1 h2
    ext y
    by_cases h3 : y = p
    · subst h3; simp [left_mem_sw]
    by_cases h4 : y = q
    · subst h4; simp [right_mem_sw, h1, h2, hpq.ne, hpq.ne']
    simp [mem_sw_of_ne h3 h4, h3, h4]
  intro X hX hmX x hx hxX
  rw [sw_eq_insert hmX hxX]
  rw [mem_shift] at hX ⊢
  by_cases hp : p ∈ X
  · rw [ite_eq_left hp] at hX
    rw [ite_eq_left (by simp [hp, (hpq.trans hq).ne])]
    have hxp : x ≠ p := fun h => hxX (h ▸ hp)
    rcases hX with hX | hX
    · exact Or.inl (key hX hmX x hx hxX)
    · by_cases hqX : q ∈ X
      · rw [sw_eq_self (by simp [hp, hqX])] at hX
        exact Or.inl (key hX hmX x hx hxX)
      by_cases hxq : x = q
      · subst hxq
        left
        rw [← hswap hp hqX]
        exact key hX (hm' hmX) p (hpq.trans hq) (by rwa [left_mem_sw])
      · right
        rw [hcomm hxp hxq]
        exact key hX (hm' hmX) x hx (by rwa [mem_sw_of_ne hxp hxq])
  · rw [ite_eq_right hp] at hX
    have h1 := key hX.1 hmX x hx hxX
    by_cases hxp : x = p
    · subst hxp
      rw [ite_eq_left (mem_insert_self _ _)]
      exact Or.inl h1
    rw [ite_eq_right (by simp [hp, Ne.symm hxp])]
    refine ⟨h1, ?_⟩
    by_cases hxq : x = q
    · subst hxq
      rw [hswap' hp hxX]
      exact key hX.1 hmX p (hpq.trans hq) hp
    · rw [hcomm hxp hxq]
      exact key hX.2 (hm' hmX) x hx (by rwa [mem_sw_of_ne hxp hxq])

/-- Shifting below the last coordinate until nothing moves. The sizes with and without the last
coordinate do not change. -/
theorem exists_shifted_last {t m : ℕ} : ∀ T, Adm t (range (m + 1)) T → Last m T →
    ∃ T', Adm t (range (m + 1)) T' ∧ Shifted T' ∧
      ∀ f : Prop → ℕ → ℤ, ∑ X ∈ T', f (m ∈ X) #X = ∑ X ∈ T, f (m ∈ X) #X := by
  intro T
  induction h : pot T using Nat.strong_induction_on generalizing T with
  | _ N ih =>
  intro hT hl
  by_cases hs : ∀ X ∈ T, ∀ p q, p < q → q < m → q ∈ X → p ∉ X → sw p q X ∈ T
  · refine ⟨T, hT, fun X hX p q hpq hq hp => ?_, fun _ => rfl⟩
    have := mem_range.1 (hT.sub _ hX hq)
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.1 this) with rfl | h
    · exact hl X hX hq p hpq hp
    · exact hs X hX p q hpq h hq hp
  push Not at hs
  obtain ⟨X, hX, p, q, hpq, hqm, hq, hp, hn⟩ := hs
  obtain ⟨T', h1, h2, h3⟩ := ih _ (h ▸ pot_shift_lt hpq hX hq hp hn) _ rfl
    (hT.shift (by simp; omega) (by simp; omega)) (hl.shift hpq hqm)
  refine ⟨T', h1, h2, fun f => ?_⟩
  rw [h3, sum_shift]
  refine sum_congr rfl fun Y _ => ?_
  rw [card_mv]
  congr 1
  rw [mv]
  split_ifs
  · rw [mem_sw_of_ne (by omega) (by omega)]
  · rfl

/-- The sizes of the pivotal traces in terms of the sizes with and without the last coordinate. -/
lemma sum_piv {t m : ℕ} {T : Finset (Finset ℕ)} (hT : Adm t (range (m + 1)) T) (g : ℕ → ℤ) :
    ∑ X ∈ piv m T, g #X = ∑ X ∈ T, if m ∈ X then g (#X - 1) else -g #X := by
  rw [sum_split hT]
  have h1 : ∀ X ∈ low m T, (if m ∈ X then g (#X - 1) else -g #X) = -g #X := fun X hX => by
    rw [ite_eq_right (mem_low.1 hX).2]
  have h2 : ∀ X, m ∉ X → (if m ∈ insert m X then g (#(insert m X) - 1) else -g #(insert m X)) =
      g #X := fun X hX => by
    rw [ite_eq_left (mem_insert_self _ _), card_insert_of_notMem hX]; rfl
  rw [sum_congr rfl h1, sum_congr rfl fun X hX => h2 X (mem_low.1 hX).2,
    sum_congr (s₁ := piv m T) rfl fun X hX => h2 X (notMem_of_subset_range (mem_piv.1 hX).1),
    sum_neg_distrib]
  ring

/-- The traces in `A` are made present and those in `R` no longer suffice with the last
coordinate. -/
def part (m : ℕ) (T A R : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (T ∪ A) \ R.image (insert m)

section part

variable {t m : ℕ} {T A R : Finset (Finset ℕ)}

lemma mem_part_low {X : Finset ℕ} (hX : m ∉ X) :
    X ∈ part m T A R ↔ X ∈ T ∨ X ∈ A := by
  rw [part, mem_sdiff, mem_union, and_iff_left_iff_imp]
  intro _ h
  obtain ⟨Y, -, rfl⟩ := mem_image.1 h
  exact hX (mem_insert_self _ _)

lemma mem_part_high (hA : A ⊆ piv m T) (hR : R ⊆ piv m T) {X : Finset ℕ} (hX : m ∉ X) :
    insert m X ∈ part m T A R ↔ insert m X ∈ T ∧ X ∉ R := by
  rw [part, mem_sdiff, mem_union]
  have h1 : insert m X ∉ A := fun h =>
    notMem_of_subset_range (mem_piv.1 (hA h)).1 (mem_insert_self _ _)
  have h2 : insert m X ∈ R.image (insert m) ↔ X ∈ R := by
    rw [mem_image]
    refine ⟨fun ⟨Y, hY, h⟩ => ?_, fun h => ⟨X, h, rfl⟩⟩
    rw [← erase_insert hX, ← h, erase_insert (notMem_of_subset_range (mem_piv.1 (hR hY)).1)]
    exact hY
  rw [h2]
  simp [h1]

lemma piv_part (hA : A ⊆ piv m T) (hR : R ⊆ piv m T) :
    piv m (part m T A R) = (piv m T \ A) \ R := by
  ext X
  rw [mem_piv, mem_sdiff, mem_sdiff, mem_piv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hm := notMem_of_subset_range h1
    rw [mem_part_low hm, not_or] at h2
    rw [mem_part_high hA hR hm] at h3
    exact ⟨⟨⟨h1, h2.1, h3.1⟩, h2.2⟩, h3.2⟩
  · rintro ⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩
    have hm := notMem_of_subset_range h1
    rw [mem_part_low hm, not_or, mem_part_high hA hR hm]
    exact ⟨h1, ⟨h2, h4⟩, h3, h5⟩

lemma part_subset (hT : Adm t (range (m + 1)) T) (hA : A ⊆ piv m T) {X : Finset ℕ}
    (hX : X ∈ part m T A R) : X ⊆ range (m + 1) := by
  rcases mem_union.1 (mem_sdiff.1 hX).1 with h | h
  · exact hT.sub _ h
  · exact (mem_piv.1 (hA h)).1.trans (range_mono (by omega))

/-- Adding a further point to a trace that needs the last coordinate makes it present without. -/
lemma mem_of_ssubset (hT : Adm t (range (m + 1)) T) (hl : Last m T) {X Y : Finset ℕ}
    (hX : insert m X ∈ T) (hmX : m ∉ X) (hXY : X ⊂ Y) (hY : Y ⊆ range m) : Y ∈ T := by
  obtain ⟨p, hpY, hpX⟩ := exists_of_ssubset hXY
  have hpm : p < m := mem_range.1 (hY hpY)
  have hp' : p ∉ insert m X := by simp [hpX, hpm.ne]
  have h4 := hl _ hX (mem_insert_self _ _) p hpm hp'
  rw [sw_eq_insert (mem_insert_self _ _) hp', erase_insert hmX] at h4
  exact hT.up _ h4 _ (insert_subset hpY hXY.subset) (hY.trans (range_mono (by omega)))

lemma adm_part (hT : Adm t (range (m + 1)) T) (hl : Last m T) (hA : A ⊆ piv m T)
    (hR : R ⊆ piv m T)
    (hAR : ∀ X ∈ A, ∀ Y ∈ piv m T, Y ∉ R → t ≤ #(X ∩ Y)) (hd : Disjoint A R) :
    Adm t (range (m + 1)) (part m T A R) := by
  have hAm : ∀ {X}, X ∈ A → m ∉ X := fun hX => notMem_of_subset_range (mem_piv.1 (hA hX)).1
  have hAY : ∀ X ∈ A, ∀ Y ∈ part m T A R, t ≤ #(X ∩ Y) := by
    intro X hX Y hY
    have hX' := (mem_piv.1 (hA hX)).2.2
    by_cases hmY : m ∈ Y
    · rw [← insert_erase hmY, inter_insert_of_notMem (hAm hX)]
      have hmE : m ∉ Y.erase m := by simp
      rw [← insert_erase hmY, mem_part_high hA hR hmE] at hY
      by_cases hYT : Y.erase m ∈ T
      · have := hT.int _ hX' _ hYT
        rwa [insert_inter_of_notMem hmE] at this
      · exact hAR X hX _ (mem_piv.2 ⟨erase_subset_range (hT.sub _ (insert_erase hmY ▸ hY.1)), hYT,
          hY.1⟩) hY.2
    · rw [mem_part_low hmY] at hY
      rcases hY with hY | hY
      · have := hT.int _ hX' _ hY
        rwa [insert_inter_of_notMem hmY] at this
      · exact hAR X hX Y (hA hY) (disjoint_left.1 hd hY)
  refine ⟨fun X hX => part_subset hT hA hX, fun X hX Y hXY hY => ?_, fun X hX Y hY => ?_⟩
  · -- closure upwards
    by_cases hmY : m ∈ Y
    · have hmE : m ∉ Y.erase m := by simp
      rw [← insert_erase hmY, mem_part_high hA hR hmE, insert_erase hmY]
      by_cases hmX : m ∈ X
      · have hmE' : m ∉ X.erase m := by simp
        rw [← insert_erase hmX, mem_part_high hA hR hmE', insert_erase hmX] at hX
        refine ⟨hT.up _ hX.1 _ hXY hY, fun h => ?_⟩
        rcases eq_or_ne (X.erase m) (Y.erase m) with he | he
        · exact hX.2 (he ▸ h)
        · exact (mem_piv.1 (hR h)).2.1 (mem_of_ssubset hT hl (by rw [insert_erase hmX]; exact hX.1)
            hmE' ((erase_subset_erase _ hXY).ssubset_of_ne he) (erase_subset_range hY))
      · rw [mem_part_low hmX] at hX
        have hXE : X ⊆ Y.erase m := fun x hx => mem_erase.2 ⟨fun h => hmX (h ▸ hx), hXY hx⟩
        rcases hX with hX | hX
        · exact ⟨hT.up _ hX _ hXY hY, fun h => (mem_piv.1 (hR h)).2.1
            (hT.up _ hX _ hXE ((erase_subset _ _).trans hY))⟩
        · have hX' := (mem_piv.1 (hA hX)).2.2
          refine ⟨hT.up _ hX' _ (insert_subset hmY hXY) hY, fun h => ?_⟩
          rcases eq_or_ne X (Y.erase m) with he | he
          · exact disjoint_left.1 hd hX (he ▸ h)
          · exact (mem_piv.1 (hR h)).2.1 (mem_of_ssubset hT hl hX' hmX (hXE.ssubset_of_ne he)
              (erase_subset_range hY))
    · have hmX : m ∉ X := fun h => hmY (hXY h)
      rw [mem_part_low hmX] at hX
      rw [mem_part_low hmY]
      rcases hX with hX | hX
      · exact Or.inl (hT.up _ hX _ hXY hY)
      · rcases eq_or_ne X Y with rfl | he
        · exact Or.inr hX
        · refine Or.inl (mem_of_ssubset hT hl (mem_piv.1 (hA hX)).2.2 hmX (hXY.ssubset_of_ne he) ?_)
          rw [← erase_eq_of_notMem hmY]; exact erase_subset_range hY
  · rcases mem_union.1 (mem_sdiff.1 hX).1 with h | h
    · rcases mem_union.1 (mem_sdiff.1 hY).1 with h' | h'
      · exact hT.int _ h _ h'
      · rw [inter_comm]; exact hAY _ h' _ hX
    · exact hAY _ h _ hY

lemma last_part (hl : Last m T) (hA : A ⊆ piv m T)
    (hR : R ⊆ piv m T) : Last m (part m T A R) := by
  intro X hX hmX p hp hpX
  have hXT : X ∈ T := by
    rw [← insert_erase hmX, mem_part_high hA hR (by simp)] at hX
    rw [← insert_erase hmX]; exact hX.1
  rw [mem_part_low]
  · exact Or.inl (hl X hXT hmX p hp hpX)
  · rwa [right_mem_sw]

lemma sum_part (hA : A ⊆ piv m T) (hR : R ⊆ piv m T) (f : Finset ℕ → ℤ) :
    ∑ X ∈ part m T A R, f X = ∑ X ∈ T, f X + ∑ X ∈ A, f X - ∑ X ∈ R, f (insert m X) := by
  have h1 : R.image (insert m) ⊆ T ∪ A := fun X hX => by
    obtain ⟨Y, hY, rfl⟩ := mem_image.1 hX
    exact mem_union_left _ (mem_piv.1 (hR hY)).2.2
  have h2 : Disjoint T A := disjoint_left.2 fun X hX hX' => (mem_piv.1 (hA hX')).2.1 hX
  have h3 := sum_sdiff (f := f) h1
  rw [sum_union h2, sum_image] at h3
  · rw [part]; linarith
  · intro X hX Y hY h
    rw [← erase_insert (notMem_of_subset_range (mem_piv.1 (hR hX)).1), h,
      erase_insert (notMem_of_subset_range (mem_piv.1 (hR hY)).1)]

lemma W_part (hA : A ⊆ piv m T) (hR : R ⊆ piv m T) (a k N : ℕ) :
    W a k N (part m T A R) = W a k N T + ∑ X ∈ A, wt a k N #X - ∑ X ∈ R, wt a k N (#X + 1) := by
  rw [W, W, sum_part hA hR]
  congr 1
  refine sum_congr rfl fun X hX => ?_
  rw [card_insert_of_notMem (notMem_of_subset_range (mem_piv.1 (hR hX)).1)]

end part

/-- The score with a premium for each central pivotal trace. -/
noncomputable def pr (t a k N m : ℕ) (z : ℝ) (T : Finset (Finset ℕ)) : ℝ :=
  W a k N T + z * #(mid t m T)

lemma pr_shift {t a k N m : ℕ} (z : ℝ) {T T' : Finset (Finset ℕ)}
    (hT : Adm t (range (m + 1)) T) (hT' : Adm t (range (m + 1)) T')
    (h : ∀ f : Prop → ℕ → ℤ, ∑ X ∈ T', f (m ∈ X) #X = ∑ X ∈ T, f (m ∈ X) #X) :
    pr t a k N m z T' = pr t a k N m z T ∧ (∀ g : ℕ → ℤ, ∑ X ∈ piv m T', g #X = ∑ X ∈ piv m T, g #X) := by
  classical
  have h1 : ∀ g : ℕ → ℤ, ∑ X ∈ piv m T', g #X = ∑ X ∈ piv m T, g #X := fun g => by
    rw [sum_piv hT, sum_piv hT']
    have := h fun b s => if b then g (s - 1) else -g s
    convert this
  refine ⟨?_, h1⟩
  have h2 : (#(mid t m T') : ℤ) = #(mid t m T) := by
    rw [mid, mid, card_filter, card_filter]
    push_cast
    exact h1 fun s => if 2 * s + 1 = m + t then 1 else 0
  have h2' : (#(mid t m T') : ℝ) = #(mid t m T) := by exact_mod_cast h2
  rw [pr, pr, h2', W, W, h fun _ s => wt a k N s]

/-- A bound for shifted families extends to families closed under replacing the last coordinate. -/
lemma pr_le_of_shifted {t a k N m : ℕ} {z v : ℝ}
    (h : ∀ T, Adm t (range (m + 1)) T → Shifted T → pr t a k N m z T ≤ v) {T : Finset (Finset ℕ)}
    (hT : Adm t (range (m + 1)) T) (hl : Last m T) : pr t a k N m z T ≤ v := by
  obtain ⟨T', h1, h2, h3⟩ := exists_shifted_last T hT hl
  rw [← (pr_shift z hT h1 h3).1]
  exact h T' h1 h2

/-- There is an optimal shifted family without pivotal traces off the central layer. -/
theorem exists_good {t a k N m : ℕ} (z : ℝ) (ht : 1 ≤ t) (hN : N + m + t = 2 * a)
    {T₀ : Finset (Finset ℕ)} (h₀ : Adm t (range (m + 1)) T₀) (hs₀ : Shifted T₀) :
    ∃ T, Adm t (range (m + 1)) T ∧ Shifted T ∧ pr t a k N m z T₀ ≤ pr t a k N m z T ∧
      (∀ X ∈ piv m T, 2 * #X + 1 = m + t) ∧
      ∀ T', Adm t (range (m + 1)) T' → Last m T' → pr t a k N m z T' ≤ pr t a k N m z T := by
  classical
  obtain ⟨T, hT, hmax⟩ := exists_max_image ((range (m + 1)).powerset.powerset.filter fun T =>
    Adm t (range (m + 1)) T ∧ Last m T) (pr t a k N m z)
    ⟨T₀, mem_filter.2 ⟨mem_powerset.2 fun X hX => mem_powerset.2 (h₀.sub _ hX), h₀, hs₀.last m⟩⟩
  obtain ⟨-, hTa, hTl⟩ := mem_filter.1 hT
  have hmax' : ∀ T', Adm t (range (m + 1)) T' → Last m T' → pr t a k N m z T' ≤ pr t a k N m z T :=
    fun T' h1 h2 => hmax T' (mem_filter.2 ⟨mem_powerset.2 fun X hX =>
      mem_powerset.2 (h1.sub _ hX), h1, h2⟩)
  -- remove the other pivotal traces
  obtain ⟨c, h1, -, h2, h3⟩ := exists_edit (a := a) (k := k) (N := N) ht hTa hTl (fun _ _ => 0)
    (fun s hs d d' => by
      simp only [sub_zero]
      exact_mod_cast pair_wt hN hs d d') (fun _ => false) (by simp)
  set A := (piv m T).filter fun X => ¬ 2 * #X + 1 = m + t ∧ c X = true with hA
  set R := (piv m T).filter fun X => ¬ 2 * #X + 1 = m + t ∧ c X = false with hR
  have hAp : A ⊆ piv m T := filter_subset _ _
  have hRp : R ⊆ piv m T := filter_subset _ _
  have hd : Disjoint A R := disjoint_left.2 fun X hX hX' => by
    have h4 := (mem_filter.1 hX).2.2
    have h5 := (mem_filter.1 hX').2.2
    rw [h4] at h5; exact absurd h5 (by simp)
  have hT1 := adm_part hTa hTl hAp hRp (fun X hX Y hY hYR => by
    obtain ⟨h4, h5, h6⟩ := mem_filter.1 hX
    by_cases hc : 2 * #Y + 1 = m + t
    · by_contra hlt
      have := conflict_card hTa hTl h4 hY (not_le.1 hlt)
      omega
    · have h7 : c Y = true := by
        by_contra h7
        exact hYR (mem_filter.2 ⟨hY, hc, by simpa using h7⟩)
      exact h2.int _ (mem_union_right _ (mem_filter.2 ⟨h4, h6⟩)) _
        (mem_union_right _ (mem_filter.2 ⟨hY, h7⟩))) hd
  have hl1 := last_part hTl hAp hRp
  have hpiv1 := piv_part hAp hRp
  have hpc : ∀ X ∈ piv m (part m T A R), 2 * #X + 1 = m + t := by
    intro X hX
    rw [hpiv1, mem_sdiff, mem_sdiff] at hX
    by_contra hc
    cases h4 : c X
    · exact hX.2 (mem_filter.2 ⟨hX.1.1, hc, h4⟩)
    · exact hX.1.2 (mem_filter.2 ⟨hX.1.1, hc, h4⟩)
  have hmid : mid t m (part m T A R) = mid t m T := by
    ext X
    rw [mem_mid, mem_mid, hpiv1, mem_sdiff, mem_sdiff]
    constructor
    · rintro ⟨h4, h5⟩; exact ⟨h4.1.1, h5⟩
    · rintro ⟨h4, h5⟩
      exact ⟨⟨⟨h4, fun h => (mem_filter.1 h).2.1 h5⟩, fun h => (mem_filter.1 h).2.1 h5⟩, h5⟩
  have hge : pr t a k N m z T ≤ pr t a k N m z (part m T A R) := by
    rw [pr, pr, hmid, add_le_add_iff_right, Int.cast_le, W_part hAp hRp]
    have h4 : (0 : ℤ) ≤ ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t),
        gam a k N #X (c X) := by
      simp only [sub_zero] at h3; exact_mod_cast h3
    rw [← sum_filter_add_sum_filter_not _ (fun X => c X = true), filter_filter, filter_filter,
      sum_congr rfl (g := fun X => wt a k N #X) (fun X hX => by
        rw [(mem_filter.1 hX).2.2]; rfl)] at h4
    have h5 : ∑ X ∈ (piv m T).filter (fun X => ¬ 2 * #X + 1 = m + t ∧ ¬ c X = true),
        gam a k N #X (c X) = -∑ X ∈ R, wt a k N (#X + 1) := by
      rw [hR, ← sum_neg_distrib]
      refine sum_congr (by ext X; simp) fun X hX => ?_
      rw [(mem_filter.1 hX).2.2]; rfl
    rw [h5] at h4
    linarith
  -- shift below the last coordinate
  obtain ⟨T', h4, h5, h6⟩ := exists_shifted_last _ hT1 hl1
  obtain ⟨h7, h8⟩ := pr_shift (a := a) (k := k) (N := N) z hT1 h4 h6
  refine ⟨T', h4, h5, ((hmax' _ h₀ (hs₀.last m)).trans hge).trans_eq h7.symm, fun X hX => ?_,
    fun T'' h9 h10 => ((hmax' _ h9 h10).trans hge).trans_eq h7.symm⟩
  have h9 := h8 fun s => if 2 * s + 1 = m + t then 0 else 1
  rw [sum_congr (s₁ := piv m (part m T A R)) rfl (g := fun _ => 0) fun X hX => by
    rw [ite_eq_left (hpc X hX)], sum_const_zero] at h9
  by_contra hc
  have h10 := (sum_eq_zero_iff_of_nonneg fun X _ => by split_ifs <;> simp).1 h9 X hX
  rw [ite_eq_right hc] at h10
  exact one_ne_zero h10

end DeepIntersectingShadows
