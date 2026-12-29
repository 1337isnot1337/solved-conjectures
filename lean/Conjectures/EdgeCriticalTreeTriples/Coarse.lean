import Conjectures.EdgeCriticalTreeTriples.PairGraph

/-!
# The linear coefficient for the double broom
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

variable {V : Type*} [Fintype V] [DecidableEq V] {H : Finset (Finset V)} {M K : ℕ} {W Y : Finset V}

/-- The triples containing both members of `W`. -/
lemma card_two_in_W (hH : IsTripleSystem H) (hW : #W = 2) :
    #{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V), h = {x, w, y}} ≤
      #{v ∈ Wᶜ | insert v W ∈ H} := by
  refine (card_le_card (t := {v ∈ Wᶜ | insert v W ∈ H}.image fun v => insert v W) ?_).trans
    card_image_le
  intro h hh
  obtain ⟨hhH, x, hx, w, hw, y, -, rfl⟩ := mem_filter.1 hh
  obtain ⟨n1, n2, n3⟩ := triple_ne hH hhH
  have hWe : W = {x, w} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hw])
    (by rw [hW, card_pair n1])).symm
  have e : insert y W = {x, w, y} := by
    rw [hWe, Finset.insert_comm, Finset.pair_comm]
  exact mem_image.2 ⟨y, mem_filter.2 ⟨by simp [hWe, n2.symm, n3.symm], by rwa [e]⟩, e⟩

omit [Fintype V] in
/-- The pairs in `Y` with a fixed third vertex. -/
lemma sum_pairs_le (hH : IsTripleSystem H) (w : V) :
    ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} ≤ #Y * (#Y - 1) := by
  refine sum_le_card_nsmul _ _ _ fun y hy => ?_
  rw [← card_erase_of_mem hy]
  refine card_le_card fun y' hy' => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hy'
  exact mem_erase.2 ⟨(triple_ne hH h2).1.symm, h1⟩

/-- A triple off `W` with a good vertex has no other vertex with a heavy partner in `W`. -/
theorem off_heavy (hfree : ExpansionFree doubleBroom H) (hY : Dominated H M W Y 32)
    (hW2 : #W = 2) (hM : 40 ≤ M) {x z y : V} (h : {x, z, y} ∈ H) (hy : y ∈ Y) (hx : x ∉ W)
    (hz : z ∉ W) : hW H M W x = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 ?_)
  intro w hw hv
  obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < #W) w
  have hc : #({w', z, y} : Finset V) < #{c | {x, w, c} ∈ H} :=
    lt_of_le_of_lt card_le_three (lt_of_lt_of_le (by omega) hv)
  obtain ⟨c, hc, hc'⟩ := exists_mem_notMem_of_card_lt_card hc
  have hc := (mem_filter.1 hc).2
  simp only [mem_insert, mem_singleton, not_or] at hc'
  have hcw : c ≠ w := (triple_ne hfree.1 hc).2.2.symm
  have hWe : W = {w, w'} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hw, hw'])
    (by rw [hW2, card_pair hne.symm])).symm
  exact no_path hfree hY hw hw' hne.symm (x := x) (c := c) (y := y) (x' := z)
    (by rwa [Finset.insert_comm]) (by rwa [Finset.pair_comm]) hy hx
    (by simp [hWe, hcw, hc'.1]) hz hc'.2.1 hc'.2.2

omit [Fintype V] in
/-- Triples with one vertex in `Y` and two outside, counted over the rich pairs. -/
lemma off_sum_le (B Z : Finset V) (hB : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∈ B → z ∈ B →
      x ∈ Z ∧ z ∈ Z) (hH : IsTripleSystem H) (hZB : Z ⊆ B) :
    ∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} ≤
      ∑ y ∈ Y, ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z + #B * #B * K := by
  have h1 : ∀ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} ≤
      ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z +
        ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H ∧ ¬ (rich H K Y Z).Adj x z} := by
    intro y hy
    have h2 : ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z =
        ∑ x ∈ B, #{z ∈ Z | (richAt H K Y Z y).Adj x z} := by
      refine sum_subset hZB fun x _ hx => ?_
      exact nbIn_eq_zero fun z _ h => hx h.1.2.1.1
    rw [h2, ← sum_add_distrib]
    refine sum_le_sum fun x hx => (card_le_card fun z hz => ?_).trans (card_union_le _ _)
    obtain ⟨hz, h⟩ := mem_filter.1 hz
    by_cases hr : (rich H K Y Z).Adj x z
    · exact mem_union_left _ (mem_filter.2 ⟨(hB x z y h hy hx hz).2, hr, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hz, h, hr⟩)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib]
  refine Nat.add_le_add_left ?_ _
  rw [sum_comm]
  calc ∑ x ∈ B, ∑ y ∈ Y, #{z ∈ B | {x, z, y} ∈ H ∧ ¬ (rich H K Y Z).Adj x z}
      = ∑ x ∈ B, ∑ z ∈ B, #{y ∈ Y | {x, z, y} ∈ H ∧ ¬ (rich H K Y Z).Adj x z} :=
        sum_congr rfl fun x _ =>
          sum_card_filter_comm Y B fun z y => {x, z, y} ∈ H ∧ ¬ (rich H K Y Z).Adj x z
    _ ≤ ∑ x ∈ B, ∑ z ∈ B, K := by
        refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
        by_contra! hcon
        obtain ⟨y, hy⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hcon)
        obtain ⟨hy, h, hr⟩ := mem_filter.1 hy
        refine hr ⟨(triple_ne hH h).1, hB x z y h hy hx hz, hcon.le.trans (card_le_card ?_)⟩
        intro y' hy'
        rw [mem_filter] at hy' ⊢; exact ⟨hy'.1, hy'.2.1⟩
    _ = _ := by simp [mul_assoc]

/-- The numerical content of the count for large `n`. -/
lemma coarse_arith {n m b z β M K SD I h : ℝ} (hn : n = m + 2 + b) (hb : b = z + β)
    (h0 : n ^ 2 - 41 ≤ h)
    (h1 : 2 * h ≤ 2 * (n - 2) + 2 * (m * (m - 1)) + 2 * (z * (2 * M) + β * (m + 99 / 100 * n)) +
      2 * (2 * b * b) + (SD + b * b * K) + 2 * I) :
    (8 + 4 * z + β / 50) * m ≤ SD + (82 + 2 * b + 4 * M * z + 2 * β * (2 + b) + 4 * b * b +
      b * b * K + 2 * I - 2 * (2 + b) ^ 2 - β * (2 + b) / 50) := by
  subst hn; subst hb
  nlinarith

set_option maxHeartbeats 1000000 in
/-- **The coefficient step.** For large `n`, a system of at least `n² - 41` triples has exactly
eight or nine vertices outside `W ∪ Y`, and the rich pairs have the largest possible number. -/
theorem coarse (hK : 40 ≤ K) (hM : Big (Fin 14) M) :
    ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ H : Finset (Finset V), ExpansionFree doubleBroom H → Fintype.card V ^ 2 ≤ #H + 41 →
      ∃ W Y : Finset V, #W = 2 ∧ Dominated H M W Y 32 ∧
        (#(W ∪ Y)ᶜ = 8 ∨ #(W ∪ Y)ᶜ = 9) ∧
        ∑ x ∈ (W ∪ Y)ᶜ, nbIn (rich H K Y (W ∪ Y)ᶜ) x (W ∪ Y)ᶜ = 4 * #(W ∪ Y)ᶜ + 8 := by
  obtain ⟨b₀, n₀, hcore⟩ := triple_core.{u} (t := 2) doubleBroom_isTree (by norm_num)
    vertexCoverNum_doubleBroom crosscutNum_doubleBroom isCriticalEdge_doubleBroom hM 1
  have hM40 : 40 ≤ M := by
    have := hM; simp [Big] at this; omega
  let C : ℕ := 82 + 2 * b₀ + 4 * M * b₀ + 2 * b₀ * (2 + b₀) + 4 * b₀ * b₀ + b₀ * b₀ * K + 2 * 2 ^ b₀
  refine ⟨n₀ + 41 + 50 * C + b₀ + 3, fun V _ _ hn H hfree hlow => ?_⟩
  have hlow' : (Fintype.card V : ℝ) ^ 2 ≤ #H + 41 := by exact_mod_cast hlow
  have hn41 : (41 : ℝ) ≤ Fintype.card V := by exact_mod_cast (by omega : 41 ≤ Fintype.card V)
  obtain ⟨W, Y, hW2, hY, hb, -, hdefc⟩ := hcore V (by omega) H hfree (by push_cast; linarith)
  replace hY : Dominated H M W Y 32 := by simpa using hY
  refine ⟨W, Y, hW2, hY, ?_⟩
  set B := (W ∪ Y)ᶜ with hB
  let Z := {x ∈ B | hW H M W x = 0}
  have hBm : ∀ x, x ∈ B ↔ x ∉ W ∧ x ∉ Y := by intro x; simp [hB]
  have hcard : #Y + 2 + #B = Fintype.card V := by
    have h1 := card_compl_add_card (W ∪ Y)
    rw [card_union_of_disjoint (disjoint_right.2 hY.notMem), hW2] at h1
    rw [hB]; omega
  have hoff : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → x ∈ Z ∧ z ∈ Z := by
    have h1 : ∀ x z y, {x, z, y} ∈ H → y ∈ Y → x ∉ W → z ∉ W → x ∈ Z := by
      intro x z y h hy hx hz
      have h0 := off_heavy hfree hY hW2 hM40 h hy hx hz
      refine mem_filter.2 ⟨(hBm x).2 ⟨hx, fun hxY => ?_⟩, h0⟩
      have h2 := card_eq_zero.1 h0
      rw [filter_true_of_mem fun w hw => hY.heavy x hxY w hw] at h2
      simp [h2] at hW2
    exact fun x z y h hy hx hz => ⟨h1 x z y h hy hx hz,
      h1 z x y (by rwa [Finset.insert_comm]) hy hz hx⟩
  have hZB : Z ⊆ B := filter_subset _ _
  have hZ : ∀ z ∈ Z, z ∉ W ∧ z ∉ Y := fun z hz => (hBm z).1 (hZB hz)
  have hp : ∀ v, v ∈ W ∨ v ∈ Y ∨ v ∈ B := by intro v; rw [hBm]; tauto
  have h1 := card_le_classes' hfree.1 W Y B hp fun x z y h hy hx hz =>
    ⟨hZB (hoff x z y h hy hx hz).1, hZB (hoff x z y h hy hx hz).2⟩
  have k1 : #{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V), h = {x, w, y}} + 2 ≤
      Fintype.card V := by
    have h2 := card_two_in_W hfree.1 hW2
    have h3 : #{v ∈ Wᶜ | insert v W ∈ H} ≤ #Wᶜ := card_le_card (filter_subset _ _)
    rw [card_compl, hW2] at h3; omega
  have k2 : ∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} ≤ 2 * (#Y * (#Y - 1)) := by
    rw [← hW2, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ _ fun w _ => sum_pairs_le hfree.1 w
  have k5 := off_sum_le (K := K) B Z (fun x z y h hy hx hz =>
    hoff x z y h hy ((hBm x).1 hx).1 ((hBm z).1 hz).1) hfree.1 hZB
  have k6 : #{h ∈ H | h ⊆ B} ≤ 2 ^ b₀ := by
    refine (card_le_card (t := B.powerset) fun h hh => mem_powerset.2 (mem_filter.1 hh).2).trans ?_
    rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) hb
  have hzβ : #Z + #{x ∈ B | ¬ hW H M W x = 0} = #B := card_filter_add_card_filter_not _
  set β := #{x ∈ B | ¬ hW H M W x = 0}
  have k3 : ((∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) : ℝ) ≤
      #Z * (2 * M) + β * (#Y + 99 / 100 * Fintype.card V) := by
    rw [← sum_filter_add_sum_filter_not B fun x => hW H M W x = 0, Nat.cast_add]
    refine add_le_add ?_ ?_
    · rw [Nat.cast_sum, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have := (sum_mixed_le (H := H) M W Y x).2
      rw [(mem_filter.1 hx).2, hW2] at this
      have : ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} ≤ 2 * M := by omega
      exact_mod_cast this
    · rw [Nat.cast_sum, ← nsmul_eq_mul]
      refine sum_le_card_nsmul _ _ _ fun x hx => ?_
      have h2 := (sum_mixed_le (H := H) M W Y x).1
      have h3 := hdefc x (mem_filter.1 hx).1
      have h4 : #{y ∈ Y | (x, y) ∈ full H W} ≤ ldeg H W x :=
        card_le_card (filter_subset_filter _ (subset_univ _))
      have h5 : #{y ∈ Y | (x, y) ∈ oShadow H} ≤ #Y := card_le_card (filter_subset _ _)
      rw [hW2] at h2
      have h6 : ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} ≤ #Y + ldeg H W x := by omega
      have h6' : ((∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) : ℝ) ≤ #Y + ldeg H W x := by
        exact_mod_cast h6
      linarith
  have hYpos : 1 ≤ #Y := le_trans (by norm_num) hY.card
  have hdeg := fun y (hy : y ∈ Y) => richAt_degree_sum hfree hY hW2 hK hZ hy
  set SD := ∑ y ∈ Y, ∑ x ∈ Z, nbIn (richAt H K Y Z y) x Z
  -- everything together
  have key : ((8 + 4 * #Z + β / 50 : ℝ)) * #Y ≤ SD + C := by
    have h2 := coarse_arith (n := Fintype.card V) (m := #Y) (b := #B) (z := #Z) (β := β) (M := M)
      (K := K) (SD := SD) (I := #{h ∈ H | h ⊆ B}) (h := #H) (by exact_mod_cast hcard.symm)
      (by exact_mod_cast hzβ.symm) (by linarith) (by
        have a1 : (2 * #H : ℝ) ≤ 2 * #{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V),
            h = {x, w, y}} + (∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) +
            2 * (∑ x ∈ B, ∑ w ∈ W, #{y ∈ Y | {x, w, y} ∈ H} : ℕ) + 2 * (2 * #B * #B) +
            (∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} : ℕ) + 2 * #{h ∈ H | h ⊆ B} := by
          rw [hW2] at h1; exact_mod_cast h1
        have a2 : (#{h ∈ H | ∃ x ∈ W, ∃ w ∈ W, ∃ y ∈ (univ : Finset V),
            h = {x, w, y}} + 2 : ℝ) ≤ Fintype.card V := by exact_mod_cast k1
        have a3 : ((∑ w ∈ W, ∑ y ∈ Y, #{y' ∈ Y | {y, y', w} ∈ H} : ℕ) : ℝ) ≤
            2 * (#Y * (#Y - 1)) := by
          have e : ((#Y - 1 : ℕ) : ℝ) = #Y - 1 := by push_cast [hYpos]; ring
          rw [← e]; exact_mod_cast k2
        have a4 : ((∑ y ∈ Y, ∑ x ∈ B, #{z ∈ B | {x, z, y} ∈ H} : ℕ) : ℝ) ≤
            SD + #B * #B * K := by exact_mod_cast k5
        linarith)
    have b1 : (#B : ℝ) ≤ b₀ := by exact_mod_cast hb
    have b2 : (#Z : ℝ) ≤ b₀ := by exact_mod_cast (card_le_card hZB).trans hb
    have b3 : (β : ℝ) ≤ b₀ := by exact_mod_cast (by omega : β ≤ b₀)
    have b4 : (#{h ∈ H | h ⊆ B} : ℝ) ≤ 2 ^ b₀ := by exact_mod_cast k6
    have c1 : 4 * (M : ℝ) * #Z ≤ 4 * M * b₀ := by gcongr
    have c2 : 2 * (β : ℝ) * (2 + #B) ≤ 2 * b₀ * (2 + b₀) := by gcongr
    have c3 : 4 * (#B : ℝ) * #B ≤ 4 * b₀ * b₀ := by gcongr
    have c4 : (#B : ℝ) * #B * K ≤ b₀ * b₀ * K := by gcongr
    have c5 : 0 ≤ 2 * (2 + (#B : ℝ)) ^ 2 := by positivity
    have c6 : 0 ≤ (β : ℝ) * (2 + #B) / 50 := by positivity
    simp only [C]; push_cast
    linarith
  have hYC : 50 * (C : ℝ) < #Y := by exact_mod_cast (by omega : 50 * C < #Y)
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hY0 : (0 : ℝ) < #Y := by linarith
  have hZ89 : #Z = 8 ∨ #Z = 9 := by
    by_contra! hcon
    have h2 : SD ≤ #Y * (4 * #Z + 7) :=
      sum_le_card_nsmul _ _ _ fun y hy => (hdeg y hy).2 hcon.1 hcon.2
    have h2' : (SD : ℝ) ≤ #Y * (4 * #Z + 7) := by exact_mod_cast h2
    have : (0 : ℝ) ≤ β / 50 * #Y := by positivity
    linarith
  have hβ : β = 0 := by
    by_contra hne
    have h2 : SD ≤ #Y * (4 * #Z + 8) := sum_le_card_nsmul _ _ _ fun y hy => (hdeg y hy).1
    have h2' : (SD : ℝ) ≤ #Y * (4 * #Z + 8) := by exact_mod_cast h2
    have h3 : (1 : ℝ) ≤ β := by exact_mod_cast Nat.pos_of_ne_zero hne
    have : (1 / 50 : ℝ) * #Y ≤ β / 50 * #Y := by gcongr
    linarith
  have hZeq : Z = B := eq_of_subset_of_card_le hZB (by omega)
  rw [hZeq] at hZ89 key hZ
  refine ⟨hZ89, ?_⟩
  have hrd : ∀ x ∈ B, nbIn (rich H K Y B) x B ≤ 5 := fun x _ => rich_degree hfree hY hW2 hK hZ x
  have hup : ∑ x ∈ B, nbIn (rich H K Y B) x B ≤ #B * 5 := sum_le_card_nsmul _ _ _ hrd
  obtain ⟨r, hr⟩ := even_degree_sum (G := rich H K Y B) B
  refine le_antisymm (by omega) ?_
  by_contra! hcon
  have h2 : SD ≤ #Y * (4 * #B + 7) := by
    refine sum_le_card_nsmul _ _ _ fun y _ => le_trans ?_ (Nat.le_of_lt_succ hcon)
    rw [hZeq]
    exact sum_le_sum fun x _ => nbIn_mono (G' := rich H K Y B) (fun _ _ h => And.left h) x B
  have h2' : (SD : ℝ) ≤ #Y * (4 * #B + 7) := by exact_mod_cast h2
  have : (0 : ℝ) ≤ β / 50 * #Y := by positivity
  linarith

end EdgeCriticalTreeTriples
