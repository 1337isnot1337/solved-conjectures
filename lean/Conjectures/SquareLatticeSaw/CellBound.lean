import Conjectures.SquareLatticeSaw.Cell

/-!
# Section 2, conclusion: the cell bound `w^d z_w^{-2}`

More generally, the walks inside the cell whose vertices lie in a finite set `R ∋ p` weigh at
most `|R| z_w^{-2}`. Walks of fewer than `t` edges stay in the box of side `2t+1` about `p`,
which gives the short-walk bound `(2t+1)^d z_w^{-2}`.
-/

namespace SquareLatticeSaw

open Finset

variable {d : ℕ}

/-- `x` lies in the cell `a + Q_w` and on one of its faces. -/
def OnFace (a : Pt d) (w : ℕ) (x : Pt d) : Prop :=
  x ∈ box a w ∧ ∃ i, x i = a i ∨ x i = a i + w - 1

theorem box_subset_box_two {a : Pt d} {w : ℕ} : box a w ⊆ box a (2 * w) := by
  intro x hx
  refine mem_box.mpr fun i => ?_
  have := (mem_box.mp hx) i
  push_cast; constructor <;> omega

theorem sum_products_le {R : Finset (Pt d)} {f g : Pt d → ℝ} {Z : ℝ}
    (hf : ∀ r ∈ R, 0 ≤ f r ∧ f r ≤ Z) (hg : ∀ r ∈ R, 0 ≤ g r ∧ g r ≤ Z) :
    ∑ r ∈ R, f r * g r ≤ R.card * Z ^ 2 := by
  calc ∑ r ∈ R, f r * g r ≤ ∑ _r ∈ R, Z ^ 2 := by
        refine sum_le_sum fun r hr => ?_
        rw [sq]
        exact mul_le_mul (hf r hr).2 (hg r hr).2 (hg r hr).1 ((hf r hr).1.trans (hf r hr).2)
    _ = R.card * Z ^ 2 := by simp

/-- Walks of a family all of whose vertices lie in `R`. -/
noncomputable def inside (R : Finset (Pt d)) (F : Finset (List (Pt d))) : Finset (List (Pt d)) := by
  classical
  exact F.filter fun γ => ∀ v ∈ γ, v ∈ R

theorem mem_inside {R : Finset (Pt d)} {F : Finset (List (Pt d))} {γ : List (Pt d)} :
    γ ∈ inside R F ↔ γ ∈ F ∧ ∀ v ∈ γ, v ∈ R := by
  classical
  simp [inside]

/-- The core case: entry on the face `x_j = a_j`, walks confined to a set `R ∋ p`. -/
theorem cell_core {a : Pt d} {w : ℕ} {j : Fin d} {p q : Pt d}
    (hp : p ∈ box a w) (hq : q ∈ box a w) (hpj : p j = a j)
    (hqf : q j = a j + w - 1 ∨ q j = a j ∨ ∃ k, k ≠ j ∧ q k = a k)
    (R : Finset (Pt d)) (hpR : p ∈ R) :
    W (zw d w) (inside R (pq (box a w) p q)) ≤ R.card * bw d w ^ 2 := by
  classical
  set z := zw d w
  have hz := zw_pos d w
  have hZ := one_le_bw d w
  have hR1 : (1 : ℝ) ≤ R.card := by exact_mod_cast card_pos.mpr ⟨p, hpR⟩
  rcases hqf with hqj | hqj | ⟨k, hkj, hqk⟩
  · -- opposite face: a weak bridge
    have hsub : inside R (pq (box a w) p q) ⊆
        (pq (box a w) p q).filter fun γ => ∀ x ∈ γ, p j ≤ x j ∧ x j ≤ q j := by
      intro γ hγ
      have hγ' := (mem_inside.mp hγ).1
      refine mem_filter.mpr ⟨hγ', fun x hx => ?_⟩
      have := (mem_box.mp ((mem_pq.mp hγ').1.2 x hx)) j
      constructor <;> omega
    calc W z (inside R (pq (box a w) p q)) ≤ _ := W_mono hz.le hsub
      _ ≤ bw d w := gb_up box_subset_box_two p q j
      _ ≤ 1 * bw d w ^ 2 := by nlinarith
      _ ≤ R.card * bw d w ^ 2 := by gcongr
  · -- same face: split at a vertex of maximal `j`-coordinate
    have h := split_bound hz.le (inside R (pq (box a w) p q)) R
      (fun r => (pq (box a w) p r).filter fun γ => ∀ x ∈ γ, p j ≤ x j ∧ x j ≤ r j)
      (fun r => (pq (box a w) r q).filter fun γ => ∀ x ∈ γ, q j ≤ x j ∧ x j ≤ r j) ?_
    · refine h.trans ?_
      apply sum_products_le
      · exact fun r _ => ⟨W_nonneg hz.le _, gb_up box_subset_box_two p r j⟩
      · exact fun r _ => ⟨W_nonneg hz.le _, gb_down box_subset_box_two r q j⟩
    intro γ hγ
    obtain ⟨hγ', hR⟩ := mem_inside.mp hγ
    obtain ⟨⟨hs, hb⟩, hl⟩ := mem_pq.mp hγ'
    obtain ⟨i, hi, hmax⟩ := exists_max_index hs j
    refine ⟨γ[i], hR _ (List.getElem_mem hi), i, hi, ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨hs.take _ (by omega),
        fun x hx => hb x (List.mem_of_mem_take hx)⟩, getLast?_take_succ hi⟩, fun x hx => ?_⟩
      have hx' := List.mem_of_mem_take hx
      have := (mem_box.mp (hb x hx')) j
      exact ⟨by omega, hmax x hx'⟩
    · refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨hs.drop i hi,
        fun x hx => hb x (List.mem_of_mem_drop hx)⟩, (getLast?_drop_of_lt hi).trans hl⟩,
        fun x hx => ?_⟩
      have hx' := List.mem_of_mem_drop hx
      have := (mem_box.mp (hb x hx')) j
      exact ⟨by omega, hmax x hx'⟩
  · -- perpendicular faces: pairing, possibly after one split
    have h := split_bound hz.le (inside R (pq (box a w) p q)) R
      (fun r => (pq (box a w) p r).filter fun γ => ∀ x ∈ γ, p j ≤ x j ∧ x j ≤ r j)
      (fun r => pairFamily a w j k r q) ?_
    · refine h.trans ?_
      apply sum_products_le
      · exact fun r _ => ⟨W_nonneg hz.le _, gb_up box_subset_box_two p r j⟩
      · intro r hr
        refine ⟨W_nonneg hz.le _, ?_⟩
        by_cases hrb : r ∈ box a w
        · exact pairFamily_le hkj.symm hrb hq
        · have : pairFamily a w j k r q = ∅ := by
            apply eq_empty_of_forall_notMem
            intro γ hγ
            obtain ⟨⟨hs, hb⟩, -⟩ := mem_pq.mp (mem_filter.mp hγ).1
            exact hrb (hb r hs.mem)
          rw [this, W, sum_empty]; exact (bw_pos d w).le
    intro γ hγ
    obtain ⟨hγ', hR⟩ := mem_inside.mp hγ
    obtain ⟨⟨hs, hb⟩, hl⟩ := mem_pq.mp hγ'
    obtain ⟨i, hi, hmax⟩ := exists_max_index hs j
    have hqmem : q ∈ γ := List.mem_of_getLast? hl
    have hqM : q j ≤ γ[i] j := hmax q hqmem
    have hpq : p j ≤ q j := by have := (mem_box.mp hq) j; omega
    by_cases hM : γ[i] j ≤ 2 * q j - a j
    · obtain ⟨t, rfl⟩ := hs.eq_cons
      refine ⟨p, hpR, 0, by simp, ?_, ?_⟩
      · simp only [zero_add, List.take_succ_cons, List.take_zero]
        refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨isSAW_singleton p, by simpa using hp⟩, rfl⟩, ?_⟩
        simp
      · simp only [List.drop_zero]
        refine mem_filter.mpr ⟨hγ', fun x hx => ?_⟩
        have hb' := (mem_box.mp (hb x hx))
        have habs : |p j - q j| = q j - p j := by rw [abs_of_nonpos (by omega)]; ring
        rw [habs]
        have := hmax x hx
        refine ⟨by have := hb' k; omega, by have := hb' j; omega, by omega⟩
    · push Not at hM
      refine ⟨γ[i], hR _ (List.getElem_mem hi), i, hi, ?_, ?_⟩
      · refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨hs.take _ (by omega),
          fun x hx => hb x (List.mem_of_mem_take hx)⟩, getLast?_take_succ hi⟩, fun x hx => ?_⟩
        have hx' := List.mem_of_mem_take hx
        have := (mem_box.mp (hb x hx')) j
        exact ⟨by omega, hmax x hx'⟩
      · refine mem_filter.mpr ⟨mem_pq.mpr ⟨⟨hs.drop i hi,
          fun x hx => hb x (List.mem_of_mem_drop hx)⟩, (getLast?_drop_of_lt hi).trans hl⟩,
          fun x hx => ?_⟩
        have hx' := List.mem_of_mem_drop hx
        have hb' := mem_box.mp (hb x hx')
        have habs : |γ[i] j - q j| = γ[i] j - q j := abs_of_nonneg (by omega)
        rw [habs]
        have := hmax x hx'
        refine ⟨by have := hb' k; omega, by have := hb' j; omega, by omega⟩

/-- The reflection of a cell onto itself in the coordinate `i`. -/
def cellReflect (a : Pt d) (w : ℕ) (i : Fin d) : LatticeMap d d := reflect i (2 * a i + w - 1)

theorem cellReflect_mem {a : Pt d} {w : ℕ} {i : Fin d} {x : Pt d} (hx : x ∈ box a w) :
    (cellReflect a w i).toFun x ∈ box a w := by
  refine mem_box.mpr fun l => ?_
  have := (mem_box.mp hx) l
  by_cases hl : l = i
  · subst hl; simp [cellReflect]; omega
  · simp [cellReflect, hl]; exact this

theorem W_pq_reflect {a : Pt d} {w : ℕ} (i : Fin d) (p q : Pt d) {z : ℝ} (hz : 0 ≤ z)
    (R : Finset (Pt d)) :
    W z (inside R (pq (box a w) p q)) ≤
      W z (inside (R.image (cellReflect a w i).toFun)
        (pq (box a w) ((cellReflect a w i).toFun p) ((cellReflect a w i).toFun q))) := by
  classical
  unfold W
  refine sum_le_sum_of_injOn' (fun γ => γ.map (cellReflect a w i).toFun) _ _
    (fun _ _ _ _ h => List.map_injective_iff.mpr (cellReflect a w i).inj h) ?_
    (fun γ _ => by simp [wt, len_map]) (fun γ _ => wt_nonneg hz γ)
  intro γ hγ
  obtain ⟨hγ', hR⟩ := mem_inside.mp hγ
  obtain ⟨⟨hs, hb⟩, hl⟩ := mem_pq.mp hγ'
  refine mem_inside.mpr ⟨mem_pq.mpr ⟨⟨hs.map _, fun x hx => ?_⟩,
    by rw [List.getLast?_map, hl]; rfl⟩, fun x hx => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact cellReflect_mem (hb y hy)
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact mem_image_of_mem _ (hR y hy)

theorem card_image_cellReflect (a : Pt d) (w : ℕ) (i : Fin d) (R : Finset (Pt d)) :
    (R.image (cellReflect a w i).toFun).card = R.card := by
  classical
  exact card_image_of_injective _ (cellReflect a w i).inj

/-- Entry on the face `x_j = a_j`, exit on any face. -/
theorem cell_min_face {a : Pt d} {w : ℕ} {j : Fin d} {p q : Pt d}
    (hp : p ∈ box a w) (hpj : p j = a j) (hq : OnFace a w q) (R : Finset (Pt d))
    (hpR : p ∈ R) :
    W (zw d w) (inside R (pq (box a w) p q)) ≤ R.card * bw d w ^ 2 := by
  classical
  obtain ⟨hqb, k, hk⟩ := hq
  by_cases hkj : k = j
  · subst hkj
    rcases hk with hk | hk
    · exact cell_core hp hqb hpj (Or.inr (Or.inl hk)) R hpR
    · exact cell_core hp hqb hpj (Or.inl hk) R hpR
  · rcases hk with hk | hk
    · exact cell_core hp hqb hpj (Or.inr (Or.inr ⟨k, hkj, hk⟩)) R hpR
    · refine (W_pq_reflect k p q (zw_pos d w).le R).trans ?_
      rw [← card_image_cellReflect a w k R]
      refine cell_core (cellReflect_mem hp) (cellReflect_mem hqb) ?_
        (Or.inr (Or.inr ⟨k, hkj, ?_⟩)) _ (mem_image_of_mem _ hpR)
      · simp [cellReflect, Ne.symm hkj, hpj]
      · simp [cellReflect]; omega

/-- **Section 2.** For an entry vertex `p` and an exit vertex `q` on faces of the cell
`a + Q_w`, and any finite set `R ∋ p`, the walks inside the cell from `p` to `q` with all
vertices in `R` have weight at most `|R| z_w^{-2}`. -/
theorem cell_bound_in {a : Pt d} {w : ℕ} {p q : Pt d}
    (hp : OnFace a w p) (hq : OnFace a w q) (R : Finset (Pt d)) (hpR : p ∈ R) :
    W (zw d w) (inside R (pq (box a w) p q)) ≤ R.card * bw d w ^ 2 := by
  classical
  obtain ⟨hpb, j, hj⟩ := hp
  rcases hj with hj | hj
  · exact cell_min_face hpb hj hq R hpR
  · refine (W_pq_reflect j p q (zw_pos d w).le R).trans ?_
    rw [← card_image_cellReflect a w j R]
    refine cell_min_face (j := j) (cellReflect_mem hpb) (by simp [cellReflect]; omega) ?_
      _ (mem_image_of_mem _ hpR)
    obtain ⟨hqb, k, hk⟩ := hq
    refine ⟨cellReflect_mem hqb, k, ?_⟩
    by_cases hkj : k = j
    · subst hkj; simp [cellReflect]; omega
    · simp [cellReflect, reflect_apply_ne hkj]; exact hk

/-- **Section 2.** The cell bound `w^d z_w^{-2}`. -/
theorem cell_bound {a : Pt d} {w : ℕ} {p q : Pt d}
    (hp : OnFace a w p) (hq : OnFace a w q) :
    W (zw d w) (pq (box a w) p q) ≤ (w : ℝ) ^ d * bw d w ^ 2 := by
  classical
  have e : inside (box a w) (pq (box a w) p q) = pq (box a w) p q := by
    unfold inside
    exact filter_true_of_mem fun γ hγ => (mem_pq.mp hγ).1.2
  have h := cell_bound_in hp hq (box a w) hp.1
  rw [e, card_box] at h
  simpa using h

theorem abs_sub_le_len : ∀ (γ : List (Pt d)) (p : Pt d), γ.head? = some p → γ.IsChain Adj →
    ∀ v ∈ γ, ∀ l, |v l - p l| ≤ len γ
  | [], _, h, _, _, _, _ => by simp at h
  | [x], p, h, _, v, hv, l => by simp at h hv; subst h; subst hv; simp
  | x :: y :: t, p, h, hc, v, hv, l => by
    simp at h; subst h
    rw [List.isChain_cons_cons] at hc
    have ih := abs_sub_le_len (y :: t) y rfl hc.2
    obtain ⟨i, hi, hj⟩ := adj_iff.mp hc.1
    have hy : |y l - x l| ≤ 1 := by
      by_cases hl : l = i
      · subst hl; rcases hi with hi | hi <;> rw [hi] <;> simp
      · rw [hj l hl]; simp
    have hlen : len (x :: y :: t) = len (y :: t) + 1 := by simp [len]
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · simp
    · have := ih v (by simpa using hv) l
      rw [hlen]
      calc |v l - x l| = |(v l - y l) + (y l - x l)| := by ring_nf
        _ ≤ |v l - y l| + |y l - x l| := abs_add_le _ _
        _ ≤ _ := by push_cast; linarith

theorem mem_box_ball {p : Pt d} {γ : List (Pt d)} (hs : IsSAW p γ) {t : ℕ} (ht : len γ < t) :
    ∀ v ∈ γ, v ∈ box (p - fun _ => (t : ℤ)) (2 * t + 1) := by
  intro v hv
  refine mem_box.mpr fun l => ?_
  have h := abs_sub_le_len γ p hs.1 hs.2.1 v hv l
  rw [abs_le] at h
  simp only [Pi.sub_apply]
  push_cast
  constructor <;> omega

theorem mem_box_ball_self (p : Pt d) (t : ℕ) : p ∈ box (p - fun _ => (t : ℤ)) (2 * t + 1) := by
  refine mem_box.mpr fun l => ?_
  simp only [Pi.sub_apply]; push_cast; constructor <;> omega

/-- Short walks: the walks of fewer than `t` steps stay in the box of side `2t+1` about `p`,
so their weight is at most `(2t+1)^d z_w^{-2}`. -/
theorem cell_bound_short {a : Pt d} {w : ℕ} {p q : Pt d}
    (hp : OnFace a w p) (hq : OnFace a w q) (t : ℕ) :
    W (zw d w) ((pq (box a w) p q).filter fun γ => len γ < t) ≤
      ((2 * t + 1 : ℕ) : ℝ) ^ d * bw d w ^ 2 := by
  classical
  have hsub : (pq (box a w) p q).filter (fun γ => len γ < t) ⊆
      inside (box (p - fun _ => (t : ℤ)) (2 * t + 1)) (pq (box a w) p q) := by
    intro γ hγ
    obtain ⟨hγ', hlt⟩ := mem_filter.mp hγ
    refine mem_inside.mpr ⟨hγ', fun v hv => ?_⟩
    exact mem_box_ball (mem_pq.mp hγ').1.1 hlt v hv
  refine (W_mono (zw_pos d w).le hsub).trans ?_
  have h := cell_bound_in hp hq _ (mem_box_ball_self p t)
  rw [card_box] at h
  exact_mod_cast h

end SquareLatticeSaw
