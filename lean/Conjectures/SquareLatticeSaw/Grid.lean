import Conjectures.SquareLatticeSaw.CellBound

/-!
# Section 3: the translated grid

For an offset `o` and period `w ≥ 1` the lattice is tiled by the cells `o + w c + Q_w`.
An edge is cut when its endpoints lie in different cells; `cuts o w γ` counts the cut
edges of a walk. A cut edge joins two vertices lying on faces of their cells, and
every edge is cut for at most `w^{d-1}` of the `w^d` offsets in `Q_w`.
-/

namespace SquareLatticeSaw

open Finset

variable {d : ℕ}

/-- Cell index of `x` for the grid with offset `o` and period `w`. -/
def cellOf (o : Pt d) (w : ℕ) (x : Pt d) : Pt d := fun i => (x i - o i) / w

/-- Corner of the cell containing `x`. -/
def corner (o : Pt d) (w : ℕ) (x : Pt d) : Pt d := fun i => o i + w * ((x i - o i) / w)

/-- The cut relation. -/
def Cut (o : Pt d) (w : ℕ) (x y : Pt d) : Prop := cellOf o w x ≠ cellOf o w y

instance (o : Pt d) (w : ℕ) (x y : Pt d) : Decidable (Cut o w x y) := by
  unfold Cut; infer_instance

/-- Number of cut edges of a walk. -/
def cuts (o : Pt d) (w : ℕ) : List (Pt d) → ℕ
  | x :: y :: t => (if Cut o w x y then 1 else 0) + cuts o w (y :: t)
  | _ => 0

theorem ediv_of_decomp {w : ℤ} (hw : 0 < w) {q r : ℤ} (h0 : 0 ≤ r) (h1 : r < w) :
    (w * q + r) / w = q := by
  have := (Int.ediv_emod_unique hw (a := w * q + r) (r := r) (q := q)).mpr ⟨by ring, h0, h1⟩
  exact this.1

theorem mem_box_corner {o : Pt d} {w : ℕ} (hw : 1 ≤ w) (x : Pt d) :
    x ∈ box (corner o w x) w := by
  refine mem_box.mpr fun i => ?_
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  have h1 := Int.emod_add_mul_ediv (x i - o i) w
  have h2 := Int.emod_nonneg (x i - o i) hw'.ne'
  have h3 := Int.emod_lt_of_pos (x i - o i) hw'
  simp only [corner]
  constructor <;> linarith

theorem cellOf_eq_of_mem {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {x y : Pt d}
    (hy : y ∈ box (corner o w x) w) : cellOf o w y = cellOf o w x := by
  funext i
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  have := (mem_box.mp hy) i
  simp only [corner] at this
  simp only [cellOf]
  have e : y i - o i = w * ((x i - o i) / w) + (y i - o i - w * ((x i - o i) / w)) := by ring
  rw [e, ediv_of_decomp hw' (by linarith) (by linarith)]

theorem corner_eq_of_cellOf {o : Pt d} {w : ℕ} {x y : Pt d} (h : cellOf o w y = cellOf o w x) :
    corner o w y = corner o w x := by
  funext i
  have := congrFun h i
  simp only [cellOf] at this
  simp only [corner, this]

/-- A `+1` step that changes the cell index leaves from the top face. -/
theorem emod_of_ediv_ne_succ {w : ℤ} (hw : 0 < w) {u : ℤ} (h : (u + 1) / w ≠ u / w) :
    u % w = w - 1 := by
  have h1 := Int.emod_add_mul_ediv u w
  have h2 := Int.emod_nonneg u hw.ne'
  have h3 := Int.emod_lt_of_pos u hw
  by_contra hne
  apply h
  have e : u + 1 = w * (u / w) + (u % w + 1) := by linarith
  rw [e, ediv_of_decomp hw (by linarith) (by omega)]

/-- A `-1` step that changes the cell index leaves from the bottom face. -/
theorem emod_of_ediv_ne_pred {w : ℤ} (hw : 0 < w) {u : ℤ} (h : (u - 1) / w ≠ u / w) :
    u % w = 0 := by
  have h1 := Int.emod_add_mul_ediv u w
  have h2 := Int.emod_nonneg u hw.ne'
  have h3 := Int.emod_lt_of_pos u hw
  by_contra hne
  apply h
  have e : u - 1 = w * (u / w) + (u % w - 1) := by linarith
  rw [e, ediv_of_decomp hw (by omega) (by omega)]

theorem corner_apply_of_emod {o : Pt d} {w : ℕ} (x : Pt d) (i : Fin d) :
    x i = corner o w x i + (x i - o i) % w := by
  have h1 := Int.emod_add_mul_ediv (x i - o i) w
  simp only [corner]; linarith

/-- Both ends of a cut edge lie on faces of their cells. -/
theorem onFace_of_cut {o : Pt d} {w : ℕ} (hw : 1 ≤ w) {x y : Pt d} (hxy : Adj x y)
    (hc : Cut o w x y) :
    OnFace (corner o w x) w x ∧ OnFace (corner o w y) w y := by
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  obtain ⟨i, hi, hj⟩ := adj_iff.mp hxy
  have hci : (y i - o i) / w ≠ (x i - o i) / w := by
    intro e
    apply hc
    funext l
    by_cases hl : l = i
    · subst hl; exact e.symm
    · simp only [cellOf, hj l hl]
  refine ⟨⟨mem_box_corner hw x, i, ?_⟩, ⟨mem_box_corner hw y, i, ?_⟩⟩
  · rcases hi with hi | hi
    · have e : y i - o i = x i - o i + 1 := by omega
      rw [e] at hci
      have := emod_of_ediv_ne_succ hw' hci
      right; rw [corner_apply_of_emod (o := o) (w := w) x i, this]; ring
    · have e : y i - o i = x i - o i - 1 := by omega
      rw [e] at hci
      have := emod_of_ediv_ne_pred hw' hci
      left; rw [corner_apply_of_emod (o := o) (w := w) x i, this]; ring
  · rcases hi with hi | hi
    · have e : x i - o i = y i - o i - 1 := by omega
      rw [e] at hci
      have := emod_of_ediv_ne_pred hw' (Ne.symm hci)
      left; rw [corner_apply_of_emod (o := o) (w := w) y i, this]; ring
    · have e : x i - o i = y i - o i + 1 := by omega
      rw [e] at hci
      have := emod_of_ediv_ne_succ hw' (Ne.symm hci)
      right; rw [corner_apply_of_emod (o := o) (w := w) y i, this]; ring

/-! ## Decomposition at the first cut -/

theorem cuts_zero_cellOf {o : Pt d} {w : ℕ} : ∀ {x : Pt d} {t : List (Pt d)},
    cuts o w (x :: t) = 0 → ∀ v ∈ x :: t, cellOf o w v = cellOf o w x
  | x, [], _, v, hv => by simp at hv; rw [hv]
  | x, y :: t, h, v, hv => by
    simp only [cuts] at h
    have hxy : ¬ Cut o w x y := by intro hc; simp [hc] at h
    have h' : cuts o w (y :: t) = 0 := by simp [hxy] at h; exact h
    have ih := cuts_zero_cellOf h'
    unfold Cut at hxy; push Not at hxy
    simp only [List.mem_cons] at hv
    rcases hv with rfl | hv
    · rfl
    · rw [ih v (List.mem_cons.mpr hv), hxy]

theorem first_cut {o : Pt d} {w : ℕ} : ∀ (γ : List (Pt d)), 1 ≤ cuts o w γ →
    ∃ i, ∃ hi : i + 1 < γ.length, cuts o w (γ.take (i + 1)) = 0 ∧ Cut o w γ[i] γ[i + 1] ∧
      cuts o w (γ.drop (i + 1)) + 1 = cuts o w γ
  | [], h => by simp [cuts] at h
  | [x], h => by simp [cuts] at h
  | x :: y :: t, h => by
    by_cases hc : Cut o w x y
    · refine ⟨0, by simp, by simp [cuts], by simpa using hc, ?_⟩
      simp [cuts, hc]; ring
    · have h' : 1 ≤ cuts o w (y :: t) := by simp [cuts, hc] at h; exact h
      obtain ⟨i, hi, h1, h2, h3⟩ := first_cut (y :: t) h'
      refine ⟨i + 1, by simp at hi ⊢; omega, ?_, by simpa using h2, ?_⟩
      · rw [List.take_succ_cons]
        cases i with
        | zero => simp [cuts, hc]
        | succ i =>
          rw [List.take_succ_cons]
          simp only [cuts, hc, ite_false, zero_add]
          simpa [List.take_succ_cons] using h1
      · simp only [List.drop_succ_cons, cuts, hc, ite_false, zero_add]; exact h3

/-! ## Counting offsets -/

theorem cuts_eq_sum_zip {o : Pt d} {w : ℕ} : ∀ γ : List (Pt d),
    cuts o w γ = ((γ.zip γ.tail).map fun e => if Cut o w e.1 e.2 then 1 else 0).sum
  | [] => by simp [cuts]
  | [x] => by simp [cuts]
  | x :: y :: t => by
    rw [cuts, cuts_eq_sum_zip (y :: t)]
    simp

theorem adj_of_mem_zip : ∀ {γ : List (Pt d)}, γ.IsChain Adj → ∀ e ∈ γ.zip γ.tail, Adj e.1 e.2
  | [], _, e, he => by simp at he
  | [x], _, e, he => by simp at he
  | x :: y :: t, h, e, he => by
    rw [List.isChain_cons_cons] at h
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact h.1
    · exact adj_of_mem_zip h.2 e he

theorem card_offsets_coord (w : ℕ) (i : Fin d) (v : ℤ) :
    ((box (0 : Pt d) w).filter fun o => o i = v).card ≤ w ^ (d - 1) := by
  classical
  calc ((box (0 : Pt d) w).filter fun o => o i = v).card
      ≤ (Fintype.piFinset fun _ : {l : Fin d // l ≠ i} => Finset.Ico (0 : ℤ) w).card := by
        apply card_le_card_of_injOn (fun o l => o l.1)
        · intro o ho
          obtain ⟨hb, -⟩ := mem_filter.mp ho
          simp only [coe_filter, Set.mem_ofPred_eq] at *
          refine Fintype.mem_piFinset.mpr fun l => ?_
          have := (mem_box.mp hb) l.1
          simpa using this
        · intro o ho o' ho' h
          funext l
          by_cases hl : l = i
          · subst hl
            rw [(mem_filter.mp ho).2, (mem_filter.mp ho').2]
          · exact congrFun h ⟨l, hl⟩
    _ = w ^ (d - 1) := by
        rw [Fintype.card_piFinset]
        simp [Fintype.card_subtype_compl]

/-- The cells of a single edge: all offsets cutting it share one coordinate value. -/
theorem card_offsets_cut (w : ℕ) (hw : 1 ≤ w) {x y : Pt d} (hxy : Adj x y) :
    ((box (0 : Pt d) w).filter fun o => Cut o w x y).card ≤ w ^ (d - 1) := by
  classical
  have hw' : (0 : ℤ) < w := by exact_mod_cast hw
  obtain ⟨i, hi, hj⟩ := adj_iff.mp hxy
  -- any two cutting offsets agree in coordinate `i`
  have key : ∀ o ∈ box (0 : Pt d) w, Cut o w x y →
      (x i - o i) % w = if y i = x i + 1 then (w : ℤ) - 1 else 0 := by
    intro o _ hc
    have hci : (y i - o i) / w ≠ (x i - o i) / w := by
      intro e; apply hc; funext l
      by_cases hl : l = i
      · subst hl; exact e.symm
      · simp only [cellOf, hj l hl]
    split_ifs with hh
    · have e : y i - o i = x i - o i + 1 := by omega
      rw [e] at hci
      exact emod_of_ediv_ne_succ hw' hci
    · have e : y i - o i = x i - o i - 1 := by omega
      rw [e] at hci
      exact emod_of_ediv_ne_pred hw' hci
  by_cases hne : ((box (0 : Pt d) w).filter fun o => Cut o w x y).Nonempty
  · obtain ⟨o₀, ho₀⟩ := hne
    refine le_trans (card_le_card ?_) (card_offsets_coord w i (o₀ i))
    intro o ho
    obtain ⟨hb, hc⟩ := mem_filter.mp ho
    obtain ⟨hb₀, hc₀⟩ := mem_filter.mp ho₀
    refine mem_filter.mpr ⟨hb, ?_⟩
    have e1 := key o hb hc
    have e2 := key o₀ hb₀ hc₀
    have hdvd : (w : ℤ) ∣ o₀ i - o i := by
      have h3 : Int.ModEq w (x i - o i) (x i - o₀ i) := by
        unfold Int.ModEq; rw [e1, e2]
      have := h3.symm.dvd
      rwa [show x i - o i - (x i - o₀ i) = o₀ i - o i by ring] at this
    have hb1 := (mem_box.mp hb) i
    have hb2 := (mem_box.mp hb₀) i
    have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; simp at hb1 hb2; constructor <;> omega)
    omega
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

/-- Averaging over offsets: some offset cuts at most `n/w` edges of a walk of length `n`. -/
theorem exists_offset (w : ℕ) (hw : 1 ≤ w) (hd : 1 ≤ d) {p : Pt d} {γ : List (Pt d)}
    (hγ : IsSAW p γ) :
    ∃ o ∈ box (0 : Pt d) w, cuts o w γ * w ≤ len γ := by
  classical
  have hsum : ∑ o ∈ box (0 : Pt d) w, cuts o w γ ≤ len γ * w ^ (d - 1) := by
    simp_rw [cuts_eq_sum_zip]
    have hadj := adj_of_mem_zip hγ.2.1
    have hlen : (γ.zip γ.tail).length = len γ := by simp [len]
    rw [← hlen]
    clear hlen
    generalize γ.zip γ.tail = L at hadj ⊢
    induction L with
    | nil => simp
    | cons e L ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, List.length_cons]
      have h1 := ih (fun e' he' => hadj e' (List.mem_cons_of_mem _ he'))
      have h2 : ∑ o ∈ box (0 : Pt d) w, (if Cut o w e.1 e.2 then 1 else 0) ≤ w ^ (d - 1) := by
        rw [← card_filter]
        exact card_offsets_cut w hw (hadj e (by simp))
      rw [add_mul, one_mul, add_comm (L.length * _)]
      exact add_le_add h2 h1
  by_contra hcon
  push Not at hcon
  have h1 : ∑ o ∈ box (0 : Pt d) w, (len γ + 1) ≤ ∑ o ∈ box (0 : Pt d) w, cuts o w γ * w :=
    sum_le_sum fun o ho => hcon o ho
  rw [← sum_mul, sum_const, card_box, smul_eq_mul] at h1
  have h2 := Nat.mul_le_mul_right w hsum
  have hwd : w ^ d = w ^ (d - 1) * w := by
    rw [← pow_succ]; congr 1; omega
  rw [hwd] at h1
  nlinarith [Nat.zero_lt_of_lt hw, pow_pos (Nat.zero_lt_of_lt hw) (d - 1)]

end SquareLatticeSaw
