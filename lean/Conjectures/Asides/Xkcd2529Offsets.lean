import Conjectures.Asides.Xkcd2529Diameter

/-! # Comparing arbitrary fixed spacing with marking every step -/

namespace MarbleWalk

def taxicab (v : Point) := v.1.natAbs + v.2.natAbs

private def rim (n i : ℕ) : Finset Point :=
  let a : ℤ := i + 1
  let b : ℤ := (n : ℤ) - i
  {(a,b),(-b,a),(-a,-b),(b,-a)}

private def disk : ℕ → Finset Point
  | 0 => {0}
  | n+1 => disk n ∪ (Finset.range (n+1)).biUnion (rim n)

private theorem mem_disk {v : Point} {n : ℕ} (h : taxicab v ≤ n) : v ∈ disk n := by
  rcases v with ⟨x,y⟩
  simp only [taxicab] at h
  induction n with
  | zero =>
    simp only [disk, Finset.mem_singleton]
    exact Prod.ext (by change x = 0; omega) (by change y = 0; omega)
  | succ n ih =>
    rw [disk, Finset.mem_union]
    by_cases h' : x.natAbs + y.natAbs ≤ n
    · exact Or.inl (ih h')
    right
    apply Finset.mem_biUnion.mpr
    by_cases hx : x > 0 ∧ y ≥ 0
    · refine ⟨x.toNat-1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [rim, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    by_cases hy : x ≤ 0 ∧ y > 0
    · refine ⟨y.toNat-1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [rim, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    by_cases hx' : x < 0 ∧ y ≤ 0
    · refine ⟨(-x).toNat-1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [rim, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
    · refine ⟨(-y).toNat-1, Finset.mem_range.mpr (by omega), ?_⟩
      simp only [rim, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega

private theorem disk_card (n : ℕ) : (disk n).card ≤ 1 + 2 * (n+1) * n := by
  induction n with
  | zero => simp [disk]
  | succ n ih =>
    have h (i : ℕ) : (rim n i).card ≤ 4 := by
      unfold rim
      exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
        ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)))
    rw [disk]
    apply (Finset.card_union_le _ _).trans
    apply le_trans (Nat.add_le_add ih (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum (fun i _ => h i))))
    rw [Finset.sum_const_nat (m := 4) (fun _ _ => rfl), Finset.card_range]
    exact le_of_eq (by ring)

theorem chain_close {a : Point} {t : Path} (ha : (a :: t).IsChain Adj)
    {x : Point} (hx : x ∈ a :: t) : taxicab (x-a) ≤ t.length := by
  induction t generalizing a with
  | nil =>
    rw [List.mem_singleton.mp hx]
    simp [taxicab]
  | cons b t ih =>
    obtain ⟨hab,hbt⟩ := List.isChain_cons_cons.mp ha
    rcases List.mem_cons.mp hx with rfl|hx
    · simp [taxicab]
    have h := ih hbt hx
    simp only [taxicab, Adj, Prod.fst_sub, Prod.snd_sub, List.length_cons] at hab h ⊢
    omega

theorem marks_every (k : ℕ) (w : Path) : marks 1 k w = w.take k ∨ w.length < k := by
  induction k generalizing w with
  | zero => simp [marks]
  | succ k ih =>
    cases w with
    | nil => simp
    | cons p w =>
      simpa [marks] using ih w

private theorem cover {N k : ℕ} (hN : 0 < N) {w : Path}
    (len : w.length = N*k+1) (chain : w.IsChain Adj) :
    (∀ p ∈ marks N k w, p ∈ w.take (N*k)) ∧
    ∀ p ∈ w.take (N*k), ∃ q ∈ marks N k w, taxicab (p-q) ≤ N-1 := by
  induction k generalizing w with
  | zero => simp [marks]
  | succ k ih =>
    have e : N * (k+1) = N + N*k := by rw [Nat.mul_succ, Nat.add_comm]
    rw [e] at len ⊢
    have h := ih (w := w.drop N) (by rw [List.length_drop]; omega) (chain.drop _)
    rw [List.take_add, marks]
    have t : ∃ u, w.take N = w.headD origin :: u ∧ u.length = N-1 := by
      cases w with
      | nil => simp at len
      | cons a b =>
        cases N with
        | zero => omega
        | succ n =>
          refine ⟨b.take n, rfl, ?_⟩
          simp only [List.length_cons] at len
          exact List.length_take_of_le (by omega)
    obtain ⟨u,hu,hlen⟩ := t
    have hc := chain.take N
    rw [hu] at hc ⊢
    constructor
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · exact List.mem_append_right _ (h.1 _ hp)
    · intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact ⟨_,List.mem_cons_self, hlen ▸ chain_close hc hp⟩
      · obtain ⟨q,hq,hpq⟩ := h.2 p hp
        exact ⟨q,List.mem_cons_of_mem _ hq,hpq⟩

noncomputable def Line.offset (l : Line) (v : Point) : Line :=
  ⟨l.a,l.b,l.c - (l.a * v.1 + l.b * v.2),l.proper⟩

theorem Line.offset_on {l : Line} {p q : Point} (hp : l.On p) :
    (l.offset (p-q)).On q := by
  unfold Line.On at *
  simp only [offset, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  rw [← hp]
  ring

theorem score_of_cover {s t offsets : Finset Point}
    (h : ∀ p ∈ s, ∃ q ∈ t, p - q ∈ offsets) : score s ≤ offsets.card * score t := by
  obtain ⟨l,hl⟩ := (score_spec s).2
  let sets (v : Point) := ((l.offset v).trace t).image (v + ·)
  have subset : l.trace s ⊆ offsets.biUnion sets := by
    intro p hp
    obtain ⟨hs, hon⟩ := Line.mem_trace.mp hp
    obtain ⟨q,hq,hv⟩ := h p hs
    exact Finset.mem_biUnion.mpr ⟨p-q,hv,Finset.mem_image.mpr
      ⟨q, Line.mem_trace.mpr ⟨hq, Line.offset_on hon⟩, sub_add_cancel _ _⟩⟩
  have hle (v : Point) : (sets v).card ≤ score t :=
    Finset.card_image_le.trans (Line.trace_le_score _ _)
  rw [← hl]
  apply (Finset.card_le_card subset).trans
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum (fun v _ => hle v)).trans_eq
    (Finset.sum_const_nat (fun _ _ => rfl))

theorem spacing_bounds {N k : ℕ} (hN : 0 < N) {w : Path} (hw : SAW (N*k) w) :
    maximum N k w ≤ maximum 1 (N*k) w ∧
    maximum 1 (N*k) w ≤ (1 + 2*N*(N-1)) * maximum N k w := by
  have he : beads 1 (N*k) w = (w.take (N*k)).toFinset := by
    rw [beads, (marks_every (N*k) w).resolve_right (by have := hw.1; omega)]
  have h := cover hN hw.1 hw.chain
  unfold maximum
  rw [he]
  constructor
  · exact score_mono fun p hp => List.mem_toFinset.mpr (h.1 _ (List.mem_toFinset.mp hp))
  · have bound := disk_card (N-1)
    rw [Nat.sub_add_cancel hN] at bound
    apply le_trans _ (Nat.mul_le_mul_right _ bound)
    apply score_of_cover
    intro p hp
    obtain ⟨q,hq,hd⟩ := h.2 p (List.mem_toFinset.mp hp)
    exact ⟨q,List.mem_toFinset.mpr hq,mem_disk hd⟩

end MarbleWalk
