import Conjectures.ZakSelfEmbedding.Descend

/-!
# Lists of degrees

`cert_level`: the certificates for the lists in `vecs` cover all graphs with a given order, size and
maximum degree.
-/

open Finset

namespace ZakSelfEmbedding

open SimpleGraph
open scoped Classical

/-- The degrees `k + 2, …, 2`. -/
def degs : ℕ → List ℕ
  | 0 => [2]
  | k + 1 => (k + 3) :: degs k

/-- The numbers of vertices of the degrees in `degs k` for which the sum of all `degree - 1`
is `e`. -/
def parts : ℕ → ℕ → List (List (ℕ × ℕ))
  | 0, e => [[(2, e)]]
  | k + 1, e => (List.range (e / (k + 2) + 1)).flatMap fun c =>
      (parts k (e - c * (k + 2))).map ((k + 3, c) :: ·)

/-- The lists of degrees at most `k + 2` with `m` vertices, `z` of them of degree 0, and with sum of
degrees `s`. -/
def vecs (k m s z : ℕ) : List (List (ℕ × ℕ)) :=
  ((parts k (s + z - m)).filter fun w => (w.map Prod.snd).sum ≤ m - z).map
    fun w => (1, m - z - (w.map Prod.snd).sum) :: (w ++ [(0, z)])

/-- Some vertex has degree `D`, and none has degree 1 unless `lf`. -/
def okv (D : ℕ) (lf : Bool) (v : List (ℕ × ℕ)) : Bool :=
  v.all fun p => (!(p.1 == D) || !(p.2 == 0)) && (lf || !(p.1 == 1) || p.2 == 0)

/-- The lists of degrees at most three in which the vertices of smaller degree can form a
clique. -/
def lowVecs (n : ℕ) : List (List (ℕ × ℕ)) :=
  ([(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 2, 0), (0, 1, 1), (0, 0, 2), (0, 0, 3)].filter
    fun p => (p.2.1 + 3 * (n - (p.1 + p.2.1 + p.2.2))) % 2 = 0).map
    fun p => [(1, p.2.1), (2, p.2.2), (0, p.1), (3, n - (p.1 + p.2.1 + p.2.2))]

variable {V : Type*} [Fintype V]

/-- The number of vertices of degree `d` in `U`. -/
noncomputable def cnt (F : SimpleGraph V) (U : Finset V) (d : ℕ) : ℕ :=
  (U.filter (fun x => F.degree x = d)).card

lemma counts_cnt (F : SimpleGraph V) {ds : List ℕ} (hds : ds.Nodup) {U : Finset V}
    (hU : ∀ x ∈ U, F.degree x ∈ ds) :
    Counts F (ds.map fun d => (d, cnt F U d)) U ∧ (ds.map (cnt F U)).sum = U.card ∧
      (ds.map fun d => d * cnt F U d).sum = ∑ x ∈ U, F.degree x := by
  induction ds generalizing U with
  | nil =>
    obtain rfl : U = ∅ := eq_empty_of_forall_notMem fun x hx => by simpa using hU x hx
    exact ⟨rfl, by simp⟩
  | cons d ds ih =>
    rw [List.nodup_cons] at hds
    set U' := U.filter (fun x => F.degree x ≠ d) with hU'
    have hc : ∀ d' ∈ ds, cnt F U' d' = cnt F U d' := fun d' hd' => by
      refine congrArg card ?_
      ext x
      simp only [hU', mem_filter]
      constructor
      · exact fun h => ⟨h.1.1, h.2⟩
      · exact fun h => ⟨⟨h.1, fun e => hds.1 (by rw [← e, h.2]; exact hd')⟩, h.2⟩
    obtain ⟨h1, h2, h3⟩ := ih hds.2 (U := U') fun x hx => by
      rw [hU', mem_filter] at hx
      exact (List.mem_cons.mp (hU x hx.1)).resolve_left hx.2
    rw [List.map_congr_left fun d' hd' => by rw [hc d' hd']] at h1 h2 h3
    refine ⟨⟨rfl, h1⟩, ?_, ?_⟩
    · rw [List.map_cons, List.sum_cons, h2]
      exact card_filter_add_card_filter_not _
    · rw [List.map_cons, List.sum_cons, h3,
        ← sum_filter_add_sum_filter_not U (fun x => F.degree x = d),
        sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul, mul_comm]
      rfl

lemma mem_parts (c : ℕ → ℕ) (k : ℕ) : (degs k).map (fun d => (d, c d)) ∈
    parts k ((degs k).map fun d => (d - 1) * c d).sum := by
  induction k with
  | zero => simp [degs, parts]
  | succ k ih =>
    rw [degs, List.map_cons, List.map_cons, List.sum_cons, parts, List.mem_flatMap]
    set r := ((degs k).map fun d => (d - 1) * c d).sum
    have e : (k + 3 - 1) * c (k + 3) = c (k + 3) * (k + 2) := by
      rw [show k + 3 - 1 = k + 2 by omega, mul_comm]
    refine ⟨c (k + 3), List.mem_range.mpr (Nat.lt_succ_of_le ?_), ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega)]
      omega
    · rw [e, Nat.add_sub_cancel_left]
      exact List.mem_map_of_mem ih

lemma degs_sum (c : ℕ → ℕ) (k : ℕ) : ((degs k).map fun d => (d - 1) * c d).sum +
    ((degs k).map c).sum = ((degs k).map fun d => d * c d).sum := by
  induction k with
  | zero => simp [degs]; ring
  | succ k ih =>
    simp only [degs, List.map_cons, List.sum_cons, ← ih]
    rw [show k + 3 - 1 = k + 2 by omega]
    ring

lemma mem_degs {k d : ℕ} (h : 2 ≤ d) (h' : d ≤ k + 2) : d ∈ degs k := by
  induction k with
  | zero => simp [degs]; omega
  | succ k ih =>
    rw [degs, List.mem_cons]
    by_cases hd : d = k + 3
    · exact Or.inl hd
    · exact Or.inr (ih (by omega))

lemma of_mem_degs {k d : ℕ} (h : d ∈ degs k) : 2 ≤ d ∧ d ≤ k + 2 := by
  induction k with
  | zero => simp [degs] at h; omega
  | succ k ih =>
    rw [degs, List.mem_cons] at h
    rcases h with h | h
    · omega
    · have := ih h; omega

lemma nodup_degs (k : ℕ) : (degs k).Nodup := by
  induction k with
  | zero => simp [degs]
  | succ k ih =>
    rw [degs, List.nodup_cons]
    exact ⟨fun h => by have := of_mem_degs h; omega, ih⟩

lemma exists_vec (F : SimpleGraph V) {k m s : ℕ} (hV : Fintype.card V = m) (hs : 2 * esz F = s)
    (hD : ∀ x, F.degree x ≤ k + 2) : ∃ v ∈ vecs k m s (cnt F univ 0), Counts F v univ ∧
      v = (1 :: (degs k ++ [0])).map fun d => (d, cnt F univ d) := by
  obtain ⟨h1, h2, h3⟩ := counts_cnt F (ds := 1 :: (degs k ++ [0])) (U := univ) (by
    rw [List.nodup_cons, List.nodup_append]
    refine ⟨fun h => ?_, nodup_degs k, by simp, fun a ha b hb => ?_⟩
    · rcases List.mem_append.mp h with h | h
      · have := of_mem_degs h; omega
      · simp at h
    · have := of_mem_degs ha
      rw [List.mem_singleton] at hb
      omega) fun x _ => by
    have := hD x
    rw [List.mem_cons, List.mem_append, List.mem_singleton]
    by_cases h : 2 ≤ F.degree x
    · exact Or.inr (Or.inl (mem_degs h this))
    · omega
  refine ⟨_, ?_, h1, rfl⟩
  set c := cnt F univ
  rw [card_univ, hV] at h2
  rw [F.sum_degrees_eq_twice_card_edges, ← esz_eq, hs] at h3
  simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append, List.map_nil,
    List.sum_nil] at h2 h3
  have h4 := degs_sum c k
  rw [vecs, List.mem_map]
  have h5 : (((degs k).map fun d => (d, c d)).map Prod.snd).sum = ((degs k).map c).sum := by
    rw [List.map_map]; rfl
  refine ⟨(degs k).map fun d => (d, c d), List.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
  · convert mem_parts c k using 2
    omega
  · rw [h5, decide_eq_true_eq]
    omega
  · rw [h5, show m - c 0 - ((degs k).map c).sum = c 1 by omega]
    simp

/-- The certificates for one maximum degree cover a graph of the given order and size. -/
lemma cert_level {F : SimpleGraph V} {n s k : ℕ} {L : List ℕ} {md : ℕ → ℕ → ℕ} {r2 lf : Bool}
    (hn0 : 0 < n) (hn : n ≤ 15) (hV : Fintype.card V = n) (hO : Obeys F md r2)
    (hs : 2 * esz F = s) (hdeg : ∀ x, F.degree x ≤ k + 2) (h0 : ∀ x, F.degree x ≠ 0)
    (hD : ∃ x, F.degree x = k + 2) (hlf : lf = true ∨ ∀ x, F.degree x ≠ 1) (hF : ¬ SelfPacks F)
    (h : ∀ v ∈ (vecs k n s 0).filter (okv (k + 2) lf), Cert n L md r2 v) :
    ∃ M ∈ L, InCode F n M := by
  have none : ∀ d, (∀ x, F.degree x ≠ d) → cnt F univ d = 0 := fun d hd => by
    rw [cnt, card_eq_zero, filter_eq_empty_iff]
    exact fun x _ => hd x
  obtain ⟨v, h1, h2, h3⟩ := exists_vec F hV hs hdeg
  rw [none 0 h0] at h1
  refine cert_sound hn0 hn hV hO h2 (h v (List.mem_filter.mpr ⟨h1, ?_⟩)) hF
  rw [okv, List.all_eq_true]
  intro p hp
  rw [h3, List.mem_map] at hp
  obtain ⟨d, -, rfl⟩ := hp
  have some : d = k + 2 → cnt F univ d ≠ 0 := fun hd => by
    obtain ⟨x, hx⟩ := hD
    exact (card_pos.mpr ⟨x, by simp [hx, hd]⟩).ne'
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq]
  refine ⟨by tauto, ?_⟩
  rcases hlf with h | h
  · exact Or.inl (Or.inl h)
  · have := none 1 h
    by_cases hd : d = 1
    · exact Or.inr (hd ▸ this)
    · exact Or.inl (Or.inr hd)

end ZakSelfEmbedding
