import Conjectures.BergeStrongDirectedCographs.Joins

/-!
# Directed cographs: concave packing numbers and nested optima

`CographOn G S` says that `G[S]` is a directed cograph. For such `S` the packing numbers are
concave (`CographOn.concave`), and every maximum `r`-pack contains, inside its vertex set, a
maximum `s`-pack for each `s ≤ r` (`CographOn.nested`, Section 1 of the written proof).
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

variable {V : Type*} [DecidableEq V] {G : Digraph V} {S A B : Finset V}
  {L M : List (List V)} {k t : ℕ}

/-- `G[S]` is a directed cograph: it is built from single vertices without loops by disjoint
unions, ordered joins and bidirected joins of subdigraphs on disjoint vertex sets. -/
inductive CographOn (G : Digraph V) : Finset V → Prop
  | single (v : V) (h : ¬ G.Adj v v) : CographOn G {v}
  | disjUnion {A B : Finset V} (hA : CographOn G A) (hB : CographOn G B)
      (h : DisjUnion G A B) : CographOn G (A ∪ B)
  | ordJoin {A B : Finset V} (hA : CographOn G A) (hB : CographOn G B)
      (h : OrdJoin G A B) : CographOn G (A ∪ B)
  | biJoin {A B : Finset V} (hA : CographOn G A) (hB : CographOn G B)
      (h : BiJoin G A B) : CographOn G (A ∪ B)

lemma BiJoin.symm (h : BiJoin G A B) : BiJoin G B A :=
  ⟨h.disj.symm, fun b hb a ha => h.back a ha b hb, fun b hb a ha => h.fwd a ha b hb⟩

/-- Induction on directed cographs in which the second side of a bidirected join has at most
one vertex more than the first. -/
lemma CographOn.inductionLarger {P : Finset V → Prop} (h : CographOn G S)
    (h1 : ∀ v, ¬ G.Adj v v → P {v})
    (h2 : ∀ A B, P A → P B → DisjUnion G A B → P (A ∪ B))
    (h3 : ∀ A B, P A → P B → OrdJoin G A B → P (A ∪ B))
    (h4 : ∀ A B, P A → P B → BiJoin G A B → B.card ≤ A.card + 1 → P (A ∪ B)) : P S := by
  induction h with
  | single v h => exact h1 v h
  | disjUnion _ _ h hA hB => exact h2 _ _ hA hB h
  | ordJoin _ _ h hA hB => exact h3 _ _ hA hB h
  | @biJoin A B _ _ h hA hB =>
    rcases le_total B.card A.card with hc | hc
    · exact h4 _ _ hA hB h (by omega)
    · rw [Finset.union_comm]
      exact h4 _ _ hB hA h.symm (by omega)

lemma CographOn.loopless (h : CographOn G S) : ∀ v ∈ S, ¬ G.Adj v v := by
  have hU : ∀ A B : Finset V, (∀ v ∈ A, ¬ G.Adj v v) → (∀ v ∈ B, ¬ G.Adj v v) →
      ∀ v ∈ A ∪ B, ¬ G.Adj v v := fun A B hA hB v hv =>
    (Finset.mem_union.1 hv).elim (hA v) (hB v)
  induction h with
  | single v h => simpa using h
  | disjUnion _ _ _ hA hB => exact hU _ _ hA hB
  | ordJoin _ _ _ hA hB => exact hU _ _ hA hB
  | biJoin _ _ _ hA hB => exact hU _ _ hA hB

/-! ### Concavity -/

lemma concave_single (v : V) : Concave (lam G {v}) := by
  intro t
  have h0 : ∀ s, lam G {v} s ≤ 1 := fun s => by simpa using lam_le_card (G := G) (S := {v}) (t := s)
  have h1 := min_le_lam (G := G) (S := {v}) (t := t + 1)
  have := h0 t
  have := h0 (t + 2)
  simp only [Finset.card_singleton] at h1
  omega

lemma DisjUnion.concave (hU : DisjUnion G A B) (hA : Concave (lam G A))
    (hB : Concave (lam G B)) : Concave (lam G (A ∪ B)) := by
  intro t
  obtain ⟨i, j, h1, h2⟩ := exists_lam_disj hU t
  obtain ⟨i', j', h3, h4⟩ := exists_lam_disj hU (t + 2)
  rw [h2, h4]
  rcases Nat.lt_or_ge i i' with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, i' = m + 1 := ⟨i' - 1, by omega⟩
    have e := hA.exch (show i ≤ m by omega)
    have h5 := lam_disj_le (G := G) hU.disj (i + 1) j
    have h6 := lam_disj_le (G := G) hU.disj m j'
    rw [show i + 1 + j = t + 1 by omega] at h5
    rw [show m + j' = t + 1 by omega] at h6
    omega
  · obtain ⟨m, rfl⟩ : ∃ m, j' = m + 1 := ⟨j' - 1, by omega⟩
    have e := hB.exch (show j ≤ m by omega)
    have h5 := lam_disj_le (G := G) hU.disj i (j + 1)
    have h6 := lam_disj_le (G := G) hU.disj i' m
    rw [show i + (j + 1) = t + 1 by omega] at h5
    rw [show i' + m = t + 1 by omega] at h6
    omega

lemma OrdJoin.concave (hJ : OrdJoin G A B) (hA : Concave (lam G A))
    (hB : Concave (lam G B)) : Concave (lam G (A ∪ B)) := by
  intro t
  have := hA t
  have := hB t
  simp only [hJ.lam_eq]
  omega

lemma BiJoin.concave (hJ : BiJoin G A B) (hb : B.card ≤ A.card + 1)
    (hA : Concave (lam G A)) : Concave (lam G (A ∪ B)) := by
  intro t
  rw [hJ.lam_eq hb (t := t + 1) (by omega), hJ.lam_eq hb (t := t + 2) (by omega)]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have h1 := hA.exch (Nat.zero_le (B.card + 1))
    have h2 := lam_mono (G := G) (S := A) (show 0 + 1 ≤ B.card + 1 by omega)
    rw [lam_zero] at h1 ⊢
    rw [show 0 + 2 + B.card = B.card + 1 + 1 by omega, show 0 + 1 + B.card = B.card + 1 by omega]
    omega
  · rw [hJ.lam_eq hb ht]
    have h1 := hA (t + B.card)
    rw [show t + 2 + B.card = t + B.card + 2 by omega,
      show t + 1 + B.card = t + B.card + 1 by omega]
    omega

/-- The packing numbers of a directed cograph have nonincreasing gains. -/
theorem CographOn.concave (h : CographOn G S) : Concave (lam G S) :=
  h.inductionLarger (fun v _ => concave_single v) (fun _ _ hA hB hU => hU.concave hA hB)
    (fun _ _ hA hB hJ => hJ.concave hA hB) (fun _ _ hA _ hJ hb => hJ.concave hb hA)

/-! ### Nested optima -/

/-- Every maximum `r`-pack contains a maximum `s`-pack on its vertex set, for each `s ≤ r`. -/
def Nested (G : Digraph V) (S : Finset V) : Prop :=
  ∀ r L, IsMaxPack G S r L → ∀ s ≤ r, ∃ M, IsMaxPack G S s M ∧ ∀ v ∈ M.flatten, v ∈ L.flatten

/-- Optimal allocations of a budget between two concave sequences can be decreased to optimal
allocations of every smaller budget. -/
lemma exists_smaller_alloc {f g : ℕ → ℕ} (hf : Concave f) (hg : Concave g) (d : ℕ) :
    ∀ i j, (∀ i' j', i' + j' = i + j → f i' + g j' ≤ f i + g j) → d ≤ i + j →
      ∃ i₁ ≤ i, ∃ j₁ ≤ j, i₁ + j₁ + d = i + j ∧
        ∀ i' j', i' + j' = i₁ + j₁ → f i' + g j' ≤ f i₁ + g j₁ := by
  induction d with
  | zero => exact fun i j h _ => ⟨i, le_rfl, j, le_rfl, rfl, h⟩
  | succ d ih =>
    intro i j h hd
    obtain ⟨i₁, hi, j₁, hj, he, ho⟩ := ih i j h (by omega)
    -- one of the two unit decreases is optimal
    have key : (∃ m, i₁ = m + 1 ∧ ∀ i' j', i' + j' = m + j₁ → f i' + g j' ≤ f m + g j₁) ∨
        ∃ m, j₁ = m + 1 ∧ ∀ i' j', i' + j' = i₁ + m → f i' + g j' ≤ f i₁ + g m := by
      by_contra hcon
      push Not at hcon
      obtain ⟨hc1, hc2⟩ := hcon
      have left : ∀ m, i₁ = m + 1 → ∀ i' j', i' + j' = m + j₁ → i' ≤ m →
          f i' + g j' ≤ f m + g j₁ := by
        intro m hm i' j' hs hle
        have h1 := hf.exch hle
        have h2 := ho (i' + 1) j' (by omega)
        rw [hm] at h2
        omega
      have right : ∀ m, j₁ = m + 1 → ∀ i' j', i' + j' = i₁ + m → j' ≤ m →
          f i' + g j' ≤ f i₁ + g m := by
        intro m hm i' j' hs hle
        have h1 := hg.exch hle
        have h2 := ho i' (j' + 1) (by omega)
        rw [hm] at h2
        omega
      -- a better allocation than either decrease lies on the other side of it
      rcases Nat.eq_zero_or_pos i₁ with hi0 | hi0
      · obtain ⟨m, hm⟩ : ∃ m, j₁ = m + 1 := ⟨j₁ - 1, by omega⟩
        obtain ⟨x, y, hxy, hlt⟩ := hc2 m hm
        have := right m hm x y hxy (by omega)
        omega
      · obtain ⟨m, hm⟩ : ∃ m, i₁ = m + 1 := ⟨i₁ - 1, by omega⟩
        obtain ⟨x, y, hxy, hlt⟩ := hc1 m hm
        have hxm : m < x := by
          by_contra hle
          have := left m hm x y hxy (by omega)
          omega
        obtain ⟨n, hn⟩ : ∃ n, j₁ = n + 1 := ⟨j₁ - 1, by omega⟩
        obtain ⟨x', y', hxy', hlt'⟩ := hc2 n hn
        have hyn : n < y' := by
          by_contra hle
          have := right n hn x' y' hxy' (by omega)
          omega
        have h1 := right n hn x y (by omega) (by omega)
        have h2 := left m hm x' y' (by omega) (by omega)
        omega
    rcases key with ⟨m, hm, h1⟩ | ⟨m, hm, h1⟩
    · exact ⟨m, by omega, j₁, hj, by omega, h1⟩
    · exact ⟨i₁, hi, m, by omega, by omega, h1⟩

lemma nested_single (v : V) : Nested G {v} := by
  intro r L hL s hs
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact ⟨[], ⟨isPack_nil, by simp, by simp⟩, by simp⟩
  · have h1 := lam_le_card (G := G) (S := {v}) (t := s)
    have h2 := min_le_lam (G := G) (S := {v}) (t := s)
    have h3 := min_le_lam (G := G) (S := {v}) (t := r)
    have h4 := hL.eq_lam
    rw [Finset.card_singleton] at h1 h2 h3
    refine ⟨singles [v], ⟨isPack_singles (by simp) (by simp), by
      simp only [singles, List.length_map, List.length_singleton]; omega, ?_⟩, ?_⟩
    · rw [flatten_singles, List.length_singleton]; omega
    · obtain ⟨w, hw⟩ := List.exists_mem_of_length_pos (show 0 < L.flatten.length by omega)
      have := Finset.mem_singleton.1 (hL.sub w hw)
      simpa [singles, ← this] using hw

lemma DisjUnion.nested (hU : DisjUnion G A B) (cA : Concave (lam G A)) (cB : Concave (lam G B))
    (hA : Nested G A) (hB : Nested G B) : Nested G (A ∪ B) := by
  intro r L hL s hs
  obtain ⟨i, j, h1, h2, h3, h4⟩ := hU.maxPack_split hL
  obtain ⟨i₁, hi, j₁, hj, he, ho⟩ := exists_smaller_alloc cA cB (r - s) i j (by
    intro i' j' h
    rw [← h4, ← h1, ← h]
    exact lam_disj_le hU.disj i' j') (by omega)
  obtain ⟨M, m1, m2⟩ := hA i _ h2 i₁ hi
  obtain ⟨N, n1, n2⟩ := hB j _ h3 j₁ hj
  have hs' : i₁ + j₁ = s := by omega
  obtain ⟨a, b, hab, hl⟩ := exists_lam_disj hU s
  have h5 := ho a b (by omega)
  have h6 := lam_disj_le (G := G) hU.disj i₁ j₁
  rw [hs'] at h6
  refine ⟨M ++ N, ⟨m1.toIsPack.append_disj n1.toIsPack hU.disj, ?_, ?_⟩, ?_⟩
  · rw [List.length_append, ← hs']
    exact Nat.add_le_add m1.length_le n1.length_le
  · rw [List.flatten_append, List.length_append, m1.eq_lam, n1.eq_lam]
    omega
  · intro v hv
    rw [List.flatten_append, List.mem_append] at hv
    rw [← inside_outside_perm.flatten.mem_iff, List.flatten_append, List.mem_append]
    exact hv.imp (m2 v) (n2 v)

lemma OrdJoin.nested (hJ : OrdJoin G A B) (hA : Nested G A) (hB : Nested G B) :
    Nested G (A ∪ B) := by
  intro r L hL s hs
  obtain ⟨h1, h2⟩ := hJ.maxPack_proj hL
  obtain ⟨M, m1, m2⟩ := hA r _ h1 s hs
  obtain ⟨N, n1, n2⟩ := hB r _ h2 s hs
  obtain ⟨K, k1, k2, k3⟩ := hJ.exists_zip m1.toIsPack n1.toIsPack m1.length_le n1.length_le
  refine ⟨K, ⟨k1, k2, ?_⟩, fun v hv => ?_⟩
  · rw [k3.length_eq, List.length_append, m1.eq_lam, n1.eq_lam, hJ.lam_eq]
  · rw [k3.mem_iff, List.mem_append] at hv
    rcases hv with hv | hv
    · have := m2 v hv
      rw [flatten_proj] at this
      exact (List.mem_filter.1 this).1
    · have := n2 v hv
      rw [flatten_proj] at this
      exact (List.mem_filter.1 this).1

lemma BiJoin.nested (hJ : BiJoin G A B) (hb : B.card ≤ A.card + 1) (hA : Nested G A) :
    Nested G (A ∪ B) := by
  intro r L hL s hs
  rcases Nat.eq_zero_or_pos s with rfl | hs0
  · exact ⟨[], ⟨isPack_nil, by simp, by simp⟩, by simp⟩
  · obtain ⟨h1, h2⟩ := hJ.maxPack_runs hb (hs0.trans_le hs) hL
    obtain ⟨M, m1, m2⟩ := hA _ _ h2 (s + B.card) (by omega)
    obtain ⟨K, k1, k2, k3⟩ := hJ.construct hs0 m1.toIsPack m1.length_le
      (by rw [m1.eq_lam]; exact BiJoin.card_le_lam hb hs0)
    refine ⟨K, ⟨k1, k2, ?_⟩, fun v hv => ?_⟩
    · rw [k3.length_eq, List.length_append, m1.eq_lam, Finset.length_toList, hJ.lam_eq hb hs0]
      omega
    · rw [k3.mem_iff, List.mem_append] at hv
      rcases hv with hv | hv
      · have := m2 v hv
        rw [flatten_allRuns] at this
        exact (List.mem_filter.1 this).1
      · exact h1 v (Finset.mem_toList.1 hv)

/-- **Nested optima inside every maximum pack** (Section 1). In a directed cograph, the vertex
set of any maximum `r`-pack contains a maximum `s`-pack for each `s ≤ r`. -/
theorem CographOn.nested (h : CographOn G S) : Nested G S :=
  (h.inductionLarger (P := fun S => Concave (lam G S) ∧ Nested G S)
    (fun v _ => ⟨concave_single v, nested_single v⟩)
    (fun _ _ hA hB hU => ⟨hU.concave hA.1 hB.1, hU.nested hA.1 hB.1 hA.2 hB.2⟩)
    (fun _ _ hA hB hJ => ⟨hJ.concave hA.1 hB.1, hJ.nested hA.2 hB.2⟩)
    (fun _ _ hA _ hJ hb => ⟨hJ.concave hb hA.1, hJ.nested hb hA.2⟩)).2

end BergeStrongDirectedCographs
