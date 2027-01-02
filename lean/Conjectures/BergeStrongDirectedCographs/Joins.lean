import Conjectures.BergeStrongDirectedCographs.Basic

/-!
# The three directed cograph operations and their packing formulas

For disjoint vertex sets `A` and `B` we treat disjoint unions, ordered joins `A → B` and
bidirected joins `A ∨ B`, and prove the packing formula of each operation:

* `lam_disj_le`, `exists_lam_disj`: `λ_t(A ⊔ B)` is the maximum of `λ_i(A) + λ_j(B)` over
  `i + j = t`;
* `OrdJoin.lam_eq`: `λ_t(A → B) = λ_t(A) + λ_t(B)`;
* `BiJoin.lam_eq`: `λ_t(A ∨ B) = |B| + λ_{t+|B|}(A)` for `t ≥ 1` and `|B| ≤ |A| + 1`.
-/

set_option linter.unusedSectionVars false

namespace BergeStrongDirectedCographs

variable {V : Type*} [DecidableEq V] {G : Digraph V} {S A B : Finset V}
  {L M : List (List V)} {k t : ℕ}

/-- There are no arcs of `G` between the disjoint sets `A` and `B`. -/
structure DisjUnion (G : Digraph V) (A B : Finset V) : Prop where
  disj : Disjoint A B
  no_fwd : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b
  no_back : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj b a

/-- All arcs from `A` to `B` are present and none goes back. -/
structure OrdJoin (G : Digraph V) (A B : Finset V) : Prop where
  disj : Disjoint A B
  fwd : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b
  no_back : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj b a

/-- All arcs between `A` and `B` are present in both directions. -/
structure BiJoin (G : Digraph V) (A B : Finset V) : Prop where
  disj : Disjoint A B
  fwd : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b
  back : ∀ a ∈ A, ∀ b ∈ B, G.Adj b a

/-! ### Projections along a cut -/

/-- The parts of the paths of `L` inside `A`. -/
def proj (A : Finset V) (L : List (List V)) : List (List V) := L.map fun p => p.filter (· ∈ A)

lemma flatten_proj : (proj A L).flatten = L.flatten.filter (· ∈ A) := by
  rw [proj, List.filter_flatten]

lemma length_proj : (proj A L).length = L.length := by simp [proj]

lemma length_filter_add (hd : Disjoint A B) {l : List V} (h : ∀ v ∈ l, v ∈ A ∪ B) :
    (l.filter (· ∈ A)).length + (l.filter (· ∈ B)).length = l.length := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    have h1 := ih fun x hx => h x (by simp [hx])
    have h2 := h v (by simp)
    rw [Finset.mem_union] at h2
    by_cases hA : v ∈ A
    · have hB := Finset.disjoint_left.1 hd hA
      simp only [List.filter_cons, hA, hB, decide_true, decide_false, ite_true, List.length_cons,
        Bool.false_eq_true, ite_false]
      omega
    · have hB := h2.resolve_left hA
      simp only [List.filter_cons, hA, hB, decide_true, decide_false, ite_true, List.length_cons,
        Bool.false_eq_true, ite_false]
      omega

/-- A path that cannot go back from `B` to `A` is an `A`-part followed by a `B`-part. -/
lemma chain_split (hd : Disjoint A B) (hb : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj b a) {p : List V}
    (hc : p.IsChain G.Adj) (h : ∀ v ∈ p, v ∈ A ∪ B) :
    p = p.filter (· ∈ A) ++ p.filter (· ∈ B) := by
  have key : ∀ (l : List V) (v : V), v ∈ B → (v :: l).IsChain G.Adj → (∀ x ∈ l, x ∈ A ∪ B) →
      ∀ x ∈ l, x ∈ B := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      intro v hv hc h
      rw [List.isChain_cons_cons] at hc
      have hw : w ∈ B := by
        rcases Finset.mem_union.1 (h w (by simp)) with hA | hB
        · exact absurd hc.1 (hb w hA v hv)
        · exact hB
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hw
      · exact ih w hw hc.2 (fun y hy => h y (by simp [hy])) x hx
  induction p with
  | nil => rfl
  | cons v l ih =>
    have h1 := ih hc.of_cons fun x hx => h x (by simp [hx])
    rcases Finset.mem_union.1 (h v (by simp)) with hA | hB
    · have hB := Finset.disjoint_left.1 hd hA
      simp only [List.filter_cons, hA, hB, decide_true, decide_false, ite_true,
        Bool.false_eq_true, ite_false, List.cons_append]
      rw [← h1]
    · have hall := key l v hB hc fun x hx => h x (by simp [hx])
      have e1 : (v :: l).filter (· ∈ A) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        have : x ∈ B := by
          rcases List.mem_cons.1 hx with rfl | hx
          exacts [hB, hall x hx]
        simpa using Finset.disjoint_right.1 hd this
      have e2 : (v :: l).filter (· ∈ B) = v :: l := by
        rw [List.filter_eq_self]
        intro x hx
        rcases List.mem_cons.1 hx with rfl | hx
        · simpa using hB
        · simpa using hall x hx
      rw [e1, e2, List.nil_append]

lemma IsPack.proj (h : IsPack G (A ∪ B) L) (hd : Disjoint A B)
    (hb : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj b a) :
    IsPack G A (proj A L) ∧ IsPack G B (proj B L) := by
  have hs : ∀ p ∈ L, (p.filter (· ∈ A)).IsChain G.Adj ∧ (p.filter (· ∈ B)).IsChain G.Adj := by
    intro p hp
    have hc := h.chain p hp
    rw [chain_split hd hb hc fun v hv => h.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩),
      List.isChain_append] at hc
    exact ⟨hc.1, hc.2.1⟩
  constructor
  · refine ⟨by rw [flatten_proj]; exact h.nodup.filter _, fun v hv => ?_, fun q hq => ?_⟩
    · rw [flatten_proj, List.mem_filter] at hv
      simpa using hv.2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact (hs p hp).1
  · refine ⟨by rw [flatten_proj]; exact h.nodup.filter _, fun v hv => ?_, fun q hq => ?_⟩
    · rw [flatten_proj, List.mem_filter] at hv
      simpa using hv.2
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hq
      exact (hs p hp).2

lemma IsPack.cov_proj (h : IsPack G (A ∪ B) L) (hd : Disjoint A B) :
    (BergeStrongDirectedCographs.proj A L).flatten.length +
      (BergeStrongDirectedCographs.proj B L).flatten.length = L.flatten.length := by
  rw [flatten_proj, flatten_proj, length_filter_add hd h.sub]

lemma IsFull.proj (h : IsFull G (A ∪ B) L) (hd : Disjoint A B)
    (hb : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj b a) :
    IsFull G A (proj A L) ∧ IsFull G B (proj B L) := by
  have h1 := h.toIsPack.proj hd hb
  refine ⟨⟨h1.1, fun v hv => ?_⟩, ⟨h1.2, fun v hv => ?_⟩⟩
  · rw [flatten_proj, List.mem_filter]
    exact ⟨h.cover v (Finset.mem_union_left _ hv), by simpa⟩
  · rw [flatten_proj, List.mem_filter]
    exact ⟨h.cover v (Finset.mem_union_right _ hv), by simpa⟩

/-! ### Ordered joins -/

/-- Concatenate two lists of paths termwise. -/
def zip (L M : List (List V)) : List (List V) := List.zipWith (· ++ ·) L M

lemma zip_perm : ∀ {L M : List (List V)}, L.length = M.length →
    (zip L M).flatten.Perm (L.flatten ++ M.flatten)
  | [], [], _ => by simp [zip]
  | p :: L, q :: M, h => by
    have ih := zip_perm (L := L) (M := M) (by simpa using h)
    simp only [zip, List.zipWith_cons_cons, List.flatten_cons, List.append_assoc] at *
    refine List.Perm.append_left p ?_
    refine (List.Perm.append_left q ih).trans ?_
    rw [← List.append_assoc, ← List.append_assoc]
    exact List.Perm.append_right _ List.perm_append_comm

lemma mem_zip : ∀ {L M : List (List V)} {p : List V}, p ∈ zip L M →
    ∃ a ∈ L, ∃ b ∈ M, p = a ++ b
  | [], _, _, h => by simp [zip] at h
  | _ :: _, [], _, h => by simp [zip] at h
  | a :: L, b :: M, p, h => by
    simp only [zip, List.zipWith_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, by simp, b, by simp, rfl⟩
    · obtain ⟨a', ha, b', hb, e⟩ := mem_zip (L := L) (M := M) h
      exact ⟨a', by simp [ha], b', by simp [hb], e⟩

lemma OrdJoin.zip (hJ : OrdJoin G A B) (hL : IsPack G A L) (hM : IsPack G B M)
    (hlen : L.length = M.length) : IsPack G (A ∪ B) (zip L M) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [(zip_perm hlen).nodup_iff, List.nodup_append]
    refine ⟨hL.nodup, hM.nodup, fun a ha b hb hab => ?_⟩
    exact Finset.disjoint_left.1 hJ.disj (hL.sub a ha) (hab ▸ hM.sub b hb)
  · intro v hv
    rw [(zip_perm hlen).mem_iff, List.mem_append] at hv
    exact Finset.mem_union.2 (hv.imp (hL.sub v) (hM.sub v))
  · intro p hp
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_zip hp
    rw [List.isChain_append]
    refine ⟨hL.chain a ha, hM.chain b hb, fun x hx y hy => ?_⟩
    exact hJ.fwd x (hL.sub x (List.mem_flatten.2 ⟨a, ha, List.mem_of_getLast? hx⟩)) y
      (hM.sub y (List.mem_flatten.2 ⟨b, hb, List.mem_of_head? hy⟩))

/-- Pad a pack by empty lists to an exact length. -/
lemma IsPack.exists_pad (h : IsPack G S L) (ht : L.length ≤ t) :
    ∃ L', IsPack G S L' ∧ L'.length = t ∧ L'.flatten = L.flatten := by
  have e : (L ++ List.replicate (t - L.length) []).flatten = L.flatten := by simp
  refine ⟨L ++ List.replicate (t - L.length) [], ⟨e ▸ h.nodup, e ▸ h.sub, ?_⟩, ?_, e⟩
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.chain p hp
    · rw [List.eq_of_mem_replicate hp]; simp
  · simp; omega

lemma OrdJoin.exists_zip (hJ : OrdJoin G A B) (hL : IsPack G A L) (hM : IsPack G B M)
    (hLt : L.length ≤ t) (hMt : M.length ≤ t) :
    ∃ N, IsPack G (A ∪ B) N ∧ N.length ≤ t ∧ N.flatten.Perm (L.flatten ++ M.flatten) := by
  obtain ⟨L', h1, h2, h3⟩ := hL.exists_pad hLt
  obtain ⟨M', h4, h5, h6⟩ := hM.exists_pad hMt
  refine ⟨BergeStrongDirectedCographs.zip L' M', hJ.zip h1 h4 (h2.trans h5.symm), ?_, ?_⟩
  · simp [BergeStrongDirectedCographs.zip, h2, h5]
  · rw [← h3, ← h6]
    exact zip_perm (h2.trans h5.symm)

/-- The packing formula of an ordered join. -/
theorem OrdJoin.lam_eq (hJ : OrdJoin G A B) (t : ℕ) :
    lam G (A ∪ B) t = lam G A t + lam G B t := by
  apply le_antisymm
  · obtain ⟨L, hL⟩ := exists_isMaxPack G (A ∪ B) t
    have h1 := hL.toIsPack.proj hJ.disj hJ.no_back
    have h2 := hL.toIsPack.cov_proj hJ.disj
    have h3 := h1.1.le_lam (t := t) (by rw [length_proj]; exact hL.length_le)
    have h4 := h1.2.le_lam (t := t) (by rw [length_proj]; exact hL.length_le)
    rw [← hL.eq_lam]
    omega
  · obtain ⟨L, hL⟩ := exists_isMaxPack G A t
    obtain ⟨M, hM⟩ := exists_isMaxPack G B t
    obtain ⟨N, h1, h2, h3⟩ := hJ.exists_zip hL.toIsPack hM.toIsPack hL.length_le hM.length_le
    have h4 := h1.le_lam h2
    rw [h3.length_eq, List.length_append, hL.eq_lam, hM.eq_lam] at h4
    exact h4

/-- A maximum pack of an ordered join projects onto maximum packs of both sides. -/
lemma OrdJoin.maxPack_proj (hJ : OrdJoin G A B) (hL : IsMaxPack G (A ∪ B) t L) :
    IsMaxPack G A t (proj A L) ∧ IsMaxPack G B t (proj B L) := by
  have h1 := hL.toIsPack.proj hJ.disj hJ.no_back
  have h2 := hL.toIsPack.cov_proj hJ.disj
  have l1 : (proj A L).length ≤ t := by rw [length_proj]; exact hL.length_le
  have l2 : (proj B L).length ≤ t := by rw [length_proj]; exact hL.length_le
  have h3 := h1.1.le_lam l1
  have h4 := h1.2.le_lam l2
  have h5 := hJ.lam_eq t
  have h6 := hL.eq_lam
  exact ⟨⟨h1.1, l1, by omega⟩, ⟨h1.2, l2, by omega⟩⟩

/-! ### Disjoint unions -/

/-- The paths of `L` inside `A`. -/
def inside (A : Finset V) (L : List (List V)) : List (List V) :=
  L.filter fun p => decide (∀ v ∈ p, v ∈ A)

/-- The paths of `L` not inside `A`. -/
def outside (A : Finset V) (L : List (List V)) : List (List V) :=
  L.filter fun p => !decide (∀ v ∈ p, v ∈ A)

lemma inside_outside_perm : (inside A L ++ outside A L).Perm L := List.filter_append_perm _ L

lemma DisjUnion.path (hU : DisjUnion G A B) {p : List V} (hc : p.IsChain G.Adj)
    (h : ∀ v ∈ p, v ∈ A ∪ B) : (∀ v ∈ p, v ∈ A) ∨ ∀ v ∈ p, v ∈ B := by
  induction p with
  | nil => simp
  | cons v l ih =>
    have h1 := ih hc.of_cons fun x hx => h x (by simp [hx])
    cases l with
    | nil => simpa using h v (by simp)
    | cons w l =>
      rw [List.isChain_cons_cons] at hc
      rcases Finset.mem_union.1 (h v (by simp)) with hv | hv <;>
      rcases h1 with h1 | h1
      · exact Or.inl (List.forall_mem_cons.2 ⟨hv, h1⟩)
      · exact absurd hc.1 (hU.no_fwd v hv w (h1 w (by simp)))
      · exact absurd hc.1 (hU.no_back w (h1 w (by simp)) v hv)
      · exact Or.inr (List.forall_mem_cons.2 ⟨hv, h1⟩)

lemma IsPack.inside (h : IsPack G (A ∪ B) L) (hU : DisjUnion G A B) :
    IsPack G A (inside A L) ∧ IsPack G B (outside A L) := by
  have h1 : IsPack G (A ∪ B) (BergeStrongDirectedCographs.inside A L) :=
    h.sublist List.filter_sublist
  have h2 : IsPack G (A ∪ B) (BergeStrongDirectedCographs.outside A L) :=
    h.sublist List.filter_sublist
  refine ⟨⟨h1.nodup, fun v hv => ?_, h1.chain⟩, ⟨h2.nodup, fun v hv => ?_, h2.chain⟩⟩
  · obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    have := (List.mem_filter.1 hp).2
    exact (by simpa using this : ∀ v ∈ p, v ∈ A) v hvp
  · obtain ⟨p, hp, hvp⟩ := List.mem_flatten.1 hv
    have hn : ¬ ∀ v ∈ p, v ∈ A := by simpa using (List.mem_filter.1 hp).2
    exact ((hU.path (h2.chain p hp)
      fun v hv => h2.sub v (List.mem_flatten.2 ⟨p, hp, hv⟩)).resolve_left hn) v hvp

lemma IsPack.append_disj (hL : IsPack G A L) (hM : IsPack G B M) (hd : Disjoint A B) :
    IsPack G (A ∪ B) (L ++ M) :=
  (hL.mono Finset.subset_union_left).append (hM.mono Finset.subset_union_right)
    fun v hv hv' => Finset.disjoint_left.1 hd (hL.sub v hv) (hM.sub v hv')

lemma IsFull.append_disj (hL : IsFull G A L) (hM : IsFull G B M) (hd : Disjoint A B) :
    IsFull G (A ∪ B) (L ++ M) := by
  refine ⟨hL.toIsPack.append_disj hM.toIsPack hd, fun v hv => ?_⟩
  rw [List.flatten_append, List.mem_append]
  exact (Finset.mem_union.1 hv).imp (hL.cover v) (hM.cover v)

lemma IsFull.inside (h : IsFull G (A ∪ B) L) (hU : DisjUnion G A B) :
    IsFull G A (inside A L) ∧ IsFull G B (outside A L) := by
  obtain ⟨h1, h2⟩ := h.toIsPack.inside hU
  have hm : ∀ v ∈ A ∪ B, v ∈ (BergeStrongDirectedCographs.inside A L).flatten ∨
      v ∈ (BergeStrongDirectedCographs.outside A L).flatten := by
    intro v hv
    rw [← List.mem_append, ← List.flatten_append, inside_outside_perm.flatten.mem_iff]
    exact h.cover v hv
  refine ⟨⟨h1, fun v hv => ?_⟩, ⟨h2, fun v hv => ?_⟩⟩
  · exact (hm v (Finset.mem_union_left _ hv)).resolve_right fun hv' =>
      Finset.disjoint_left.1 hU.disj hv (h2.sub v hv')
  · exact (hm v (Finset.mem_union_right _ hv)).resolve_left fun hv' =>
      Finset.disjoint_left.1 hU.disj (h1.sub v hv') hv

/-- Packs of the two sides combine; no condition on the arcs between them is needed. -/
theorem lam_disj_le (hd : Disjoint A B) (i j : ℕ) :
    lam G A i + lam G B j ≤ lam G (A ∪ B) (i + j) := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G A i
  obtain ⟨M, hM⟩ := exists_isMaxPack G B j
  have h := (hL.toIsPack.append_disj hM.toIsPack hd).le_lam (t := i + j) (by
    rw [List.length_append]; exact Nat.add_le_add hL.length_le hM.length_le)
  rwa [List.flatten_append, List.length_append, hL.eq_lam, hM.eq_lam] at h

/-- A maximum pack of a disjoint union splits into maximum packs at an optimal allocation. -/
lemma DisjUnion.maxPack_split (hU : DisjUnion G A B) (hL : IsMaxPack G (A ∪ B) t L) :
    ∃ i j, i + j = t ∧ IsMaxPack G A i (inside A L) ∧ IsMaxPack G B j (outside A L) ∧
      lam G (A ∪ B) t = lam G A i + lam G B j := by
  obtain ⟨h1, h2⟩ := hL.toIsPack.inside hU
  have hp := inside_outside_perm (A := A) (L := L)
  have hl := hp.length_eq
  have hc := hp.flatten.length_eq
  rw [List.length_append] at hl
  rw [List.flatten_append, List.length_append, hL.eq_lam] at hc
  have hle := hL.length_le
  have h3 := h1.le_lam le_rfl
  have l2 : (outside A L).length ≤ t - (inside A L).length := by omega
  have h4 := h2.le_lam l2
  have h5 := lam_disj_le (G := G) hU.disj (inside A L).length (t - (inside A L).length)
  have e : (inside A L).length + (t - (inside A L).length) = t := by omega
  rw [e] at h5
  exact ⟨_, _, e, ⟨h1, le_rfl, by omega⟩, ⟨h2, l2, by omega⟩, by omega⟩

/-- The packing formula of a disjoint union: some allocation attains the bound
`lam_disj_le`. -/
theorem exists_lam_disj (hU : DisjUnion G A B) (t : ℕ) :
    ∃ i j, i + j = t ∧ lam G (A ∪ B) t = lam G A i + lam G B j := by
  obtain ⟨L, hL⟩ := exists_isMaxPack G (A ∪ B) t
  obtain ⟨i, j, h1, -, -, h2⟩ := hU.maxPack_split hL
  exact ⟨i, j, h1, h2⟩

/-! ### Runs of a path after deleting `B` -/

/-- The runs left by deleting the vertices of `B` from a list. -/
def runs (B : Finset V) : List V → List (List V)
  | [] => [[]]
  | v :: l =>
    if v ∈ B then [] :: runs B l
    else match runs B l with
      | [] => [[v]]
      | r :: rs => (v :: r) :: rs

lemma length_runs (l : List V) : (runs B l).length = (l.filter (· ∈ B)).length + 1 := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v ∈ B
    · simp [runs, hv, ih]
    · rw [runs, ite_eq_right hv]
      cases h : runs B l with
      | nil => simp [h] at ih
      | cons r rs => simp [h] at ih; simp [hv, ih]

lemma flatten_runs (l : List V) : (runs B l).flatten = l.filter (· ∉ B) := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v ∈ B
    · simp [runs, hv, ih]
    · rw [runs, ite_eq_right hv]
      cases h : runs B l with
      | nil => simpa [h, hv] using ih
      | cons r rs => simp [h] at ih; simp [hv, ← ih]

lemma chain_runs {l : List V} (hc : l.IsChain G.Adj) :
    (∀ r ∈ runs B l, r.IsChain G.Adj) ∧
      ∀ r ∈ (runs B l).head?, ∀ x ∈ r.head?, x ∈ l.head? := by
  induction l with
  | nil => simp [runs]
  | cons v l ih =>
    obtain ⟨h1, h2⟩ := ih hc.of_cons
    by_cases hv : v ∈ B
    · rw [runs, ite_eq_left hv]
      exact ⟨fun r hr => (List.mem_cons.1 hr).elim (fun e => e ▸ by simp) (h1 r), by simp⟩
    · rw [runs, ite_eq_right hv]
      cases h : runs B l with
      | nil => simp
      | cons r rs =>
        rw [h] at h1 h2
        refine ⟨fun q hq => ?_, by simp⟩
        rcases List.mem_cons.1 hq with rfl | hq
        · rw [List.isChain_cons]
          refine ⟨fun y hy => ?_, h1 r (by simp)⟩
          exact (List.isChain_cons.1 hc).1 y (h2 r (by simp) y hy)
        · exact h1 q (by simp [hq])

/-- All runs of all paths of a pack. -/
def allRuns (B : Finset V) (L : List (List V)) : List (List V) := L.flatMap (runs B)

lemma length_allRuns :
    (allRuns B L).length = L.length + (L.flatten.filter (· ∈ B)).length := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [allRuns, List.flatMap_cons, List.length_append, List.flatten_cons,
      List.filter_append, List.length_cons, length_runs] at *
    omega

lemma flatten_allRuns : (allRuns B L).flatten = L.flatten.filter (· ∉ B) := by
  induction L with
  | nil => rfl
  | cons p L ih =>
    simp only [allRuns, List.flatMap_cons, List.flatten_append, List.flatten_cons,
      List.filter_append, flatten_runs] at *
    rw [ih]

lemma IsPack.allRuns (h : IsPack G (A ∪ B) L) : IsPack G A (allRuns B L) := by
  refine ⟨by rw [flatten_allRuns]; exact h.nodup.filter _, fun v hv => ?_, fun r hr => ?_⟩
  · rw [flatten_allRuns, List.mem_filter] at hv
    exact (Finset.mem_union.1 (h.sub v hv.1)).resolve_right (by simpa using hv.2)
  · obtain ⟨p, hp, hr⟩ := List.mem_flatMap.1 hr
    exact (chain_runs (h.chain p hp)).1 r hr

lemma IsPack.cov_allRuns :
    (BergeStrongDirectedCographs.allRuns B L).flatten.length +
      (L.flatten.filter (· ∈ B)).length = L.flatten.length := by
  rw [flatten_allRuns]
  generalize L.flatten = l
  induction l with
  | nil => rfl
  | cons v l ih =>
    by_cases hv : v ∈ B <;> simp [hv] at ih ⊢ <;> omega

lemma IsPack.toFinset_filter (h : IsPack G S L) :
    (L.flatten.filter (· ∈ B)).toFinset.card = (L.flatten.filter (· ∈ B)).length :=
  List.toFinset_card_of_nodup (h.nodup.filter _)

lemma IsPack.filter_le (h : IsPack G S L) : (L.flatten.filter (· ∈ B)).length ≤ B.card := by
  rw [← h.toFinset_filter]
  refine Finset.card_le_card fun v hv => ?_
  simpa using (List.mem_filter.1 (List.mem_toFinset.1 hv)).2

/-! ### Weaving runs of `A` with separators from `B` -/

/-- Place the members of the first list between consecutive lists of the second one. -/
def weave : List V → List (List V) → List V
  | _, [] => []
  | [], q :: _ => q
  | b :: bs, q :: qs => q ++ b :: weave bs qs

lemma weave_perm : ∀ {bs : List V} {qs : List (List V)}, qs.length = bs.length + 1 →
    (weave bs qs).Perm (qs.flatten ++ bs)
  | _, [], h => by simp at h
  | [], [q], _ => by simp [weave]
  | [], _ :: _ :: _, h => by simp at h
  | b :: bs, q :: qs, h => by
    have ih := weave_perm (bs := bs) (qs := qs) (by simpa using h)
    simp only [weave, List.flatten_cons, List.append_assoc]
    exact List.Perm.append_left q ((ih.cons b).trans List.perm_middle.symm)

lemma BiJoin.weave (hJ : BiJoin G A B) : ∀ {bs : List V} {qs : List (List V)},
    qs.length = bs.length + 1 → (∀ b ∈ bs, b ∈ B) → (∀ q ∈ qs, q.IsChain G.Adj) →
    (∀ q ∈ qs, ∀ v ∈ q, v ∈ A) → (∀ q ∈ qs.dropLast, q ≠ []) →
    (weave bs qs).IsChain G.Adj ∧ ∀ x ∈ (weave bs qs).head?, x ∈ A
  | _, [], h, _, _, _, _ => by simp at h
  | [], q :: qs, _, _, hc, hA, _ => by
    refine ⟨hc q (by simp), fun x hx => hA q (by simp) x ?_⟩
    exact List.mem_of_head? hx
  | b :: bs, [q], h, _, _, _, _ => by simp at h
  | b :: bs, q :: q' :: qs, h, hB, hc, hA, hn => by
    obtain ⟨h1, h2⟩ := BiJoin.weave hJ (bs := bs) (qs := q' :: qs) (by simpa using h)
      (fun x hx => hB x (by simp [hx])) (fun x hx => hc x (List.mem_cons_of_mem _ hx))
      (fun x hx => hA x (List.mem_cons_of_mem _ hx))
      (fun x hx => hn x (by rw [List.dropLast_cons_cons]; exact List.mem_cons_of_mem _ hx))
    have hb := hB b (by simp)
    have hq := hn q (by simp)
    rw [BergeStrongDirectedCographs.weave]
    constructor
    · rw [List.isChain_append, List.isChain_cons]
      refine ⟨hc q (by simp), ⟨fun y hy => hJ.back y (h2 y hy) b hb, h1⟩, fun x hx y hy => ?_⟩
      have hy' : b = y := by simpa using hy
      subst hy'
      exact hJ.fwd x (hA q (by simp) x (List.mem_of_getLast? hx)) b hb
    · intro x hx
      rw [List.head?_append_of_ne_nil _ hq] at hx
      exact hA q (by simp) x (List.mem_of_head? hx)

/-- Cut the paths of a pack further until there are exactly `n` nonempty ones. -/
lemma IsPack.exists_refine (h : IsPack G S L) (hne : ∀ p ∈ L, p ≠ []) {n : ℕ}
    (h1 : L.length ≤ n) (h2 : n ≤ L.flatten.length) :
    ∃ M, IsPack G S M ∧ (∀ p ∈ M, p ≠ []) ∧ M.length = n ∧ M.flatten = L.flatten := by
  induction n, h1 using Nat.le_induction with
  | base => exact ⟨L, h, hne, rfl, rfl⟩
  | succ n _ ih =>
    obtain ⟨M, h3, h4, h5, h6⟩ := ih (by omega)
    have hex : ∃ p ∈ M, 2 ≤ p.length := by
      by_contra hcon
      push Not at hcon
      have : M.flatten.length ≤ M.length := by
        clear h3 h4 h5 h6
        induction M with
        | nil => simp
        | cons p M ih =>
          have := hcon p (by simp)
          have := ih fun q hq => hcon q (by simp [hq])
          simp only [List.flatten_cons, List.length_append, List.length_cons]
          omega
      rw [h6] at this
      omega
    obtain ⟨p, hp, hl⟩ := hex
    obtain ⟨s, t, rfl⟩ := List.append_of_mem hp
    obtain ⟨x, l, rfl⟩ : ∃ x l, p = x :: l := by
      cases p with
      | nil => simp at hl
      | cons x l => exact ⟨x, l, rfl⟩
    have hf : (s ++ [x] :: l :: t).flatten = (s ++ (x :: l) :: t).flatten := by simp
    refine ⟨s ++ [x] :: l :: t, ⟨hf ▸ h3.nodup, hf ▸ h3.sub, fun q hq => ?_⟩, fun q hq => ?_,
      ?_, hf.trans h6⟩
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | rfl | hq
      · exact h3.chain q (by simp [hq])
      · simp
      · exact (h3.chain (x :: q) (by simp)).of_cons
      · exact h3.chain q (by simp [hq])
    · simp only [List.mem_append, List.mem_cons] at hq
      rcases hq with hq | rfl | rfl | hq
      · exact h4 q (by simp [hq])
      · simp
      · rintro rfl; simp at hl
      · exact h4 q (by simp [hq])
    · simp only [List.length_append, List.length_cons] at h5 ⊢
      omega

/-- The join construction: a pack of `A` with at most `t + |B|` paths covering at least
`|B| - 1` vertices extends by all of `B` to a pack of `A ∨ B` with at most `t` paths. -/
lemma BiJoin.construct (hJ : BiJoin G A B) (ht : 1 ≤ t) (hM : IsPack G A M)
    (hl : M.length ≤ t + B.card) (hb : B.card ≤ M.flatten.length + 1) :
    ∃ L, IsPack G (A ∪ B) L ∧ L.length ≤ t ∧ L.flatten.Perm (M.flatten ++ B.toList) := by
  have hf0 : (M.filter fun p => !p.isEmpty).flatten = M.flatten := List.flatten_filter_not_isEmpty
  have hM0 : IsPack G A (M.filter fun p => !p.isEmpty) := hM.sublist List.filter_sublist
  have hl0 := (List.length_filter_le (fun p : List V => !p.isEmpty) M).trans hl
  have hn0 : ∀ p ∈ M.filter fun p => !p.isEmpty, p ≠ [] := by
    intro p hp
    simpa using (List.mem_filter.1 hp).2
  rw [← hf0] at hb ⊢
  clear hf0 hl hM
  generalize M.filter (fun p => !p.isEmpty) = M at *
  have hlc : M.length ≤ M.flatten.length := by
    clear hM0 hl0 hb
    induction M with
    | nil => simp
    | cons p M ih =>
      have := List.length_pos_iff.2 (hn0 p (by simp))
      have := ih fun q hq => hn0 q (by simp [hq])
      simp only [List.flatten_cons, List.length_append, List.length_cons]
      omega
  have hBl : B.toList.length = B.card := Finset.length_toList B
  have hBm : ∀ b ∈ B.toList, b ∈ B := fun b hb => Finset.mem_toList.1 hb
  -- it suffices to control the chains and the coverage
  have fin : ∀ L : List (List V), (∀ p ∈ L, p.IsChain G.Adj) →
      L.flatten.Perm (M.flatten ++ B.toList) → IsPack G (A ∪ B) L := by
    intro L hc hp
    refine ⟨?_, fun v hv => ?_, hc⟩
    · rw [hp.nodup_iff, List.nodup_append]
      refine ⟨hM0.nodup, B.nodup_toList, fun a ha b hb hab => ?_⟩
      exact Finset.disjoint_left.1 hJ.disj (hM0.sub a ha) (hab ▸ hBm b hb)
    · rw [hp.mem_iff, List.mem_append] at hv
      exact Finset.mem_union.2 (hv.imp (hM0.sub v) (hBm v))
  by_cases hz : B.card + 1 ≤ M.flatten.length
  · obtain ⟨N, h1, h2, h3, h4⟩ := hM0.exists_refine hn0
      (n := max M.length (B.card + 1)) (le_max_left _ _) (by omega)
    have hlen : (N.take (B.card + 1)).length = B.toList.length + 1 := by
      rw [List.length_take]; omega
    have hsub : ∀ q ∈ N.take (B.card + 1), q ∈ N := fun q hq => List.mem_of_mem_take hq
    have hw := hJ.weave hlen hBm (fun q hq => h1.chain q (hsub q hq))
      (fun q hq v hv => h1.sub v (List.mem_flatten.2 ⟨q, hsub q hq, hv⟩))
      (fun q hq => h2 q (hsub q (List.mem_of_mem_dropLast hq)))
    have hp : (BergeStrongDirectedCographs.weave B.toList (N.take (B.card + 1)) ::
        N.drop (B.card + 1)).flatten.Perm (M.flatten ++ B.toList) := by
      rw [List.flatten_cons, ← h4]
      refine ((weave_perm hlen).append_right _).trans ?_
      conv_rhs => rw [← List.take_append_drop (B.card + 1) N, List.flatten_append]
      rw [List.append_assoc, List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
    refine ⟨_, fin _ (fun p hp => ?_) hp, ?_, hp⟩
    · rcases List.mem_cons.1 hp with rfl | hp
      · exact hw.1
      · exact h1.chain p (List.mem_of_mem_drop hp)
    · rw [List.length_cons, List.length_drop]
      omega
  · -- one path suffices: all vertices of `A` are singled out and separated
    obtain ⟨N, h1, h2, h3, h4⟩ := hM0.exists_refine hn0 (n := M.flatten.length) hlc le_rfl
    suffices h : ∃ p : List V, p.IsChain G.Adj ∧ p.Perm (M.flatten ++ B.toList) by
      obtain ⟨p, hc, hp⟩ := h
      have hp' : [p].flatten.Perm (M.flatten ++ B.toList) := by simpa using hp
      exact ⟨[p], fin _ (by simpa using hc) hp', by simpa using ht, hp'⟩
    cases hB : B.toList with
    | nil =>
      have : M.flatten = [] := by
        rw [hB] at hBl
        simp only [List.length_nil] at hBl
        exact List.length_eq_zero_iff.1 (by omega)
      exact ⟨[], by simp, by simp [this]⟩
    | cons b bs =>
      rw [hB] at hBl hBm
      simp only [List.length_cons] at hBl
      have hbB := hBm b (by simp)
      have key : ∀ qs : List (List V), qs.length = bs.length + 1 →
          (∀ q ∈ qs, q.IsChain G.Adj) → (∀ q ∈ qs, ∀ v ∈ q, v ∈ A) →
          (∀ q ∈ qs.dropLast, q ≠ []) → qs.flatten = M.flatten →
          ∃ p : List V, p.IsChain G.Adj ∧ p.Perm (M.flatten ++ b :: bs) := by
        intro qs hq1 hq2 hq3 hq4 hq5
        have hw := hJ.weave hq1 (fun x hx => hBm x (by simp [hx])) hq2 hq3 hq4
        refine ⟨b :: BergeStrongDirectedCographs.weave bs qs, ?_, ?_⟩
        · rw [List.isChain_cons]
          exact ⟨fun y hy => hJ.back y (hw.2 y hy) b hbB, hw.1⟩
        · rw [← hq5]
          exact ((weave_perm hq1).cons b).trans List.perm_middle.symm
      have hsub : ∀ q ∈ N, ∀ v ∈ q, v ∈ A := fun q hq v hv =>
        h1.sub v (List.mem_flatten.2 ⟨q, hq, hv⟩)
      by_cases hzb : M.flatten.length = B.card
      · exact key N (by omega) h1.chain hsub
          (fun q hq => h2 q (List.mem_of_mem_dropLast hq)) h4
      · refine key (N ++ [[]]) (by simp; omega) ?_ ?_ ?_ (by simp [h4])
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact h1.chain q hq
          · simp at hq; simp [hq]
        · intro q hq
          rcases List.mem_append.1 hq with hq | hq
          · exact hsub q hq
          · simp at hq; simp [hq]
        · rw [List.dropLast_concat]
          exact h2

lemma BiJoin.card_le_lam (hb : B.card ≤ A.card + 1) (ht : 1 ≤ t) :
    B.card ≤ lam G A (t + B.card) + 1 := by
  have := min_le_lam (G := G) (S := A) (t := t + B.card)
  omega

/-- The packing formula of a bidirected join. The budget `t = 0` is excluded. -/
theorem BiJoin.lam_eq (hJ : BiJoin G A B) (hb : B.card ≤ A.card + 1) (ht : 1 ≤ t) :
    lam G (A ∪ B) t = B.card + lam G A (t + B.card) := by
  apply le_antisymm
  · obtain ⟨L, hL⟩ := exists_isMaxPack G (A ∪ B) t
    have h1 := hL.toIsPack.filter_le (B := B)
    have h2 := hL.toIsPack.allRuns.le_lam (t := t + B.card) (by
      rw [length_allRuns]; exact Nat.add_le_add hL.length_le h1)
    have h3 := IsPack.cov_allRuns (B := B) (L := L)
    rw [← hL.eq_lam]
    omega
  · obtain ⟨M, hM⟩ := exists_isMaxPack G A (t + B.card)
    obtain ⟨L, h1, h2, h3⟩ := hJ.construct ht hM.toIsPack hM.length_le
      (by rw [hM.eq_lam]; exact BiJoin.card_le_lam hb ht)
    have h4 := h1.le_lam h2
    rw [h3.length_eq, List.length_append, hM.eq_lam, Finset.length_toList] at h4
    omega

/-- A maximum pack of a bidirected join contains all of `B`, and its `A`-runs form a maximum
`(t + |B|)`-pack of `A`. -/
lemma BiJoin.maxPack_runs (hJ : BiJoin G A B) (hb : B.card ≤ A.card + 1) (ht : 1 ≤ t)
    (hL : IsMaxPack G (A ∪ B) t L) :
    (∀ b ∈ B, b ∈ L.flatten) ∧ IsMaxPack G A (t + B.card) (allRuns B L) := by
  have h1 := hL.toIsPack.filter_le (B := B)
  have hl : (allRuns B L).length ≤ t + B.card := by
    rw [length_allRuns]; exact Nat.add_le_add hL.length_le h1
  have h2 := hL.toIsPack.allRuns.le_lam hl
  have h3 := IsPack.cov_allRuns (B := B) (L := L)
  have h4 := hJ.lam_eq hb ht
  have h5 := hL.eq_lam
  refine ⟨fun b hbB => ?_, hL.toIsPack.allRuns, hl, by omega⟩
  have hsub : (L.flatten.filter (· ∈ B)).toFinset ⊆ B := fun v hv => by
    simpa using (List.mem_filter.1 (List.mem_toFinset.1 hv)).2
  have heq := Finset.eq_of_subset_of_card_le hsub (by rw [hL.toIsPack.toFinset_filter]; omega)
  rw [← heq, List.mem_toFinset, List.mem_filter] at hbB
  exact hbB.1

end BergeStrongDirectedCographs
