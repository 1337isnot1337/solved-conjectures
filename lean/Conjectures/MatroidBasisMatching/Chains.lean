import Conjectures.MatroidBasisMatching.Transfer
import Conjectures.MatroidBasisMatching.Ordinary

/-!
# The Erdős matching bound for unions of thresholds on a chain

`chain_bound`: a union of threshold families whose cores form a chain satisfies the Erdős bound as
soon as the union has no matching of size `p`.  No total-cost hypothesis is used.
-/

namespace MatroidBasisMatching

open Finset

section Extend

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Disjoint sets of size at most `r` extend to disjoint `r`-sets when `p * r ≤ n`. -/
theorem extend_disjoint {p r : ℕ} (hn : p * r ≤ Fintype.card V) (f : Fin p → Finset V)
    (hf : ∀ i, #(f i) ≤ r) (hd : Pairwise fun i j => Disjoint (f i) (f j)) :
    ∃ g : Fin p → Finset V, (∀ i, f i ⊆ g i) ∧ (∀ i, #(g i) = r) ∧
      Pairwise fun i j => Disjoint (g i) (g j) := by
  suffices h : ∀ s : Finset (Fin p), ∃ g : Fin p → Finset V, (∀ i, f i ⊆ g i) ∧
      (∀ i, #(g i) ≤ r) ∧ (∀ i ∈ s, #(g i) = r) ∧ Pairwise fun i j => Disjoint (g i) (g j) by
    obtain ⟨g, h1, _, h3, h4⟩ := h univ
    exact ⟨g, h1, fun i => h3 i (mem_univ i), h4⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨f, fun _ => subset_rfl, hf, by simp, hd⟩
  | insert a s ha ih =>
    obtain ⟨g, h1, h2, h3, h4⟩ := ih
    set Z := (univ.erase a).biUnion g with hZ
    have hZc : #Z + r ≤ Fintype.card V := by
      have h5 : #Z ≤ (p - 1) * r := by
        refine card_biUnion_le.trans ?_
        have := sum_le_card_nsmul (univ.erase a) (fun i => #(g i)) r fun i _ => h2 i
        rwa [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin, smul_eq_mul] at this
      have hp : 1 ≤ p := a.pos
      have : (p - 1) * r + r = p * r := by
        rw [show p = (p - 1) + 1 by omega, Nat.add_mul, Nat.add_sub_cancel]; ring
      omega
    have hsub : g a ⊆ Zᶜ := by
      intro x hx
      rw [mem_compl, hZ, mem_biUnion]
      rintro ⟨i, hi, hxi⟩
      exact disjoint_left.1 (h4 (ne_of_mem_erase hi)) hxi hx
    obtain ⟨W, hW1, hW2, hW3⟩ := exists_subsuperset_card_eq hsub (h2 a)
      (by rw [card_compl]; omega)
    have hWd : ∀ i, i ≠ a → Disjoint W (g i) := by
      intro i hi
      rw [disjoint_left]
      intro x hx hxi
      have := hW2 hx
      rw [mem_compl] at this
      exact this (mem_biUnion.2 ⟨i, mem_erase.2 ⟨hi, mem_univ i⟩, hxi⟩)
    refine ⟨Function.update g a W, fun i => ?_, fun i => ?_, fun i hi => ?_, fun i j hij => ?_⟩
    · by_cases h : i = a
      · subst h; rw [Function.update_self]; exact (h1 i).trans hW1
      · rw [Function.update_of_ne h]; exact h1 i
    · by_cases h : i = a
      · subst h; rw [Function.update_self, hW3]
      · rw [Function.update_of_ne h]; exact h2 i
    · by_cases h : i = a
      · subst h; rw [Function.update_self, hW3]
      · rw [Function.update_of_ne h]; exact h3 i ((mem_insert.1 hi).resolve_left h)
    · beta_reduce
      by_cases h : i = a
      · subst h; rw [Function.update_self, Function.update_of_ne hij.symm]; exact hWd j hij.symm
      · rw [Function.update_of_ne h]
        by_cases h' : j = a
        · subst h'; rw [Function.update_self]; exact (hWd i h).symm
        · rw [Function.update_of_ne h']; exact h4 hij

/-- `N` pairwise disjoint blocks inside `X`, each with the property `Q`. -/
def Packs (Q : Finset V → Prop) (N : ℕ) (X : Finset V) : Prop :=
  ∃ f : Fin N → Finset V, (Pairwise fun i j => Disjoint (f i) (f j)) ∧ ∀ i, f i ⊆ X ∧ Q (f i)

omit [Fintype V] [DecidableEq V] in
lemma Packs.nil (Q : Finset V → Prop) : Packs Q 0 ∅ :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

omit [Fintype V] in
lemma Packs.add_one {Q : Finset V → Prop} {N : ℕ} {X P : Finset V} (h : Packs Q N X)
    (hP : Q P) (hd : Disjoint P X) : Packs Q (N + 1) (X ∪ P) := by
  obtain ⟨f, hf, hf'⟩ := h
  refine ⟨Fin.cons P f, fun i j hij => ?_, fun i => ?_⟩
  · beta_reduce
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact absurd rfl hij
    · exact hd.mono_right (hf' j).1
    · exact (hd.mono_right (hf' i).1).symm
    · exact hf fun h => hij (congrArg Fin.succ h)
  · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · exact ⟨subset_union_right, hP⟩
    · exact ⟨(hf' i).1.trans subset_union_left, (hf' i).2⟩

omit [Fintype V] in
/-- Adding `a` blocks of size `t` inside the free part of a core `W`. -/
lemma Packs.add {Q : Finset V → Prop} {N t : ℕ} {X W : Finset V} (h : Packs Q N X)
    (hQ : ∀ P ⊆ W \ X, #P = t → Q P) (hX : X ⊆ W) : ∀ a, #X + a * t ≤ #W →
      ∃ X', X ⊆ X' ∧ X' ⊆ W ∧ #X' = #X + a * t ∧ Packs Q (N + a) X' := by
  intro a
  induction a with
  | zero => intro _; exact ⟨X, subset_rfl, hX, by simp, h⟩
  | succ a ih =>
    intro ha
    have e : (a + 1) * t = a * t + t := by ring
    obtain ⟨X', h0, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨P, hP1, hP2⟩ := exists_subset_card_eq (s := W \ X') (n := t)
      (by rw [card_sdiff_of_subset h1]; omega)
    have hd : Disjoint P X' := disjoint_sdiff_self_left.mono_left hP1
    refine ⟨X' ∪ P, h0.trans subset_union_left, union_subset h1 (hP1.trans sdiff_subset), ?_,
      h3.add_one (hQ P (hP1.trans (sdiff_subset_sdiff subset_rfl h0)) hP2) hd⟩
    rw [card_union_of_disjoint hd.symm]; omega

/-- Packed blocks extend to a matching. -/
lemma Packs.hasMatching {Q : Finset V → Prop} {r N p : ℕ} {X : Finset V} (h : Packs Q N X)
    (hp : p ≤ N) (hn : p * r ≤ Fintype.card V) (G : Finset (Finset V))
    (hQ : ∀ P, Q P → #P ≤ r ∧ ∀ B, P ⊆ B → #B = r → B ∈ G) : HasMatching G p := by
  obtain ⟨f, hf, hf'⟩ := h
  obtain ⟨g, g1, g2, g3⟩ := extend_disjoint (r := r) hn (fun i : Fin p => f (Fin.castLE hp i))
    (fun i => (hQ _ (hf' (Fin.castLE hp i)).2).1) (fun i j hij => hf (by simpa using hij))
  exact ⟨g, fun i => (hQ _ (hf' (Fin.castLE hp i)).2).2 _ (g1 i) (g2 i), g3⟩

end Extend

section SetRows

variable {V : Type*} [DecidableEq V]

/-- Number of `j`-subsets of `X` with the property `P`. -/
def row (P : Finset V → Prop) [DecidablePred P] (X : Finset V) (j : ℕ) : ℕ :=
  #{B ∈ powersetCard j X | P B}

lemma row_insert (P : Finset V → Prop) [DecidablePred P] {X : Finset V} {x : V} (hx : x ∉ X)
    (hP : ∀ B ⊆ X, P (insert x B) ↔ P B) : row P (insert x X) = adj (row P X) := by
  ext j
  rcases j with _ | j
  · rw [adj_zero, row, row, powersetCard_zero, powersetCard_zero]
  · rw [adj_succ, row, row, row, powersetCard_succ_insert hx, filter_union,
      card_union_of_disjoint]
    · congr 1
      refine (card_nbij (fun B => insert x B) ?_ ?_ ?_).symm
      · intro B hB
        simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq, mem_image] at *
        exact ⟨⟨B, hB.1, rfl⟩, (hP B hB.1.1).2 hB.2⟩
      · intro B hB C hC h
        simp only [coe_filter, mem_powersetCard, Set.mem_ofPred_eq] at hB hC
        beta_reduce at h
        rw [← erase_insert (fun h => hx (hB.1.1 h)), h, erase_insert (fun h => hx (hC.1.1 h))]
      · intro C hC
        simp only [coe_filter, mem_image, mem_powersetCard, Set.mem_ofPred_eq] at hC
        obtain ⟨⟨B, hB, rfl⟩, hC⟩ := hC
        exact ⟨B, by simpa [hB] using (hP B hB.1).1 hC, rfl⟩
    · refine (disjoint_left.2 fun B hB hB' => ?_)
      simp only [mem_filter, mem_image, mem_powersetCard] at hB hB'
      obtain ⟨⟨C, _, rfl⟩, _⟩ := hB'
      exact hx (hB.1.1 (mem_insert_self x C))

lemma row_extend (P : Finset V → Prop) [DecidablePred P] {X Y : Finset V} (hXY : X ⊆ Y)
    (hP : ∀ x, x ∉ X → ∀ B, P (insert x B) ↔ P B) : row P Y = adj^[#Y - #X] (row P X) := by
  suffices h : ∀ D : Finset V, Disjoint X D → row P (X ∪ D) = adj^[#D] (row P X) by
    have := h (Y \ X) disjoint_sdiff_self_right
    rwa [union_sdiff_of_subset hXY, card_sdiff_of_subset hXY] at this
  intro D
  induction D using Finset.induction_on with
  | empty => intro _; simp
  | insert x D hx ih =>
    intro hd
    rw [disjoint_insert_right] at hd
    rw [union_insert, row_insert P (by rw [mem_union]; tauto) fun B _ => hP x hd.1 B, ih hd.2,
      card_insert_of_notMem hx, Function.iterate_succ_apply']

/-- Avoiding the tests `(U 1, 1), …, (U s, s)`. -/
def Avoids (U : ℕ → Finset V) (s : ℕ) (B : Finset V) : Prop :=
  ∀ i ∈ Icc 1 s, #(B ∩ U i) < i

instance (U : ℕ → Finset V) (s : ℕ) : DecidablePred (Avoids U s) := fun B => by
  unfold Avoids; infer_instance

lemma avoids_insert {U : ℕ → Finset V} (hU : Monotone U) {s : ℕ} {x : V} (hx : x ∉ U s)
    (B : Finset V) : Avoids U s (insert x B) ↔ Avoids U s B := by
  unfold Avoids
  refine forall₂_congr fun i hi => ?_
  rw [insert_inter_of_notMem fun h => hx (hU (mem_Icc.1 hi).2 h)]

/-- One more test: the enlarged row is a lower bound for the true one. -/
lemma avoidRow_le_cons {U : ℕ → Finset V} (hU : Monotone U) {s a : ℕ} {L : List (ℕ × ℕ)}
    (hs : #(U s) ≤ coreSize L) (hmono : coreSize L ≤ coreSize ((a, s + 1) :: L))
    (ih : ∀ X, U s ⊆ X → #X = coreSize L → ∀ j, avoidRow L j ≤ row (Avoids U s) X j)
    (X : Finset V) (hX : U (s + 1) ⊆ X) (hXc : #X = coreSize ((a, s + 1) :: L)) (j : ℕ) :
    avoidRow ((a, s + 1) :: L) j ≤ row (Avoids U (s + 1)) X j := by
  obtain ⟨X', h1, h2, h3⟩ := exists_subsuperset_card_eq ((hU (Nat.le_add_right s 1)).trans hX) hs
    (by omega)
  have h4 := row_extend (Avoids U s) h2 fun x hx B => avoids_insert hU (fun h => hx (h1 h)) B
  rw [avoidRow, cut]
  split_ifs with hj
  swap
  · exact Nat.zero_le _
  change j < s + 1 at hj
  refine (iter_mono (ih X' h1 h3) _ j).trans ?_
  rw [← hXc, ← h3, ← h4]
  refine card_le_card fun B hB => ?_
  rw [mem_filter, mem_powersetCard] at *
  refine ⟨hB.1, fun i hi => ?_⟩
  rw [mem_Icc] at hi
  rcases Nat.lt_or_ge i (s + 1) with h | h
  · exact hB.2 i (by rw [mem_Icc]; omega)
  · obtain rfl : i = s + 1 := by omega
    exact (card_le_card inter_subset_left).trans_lt (by omega)

end SetRows

section Greedy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The greedy packing of the cores `U 1 ⊆ U 2 ⊆ …`, recorded as counts for each threshold. -/
def greedy (U : ℕ → Finset V) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | s + 1 => ((#(U (s + 1)) - packed (greedy U s)) / (s + 1), s + 1) :: greedy U s

omit [Fintype V] [DecidableEq V] in
lemma greedy_cons_valid (U : ℕ → Finset V) {r : ℕ} : ∀ s, s ≤ r → Valid r (greedy U s) ∧
    ∀ a, s + 1 ≤ r → Valid r ((a, s + 1) :: greedy U s) := by
  intro s
  induction s with
  | zero => intro _; exact ⟨trivial, fun a h => ⟨le_rfl, Or.inl rfl, h, trivial⟩⟩
  | succ s ih =>
    intro hs
    have h := (ih (by omega)).2 ((#(U (s + 1)) - packed (greedy U s)) / (s + 1)) hs
    exact ⟨h, fun a ha => ⟨Nat.le_succ _, Or.inr (Nat.lt_succ_self _), ha, h⟩⟩

omit [Fintype V] [DecidableEq V] in
lemma greedy_bounds {U : ℕ → Finset V} (hU : Monotone U) (h0 : U 0 = ∅) : ∀ s,
    packed (greedy U s) ≤ #(U s) ∧ #(U s) ≤ coreSize (greedy U s) := by
  intro s
  induction s with
  | zero => simp [greedy, packed, h0]
  | succ s ih =>
    have h1 := card_le_card (hU (Nat.le_add_right s 1))
    have h2 := Nat.div_mul_le_self (#(U (s + 1)) - packed (greedy U s)) (s + 1)
    have h3 := Nat.lt_div_mul_add (a := #(U (s + 1)) - packed (greedy U s)) (Nat.add_one_pos s)
    simp only [greedy, packed, coreSize, lastT]
    omega

/-- A block packed by the greedy procedure: a `t`-subset of `U t` with `1 ≤ t ≤ r`. -/
def IsBlock (U : ℕ → Finset V) (r : ℕ) (P : Finset V) : Prop :=
  ∃ t, 1 ≤ t ∧ t ≤ r ∧ #P = t ∧ P ⊆ U t

omit [Fintype V] in
lemma greedy_packs {U : ℕ → Finset V} (hU : Monotone U) (h0 : U 0 = ∅) {r : ℕ} : ∀ s, s ≤ r →
    ∃ X ⊆ U s, #X = packed (greedy U s) ∧ Packs (IsBlock U r) (total (greedy U s)) X := by
  intro s
  induction s with
  | zero => intro _; exact ⟨∅, empty_subset _, rfl, Packs.nil _⟩
  | succ s ih =>
    intro hs
    obtain ⟨X, h1, h2, h3⟩ := ih (by omega)
    have h4 := Nat.div_mul_le_self (#(U (s + 1)) - packed (greedy U s)) (s + 1)
    have h5 := (greedy_bounds hU h0 s).1.trans (card_le_card (hU (Nat.le_add_right s 1)))
    obtain ⟨X', -, g1, g2, g3⟩ := h3.add (t := s + 1) (W := U (s + 1))
      (fun P hP hPc => ⟨s + 1, by omega, hs, hPc, hP.trans sdiff_subset⟩)
      (h1.trans (hU (Nat.le_add_right s 1)))
      ((#(U (s + 1)) - packed (greedy U s)) / (s + 1)) (by omega)
    exact ⟨X', g1, by rw [g2, h2]; rfl, g3⟩

omit [Fintype V] in
lemma greedy_row {U : ℕ → Finset V} (hU : Monotone U) (h0 : U 0 = ∅) : ∀ s X, U s ⊆ X →
    #X = coreSize (greedy U s) → ∀ j, avoidRow (greedy U s) j ≤ row (Avoids U s) X j := by
  intro s
  induction s with
  | zero =>
    intro X _ hX j
    have : X = ∅ := card_eq_zero.1 hX
    subst this
    rcases j with _ | j
    · simp [greedy, avoidRow, unit0, row, Avoids]
    · simp [greedy, avoidRow, unit0]
  | succ s ih =>
    intro X hX hXc j
    have hv := ((greedy_cons_valid U (r := s + 1) s (by omega)).2
      ((#(U (s + 1)) - packed (greedy U s)) / (s + 1)) le_rfl)
    exact avoidRow_le_cons hU (greedy_bounds hU h0 s).2 (coreSize_sub hv).2 ih X hX hXc j

/-- **Canonical form of the chain theorem**: cores `U 1 ⊆ … ⊆ U r`, one for each threshold. -/
theorem canonical_chain_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ Fintype.card V)
    (U : ℕ → Finset V) (hU : Monotone U) (h0 : U 0 = ∅) (G : Finset (Finset V))
    (hG : ∀ B : Finset V, B ∈ G ↔ #B = r ∧ ∃ t, 1 ≤ t ∧ t ≤ r ∧ t ≤ #(B ∩ U t))
    (hno : ¬ HasMatching G p) : #G ≤ emcBound (Fintype.card V) r p := by
  have htot : total (greedy U r) ≤ p - 1 := by
    by_contra hcon
    obtain ⟨X, _, _, hX⟩ := greedy_packs hU h0 r le_rfl
    refine hno (hX.hasMatching (by omega) hn G ?_)
    rintro P ⟨t, h1, h2, h3, h4⟩
    exact ⟨by omega, fun B hPB hB => (hG B).2 ⟨hB, t, h1, h2,
      h3.symm.le.trans (card_le_card (subset_inter hPB h4))⟩⟩
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  set a₀ := (#(U (s + 1)) - packed (greedy U s)) / (s + 1) with ha₀
  have htot' : total (greedy U s) + a₀ ≤ p - 1 := htot
  clear_value a₀
  set a := p - 1 - total (greedy U s) with ha
  set L : List (ℕ × ℕ) := (a, s + 1) :: greedy U s with hL
  have hV : Valid (s + 1) L := (greedy_cons_valid U s (by omega)).2 a le_rfl
  have hVt : total L = p - 1 := by simp only [hL, total]; omega
  have hbig : #(U (s + 1)) ≤ coreSize L := by
    have h1 := (greedy_bounds hU h0 (s + 1)).2
    have h2 : a₀ * (s + 1) ≤ a * (s + 1) := Nat.mul_le_mul_right _ (by omega)
    refine h1.trans ?_
    simp only [hL, greedy, coreSize, packed, lastT, ← ha₀]; omega
  have hcore : coreSize L ≤ Fintype.card V := by
    have h1 := hV.packed_le
    have h2 : p * (s + 1) = (p - 1) * (s + 1) + (s + 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega]
      ring
    rw [hVt] at h1
    have h3 : lastT L = s + 1 := rfl
    rw [h3] at h1
    rw [coreSize, h3]; omega
  obtain ⟨X, hX1, -, hX2⟩ := exists_subsuperset_card_eq (subset_univ (U (s + 1))) hbig
    (by rwa [card_univ])
  have hrow := avoidRow_le_cons hU (greedy_bounds hU h0 s).2 (coreSize_sub hV).2
    (greedy_row hU h0 s) X hX1 hX2
  have hext := row_extend (Avoids U (s + 1)) (subset_univ X)
    fun x hx B => avoids_insert hU (fun h => hx (hX1 h)) B
  have havoid : avoidCount (Fintype.card V) (s + 1) L ≤ row (Avoids U (s + 1)) univ (s + 1) := by
    rw [hext, avoidCount, ← hX2, card_univ]
    exact iter_mono hrow _ _
  obtain ⟨t, ht1, ht2, ht3⟩ := exists_single (n := Fintype.card V) (r := s + 1) (c := p - 1)
    (by rwa [show p - 1 + 1 = p by omega]) (by omega) _ L rfl hV hVt
  have hsingle := avoidCount_single (n := Fintype.card V) (r := s + 1) (c := p - 1) ht1
    (F_core_le ht2 (by rw [show p - 1 + 1 = p by omega]; omega))
  rw [show p - 1 + 1 = p by omega] at hsingle
  have hsum : #G + row (Avoids U (s + 1)) univ (s + 1) ≤ (Fintype.card V).choose (s + 1) := by
    rw [← card_univ, ← card_powersetCard, row, ← card_union_of_disjoint]
    · refine card_le_card (union_subset (fun B hB => ?_) (filter_subset _ _))
      rw [mem_powersetCard]; exact ⟨subset_univ _, ((hG B).1 hB).1⟩
    · rw [disjoint_left]
      intro B hB hB'
      obtain ⟨_, t, h1, h2, h3⟩ := (hG B).1 hB
      exact absurd ((mem_filter.1 hB').2 t (mem_Icc.2 ⟨h1, h2⟩)) (not_lt.2 h3)
  refine le_trans ?_ (F_le_emcBound hp ht1 ht2 (by omega))
  omega

end Greedy

section Chain

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι]

/-- The union of the tests `(U i, t i)`: all `r`-sets with at least `t i` elements in `U i` for
some `i`. -/
def unionThr (r : ℕ) (U : ι → Finset V) (t : ι → ℕ) : Finset (Finset V) :=
  univ.biUnion fun i => Thr r (t i) (U i)

lemma mem_unionThr {r : ℕ} {U : ι → Finset V} {t : ι → ℕ} {B : Finset V} :
    B ∈ unionThr r U t ↔ #B = r ∧ ∃ i, t i ≤ #(B ∩ U i) := by
  simp [unionThr, mem_Thr]

/-- A matching-free union of tests has no test with threshold zero. -/
lemma one_le_threshold {p r : ℕ} (hn : p * r ≤ Fintype.card V) {U : ι → Finset V} {t : ι → ℕ}
    (hno : ¬ HasMatching (unionThr r U t) p) (i : ι) : 1 ≤ t i := by
  by_contra h
  obtain ⟨g, _, g2, g3⟩ := extend_disjoint (V := V) (r := r) hn (fun _ : Fin p => ∅)
    (by simp) (fun _ _ _ => by simp)
  exact hno ⟨g, fun j => mem_unionThr.2 ⟨g2 j, i, by omega⟩, g3⟩

/-- Cores of a chain collected by threshold: `stage s` is the largest core with threshold at most
`s`. -/
def stage (U : ι → Finset V) (t : ι → ℕ) (s : ℕ) : Finset V :=
  ({i | t i ≤ s} : Finset ι).biUnion U

omit [Fintype V] in
lemma stage_mono (U : ι → Finset V) (t : ι → ℕ) : Monotone (stage U t) := by
  intro a b hab
  refine biUnion_subset_biUnion_of_subset_left _ fun i hi => ?_
  rw [mem_filter] at *; exact ⟨hi.1, hi.2.trans hab⟩

omit [Fintype V] in
lemma stage_zero {U : ι → Finset V} {t : ι → ℕ} (ht : ∀ i, 1 ≤ t i) : stage U t 0 = ∅ := by
  have h : ({i | t i ≤ 0} : Finset ι) = ∅ := filter_eq_empty_iff.2 fun i _ => by
    have := ht i; omega
  rw [stage, h, biUnion_empty]

lemma mem_unionThr_stage {r : ℕ} {U : ι → Finset V} {t : ι → ℕ} (ht : ∀ i, 1 ≤ t i)
    (hchain : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i) (B : Finset V) :
    B ∈ unionThr r U t ↔ #B = r ∧ ∃ s, 1 ≤ s ∧ s ≤ r ∧ s ≤ #(B ∩ stage U t s) := by
  rw [mem_unionThr]
  refine and_congr_right fun hB => ⟨?_, ?_⟩
  · rintro ⟨i, hi⟩
    refine ⟨t i, ht i, hi.trans ((card_le_card inter_subset_left).trans hB.le), hi.trans ?_⟩
    exact card_le_card (inter_subset_inter_left
      (subset_biUnion_of_mem U (mem_filter.2 ⟨mem_univ i, le_rfl⟩)))
  · rintro ⟨s, hs, _, h⟩
    rcases ({i | t i ≤ s} : Finset ι).eq_empty_or_nonempty with he | hne
    · rw [stage, he] at h; simp at h; omega
    · obtain ⟨i, hi, hmax⟩ := exists_max_image _ (fun i => #(U i)) hne
      refine ⟨i, (mem_filter.1 hi).2.trans (h.trans (card_le_card (inter_subset_inter_left ?_)))⟩
      refine biUnion_subset.2 fun j hj => ?_
      rcases hchain i j with h' | h'
      · exact (eq_of_subset_of_card_le h' (hmax j hj)).symm.subset
      · exact h'

/-- **The chain theorem.**  Let `p ≥ 2`, `r ≥ 1` and `n ≥ p r`.  If the cores `U i` form a chain
under inclusion and the union of the tests `(U i, t i)` has no `p` pairwise disjoint members, then
it satisfies the Erdős bound. -/
theorem chain_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ Fintype.card V)
    (U : ι → Finset V) (t : ι → ℕ) (hchain : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i)
    (hno : ¬ HasMatching (unionThr r U t) p) :
    #(unionThr r U t) ≤ emcBound (Fintype.card V) r p := by
  have ht := one_le_threshold hn hno
  exact canonical_chain_bound hp hr hn (stage U t) (stage_mono U t) (stage_zero ht) _
    (mem_unionThr_stage ht hchain) hno

/-- Every subfamily of a matching-free union of tests on a chain satisfies the bound. -/
theorem chain_bound_subfamily {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hn : p * r ≤ Fintype.card V) (U : ι → Finset V) (t : ι → ℕ)
    (hchain : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i) (hno : ¬ HasMatching (unionThr r U t) p)
    (G : Finset (Finset V)) (hG : G ⊆ unionThr r U t) :
    #G ≤ emcBound (Fintype.card V) r p :=
  (card_le_card hG).trans (chain_bound hp hr hn U t hchain hno)

end Chain

end MatroidBasisMatching
