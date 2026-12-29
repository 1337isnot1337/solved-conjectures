import Conjectures.EdgeCriticalTreeTriples.Clone
import Conjectures.EdgeCriticalTreeTriples.Core

/-!
# Extremal triple systems of a bounded template form
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The pairs of `C` that form a triple with `z`. -/
def prof (H : Finset (Finset V)) (C : Finset V) (z : V) : Finset (Finset V) :=
  {e ∈ powersetCard 2 C | insert z e ∈ H}

/-- The pairs of `Z` that are not completed by all of `W`. -/
def missing (H : Finset (Finset V)) (W Z : Finset V) : Finset (Finset V) :=
  {e ∈ powersetCard 2 Z | ∃ w ∈ W, insert w e ∉ H}

omit [Fintype V] in
/-- Counting by the number of vertices outside `C`. -/
lemma card_add_missing_le {H : Finset (Finset V)} (hH : IsTripleSystem H) {W C Z : Finset V}
    (hZ : ∀ v, v ∉ C → v ∈ Z)
    (htwo : ∀ x z y, {x, z, y} ∈ H → z ∈ Z → y ∈ Z → x ∈ W) :
    #H + #(missing H W Z) ≤ #{h ∈ H | h ⊆ C} + ∑ z ∈ Z, #(prof H C z) + #W * (#Z).choose 2 := by
  have h1 : H ⊆ {h ∈ H | h ⊆ C} ∪ (Z.biUnion fun z => (prof H C z).image (insert z)) ∪
      W.biUnion fun w => ({e ∈ powersetCard 2 Z | insert w e ∈ H}).image (insert w) := by
    intro h hh
    by_cases hC : h ⊆ C
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hh, hC⟩))
    obtain ⟨z, hz, hzC⟩ := not_subset.1 hC
    obtain ⟨a, b, rfl⟩ := exists_eq_triple₁ hH hh hz
    obtain ⟨n1, n2, n3⟩ := triple_ne hH hh
    have hzZ := hZ z hzC
    by_cases ha : a ∈ C
    · by_cases hb : b ∈ C
      · refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨z, hzZ, mem_image.2
          ⟨{a, b}, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair n3⟩, hh⟩, rfl⟩⟩))
        simp [insert_subset_iff, ha, hb]
      · have e : ({z, a, b} : Finset V) = {a, z, b} := Finset.insert_comm _ _ _
        rw [e] at hh ⊢
        refine mem_union_right _ (mem_biUnion.2 ⟨a, htwo _ _ _ hh hzZ (hZ b hb), mem_image.2
          ⟨{z, b}, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair n2⟩, hh⟩, rfl⟩⟩)
        simp [insert_subset_iff, hzZ, hZ b hb]
    · have e : ({z, a, b} : Finset V) = {b, z, a} := by
        rw [Finset.pair_comm, Finset.insert_comm]
      rw [e] at hh ⊢
      refine mem_union_right _ (mem_biUnion.2 ⟨b, htwo _ _ _ hh hzZ (hZ a ha), mem_image.2
        ⟨{z, a}, mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair n1⟩, hh⟩, rfl⟩⟩)
      simp [insert_subset_iff, hzZ, hZ a ha]
  have h2 : #(missing H W Z) ≤ ∑ w ∈ W, #{e ∈ powersetCard 2 Z | ¬ insert w e ∈ H} := by
    refine (card_le_card fun e he => ?_).trans card_biUnion_le
    obtain ⟨he, w, hw, h⟩ := mem_filter.1 he
    exact mem_biUnion.2 ⟨w, hw, mem_filter.2 ⟨he, h⟩⟩
  have h3 : ∑ w ∈ W, #{e ∈ powersetCard 2 Z | insert w e ∈ H} +
      ∑ w ∈ W, #{e ∈ powersetCard 2 Z | ¬ insert w e ∈ H} = #W * (#Z).choose 2 := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun w _ => ?_
    rw [card_filter_add_card_filter_not, card_powersetCard]
  have h4 := (card_le_card h1).trans (card_union_le _ _)
  have h5 := card_union_le {h ∈ H | h ⊆ C} (Z.biUnion fun z => (prof H C z).image (insert z))
  have h6 : #(Z.biUnion fun z => (prof H C z).image (insert z)) ≤ ∑ z ∈ Z, #(prof H C z) :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  have h7 : #(W.biUnion fun w => ({e ∈ powersetCard 2 Z | insert w e ∈ H}).image (insert w)) ≤
      ∑ w ∈ W, #{e ∈ powersetCard 2 Z | insert w e ∈ H} :=
    card_biUnion_le.trans (sum_le_sum fun _ _ => card_image_le)
  omega

omit [Fintype V] in
/-- A set without large independent sets spans many pairs of `D`. -/
lemma many_pairs (D : Finset (Finset V)) (h : ℕ) (d : ℕ) : ∀ S : Finset V,
    (∀ Q ⊆ S, (∀ y ∈ Q, ∀ y' ∈ Q, y ≠ y' → {y, y'} ∉ D) → #Q < h) →
    d * #S ≤ #{e ∈ D | e ⊆ S} + d * d * h := by
  classical
  induction d with
  | zero => intro S _; simp
  | succ d ih =>
    intro S hS
    -- a maximal independent subset
    obtain ⟨I, hI, hmax⟩ := exists_max_image
      {Q ∈ S.powerset | ∀ y ∈ Q, ∀ y' ∈ Q, y ≠ y' → {y, y'} ∉ D} card ⟨∅, by simp⟩
    obtain ⟨hIS, hind⟩ := mem_filter.1 hI
    rw [mem_powerset] at hIS
    have hIh := hS I hIS hind
    have h1 := ih (S \ I) fun Q hQ hq => hS Q (hQ.trans sdiff_subset) hq
    have hex : ∀ z ∈ S \ I, ∃ y ∈ I, {z, y} ∈ D := by
      intro z hz
      obtain ⟨hzS, hzI⟩ := mem_sdiff.1 hz
      by_contra! hcon
      have h2 := hmax (insert z I) (mem_filter.2 ⟨mem_powerset.2 (insert_subset hzS hIS), ?_⟩)
      · rw [card_insert_of_notMem hzI] at h2; omega
      · intro y hy y' hy' hne
        rcases mem_insert.1 hy with rfl | hyI <;> rcases mem_insert.1 hy' with rfl | hyI'
        · exact absurd rfl hne
        · exact hcon y' hyI'
        · rw [Finset.pair_comm]; exact hcon y hyI
        · exact hind y hyI y' hyI' hne
    choose! g hgI hgD using hex
    have h3 : #(S \ I) ≤ #{e ∈ D | e ⊆ S ∧ ¬ e ⊆ S \ I} := by
      refine card_le_card_of_injOn (fun z => {z, g z}) (fun z hz => ?_) fun z hz z' hz' he => ?_
      · have hz : z ∈ S \ I := hz
        refine mem_filter.2 ⟨hgD z hz, ?_, fun h => ?_⟩
        · simp [insert_subset_iff, (mem_sdiff.1 hz).1, hIS (hgI z hz)]
        · exact (mem_sdiff.1 (h (by simp : g z ∈ _))).2 (hgI z hz)
      · have hz : z ∈ S \ I := hz
        have hz' : z' ∈ S \ I := hz'
        have he : ({z, g z} : Finset V) = {z', g z'} := he
        have : z ∈ ({z', g z'} : Finset V) := by rw [← he]; simp
        rcases mem_insert.1 this with h | h
        · exact h
        · rw [mem_singleton.1 h] at hz
          exact absurd (hgI z' hz') (mem_sdiff.1 hz).2
    have h4 : #{e ∈ D | e ⊆ S \ I} + #{e ∈ D | e ⊆ S ∧ ¬ e ⊆ S \ I} ≤ #{e ∈ D | e ⊆ S} := by
      rw [← card_union_of_disjoint]
      · refine card_le_card fun e he => ?_
        rcases mem_union.1 he with he | he
        · exact mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.trans sdiff_subset⟩
        · exact mem_filter.2 ⟨(mem_filter.1 he).1, (mem_filter.1 he).2.1⟩
      · rw [disjoint_left]; intro e h h'
        exact (mem_filter.1 h').2.2 (mem_filter.1 h).2
    have h5 : #S = #(S \ I) + #I := (card_sdiff_add_card_eq_card hIS).symm
    have h6 : (d + 1) * #I ≤ (d + 1) * h := Nat.mul_le_mul_left _ hIh.le
    have h7 : (d + 1) * (d + 1) * h = d * d * h + d * h + (d + 1) * h := by ring
    have h8 : (d + 1) * #S = d * #(S \ I) + #(S \ I) + (d + 1) * #I := by rw [h5]; ring
    have h9 : 0 ≤ d * h := Nat.zero_le _
    omega

lemma choose_le_pow' (n k : ℕ) : n.choose k ≤ n ^ k := by
  refine le_trans ?_ (Nat.descFactorial_le_pow n k)
  rw [Nat.descFactorial_eq_factorial_mul_choose]
  exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos k)

omit [Fintype V] in
lemma card_prof_le (H : Finset (Finset V)) (C : Finset V) (z : V) : #(prof H C z) ≤ #C ^ 2 :=
  ((card_le_card (filter_subset _ _)).trans_eq (card_powersetCard _ _)).trans (choose_le_pow' _ _)

omit [Fintype V] in
lemma card_inside_le_pow {H : Finset (Finset V)} (hH : IsTripleSystem H) (C : Finset V) :
    #{h ∈ H | h ⊆ C} ≤ #C ^ 3 := by
  refine (card_le_card (t := powersetCard 3 C) fun h hh => ?_).trans
    ((card_powersetCard _ _).le.trans (choose_le_pow' _ _))
  exact mem_powersetCard.2 ⟨(mem_filter.1 hh).2, hH h (mem_filter.1 hh).1⟩

variable {α : Type*} [Fintype α] {T : SimpleGraph α} [DecidableRel T.Adj]

omit [Fintype V] [DecidableEq V] in
/-- The expansion of a tree has at least one vertex. -/
lemma expansion_pos {H : Finset (Finset V)} (hfree : ExpansionFree T H) :
    0 < Fintype.card α + #T.edgeFinset := by
  by_contra hcon
  have hα : IsEmpty α := by rw [← Fintype.card_eq_zero_iff]; omega
  exact hfree.2 ⟨⟨fun v => v.elim (fun a => isEmptyElim a)
    fun e => isEmptyElim (Quot.out e.1).1, fun v => v.elim (fun a => isEmptyElim a)
    fun e => isEmptyElim (Quot.out e.1).1⟩, fun e => isEmptyElim (Quot.out e.1).1⟩

/-- In a system with the largest number of triples few pairs are missing. -/
theorem missing_le {H : Finset (Finset V)} (hfree : ExpansionFree T H) {W C : Finset V}
    (hWC : W ⊆ C) (htwo : ∀ x z y, {x, z, y} ∈ H → z ∈ Cᶜ → y ∈ Cᶜ → x ∈ W)
    (hex : #H = exTriples (Fintype.card V) T) (hlow : #W * (#Cᶜ).choose 2 ≤ #H) :
    let p := #C ^ 2
    #(missing H W Cᶜ) ≤ #C ^ 3 + p * (#C ^ 3 + 2 ^ p * ((p + 1) * (p + 1) *
      (Fintype.card α + #T.edgeFinset))) := by
  classical
  intro p
  have hh0 := expansion_pos hfree
  set h := Fintype.card α + #T.edgeFinset
  set Z := Cᶜ with hZ
  set D := missing H W Z
  have hcount := card_add_missing_le hfree.1 (W := W) (C := C) (Z := Z) (fun v hv => by simpa [hZ])
    htwo
  rw [show missing H W Z = D from rfl] at hcount
  have he0 := card_inside_le_pow hfree.1 C
  have hn : #C + #Z = Fintype.card V := card_add_card_compl C
  let cls : Finset (Finset V) → Finset V := fun P => {z ∈ Z | prof H C z = P}
  let U : Finset (Finset V) → Prop := fun P =>
    ∃ Q ⊆ cls P, (∀ y ∈ Q, ∀ y' ∈ Q, y ≠ y' → {y, y'} ∉ D) ∧ h ≤ #Q
  let Pr : Finset (Finset (Finset V)) := (powersetCard 2 C).powerset
  have hP : #Pr ≤ 2 ^ p := by
    rw [card_powerset, card_powersetCard]
    exact Nat.pow_le_pow_right (by norm_num) (choose_le_pow' _ _)
  -- a usable profile can be used everywhere
  have huse : ∀ P, U P → #{h ∈ H | h ⊆ C} + #P * #Z + #W * (#Z).choose 2 ≤ #H := by
    rintro P ⟨Q, hQ, hind, hQh⟩
    obtain ⟨q, hq⟩ := card_pos.1 (hh0.trans_le hQh)
    have hPq := (mem_filter.1 (hQ hq)).2
    rw [hex, ← hn]
    refine clone_bound hfree hWC (Q := Q) ?_ hQh (F := P) ?_ ?_ ?_ _
    · rw [disjoint_left]; intro v hv
      simpa [hZ] using (mem_filter.1 (hQ hv)).1
    · intro e he
      rw [← hPq] at he
      exact mem_powersetCard.1 (mem_filter.1 he).1
    · intro e he y hy
      rw [← (mem_filter.1 (hQ hy)).2] at he
      exact (mem_filter.1 he).2
    · intro w hw y hy y' hy' hne
      by_contra hcon
      refine hind y hy y' hy' hne (mem_filter.2 ⟨mem_powersetCard.2 ⟨?_, card_pair hne⟩, w, hw,
        hcon⟩)
      simp [insert_subset_iff, (mem_filter.1 (hQ hy)).1, (mem_filter.1 (hQ hy')).1]
  have hUP : ∀ P, U P → P ∈ Pr := by
    rintro P ⟨Q, hQ, -, hQh⟩
    obtain ⟨q, hq⟩ := card_pos.1 (hh0.trans_le hQh)
    exact mem_powerset.2 ((mem_filter.1 (hQ hq)).2 ▸ filter_subset _ _)
  -- the largest usable profile
  obtain ⟨f, hf1, hf2⟩ : ∃ f, #D + f * #Z ≤ #C ^ 3 + ∑ z ∈ Z, #(prof H C z) ∧
      ∀ P, U P → #P ≤ f := by
    by_cases hU : ({P ∈ Pr | U P}).Nonempty
    · obtain ⟨P, hP, hmax⟩ := exists_max_image _ card hU
      have h1 := huse P (mem_filter.1 hP).2
      refine ⟨#P, by omega, fun P' hP' => ?_⟩
      exact hmax P' (mem_filter.2 ⟨hUP P' hP', hP'⟩)
    · exact ⟨0, by omega, fun P hP => absurd ⟨P, mem_filter.2 ⟨hUP P hP, hP⟩⟩ hU⟩
  -- the vertices with unusable profiles
  let R : Finset V := {z ∈ Z | ¬ U (prof H C z)}
  have h1 : ∑ z ∈ Z, #(prof H C z) ≤ f * #Z + p * #R := by
    calc _ ≤ ∑ z ∈ Z, (f + if z ∈ R then p else 0) := by
          refine sum_le_sum fun z hz => ?_
          split_ifs with hzR
          · exact (card_prof_le H C z).trans (Nat.le_add_left _ _)
          · refine hf2 _ ?_
            by_contra hcon
            exact hzR (mem_filter.2 ⟨hz, hcon⟩)
      _ = _ := by
          rw [sum_add_distrib, sum_const, sum_ite_mem, inter_eq_right.2 (filter_subset _ _),
            sum_const, smul_eq_mul, smul_eq_mul, Nat.mul_comm, Nat.mul_comm p]
  have h2 : (p + 1) * #R ≤ #D + #Pr * ((p + 1) * (p + 1) * h) := by
    have e1 : #R = ∑ P ∈ {P ∈ Pr | ¬ U P}, #(cls P) := by
      rw [card_eq_sum_card_fiberwise (f := prof H C) (t := {P ∈ Pr | ¬ U P})]
      · refine sum_congr rfl fun P hP => ?_
        congr 1; ext z
        simp only [R, cls, mem_filter]
        constructor
        · rintro ⟨⟨a, -⟩, b⟩; exact ⟨a, b⟩
        · rintro ⟨a, b⟩; exact ⟨⟨a, by rw [b]; exact (mem_filter.1 hP).2⟩, b⟩
      · intro z hz
        exact mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), (mem_filter.1 hz).2⟩
    have e2 : ∑ P ∈ {P ∈ Pr | ¬ U P}, #{e ∈ D | e ⊆ cls P} ≤ #D := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.2 fun _ _ => filter_subset _ _)
      · intro P _ P' _ hne
        rw [Function.onFun, disjoint_left]
        intro e he he'
        obtain ⟨heD, he⟩ := mem_filter.1 he
        obtain ⟨y, hy⟩ := card_pos.1 (by
          rw [(mem_powersetCard.1 (mem_filter.1 heD).1).2]; norm_num : 0 < #e)
        exact hne ((mem_filter.1 (he hy)).2.symm.trans
          (mem_filter.1 ((mem_filter.1 he').2 hy)).2)
    calc (p + 1) * #R = ∑ P ∈ {P ∈ Pr | ¬ U P}, (p + 1) * #(cls P) := by rw [e1, mul_sum]
      _ ≤ ∑ P ∈ {P ∈ Pr | ¬ U P}, (#{e ∈ D | e ⊆ cls P} + (p + 1) * (p + 1) * h) := by
          refine sum_le_sum fun P hP => many_pairs D h (p + 1) _ fun Q hQ hind => ?_
          by_contra! hcon
          exact (mem_filter.1 hP).2 ⟨Q, hQ, hind, hcon⟩
      _ ≤ _ := by
          rw [sum_add_distrib, sum_const, smul_eq_mul]
          exact Nat.add_le_add e2 (Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _)))
  have h3 : #Pr * ((p + 1) * (p + 1) * h) ≤ 2 ^ p * ((p + 1) * (p + 1) * h) :=
    Nat.mul_le_mul_right _ hP
  have h4 : #R ≤ #C ^ 3 + 2 ^ p * ((p + 1) * (p + 1) * h) := by
    have : (p + 1) * #R = p * #R + #R := by ring
    omega
  have h5 := Nat.mul_le_mul_left p h4
  omega

/-- **An extremal system has the size of a bounded template**, with `a` core vertices, `e₀` triples
in the core and `f` triples at each further vertex. -/
theorem template_of {H : Finset (Finset V)} (hfree : ExpansionFree T H) {W C : Finset V}
    (hWC : W ⊆ C) (htwo : ∀ x z y, {x, z, y} ∈ H → z ∈ Cᶜ → y ∈ Cᶜ → x ∈ W)
    (hex : #H = exTriples (Fintype.card V) T) {m : ℕ} (hm : #(missing H W Cᶜ) ≤ m)
    (hn : #C + 2 * m + 2 ^ #C ^ 2 * (Fintype.card α + #T.edgeFinset) < Fintype.card V) :
    ∃ a e₀ f k : ℕ, a ≤ #C + 2 * m + 2 ^ #C ^ 2 * (Fintype.card α + #T.edgeFinset) ∧
      e₀ ≤ a ^ 3 ∧ f ≤ a ^ 2 ∧ a + k = Fintype.card V ∧
      exTriples (Fintype.card V) T = e₀ + f * k + #W * k.choose 2 ∧
      ∀ k', e₀ + f * k' + #W * k'.choose 2 ≤ exTriples (a + k') T := by
  classical
  set h := Fintype.card α + #T.edgeFinset
  set D := missing H W Cᶜ with hD
  let X₁ : Finset V := D.biUnion id
  let cls : V → Finset V := fun z => {z' ∈ Cᶜ \ X₁ | prof H C z' = prof H C z}
  let X₂ : Finset V := {z ∈ Cᶜ \ X₁ | #(cls z) < h}
  have hX₁ : #X₁ ≤ 2 * m := by
    have : #X₁ ≤ #D * 2 := card_biUnion_le_card_mul _ _ _ fun e he =>
      (mem_powersetCard.1 (mem_filter.1 he).1).2.le
    omega
  have hX₂ : #X₂ ≤ 2 ^ #C ^ 2 * h := by
    have h1 : #X₂ ≤ h * #((powersetCard 2 C).powerset) := by
      refine card_le_mul_card_image_of_maps_to (f := prof H C)
        (fun z _ => mem_powerset.2 (filter_subset _ _)) _ fun P _ => ?_
      by_cases hP : ({z ∈ X₂ | prof H C z = P}).Nonempty
      · obtain ⟨z, hz⟩ := hP
        obtain ⟨hzX, rfl⟩ := mem_filter.1 hz
        have hzc : #(cls z) < h := (mem_filter.1 hzX).2
        refine (card_le_card fun z' hz' => ?_).trans hzc.le
        obtain ⟨hz', he⟩ := mem_filter.1 hz'
        exact mem_filter.2 ⟨(mem_filter.1 hz').1, he⟩
      · rw [not_nonempty_iff_eq_empty.1 hP]; simp
    have h2 : #((powersetCard 2 C).powerset) ≤ 2 ^ #C ^ 2 := by
      rw [card_powerset, card_powersetCard]
      exact Nat.pow_le_pow_right (by norm_num) (choose_le_pow' _ _)
    rw [Nat.mul_comm]; exact h1.trans (Nat.mul_le_mul_left _ h2)
  let C' := C ∪ X₁ ∪ X₂
  have hC' : #C' ≤ #C + 2 * m + 2 ^ #C ^ 2 * h := by
    have h1 := card_union_le (C ∪ X₁) X₂
    have h2 := card_union_le C X₁
    change #(C ∪ X₁ ∪ X₂) ≤ _; omega
  have hcard : #C' + #C'ᶜ = Fintype.card V := card_add_card_compl C'
  have hmem : ∀ z, z ∈ C'ᶜ ↔ z ∈ Cᶜ \ X₁ ∧ z ∉ X₂ := by
    intro z; simp only [C', mem_compl, mem_union, mem_sdiff]; tauto
  have hZ : ∀ z ∈ C'ᶜ, z ∈ Cᶜ := fun z hz => (mem_sdiff.1 ((hmem z).1 hz).1).1
  -- no pair is missing outside the new core
  have hfullX : ∀ z ∈ C'ᶜ, ∀ y ∈ Cᶜ, z ≠ y → ∀ w ∈ W, {w, z, y} ∈ H := by
    intro z hz y hy hne w hw
    by_contra hcon
    refine (mem_sdiff.1 ((hmem z).1 hz).1).2 (mem_biUnion.2 ⟨{z, y}, mem_filter.2
      ⟨mem_powersetCard.2 ⟨?_, card_pair hne⟩, w, hw, hcon⟩, by simp⟩)
    simp [insert_subset_iff, hZ z hz, hy]
  have hWC' : W ⊆ C' := hWC.trans (subset_union_left.trans subset_union_left)
  -- the old profile determines the new one
  have hsame : ∀ y ∈ C'ᶜ, ∀ y' ∈ C'ᶜ, prof H C y' = prof H C y → ∀ e ∈ prof H C' y,
      insert y' e ∈ H := by
    intro y hy y' hy' hp e he
    obtain ⟨he, heH⟩ := mem_filter.1 he
    obtain ⟨heC, he2⟩ := mem_powersetCard.1 he
    by_cases hec : e ⊆ C
    · have : e ∈ prof H C y := mem_filter.2 ⟨mem_powersetCard.2 ⟨hec, he2⟩, heH⟩
      rw [← hp] at this
      exact (mem_filter.1 this).2
    · obtain ⟨x, hx, hxC⟩ := not_subset.1 hec
      obtain ⟨u, hu⟩ : ∃ u, e = {u, x} := by
        obtain ⟨a, b, -, rfl⟩ := card_eq_two.1 he2
        rcases mem_insert.1 hx with rfl | hx
        · exact ⟨b, Finset.pair_comm _ _⟩
        · rw [mem_singleton.1 hx]; exact ⟨a, rfl⟩
      subst hu
      have hxZ : x ∈ Cᶜ := mem_compl.2 hxC
      rw [Finset.insert_comm] at heH ⊢
      have huW := htwo u y x heH (hZ y hy) hxZ
      refine hfullX y' hy' x hxZ ?_ u huW
      rintro rfl
      exact mem_compl.1 hy' (heC (by simp))
  have hclone : ∀ y ∈ C'ᶜ, ∀ k', #{h ∈ H | h ⊆ C'} + #(prof H C' y) * k' + #W * k'.choose 2 ≤
      exTriples (#C' + k') T := by
    intro y hy k'
    have hy1 := (hmem y).1 hy
    have hbig : h ≤ #(cls y) := by
      by_contra! hcon
      exact hy1.2 (mem_filter.2 ⟨hy1.1, hcon⟩)
    have hcls : ∀ z ∈ cls y, z ∈ C'ᶜ := by
      intro z hz
      obtain ⟨hz1, hz2⟩ := mem_filter.1 hz
      refine (hmem z).2 ⟨hz1, fun h' => ?_⟩
      have := (mem_filter.1 h').2
      simp only [cls, hz2] at this hbig
      omega
    refine clone_bound hfree hWC' (Q := cls y) ?_ hbig (F := prof H C' y) ?_ ?_ ?_ k'
    · rw [disjoint_left]; intro v hv; exact mem_compl.1 (hcls v hv)
    · intro e he; exact mem_powersetCard.1 (mem_filter.1 he).1
    · intro e he z hz
      exact hsame y hy z (hcls z hz) (mem_filter.1 hz).2 e he
    · intro w hw z hz z' hz' hne
      exact hfullX z (hcls z hz) z' (hZ z' (hcls z' hz')) hne w hw
  obtain ⟨y, hy, hmax⟩ := exists_max_image C'ᶜ (fun y => #(prof H C' y))
    (card_pos.1 (by omega))
  have h1 := card_add_missing_le hfree.1 (W := W) (C := C') (Z := C'ᶜ) (fun v hv => by simpa)
    fun x z y h hz hy => htwo x z y h (hZ z hz) (hZ y hy)
  have h2 : ∑ z ∈ C'ᶜ, #(prof H C' z) ≤ #C'ᶜ * #(prof H C' y) := by
    rw [← smul_eq_mul]; exact sum_le_card_nsmul _ _ _ hmax
  have h3 := hclone y hy #C'ᶜ
  rw [hcard] at h3
  refine ⟨#C', #{h ∈ H | h ⊆ C'}, #(prof H C' y), #C'ᶜ, hC', card_inside_le_pow hfree.1 C',
    card_prof_le H C' y, hcard, ?_, hclone y hy⟩
  rw [Nat.mul_comm] at h2
  omega

end

end EdgeCriticalTreeTriples
