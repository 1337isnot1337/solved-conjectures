import Conjectures.MatroidBasisMatching.Chains
import Conjectures.MatroidBasisMatching.Covers

/-!
# Consequences of the chain theorem

The enlarged chains have no matching of size `p` (`enlarged_no_matching`), the chain bound is sharp
(`chain_bound_attained`), two tests with arbitrary cores satisfy the bound (`two_core_bound`), and
for `p = 2` a matching-free chain of tests lies inside one test of cost one
(`chain_cover_two`).
-/

namespace MatroidBasisMatching

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

section Enlarged

/-- Summation by parts: if the earlier partial sums of `d` are nonpositive and `t` is monotone, the
weighted sum is at least the last weight times the last partial sum. -/
lemma summation_by_parts {t : ℕ → ℤ} (ht : Monotone t) {d : ℕ → ℤ} : ∀ i,
    (∀ k ≤ i, ∑ j ∈ range k, d j ≤ 0) →
      t i * ∑ j ∈ range (i + 1), d j ≤ ∑ j ∈ range (i + 1), d j * t j := by
  intro i
  induction i with
  | zero => intro _; simp [mul_comm]
  | succ i ih =>
    intro h
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h (i + 1) le_rfl
    have h3 := ht (Nat.le_add_right i 1)
    rw [sum_range_succ _ (i + 1), sum_range_succ _ (i + 1)]
    nlinarith

/-- **The enlarged union has no large matching.**  Let the tests have thresholds `t 0 ≤ t 1 ≤ …`
with `t i ≥ 1`, nested cores, and counts `a i` with sum less than `p`.  If each core has at most
`S_i + t_i - 1` elements, where `S_i = ∑ j ≤ i, a j * t j`, then the union of the first `m` tests
has no `p` pairwise disjoint members. -/
theorem enlarged_no_matching {r p m : ℕ} (U : ℕ → Finset V) (t a : ℕ → ℕ) (hU : Monotone U)
    (ht : Monotone t) (ht1 : ∀ i, 1 ≤ t i) (ha : ∑ i ∈ range m, a i < p)
    (hcard : ∀ i < m, #(U i) ≤ ∑ j ∈ range (i + 1), a j * t j + t i - 1)
    (G : Finset (Finset V)) (hG : ∀ B ∈ G, ∃ i < m, B ∈ Thr r (t i) (U i)) :
    ¬ HasMatching G p := by
  rintro ⟨f, hf, hd⟩
  choose g hgm hg using fun j => hG (f j) (hf j)
  let b : ℕ → ℕ := fun i => #{j | g j = i}
  have hsum : ∀ i < m, ∑ j ∈ range (i + 1), b j * t j ≤ #(U i) := by
    intro i _
    calc ∑ j ∈ range (i + 1), b j * t j
        = ∑ j ∈ range (i + 1), ∑ x ∈ {x | g x = j}, t (g x) := by
          refine sum_congr rfl fun j _ => ?_
          rw [sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2], sum_const, smul_eq_mul]
      _ = ∑ x ∈ {x | g x ∈ range (i + 1)}, t (g x) := by
          rw [← sum_fiberwise_of_maps_to (s := ({x | g x ∈ range (i + 1)} : Finset (Fin p)))
            (t := range (i + 1)) (g := g) fun x hx => (mem_filter.1 hx).2]
          refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
          ext x
          simp only [mem_filter, mem_univ, true_and]
          exact ⟨fun h => ⟨h ▸ hj, h⟩, fun h => h.2⟩
      _ ≤ ∑ x ∈ {x | g x ∈ range (i + 1)}, #(f x ∩ U i) := by
          refine sum_le_sum fun x hx => (mem_Thr.1 (hg x)).2.trans (card_le_card ?_)
          have := mem_range.1 (mem_filter.1 hx).2
          exact inter_subset_inter_left (hU (by omega))
      _ = #(({x | g x ∈ range (i + 1)} : Finset (Fin p)).biUnion fun x => f x ∩ U i) := by
          rw [card_biUnion]
          intro x _ y _ hxy
          exact (hd hxy).mono inter_subset_left inter_subset_left
      _ ≤ #(U i) := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  have key : ∀ k ≤ m, ∑ j ∈ range k, ((b j : ℤ) - a j) ≤ 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      rcases k with _ | i
      · simp
      by_contra hcon
      have h1 := summation_by_parts (t := fun i => (t i : ℤ)) (fun x y h => by
        beta_reduce; exact_mod_cast ht h) (d := fun j => (b j : ℤ) - a j) i fun k hk' =>
          ih k (by omega) (by omega)
      have h2 : (t i : ℤ) * 1 ≤ t i * ∑ j ∈ range (i + 1), ((b j : ℤ) - a j) :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      have h3 := (hsum i (by omega)).trans (hcard i (by omega))
      have h4 : ∑ j ∈ range (i + 1), ((b j : ℤ) - a j) * t j =
          ((∑ j ∈ range (i + 1), b j * t j : ℕ) : ℤ) -
            ((∑ j ∈ range (i + 1), a j * t j : ℕ) : ℤ) := by
        push_cast; rw [← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
      have h5 := ht1 i
      beta_reduce at h1
      omega
  have hb : ∑ j ∈ range m, b j = p := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin p))) (f := g) (t := range m)
      (fun x _ => by simpa using hgm x)
    rw [card_univ, Fintype.card_fin] at this
    exact this.symm
  have h1 := key m le_rfl
  rw [sum_sub_distrib] at h1
  have h2 : (∑ j ∈ range m, (b j : ℤ)) = p := by exact_mod_cast hb
  have h3 : (∑ j ∈ range m, (a j : ℤ)) < p := by exact_mod_cast ha
  omega

/-- **Sharpness of the chain bound**: one of the single tests `(p - 1, 1)` and `(p r - 1, r)` has
no matching of size `p` and attains the bound. -/
theorem chain_bound_attained {p r : ℕ} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hn : p * r ≤ Fintype.card V + 1) :
    ∃ (U : Finset V) (t : ℕ), (t = 1 ∧ #U = p - 1 ∨ t = r ∧ #U = p * r - 1) ∧
      ¬ HasMatching (Thr r t U) p ∧ #(Thr r t U) = emcBound (Fintype.card V) r p := by
  have key : ∀ t, 1 ≤ t → t ≤ r → ∃ U : Finset V, #U = p * t - 1 ∧
      ¬ HasMatching (Thr r t U) p ∧ #(Thr r t U) = F p r t (Fintype.card V) := by
    intro t ht htr
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := p * t - 1)
      (by rw [card_univ]; exact F_core_le htr hn)
    refine ⟨U, hU, fun h => ?_, by rw [card_Thr, hU, F]⟩
    have h1 := h.mul_le
    have h2 : 1 * 1 ≤ p * t := Nat.mul_le_mul hp ht
    omega
  rw [emcBound_eq hp hr (by omega)]
  rcases le_total (F p r r (Fintype.card V)) (F p r 1 (Fintype.card V)) with h | h
  · obtain ⟨U, h1, h2, h3⟩ := key 1 le_rfl hr
    exact ⟨U, 1, Or.inl ⟨rfl, by simpa using h1⟩, h2, by rw [h3, max_eq_right h]⟩
  · obtain ⟨U, h1, h2, h3⟩ := key r hr le_rfl
    exact ⟨U, r, Or.inr ⟨rfl, h1⟩, h2, by rw [h3, max_eq_left h]⟩

end Enlarged

section TwoCores

/-- A single test without a matching of size `p`. -/
lemma single_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ Fintype.card V)
    (U : Finset V) (t : ℕ) (hno : ¬ HasMatching (Thr r t U) p) :
    #(Thr r t U) ≤ emcBound (Fintype.card V) r p := by
  have h : unionThr r (fun _ : Unit => U) (fun _ => t) = Thr r t U := by
    ext B; simp [unionThr]
  rw [← h] at hno ⊢
  exact chain_bound hp hr hn _ _ (fun _ _ => Or.inl subset_rfl) hno

/-- Two tests with nested cores. -/
lemma nested_pair_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ Fintype.card V)
    {U W : Finset V} (hUW : U ⊆ W) (t k : ℕ)
    (hno : ¬ HasMatching (Thr r t U ∪ Thr r k W) p) :
    #(Thr r t U ∪ Thr r k W) ≤ emcBound (Fintype.card V) r p := by
  have h : unionThr r (fun b : Bool => if b then U else W) (fun b => if b then t else k) =
      Thr r t U ∪ Thr r k W := by
    ext B; simp [unionThr]
  rw [← h] at hno ⊢
  refine chain_bound hp hr hn _ _ (fun i j => ?_) hno
  cases i <;> cases j <;> simp [hUW]

/-- Blocks from a matching-free pair of tests: the union of the cores is small. -/
lemma union_core_lt {p r t k : ℕ} {U W : Finset V} (hn : p * r ≤ Fintype.card V) (htr : t ≤ r)
    (hkr : k ≤ r) (hno : ¬ HasMatching (Thr r t U ∪ Thr r k W) p) {a : ℕ} (hap : a ≤ p)
    (ha : a * t ≤ #U) (hb : (p - a) * k ≤ #W) : #(U ∪ W) < a * t + (p - a) * k := by
  by_contra hcon
  rw [not_lt] at hcon
  let Q : Finset V → Prop := fun P => #P = t ∧ P ⊆ U ∨ #P = k ∧ P ⊆ W
  obtain ⟨X, hXU, hXc, hXW⟩ : ∃ X ⊆ U, #X = a * t ∧ (p - a) * k ≤ #(W \ X) := by
    rcases le_total (a * t) #(U \ W) with h | h
    · obtain ⟨X, h1, h2⟩ := exists_subset_card_eq h
      refine ⟨X, h1.trans sdiff_subset, h2, ?_⟩
      rwa [sdiff_eq_self_of_disjoint (disjoint_sdiff.mono_right h1)]
    · obtain ⟨X, h1, h2, h3⟩ := exists_subsuperset_card_eq (sdiff_subset (s := U) (t := W)) h ha
      refine ⟨X, h2, h3, ?_⟩
      have e : W \ X = (U ∪ W) \ X := by
        ext x
        simp only [mem_sdiff, mem_union]
        have : x ∈ U → x ∉ W → x ∈ X := fun hx hx' => h1 (mem_sdiff.2 ⟨hx, hx'⟩)
        tauto
      rw [e, card_sdiff_of_subset (h2.trans subset_union_left)]
      omega
  obtain ⟨X', -, hX1, hX2, hX3⟩ := (Packs.nil Q).add (t := t) (W := X)
    (fun P hP hPc => Or.inl ⟨hPc, (hP.trans sdiff_subset).trans hXU⟩) (empty_subset _) a
    (by simp [hXc])
  have hX' : X' = X := eq_of_subset_of_card_le hX1 (by rw [hX2, hXc]; simp)
  subst hX'
  obtain ⟨Z, -, -, -, hZ⟩ := hX3.add (t := k) (W := W ∪ X')
    (fun P hP hPc => Or.inr ⟨hPc, hP.trans (by
      intro x; simp only [mem_sdiff, mem_union]; tauto)⟩) subset_union_right (p - a)
    (by rw [← sdiff_union_self_eq_union, card_union_of_disjoint sdiff_disjoint]; omega)
  refine hno (hZ.hasMatching (r := r) (by omega) hn _ ?_)
  rintro P (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · exact ⟨by omega, fun B hPB hB => mem_union_left _ (mem_Thr.2 ⟨hB,
      h1.symm.le.trans (card_le_card (subset_inter hPB h2))⟩)⟩
  · exact ⟨by omega, fun B hPB hB => mem_union_right _ (mem_Thr.2 ⟨hB,
      h1.symm.le.trans (card_le_card (subset_inter hPB h2))⟩)⟩

/-- Enlarging the core of the larger threshold to the union of the cores creates no matching of
size `p`. -/
lemma union_core_no_matching {p r t k a : ℕ} {U W : Finset V} (htk : t ≤ k) (hap : a ≤ p)
    (hU : #U < (a + 1) * t) (hlt : #(U ∪ W) < a * t + (p - a) * k) :
    ¬ HasMatching (Thr r t U ∪ Thr r k (U ∪ W)) p := by
  rintro ⟨f, hf, hd⟩
  let A : Finset (Fin p) := {i | t ≤ #(f i ∩ U)}
  have hAc : #A * t ≤ #U := by
    calc #A * t = ∑ _i ∈ A, t := by simp
      _ ≤ ∑ i ∈ A, #(f i ∩ U) := sum_le_sum fun i hi => (mem_filter.1 hi).2
      _ = #(A.biUnion fun i => f i ∩ U) := by
          rw [card_biUnion]
          intro x _ y _ hxy
          exact (hd hxy).mono inter_subset_left inter_subset_left
      _ ≤ #U := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  have hAa : #A ≤ a := Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right (hAc.trans_lt hU))
  have htot : #A * t + (p - #A) * k ≤ #(U ∪ W) := by
    calc #A * t + (p - #A) * k = ∑ i ∈ A, t + ∑ i ∈ Aᶜ, k := by simp [card_compl]
      _ ≤ ∑ i ∈ A, #(f i ∩ (U ∪ W)) + ∑ i ∈ Aᶜ, #(f i ∩ (U ∪ W)) := by
          refine Nat.add_le_add (sum_le_sum fun i hi => (mem_filter.1 hi).2.trans
            (card_le_card (inter_subset_inter_left subset_union_left))) (sum_le_sum fun i hi => ?_)
          have hi' : ¬ t ≤ #(f i ∩ U) := by simpa [A] using hi
          rcases mem_union.1 (hf i) with h | h
          · exact absurd (mem_Thr.1 h).2 hi'
          · exact (mem_Thr.1 h).2
      _ = ∑ i, #(f i ∩ (U ∪ W)) := sum_add_sum_compl _ _
      _ = #(univ.biUnion fun i => f i ∩ (U ∪ W)) := by
          rw [card_biUnion]
          intro x _ y _ hxy
          exact (hd hxy).mono inter_subset_left inter_subset_left
      _ ≤ _ := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hAa
  have e1 : (p - #A) * k = (p - (#A + c)) * k + c * k := by
    rw [← Nat.add_mul]; congr 1; omega
  have e2 : (#A + c) * t = #A * t + c * t := by ring
  have e3 := Nat.mul_le_mul_left c htk
  omega

/-- **Two arbitrary cores.**  Let `p ≥ 2`, `r ≥ 1` and `n ≥ p r`.  If the union of two tests, with
no relation between their cores, has no matching of size `p`, it satisfies the Erdős bound. -/
theorem two_core_bound {p r : ℕ} (hp : 2 ≤ p) (hr : 1 ≤ r) (hn : p * r ≤ Fintype.card V)
    (U W : Finset V) (t k : ℕ) (hno : ¬ HasMatching (Thr r t U ∪ Thr r k W) p) :
    #(Thr r t U ∪ Thr r k W) ≤ emcBound (Fintype.card V) r p := by
  wlog htk : t ≤ k generalizing U W t k
  · rw [union_comm] at hno ⊢
    exact this W U k t hno (by omega)
  have hnoU : ¬ HasMatching (Thr r t U) p := fun h => hno (h.mono subset_union_left)
  have ht : 1 ≤ t := one_le_threshold (U := fun _ : Unit => U) (t := fun _ => t) hn
    (by rwa [show unionThr r (fun _ : Unit => U) (fun _ => t) = Thr r t U by
      ext B; simp [unionThr]]) ()
  by_cases hkr : k ≤ r
  swap
  · have he : Thr r k W = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro B hB
      rw [mem_Thr] at hB
      have := card_le_card (inter_subset_left : B ∩ W ⊆ B)
      omega
    rw [he, union_empty]
    exact single_bound hp hr hn U t hnoU
  have hnoW : ¬ HasMatching (Thr r k W) p := fun h => hno (h.mono subset_union_right)
  have hap : #U / t < p := by
    by_contra h
    have h1 := (Nat.le_div_iff_mul_le ht).1 (not_lt.1 h)
    have := union_core_lt (W := (∅ : Finset V)) hn (htk.trans hkr) (htk.trans hkr) (k := t)
      (fun h' => hnoU (h'.mono (union_subset subset_rfl fun B hB => by
        rw [mem_Thr] at hB; simp at hB; omega))) le_rfl h1 (by simp)
    rw [union_empty] at this
    simp at this; omega
  by_cases hab : #U / t + #W / k < p ∧ 2 ≤ r
  · obtain ⟨h1, h2⟩ := hab
    have h3 := cover_bound (q := p - 1) h2 (by rw [show p - 1 + 1 = p by omega]; omega)
      (fun b : Bool => if b then U else W) (fun b => if b then t else k)
      (fun b => by cases b <;> simp <;> omega) (fun b => by cases b <;> simp <;> omega)
      (by simp; omega) (Thr r t U ∪ Thr r k W) fun B hB => by
        rcases mem_union.1 hB with h | h
        · exact ⟨true, by simpa using h⟩
        · exact ⟨false, by simpa using h⟩
    rwa [coverBound_eq, show p - 1 + 1 = p by omega] at h3
  have hlt : ¬ HasMatching (Thr r t U ∪ Thr r k (U ∪ W)) p := by
    by_cases h2 : 2 ≤ r
    · have hb : p - #U / t ≤ #W / k := by omega
      refine union_core_no_matching htk hap.le ?_ (union_core_lt hn (htk.trans hkr) hkr hno hap.le
        (Nat.div_mul_le_self _ _) ((Nat.le_div_iff_mul_le (by omega)).1 hb))
      have := Nat.lt_div_mul_add (a := #U) ht
      rw [Nat.add_mul]; omega
    · obtain rfl : t = 1 := by omega
      obtain rfl : k = 1 := by omega
      refine fun h => hno (h.mono fun B hB => ?_)
      simp only [mem_union, mem_Thr, Nat.one_le_iff_ne_zero, Ne, card_eq_zero,
        ← disjoint_iff_inter_eq_empty, disjoint_union_right] at hB ⊢
      tauto
  refine le_trans (card_le_card ?_) (nested_pair_bound hp hr hn subset_union_left t k hlt)
  exact union_subset_union subset_rfl (Thr_mono_core subset_union_right)

end TwoCores

section PairCover

/-- A finite chain has an initial segment of every size. -/
lemma exists_initial_segment {U : ℕ → Finset V} (hU : Monotone U) {m : ℕ}
    (hm : m ≤ Fintype.card V) : ∃ X : Finset V, #X = m ∧ ∀ s, U s ⊆ X ∨ X ⊆ U s := by
  by_cases h : ∃ s, m < #(U s)
  · have h1 := Nat.find_spec h
    have h2 := fun s => Nat.find_min (m := s) h
    set s₀ := Nat.find h
    obtain ⟨X, hX1, hX2, hX3⟩ := exists_subsuperset_card_eq
      (s := (range s₀).biUnion U) (t := U s₀) (n := m)
      (biUnion_subset.2 fun s hs => hU (mem_range.1 hs).le) (by
        rcases Nat.eq_zero_or_pos s₀ with h0 | h0
        · rw [h0]; simp
        · refine (card_le_card (biUnion_subset.2 fun s hs => hU (?_ : s ≤ s₀ - 1))).trans
            (not_lt.1 (h2 (s₀ - 1) (by omega)))
          have := mem_range.1 hs; omega) h1.le
    refine ⟨X, hX3, fun s => ?_⟩
    rcases Nat.lt_or_ge s s₀ with hs | hs
    · exact Or.inl ((subset_biUnion_of_mem U (mem_range.2 hs)).trans hX1)
    · exact Or.inr (hX2.trans (hU hs))
  · push Not at h
    obtain ⟨s₀, hs₀⟩ : ∃ s₀, ∀ s, U s ⊆ U s₀ := by
      obtain ⟨_, ⟨s₀, rfl⟩, hmax⟩ := Set.Finite.exists_maximalFor (fun X : Finset V => #X)
        (Set.range U) (Set.toFinite _) ⟨_, ⟨0, rfl⟩⟩
      refine ⟨s₀, fun s => ?_⟩
      rcases le_total s s₀ with h' | h'
      · exact hU h'
      · exact (eq_of_subset_of_card_le (hU h') (by
          by_contra hc; exact hc (hmax ⟨s, rfl⟩ (by beta_reduce; omega)))).symm.subset
    obtain ⟨X, hX1, -, hX3⟩ := exists_subsuperset_card_eq (subset_univ (U s₀)) (h s₀)
      (by rwa [card_univ])
    exact ⟨X, hX3, fun s => Or.inl ((hs₀ s).trans hX1)⟩

/-- **Two disjoint members.**  If `n ≥ 2 r` and a union of tests on a chain has no two disjoint
members, then it is contained in a single test of cost at most one: a core of `2 t - 1` elements
with a threshold `1 ≤ t ≤ r`. -/
theorem chain_cover_two {ι : Type*} [Fintype ι] {r : ℕ} (hr : 1 ≤ r)
    (hn : 2 * r ≤ Fintype.card V) (U : ι → Finset V) (t : ι → ℕ)
    (hchain : ∀ i j, U i ⊆ U j ∨ U j ⊆ U i) (hno : ¬ HasMatching (unionThr r U t) 2) :
    ∃ (X : Finset V) (s : ℕ), 1 ≤ s ∧ s ≤ r ∧ #X = 2 * s - 1 ∧ unionThr r U t ⊆ Thr r s X := by
  have ht := one_le_threshold hn hno
  have hmem := mem_unionThr_stage (r := r) ht hchain
  have hU := stage_mono U t
  set C := stage U t with hC
  by_cases h : ∃ s, 1 ≤ s ∧ s ≤ r ∧ s ≤ #(C s)
  · obtain ⟨a1, a2, a3⟩ := Nat.find_spec h
    have hmin := fun s => Nat.find_min (m := s) h
    set s₀ := Nat.find h
    obtain ⟨X, hX, hXC⟩ := exists_initial_segment hU (m := 2 * s₀ - 1) (by omega)
    refine ⟨X, s₀, a1, a2, hX, fun B hB => ?_⟩
    obtain ⟨hBr, s, h1, h2, h3⟩ := (hmem B).1 hB
    rw [mem_Thr]
    refine ⟨hBr, ?_⟩
    have hs : s₀ ≤ s := by
      by_contra hc
      exact hmin s (by omega) ⟨h1, h2, h3.trans (card_le_card inter_subset_right)⟩
    rcases hXC s with h' | h'
    · exact (hs.trans h3).trans (card_le_card (inter_subset_inter_left h'))
    have hsize : #(C s) < s₀ + s := by
      by_contra hc
      obtain ⟨P, hP1, hP2⟩ := exists_subset_card_eq a3
      have hP3 : P ⊆ C s := hP1.trans (hU hs)
      let Q : Finset V → Prop := fun P => ∃ s, 1 ≤ s ∧ s ≤ r ∧ #P = s ∧ P ⊆ C s
      have h4 := (Packs.nil Q).add_one (P := P) ⟨s₀, a1, a2, hP2, hP1⟩ (disjoint_empty_right _)
      obtain ⟨Z, -, -, -, hZ⟩ := h4.add (t := s) (W := C s)
        (fun P' hP' hPc => ⟨s, h1, h2, hPc, hP'.trans sdiff_subset⟩) (by simpa using hP3) 1
        (by simp [hP2]; omega)
      refine hno (hZ.hasMatching (r := r) le_rfl hn _ ?_)
      rintro P' ⟨s', b1, b2, b3, b4⟩
      exact ⟨by omega, fun B hPB hB => (hmem B).2 ⟨hB, s', b1, b2,
        b3.symm.le.trans (card_le_card (subset_inter hPB b4))⟩⟩
    have h5 : #(B ∩ C s) ≤ #(B ∩ X) + #(C s \ X) := by
      refine (card_le_card (fun x hx => ?_)).trans (card_union_le _ _)
      rw [mem_inter] at hx
      by_cases hxX : x ∈ X
      · exact mem_union_left _ (mem_inter.2 ⟨hx.1, hxX⟩)
      · exact mem_union_right _ (mem_sdiff.2 ⟨hx.2, hxX⟩)
    rw [card_sdiff_of_subset h'] at h5
    have h6 := card_le_card h'
    omega
  · obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := 1)
      (by rw [card_univ]; omega)
    refine ⟨X, 1, le_rfl, hr, hX, fun B hB => ?_⟩
    obtain ⟨_, s, h1, h2, h3⟩ := (hmem B).1 hB
    exact absurd ⟨s, h1, h2, h3.trans (card_le_card inter_subset_right)⟩ h

end PairCover

end MatroidBasisMatching
