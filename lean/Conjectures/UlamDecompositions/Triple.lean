/-
The lower bound from three graphs: a spanning star, a cycle through all but one vertex,
and isolated edges beside a last group of vertices.
-/
import Conjectures.UlamDecompositions.Lower

namespace UlamDecompositions

open Finset

variable {n : ℕ}

/-- The cycle on the first `n − 1` vertices. -/
def cycle (_hn : 4 ≤ n) : Finset (Sym2 (Fin n)) :=
  univ.image fun i : Fin (n - 1) =>
    s(⟨i.1, by omega⟩, ⟨(i.1 + 1) % (n - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩)

theorem succ_mod (_hn : 4 ≤ n) (i : Fin (n - 1)) :
    (i.1 + 1) % (n - 1) = if i.1 + 1 = n - 1 then 0 else i.1 + 1 := by
  have := i.2
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

theorem card_cycle (hn : 4 ≤ n) : (cycle hn).card = n - 1 := by
  rw [cycle, card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b h
  have ha := a.2
  have hb := b.2
  simp only [Sym2.eq_iff, Fin.mk.injEq, succ_mod hn] at h
  apply Fin.ext
  split_ifs at h <;> omega

theorem cycle_loopless (hn : 4 ≤ n) : ∀ e ∈ cycle hn, ¬ e.IsDiag := by
  intro e he
  obtain ⟨i, _, rfl⟩ := mem_image.1 he
  have := i.2
  rw [Sym2.mk_isDiag_iff, Fin.mk.injEq, succ_mod hn]
  split_ifs <;> omega

/-- A star inside the cycle has at most two edges. -/
theorem card_le_two_of_cycle (hn : 4 ≤ n) {A : Finset (Sym2 (Fin n))} (hA : A ⊆ cycle hn)
    (c : Fin n) (hc : ∀ e ∈ A, c ∈ e) : A.card ≤ 2 := by
  classical
  let p : ℕ := if c.1 = 0 then n - 2 else c.1 - 1
  let f (i : ℕ) : Sym2 (Fin n) :=
    if h : i < n - 1 then
      s(⟨i, by omega⟩, ⟨(i + 1) % (n - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩)
    else s(c, c)
  have : A ⊆ {f c.1, f p} := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.1 (hA he)
    have hi := i.2
    have hf : f i.1 = s(⟨i.1, by omega⟩,
        ⟨(i.1 + 1) % (n - 1), (Nat.mod_lt _ (by omega)).trans (by omega)⟩) := by
      simp [f, hi]
    rw [mem_insert, mem_singleton, ← hf]
    rcases Sym2.mem_iff.1 (hc _ he) with h | h
    · left
      rw [h]
    · right
      have h' := congrArg Fin.val h
      simp only [succ_mod hn] at h'
      have : i.1 = p := by
        simp only [p]
        split_ifs at h' ⊢ <;> omega
      rw [this]
  exact (card_le_card this).trans (card_insert_le _ _)

/-- The isolated edges `{0,1}, {2,3}, …`. -/
def isolated (t : ℕ) (ht : 2 * t ≤ n + 2) : Finset (Sym2 (Fin n)) :=
  univ.image fun i : Fin (t - 1) =>
    s(⟨2 * i.1, by have := i.2; omega⟩, ⟨2 * i.1 + 1, by have := i.2; omega⟩)

theorem card_isolated (t : ℕ) (ht : 2 * t ≤ n + 2) : (isolated t ht).card = t - 1 := by
  rw [isolated, card_image_of_injective, card_univ, Fintype.card_fin]
  intro a b h
  simp only [Sym2.eq_iff, Fin.mk.injEq] at h
  exact Fin.ext (by omega)

theorem mem_isolated {t : ℕ} {ht : 2 * t ≤ n + 2} {e : Sym2 (Fin n)} :
    e ∈ isolated t ht ↔ ∃ i < t - 1, ∃ a b : Fin n, a.1 = 2 * i ∧ b.1 = 2 * i + 1 ∧ e = s(a, b) := by
  constructor
  · intro h
    obtain ⟨i, _, rfl⟩ := mem_image.1 h
    exact ⟨i.1, i.2, _, _, rfl, rfl, rfl⟩
  · rintro ⟨i, hi, a, b, ha, hb, rfl⟩
    refine mem_image.2 ⟨⟨i, hi⟩, mem_univ _, ?_⟩
    exact congrArg₂ (fun x y => s(x, y)) (Fin.ext ha.symm) (Fin.ext hb.symm)

/-- A graph realising the largest number of odd components: `t − 1` isolated edges and
`n − t` further edges on the other vertices. -/
structure OddGraph (n : ℕ) where
  edges : Finset (Sym2 (Fin n))
  rest : Finset (Sym2 (Fin n))
  le : 2 * oddMax n ≤ n + 2
  eq : edges = isolated (oddMax n) le ∪ rest
  card_rest : rest.card = n - oddMax n
  high : ∀ e ∈ rest, ∀ v ∈ e, 2 * oddMax n - 2 ≤ v.1
  loopless : ∀ e ∈ edges, ¬ e.IsDiag
  card : edges.card = n - 1

theorem exists_oddGraph (hn : 20 ≤ n) : Nonempty (OddGraph n) := by
  classical
  obtain ⟨hsq, _, hl, h2, _⟩ := lastGroup_spec hn
  obtain ⟨ho, h3, _, hle⟩ := oddMax_spec hn
  have ht : 2 * oddMax n ≤ n + 2 := by omega
  set W : Finset (Fin n) := univ.filter fun v => 2 * oddMax n - 2 ≤ v.1 with hW
  have hWc : W.card = lastGroup n := by
    have : W = Ici (⟨2 * oddMax n - 2, by omega⟩ : Fin n) := by
      ext v
      simp [hW, Fin.le_def]
    rw [this, Fin.card_Ici]
    show n - (2 * oddMax n - 2) = lastGroup n
    omega
  set K := W.offDiag.image Sym2.mk.uncurry with hK
  have hKc : K.card = (lastGroup n).choose 2 := by
    rw [hK, ← hWc]
    exact Sym2.card_image_offDiag W
  have hroom : n - oddMax n ≤ K.card := by
    rw [hKc, Nat.choose_two_right, Nat.le_div_iff_mul_le (by norm_num)]
    obtain ⟨d, hd⟩ : ∃ d, lastGroup n = d + 2 := ⟨lastGroup n - 2, by omega⟩
    have hs : n - 1 ≤ (d + 1) ^ 2 := by
      have e : lastGroup n - 1 = d + 1 := by omega
      rwa [e] at hsq
    have e1 : (d + 2) * (d + 2 - 1) = d * d + 3 * d + 2 := by
      rw [show d + 2 - 1 = d + 1 from rfl]; ring
    have e2 : (d + 1) ^ 2 = d * d + 2 * d + 1 := by ring
    rw [hd, e1]
    omega
  obtain ⟨R, hRK, hRc⟩ := exists_subset_card_eq hroom
  have hR : ∀ e ∈ R, (∀ v ∈ e, 2 * oddMax n - 2 ≤ v.1) ∧ ¬ e.IsDiag := by
    intro e he
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := mem_image.1 (hRK he)
    obtain ⟨ha, hb, hne⟩ := mem_offDiag.1 hab
    refine ⟨fun v hv => ?_, fun h => hne (Sym2.mk_isDiag_iff.1 h)⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
  have hdisj : Disjoint (isolated (oddMax n) ht) R := by
    rw [disjoint_left]
    intro e he heR
    obtain ⟨i, hi, a, b, ha, hb, rfl⟩ := mem_isolated.1 he
    have := (hR _ heR).1 a (Sym2.mem_mk_left _ _)
    omega
  refine ⟨⟨_, R, ht, rfl, hRc, fun e he => (hR e he).1, fun e he => ?_, ?_⟩⟩
  · rcases mem_union.1 he with he | he
    · obtain ⟨i, hi, a, b, ha, hb, rfl⟩ := mem_isolated.1 he
      rw [Sym2.mk_isDiag_iff, Fin.ext_iff]
      omega
    · exact (hR e he).2
  · rw [card_union_of_disjoint hdisj, card_isolated, hRc]
    omega

theorem triple_lower_bound {r : ℕ} {H : Fin r → Finset (Sym2 (Fin n))} (hn : 20 ≤ n) {v : Fin n}
    (hne : ∀ i, (H i).Nonempty) (O : OddGraph n) (hS : Decomp H (star v))
    (hC : Decomp H (cycle (by omega : 4 ≤ n))) (hO : Decomp H O.edges) :
    familyValue n ≤ r := by
  classical
  have hn4 : 4 ≤ n := by omega
  obtain ⟨Q, hQu, _, hQc, hQs⟩ := parts_of_star hS hC
  have small : ∀ i, (H i).card ≤ 2 := by
    intro i
    obtain ⟨c, hc⟩ := hQs i
    rw [← hQc i]
    exact card_le_two_of_cycle hn4 (hQu ▸ subset_biUnion_of_mem Q (mem_univ i)) c hc
  obtain ⟨Q', hQ'u, hQ'd, hQ'c, hQ's⟩ := parts_of_star hS hO
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin r), ∀ i, i ∈ I ↔ (H i).card = 2 :=
    ⟨univ.filter fun i => (H i).card = 2, fun i => by simp⟩
  have inR : ∀ i ∈ I, Q' i ⊆ O.rest := by
    intro i hi e he
    have h2 : (Q' i).card = 2 := (hQ'c i).trans ((hI i).1 hi)
    obtain ⟨c, hc⟩ := hQ's i
    have hsub : Q' i ⊆ O.edges := hQ'u ▸ subset_biUnion_of_mem Q' (mem_univ i)
    obtain ⟨f, hf, hfe⟩ := exists_mem_ne (by omega : 1 < (Q' i).card) e
    have hiso : ∀ x ∈ O.edges, x ∈ isolated (oddMax n) O.le ∨ x ∈ O.rest := by
      intro x hx
      rw [O.eq] at hx
      exact mem_union.1 hx
    refine (hiso e (hsub he)).resolve_left fun heM => ?_
    obtain ⟨i₁, hi₁, a, b, ha, hb, rfl⟩ := mem_isolated.1 heM
    have hc1 := hc _ he
    have hc2 := hc _ hf
    have hcv : c.1 = 2 * i₁ ∨ c.1 = 2 * i₁ + 1 := by
      rcases Sym2.mem_iff.1 hc1 with rfl | rfl
      exacts [Or.inl ha, Or.inr hb]
    rcases hiso f (hsub hf) with hfM | hfR
    · obtain ⟨i₂, _, a', b', ha', hb', rfl⟩ := mem_isolated.1 hfM
      have : c.1 = 2 * i₂ ∨ c.1 = 2 * i₂ + 1 := by
        rcases Sym2.mem_iff.1 hc2 with rfl | rfl
        exacts [Or.inl ha', Or.inr hb']
      have h12 : i₁ = i₂ := by omega
      subst h12
      exact hfe (congrArg₂ (fun x y => s(x, y)) (Fin.ext (ha'.trans ha.symm))
        (Fin.ext (hb'.trans hb.symm)))
    · have := O.high _ hfR c hc2
      omega
  have h2I : 2 * I.card ≤ n - oddMax n := by
    have hdisj : (I : Set (Fin r)).PairwiseDisjoint Q' := fun i _ j _ hij => hQ'd hij
    have hsub : I.biUnion Q' ⊆ O.rest := biUnion_subset.2 inR
    have := card_le_card hsub
    rw [card_biUnion hdisj, O.card_rest, sum_congr rfl (g := fun _ => 2)
      (fun i hi => (hQ'c i).trans ((hI i).1 hi)), sum_const, smul_eq_mul] at this
    omega
  have htot : n - 1 = r + I.card := by
    have h := hS.card
    rw [card_star] at h
    have : ∀ i, (H i).card = 1 + if (H i).card = 2 then 1 else 0 := by
      intro i
      have h1 := (hne i).card_pos
      have h2 := small i
      split_ifs <;> omega
    have hcount : (∑ i, if (H i).card = 2 then 1 else 0) = I.card := by
      rw [card_eq_sum_ones, ← sum_filter]
      exact sum_congr (by ext i; simp [hI]) fun _ _ => rfl
    rw [h, sum_congr rfl fun i _ => this i, sum_add_distrib, hcount]
    simp
  obtain ⟨_, h3, hodd, hle⟩ := oddMax_spec hn
  have hval := familyValue_eq hn
  omega

/-- `k` graphs with `n − 1` edges which need at least `familyValue n` parts. -/
theorem exists_hard_family (k : ℕ) (hk : 3 ≤ k) :
    ∀ n : ℕ, max 20 k ≤ n → ∃ F : Set (SimpleGraph (Fin n)), F ⊆ graphsWithEdges n (n - 1) ∧
      Nat.card F = k ∧ ∃ s, IsLeast (commonPieceCounts F) s ∧ familyValue n ≤ s := by
  intro n hn
  have h20 : 20 ≤ n := le_trans (le_max_left _ _) hn
  have hkn : k ≤ n := le_trans (le_max_right _ _) hn
  have h4 : 4 ≤ n := by omega
  have h1 : 1 < n := by omega
  obtain ⟨O⟩ := exists_oddGraph h20
  obtain ⟨ho, h3, _, hle⟩ := oddMax_spec h20
  let v : Fin n := ⟨0, by omega⟩
  let S := graph (star v)
  let C := graph (cycle h4)
  let G := graph O.edges
  have mem : ∀ E : Finset (Sym2 (Fin n)), (∀ e ∈ E, ¬ e.IsDiag) → E.card = n - 1 →
      graph E ∈ graphsWithEdges n (n - 1) := fun E hl hc =>
    (card_edges _).symm.trans (by rw [edges_graph hl, hc])
  have inj : ∀ E E' : Finset (Sym2 (Fin n)), (∀ e ∈ E, ¬ e.IsDiag) → (∀ e ∈ E', ¬ e.IsDiag) →
      graph E = graph E' → E = E' := by
    intro E E' h h' he
    rw [← edges_graph h, ← edges_graph h', he]
  have h01 : s((⟨0, by omega⟩ : Fin n), ⟨1, by omega⟩) ∈ O.edges := by
    rw [O.eq]
    exact mem_union_left _ (mem_isolated.2 ⟨0, by omega, _, _, rfl, rfl, rfl⟩)
  have h12 : s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩) ∈ cycle h4 := by
    refine mem_image.2 ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
    exact congrArg₂ (fun x y => s(x, y)) rfl (Fin.ext (Nat.mod_eq_of_lt (by omega : 1 + 1 < n - 1)))
  have h12S : s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩) ∉ star v := by
    rw [mem_star, Sym2.mem_iff]
    simp [v, Fin.ext_iff]
  have h12O : s((⟨1, by omega⟩ : Fin n), ⟨2, by omega⟩) ∉ O.edges := by
    rw [O.eq, mem_union, mem_isolated]
    rintro (⟨i, _, a, b, ha, hb, h⟩ | h)
    · rcases Sym2.eq_iff.1 h with ⟨e1, e2⟩ | ⟨e1, e2⟩
      all_goals
        have v1 := congrArg Fin.val e1
        have v2 := congrArg Fin.val e2
        simp only at v1 v2
        omega
    · have := O.high _ h ⟨1, by omega⟩ (Sym2.mem_mk_left _ _)
      simp only at this
      omega
  have hSC : S ≠ C := fun h =>
    h12S (inj _ _ (star_loopless v) (cycle_loopless h4) h ▸ h12)
  have hCG : C ≠ G := fun h => h12O (inj _ _ (cycle_loopless h4) O.loopless h ▸ h12)
  have hSG : S ≠ G := by
    intro h
    have e := inj _ _ (star_loopless v) O.loopless h
    -- some further edge of the last group misses vertex zero
    obtain ⟨f, hf⟩ : O.rest.Nonempty := card_pos.1 (by rw [O.card_rest]; omega)
    have hfO : f ∈ O.edges := by rw [O.eq]; exact mem_union_right _ hf
    have h0 := (mem_star.1 (e.symm ▸ hfO)).1
    have := O.high _ hf _ h0
    simp only [v] at this
    omega
  set F₀ : Set (SimpleGraph (Fin n)) := {S, C, G} with hF₀
  have hF₀c : F₀.ncard = 3 :=
    Set.ncard_eq_three.2 ⟨S, C, G, hSC, hSG, hCG, rfl⟩
  have hF₀s : F₀ ⊆ graphsWithEdges n (n - 1) := by
    rintro X (rfl | rfl | rfl)
    exacts [mem _ (star_loopless v) (card_star v), mem _ (cycle_loopless h4) (card_cycle h4),
      mem _ O.loopless O.card]
  have big : k ≤ (graphsWithEdges n (n - 1)).ncard := by
    have hsub : Set.range (fun w : Fin n => graph (star w)) ⊆ graphsWithEdges n (n - 1) := by
      rintro X ⟨w, rfl⟩
      exact mem _ (star_loopless w) (card_star w)
    have hinj : Function.Injective fun w : Fin n => graph (star w) := by
      intro a b h
      have e := inj _ _ (star_loopless a) (star_loopless b) h
      by_contra hab
      obtain ⟨c, hca, hcb⟩ : ∃ c : Fin n, c ≠ a ∧ c ≠ b := by
        have : ({a, b} : Finset (Fin n)) ≠ univ := by
          intro hu
          have := congrArg card hu
          have hle := card_le_two (a := a) (b := b)
          simp only [card_univ, Fintype.card_fin] at this
          omega
        obtain ⟨c, hc⟩ := not_forall.1 (mt eq_univ_iff_forall.2 this)
        rw [mem_insert, mem_singleton, not_or] at hc
        exact ⟨c, hc⟩
      have : s(a, c) ∈ star a :=
        mem_star.2 ⟨Sym2.mem_mk_left _ _, fun h => hca (Sym2.mk_isDiag_iff.1 h).symm⟩
      rw [e, mem_star, Sym2.mem_iff] at this
      rcases this.1 with h | h
      exacts [hab h.symm, hcb h.symm]
    have := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_range_of_injective hinj, Nat.card_fin] at this
    omega
  obtain ⟨F, h₀F, hF, hFc⟩ := Set.exists_subsuperset_card_eq hF₀s (by omega : F₀.ncard ≤ k) big
  have hSF : S ∈ F := h₀F (Set.mem_insert _ _)
  have hCF : C ∈ F := h₀F (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hGF : G ∈ F := h₀F (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))
  obtain ⟨s, hs⟩ := exists_isLeast (nonempty_commonPieceCounts ⟨S, hSF⟩ hF)
  refine ⟨F, hF, (Nat.card_coe_set_eq F).trans hFc, s, hs, ?_⟩
  obtain ⟨H, hHne, _, hH⟩ := mem_commonPieceCounts.1 hs.1
  have a := hH _ hSF
  have b := hH _ hCF
  have c := hH _ hGF
  rw [edges_graph (star_loopless v)] at a
  rw [edges_graph (cycle_loopless h4)] at b
  rw [edges_graph O.loopless] at c
  exact triple_lower_bound h20 hHne O a b c

end UlamDecompositions
