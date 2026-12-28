import Conjectures.KaulReinigerGraphPacking.Tools

/-!
# The equality case of the degree-sum packing theorem for forests

If `H` is a forest and `S_b(H) + b ≤ n`, where `b = Δ(G)`, then `G` and `H` pack except for two
families, which are characterised in `forest_classification`.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## The exceptional families -/

/-- `G` is `K_{b,b}` (when it has `2b` vertices). -/
def IsBalancedBipartite (G : SimpleGraph β) (b : ℕ) : Prop :=
  ∃ X : Finset β, X.card = b ∧ ∀ p q, G.Adj p q ↔ ¬ (p ∈ X ↔ q ∈ X)

/-- `G` is a disjoint union of cliques of order `b + 1`: it is `b`-regular and adjacency is
transitive. -/
def IsCliqueUnion (G : SimpleGraph β) (b : ℕ) : Prop :=
  (∀ p, G.degree p = b) ∧ ∀ p q r, G.Adj p q → G.Adj q r → p ≠ r → G.Adj p r

/-- `H` is a perfect matching, `n = 2b`, and `G` contains a clique of order `b + 1`, or `b` is
odd and `G = K_{b,b}`; here `b = Δ(G)`. -/
def MatchingException (G : SimpleGraph β) (H : SimpleGraph α) : Prop :=
  (∀ x, H.degree x = 1) ∧ Fintype.card α = 2 * G.maxDegree ∧
    ((∃ s, G.IsNClique (G.maxDegree + 1) s) ∨
      (Odd G.maxDegree ∧ IsBalancedBipartite G G.maxDegree))

/-- `G` is a union of at least two cliques of order `b + 1`, and `H` is a star with `n - 2b + 1`
leaves together with disjoint single edges; here `b = Δ(G)`. -/
def StarException (G : SimpleGraph β) (H : SimpleGraph α) : Prop :=
  IsCliqueUnion G G.maxDegree ∧ 2 * (G.maxDegree + 1) ≤ Fintype.card α ∧
    ∃ c, H.degree c = Fintype.card α - 2 * G.maxDegree + 1 ∧ ∀ x, x ≠ c → H.degree x = 1

/-! ## Elementary facts -/

/-- A set closed under adjacency all of whose vertices have degree one has even order. -/
lemma even_card_of_matched (J : SimpleGraph α) (s : Finset α) (h1 : ∀ x ∈ s, J.degree x = 1)
    (hc : ∀ x ∈ s, ∀ y, J.Adj x y → y ∈ s) : Even s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have uniq : ∀ a ∈ s, ∀ b c, J.Adj a b → J.Adj a c → b = c := by
      intro a ha b c hab hac
      have := h1 a ha
      rw [← card_neighborFinset_eq_degree] at this
      exact card_le_one.mp this.le b ((mem_neighborFinset _ _ _).mpr hab) c
        ((mem_neighborFinset _ _ _).mpr hac)
    obtain ⟨y, hxy⟩ := (J.degree_pos_iff_exists_adj x).mp (by have := h1 x hx; omega)
    have hy : y ∈ s := hc x hx y hxy
    set t := (s.erase x).erase y with ht
    have hyx : y ∈ s.erase x := mem_erase.mpr ⟨hxy.ne', hy⟩
    have hts : t ⊂ s := (erase_subset _ _).trans_ssubset (erase_ssubset hx)
    have h2 := ih t hts (fun z hz => h1 z (hts.subset hz)) (fun z hz w hzw => by
      rw [ht, mem_erase, mem_erase] at hz ⊢
      obtain ⟨hzy, hzx, hzs⟩ := hz
      refine ⟨fun e => ?_, fun e => ?_, hc z hzs w hzw⟩
      · subst e
        exact hzx (uniq _ hy _ _ hzw.symm hxy.symm)
      · subst e
        exact hzy (uniq _ hx _ _ hzw.symm hxy))
    have h3 := card_erase_add_one hx
    have h4 := card_erase_add_one hyx
    rw [← ht] at h4
    have : s.card = t.card + 2 := by omega
    rw [this]
    exact h2.add even_two

/-- An independent set of matched vertices takes at most half of a set containing their
partners. -/
lemma two_mul_card_le_of_indep (J : SimpleGraph α) (I W : Finset α) (hIW : I ⊆ W)
    (h1 : ∀ x ∈ I, J.degree x = 1) (h2 : ∀ x ∈ I, ∀ y, J.Adj x y → y ∈ W)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ J.Adj x y)
    (h3 : ∀ x ∈ I, ∀ y, J.Adj x y → J.degree y = 1) : 2 * I.card ≤ W.card := by
  have ex : ∀ x : I, ∃ y, J.Adj x y := fun x =>
    (J.degree_pos_iff_exists_adj _).mp (by have := h1 x x.2; omega)
  choose m hm using ex
  have hinj : Function.Injective m := by
    intro a b hab
    have hd := h3 a a.2 _ (hm a)
    rw [← card_neighborFinset_eq_degree] at hd
    have := card_le_one.mp hd.le a.1 ((mem_neighborFinset _ _ _).mpr (hm a).symm) b.1
      ((mem_neighborFinset _ _ _).mpr (hab ▸ (hm b).symm))
    exact Subtype.ext this
  have h4 : I.card ≤ (W \ I).card := by
    have := card_le_card_of_injOn (s := I.attach) (t := W \ I) m (fun x _ => by
      rw [mem_coe, mem_sdiff]
      exact ⟨h2 x x.2 _ (hm x), fun h => hI x x.2 _ h (hm x)⟩) hinj.injOn
    rwa [card_attach] at this
  have h5 := card_sdiff_add_card_eq_card hIW
  omega

/-- A clique whose order exceeds the maximum degree is a union of components. -/
lemma clique_closed {G : SimpleGraph β} {b : ℕ} (hb : ∀ p, G.degree p ≤ b) {U : Finset β}
    (hU : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → G.Adj p q) (hUc : U.card = b + 1) :
    ∀ p q, G.Adj p q → (p ∈ U ↔ q ∈ U) := by
  have key : ∀ p ∈ U, ∀ q, G.Adj p q → q ∈ U := by
    intro p hp q hpq
    have h1 : U.erase p ⊆ G.neighborFinset p := fun r hr => by
      rw [mem_neighborFinset]
      exact hU p hp r (mem_of_mem_erase hr) (ne_of_mem_erase hr).symm
    have h2 : U.erase p = G.neighborFinset p := by
      refine eq_of_subset_of_card_le h1 ?_
      rw [card_neighborFinset_eq_degree, card_erase_of_mem hp, hUc]
      exact (hb p).trans (by omega)
    exact mem_of_mem_erase (h2 ▸ (mem_neighborFinset _ _ _).mpr hpq)
  exact fun p q h => ⟨fun hp => key p hp q h, fun hq => key q hq p h.symm⟩

lemma pairwise_of_card_biUnion {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (s : Finset ι)
    (f : ι → Finset κ) (h : ∑ i ∈ s, (f i).card ≤ (s.biUnion f).card) :
    ∀ i ∈ s, ∀ j ∈ s, ∀ w, w ∈ f i → w ∈ f j → i = j := by
  intro i hi j hj w hwi hwj
  by_contra hne
  have h1 : s.biUnion f ⊆ (s.erase j).biUnion f ∪ (f j).erase w := by
    intro z hz
    obtain ⟨k, hk, hzk⟩ := mem_biUnion.mp hz
    rw [mem_union, mem_biUnion, mem_erase]
    by_cases hkj : k = j
    · by_cases hzw : z = w
      · exact Or.inl ⟨i, mem_erase.mpr ⟨hne, hi⟩, hzw ▸ hwi⟩
      · exact Or.inr ⟨hzw, hkj ▸ hzk⟩
    · exact Or.inl ⟨k, mem_erase.mpr ⟨hkj, hk⟩, hzk⟩
  have h2 := (card_le_card h1).trans (card_union_le _ _)
  have h3 : ((s.erase j).biUnion f).card ≤ ∑ k ∈ s.erase j, (f k).card := card_biUnion_le
  have h4 := sum_erase_add s (fun k => (f k).card) hj
  have h5 := card_erase_add_one hwj
  omega

/-! ## The exceptions do not pack -/

lemma MatchingException.not_packs {G : SimpleGraph β} {H : SimpleGraph α}
    (h : MatchingException G H) : ¬ Packs G H := by
  obtain ⟨h1, hn, hG⟩ := h
  rintro ⟨f, hf⟩
  rcases hG with ⟨s, hs⟩ | ⟨hodd, X, hX, hadj⟩
  · set I := s.map f.symm.toEmbedding with hI
    have h2 := two_mul_card_le_of_indep H I univ (subset_univ _) (fun x _ => h1 x)
      (fun x _ y _ => mem_univ _) (fun x hx y hy hxy => by
        have m : ∀ z ∈ I, f z ∈ s := fun z hz => by
          obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hz
          simpa using hp
        exact hf x y hxy (hs.isClique (m x hx) (m y hy) (fun e => hxy.ne (f.injective e))))
      (fun x _ y _ => h1 y)
    rw [hI, card_map, hs.card_eq, card_univ] at h2
    omega
  · set I := X.map f.symm.toEmbedding with hI
    have m : ∀ z, z ∈ I ↔ f z ∈ X := fun z => by
      rw [hI, mem_map_equiv, Equiv.symm_symm]
    have h2 := even_card_of_matched H I (fun x _ => h1 x) (fun x hx y hxy => by
      have h3 := hf x y hxy
      rw [hadj, not_not] at h3
      exact (m y).mpr (h3.mp ((m x).mp hx)))
    rw [hI, card_map, hX] at h2
    exact Nat.not_even_iff_odd.mpr hodd h2

lemma StarException.not_packs {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (h : StarException G H) : ¬ Packs G H := by
  obtain ⟨⟨hreg, htr⟩, hn, c, hc, hx⟩ := h
  rintro ⟨f, hf⟩
  set b := G.maxDegree with hb
  set Q := (G.neighborFinset (f c)).map f.symm.toEmbedding with hQ
  have mQ : ∀ z, z ∈ Q ↔ G.Adj (f c) (f z) := fun z => by
    rw [hQ, mem_map_equiv, Equiv.symm_symm, mem_neighborFinset]
  have hQc : Q.card = b := by rw [hQ, card_map, card_neighborFinset_eq_degree, hreg]
  have hQn : ∀ z ∈ Q, ¬ H.Adj c z := fun z hz h => hf c z h ((mQ z).mp hz)
  have hcQ : c ∉ Q := fun h => (G.irrefl ((mQ c).mp h))
  set W := univ \ insert c (H.neighborFinset c) with hW
  have hWc : W.card + 2 = 2 * b := by
    have h2 := card_sdiff_add_card_eq_card (subset_univ (insert c (H.neighborFinset c)))
    rw [← hW, card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, hc,
      card_univ] at h2
    omega
  have nbr_one : ∀ z, H.Adj c z → ∀ w, H.Adj z w → w = c := by
    intro z hcz w hzw
    have h2 := hx z hcz.ne'
    rw [← card_neighborFinset_eq_degree] at h2
    exact card_le_one.mp h2.le w ((mem_neighborFinset _ _ _).mpr hzw) c
      ((mem_neighborFinset _ _ _).mpr hcz.symm)
  have memW : ∀ z, z ∈ W ↔ z ≠ c ∧ ¬ H.Adj c z := fun z => by
    simp [hW]
  have hne : ∀ z ∈ Q, z ≠ c := fun z hz e => hcQ (e ▸ hz)
  have h3 := two_mul_card_le_of_indep H Q W
    (fun z hz => (memW z).mpr ⟨hne z hz, hQn z hz⟩)
    (fun z hz => hx z (hne z hz))
    (fun z hz w hzw => (memW w).mpr ⟨fun e => hQn z hz (e ▸ hzw.symm),
      fun h => hne z hz (nbr_one w h z hzw.symm)⟩)
    (fun z hz w hw hzw => by
      have a1 := (mQ z).mp hz
      have a2 := (mQ w).mp hw
      exact hf z w hzw (htr _ _ _ a1.symm a2 (fun e => hzw.ne (f.injective e))))
    (fun z hz w hzw => hx w (fun e => hQn z hz (e ▸ hzw.symm)))
  omega

/-! ## All exceptions have equality -/

lemma topSum_of_one_big (H : SimpleGraph α) (c : α) (h : ∀ x, x ≠ c → H.degree x = 1)
    (hc : 1 ≤ H.degree c) {b : ℕ} (hb : 1 ≤ b) (hbn : b ≤ Fintype.card α) {x : α}
    (hx : x = c ∨ 2 ≤ b) :
    ∃ s : Finset α, s.card = b ∧ c ∈ s ∧ x ∈ s ∧
      ∑ y ∈ s, H.degree y = topSum H b ∧ topSum H b = H.degree c + b - 1 := by
  have bound : ∀ t : Finset α, t.card ≤ b → ∑ y ∈ t, H.degree y ≤ H.degree c + b - 1 := by
    intro t ht
    by_cases hct : c ∈ t
    · rw [← add_sum_erase t _ hct, sum_congr rfl (fun y hy => h y (ne_of_mem_erase hy)),
        sum_const, smul_eq_mul, mul_one]
      have := card_erase_add_one hct
      omega
    · rw [sum_congr rfl (fun y (hy : y ∈ t) => h y (fun e => hct (e ▸ hy))),
        sum_const, smul_eq_mul, mul_one]
      omega
  have h0 : ({c, x} : Finset α).card ≤ b := by
    rcases hx with rfl | hx
    · simpa using hb
    · exact card_le_two.trans hx
  obtain ⟨s, h1, _, h2⟩ := exists_subsuperset_card_eq (subset_univ {c, x}) h0
    (by rwa [card_univ])
  have hcs : c ∈ s := h1 (by simp)
  have hsum : ∑ y ∈ s, H.degree y = H.degree c + b - 1 := by
    rw [← add_sum_erase s _ hcs, sum_congr rfl (fun y hy => h y (ne_of_mem_erase hy)),
      sum_const, smul_eq_mul, mul_one]
    have := card_erase_add_one hcs
    omega
  have htop : topSum H b = H.degree c + b - 1 :=
    le_antisymm (topSum_le H bound) (hsum ▸ le_topSum H h2.le)
  exact ⟨s, h2, hcs, h1 (by simp), hsum.trans htop.symm, htop⟩

lemma exception_topSum {G : SimpleGraph β} {H : SimpleGraph α} (hn : 0 < Fintype.card α)
    (h : MatchingException G H ∨ StarException G H) :
    topSum H G.maxDegree + G.maxDegree = Fintype.card α := by
  set b := G.maxDegree with hb
  rcases h with ⟨h1, h2, _⟩ | ⟨_, h2, c, hc, hx⟩
  · rw [← hb] at h2
    have : Nonempty α := Fintype.card_pos_iff.mp hn
    obtain ⟨c⟩ := this
    obtain ⟨_, _, _, _, _, h3⟩ := topSum_of_one_big H c (fun x _ => h1 x) (h1 c).ge
      (b := b) (by omega) (by omega) (x := c) (Or.inl rfl)
    have := h1 c
    omega
  · rw [← hb] at h2 hc
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · exfalso
      have := H.degree_lt_card_verts c
      omega
    obtain ⟨_, _, _, _, _, h3⟩ := topSum_of_one_big H c hx (by omega) (b := b) h0 (by omega)
      (x := c) (Or.inl rfl)
    omega

/-! ## The case of a matching -/

/-- The equality case of the Sauer–Spencer theorem, for `H` of maximum degree one. -/
lemma matching_case {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hH : ∀ x, H.degree x ≤ 1)
    (hb1 : 1 ≤ G.maxDegree) (hS : topSum H G.maxDegree + G.maxDegree ≤ Fintype.card α)
    (hno : ¬ Packs G H) : MatchingException G H := by
  set b := G.maxDegree with hb
  set n := Fintype.card α with hn
  have hGb : ∀ p, G.degree p ≤ b := G.degree_le_maxDegree
  set m := H.edgeFinset.card with hm
  have h2m : ∑ x, H.degree x = 2 * m := H.sum_degrees_eq_twice_card_edges
  set N := univ.filter (fun x => 1 ≤ H.degree x) with hN
  have hNc : N.card = 2 * m := by
    rw [← h2m, hN, card_eq_sum_ones, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have := hH x
    split <;> omega
  -- the non-isolated vertices are many
  have hbig : n < N.card + b := by
    by_contra h
    refine hno (packs_outside (d := 1) (b := b) hcard (fun s ⟨x, hx⟩ => ⟨x, hx,
      (filter_adj_card_le_degree H s x).trans (hH x)⟩) hGb ∅ ∅ rfl (by simp) (by simp) N
      (disjoint_empty_left _) (fun x _ y _ hxy => ?_) (by rw [compl_empty, card_univ]; omega))
    exact mem_filter.mpr ⟨mem_univ _, (H.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩⟩
  have hbn : b ≤ n := by
    obtain ⟨p, hp⟩ : ∃ p, b = G.degree p := by
      have : Nonempty β := by
        by_contra h
        rw [not_nonempty_iff] at h
        have : b = 0 := by
          rw [hb]
          exact Nat.le_zero.mp (maxDegree_le_of_forall_degree_le _ _ fun p => isEmptyElim p)
        omega
      exact G.exists_maximal_degree_vertex
    have := G.degree_lt_card_verts p
    omega
  have h2b : 2 * b ≤ n := by
    by_contra h
    have hb2 : b ≤ N.card := by
      by_contra h'
      have h3 : N.card ≤ ∑ x ∈ N, H.degree x := by
        rw [card_eq_sum_ones]
        exact sum_le_sum fun x hx => (mem_filter.mp hx).2
      have h4 := h3.trans (le_topSum H (k := b) (by omega))
      omega
    obtain ⟨s, hs, hsc⟩ := exists_subset_card_eq hb2
    have h4 : ∑ x ∈ s, H.degree x = b := by
      refine Eq.trans ?_ hsc
      rw [card_eq_sum_ones]
      exact sum_congr rfl fun x hx => le_antisymm (hH x) (mem_filter.mp (hs hx)).2
    have h5 : b ≤ topSum H b := (le_of_eq h4.symm).trans (le_topSum H hsc.le)
    omega
  obtain ⟨A, hA⟩ := barrier_of_not_packs hcard hH hno m h2m.symm
  set J := univ \ A with hJ
  set odd := GeneralPositionNordhausGaddum.oddComps Gᶜ J with hodd
  set a := A.card with ha
  have hJc : J.card + a = n := by
    rw [hcard, ← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ A)
  have h2mn : 2 * m ≤ n := by
    rw [← hNc, hn]; exact card_le_univ _
  -- every component is large
  have hsize : ∀ K ∈ odd, n ≤ K.card + a + b := by
    intro K hK
    have hK' : K ∈ GeneralPositionNordhausGaddum.comps Gᶜ J := (mem_filter.mp hK).1
    obtain ⟨p, hp⟩ := GeneralPositionNordhausGaddum.comps_nonempty hK'
    have h3 : univ ⊆ K ∪ A ∪ G.neighborFinset p := by
      intro q _
      rw [mem_union, mem_union, mem_neighborFinset]
      by_cases hqA : q ∈ A
      · exact Or.inl (Or.inr hqA)
      by_cases hG : G.Adj p q
      · exact Or.inr hG
      refine Or.inl (Or.inl ?_)
      by_cases hpq : p = q
      · exact hpq ▸ hp
      exact GeneralPositionNordhausGaddum.comps_closed hK' hp
        (mem_sdiff.mpr ⟨mem_univ _, hqA⟩) ⟨hpq, hG⟩
    have h4 := (card_le_card h3).trans ((card_union_le _ _).trans
      (add_le_add_left (card_union_le _ _) _))
    rw [card_univ, ← hcard, card_neighborFinset_eq_degree] at h4
    have := hGb p
    omega
  have hsum : ∑ K ∈ odd, K.card ≤ J.card := by
    rw [← GeneralPositionNordhausGaddum.sum_card_comps (J := Gᶜ) J]
    exact sum_le_sum_of_subset (filter_subset _ _)
  have hoddc : a + 2 ≤ odd.card := by omega
  have hmin : odd.card * (n - a - b) ≤ J.card := by
    refine le_trans ?_ hsum
    rw [← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun K hK => by have := hsize K hK; omega
  have hpos : ∀ K ∈ odd, 1 ≤ K.card := fun K hK =>
    card_pos.mpr (GeneralPositionNordhausGaddum.comps_nonempty (mem_filter.mp hK).1)
  have hcnt : odd.card ≤ J.card := by
    refine le_trans ?_ hsum
    rw [card_eq_sum_ones]
    exact sum_le_sum hpos
  have hc1 : 1 ≤ n - a - b := by omega
  have hmain : (a + 1) * (n - a - b) ≤ b := by
    have h3 : (a + 2) * (n - a - b) ≤ J.card := (Nat.mul_le_mul_right _ hoddc).trans hmin
    have h4 : J.card = (n - a - b) + b := by omega
    nlinarith
  have hab : a + 1 ≤ b := le_trans (Nat.le_mul_of_pos_right _ hc1) hmain
  obtain ⟨e, he⟩ : ∃ e, n = 2 * b + e := ⟨n - 2 * b, by omega⟩
  have hc2 : n - a - b = (b - a) + e := by omega
  obtain ⟨k, hk⟩ : ∃ k, b = a + 1 + k := ⟨b - a - 1, by omega⟩
  have hc3 : n - a - b = k + 1 + e := by omega
  rw [hc3] at hmain
  have he0 : e = 0 := by
    by_contra h
    have : (a + 1) * (k + 2) ≤ (a + 1) * (k + 1 + e) := Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hak : a = 0 ∨ k = 0 := by
    by_contra h
    rw [not_or] at h
    have h3 : 1 ≤ a * k := Nat.mul_pos (Nat.pos_of_ne_zero h.1) (Nat.pos_of_ne_zero h.2)
    have h4 : (a + 1) * (k + 1) = a * k + a + k + 1 := by ring
    rw [he0, add_zero, h4] at hmain
    omega
  have hn2 : n = 2 * b := by omega
  refine ⟨?_, hn2, ?_⟩
  · have hNu : N = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_univ, ← hn, hNc]
      rcases hak with h0 | h0
      · have h3 : n - a - b = b := by omega
        have h4 : odd.card * b ≤ 2 * b := by
          rw [h3] at hmin
          omega
        have h5 := Nat.le_of_mul_le_mul_right h4 (by omega)
        omega
      · omega
    intro x
    have : x ∈ N := hNu ▸ mem_univ x
    exact le_antisymm (hH x) (mem_filter.mp this).2
  rcases hak with h0 | h0
  swap
  · -- all components are single vertices
    refine Or.inl ⟨J, ?_, by omega⟩
    have h3 : ∑ K ∈ odd, K.card = ∑ K ∈ odd, 1 := by
      refine le_antisymm ?_ (sum_le_sum hpos)
      rw [← card_eq_sum_ones]
      omega
    have h4 := (sum_eq_sum_iff_of_le hpos).mp h3.symm
    have h5 : odd.biUnion id = J := by
      refine eq_of_subset_of_card_le (fun q hq => ?_) ?_
      · obtain ⟨K, hK, hqK⟩ := mem_biUnion.mp hq
        exact GeneralPositionNordhausGaddum.comps_subset (mem_filter.mp hK).1 hqK
      · rw [card_biUnion (s := odd) (t := id) (fun K hK K' hK' hne =>
          GeneralPositionNordhausGaddum.comps_disjoint (mem_filter.mp hK).1
            (mem_filter.mp hK').1 hne)]
        simp only [id]
        rw [h3, ← card_eq_sum_ones]
        omega
    intro p hp q hq hpq
    rw [← h5, coe_biUnion, Set.mem_iUnion₂] at hp
    obtain ⟨K, hK, hpK⟩ := hp
    by_contra hG
    have hqK : q ∈ K := GeneralPositionNordhausGaddum.comps_closed (mem_filter.mp hK).1 hpK
      hq ⟨hpq, hG⟩
    have h6 := h4 K hK
    exact hpq (card_le_one.mp h6.symm.le p hpK q hqK)
  · -- two odd components of order `b`
    have hA0 : A = ∅ := card_eq_zero.mp h0
    have h2 : 2 ≤ odd.card := by omega
    obtain ⟨K, hK, K', hK', hne⟩ := one_lt_card.mp h2
    have s1 : b ≤ K.card := by have := hsize K hK; omega
    have s2 : b ≤ K'.card := by have := hsize K' hK'; omega
    have hK1 := (mem_filter.mp hK).1
    have hK'1 := (mem_filter.mp hK').1
    have hdisj := GeneralPositionNordhausGaddum.comps_disjoint hK1 hK'1 hne
    have hun : K ∪ K' = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_union_of_disjoint hdisj, card_univ, ← hcard]
      omega
    have hKK : K.card + K'.card ≤ n := by
      rw [← card_union_of_disjoint hdisj, hun, card_univ, ← hcard]
    have eK : K.card = b := by omega
    have eK' : K'.card = b := by omega
    have hJu : J = univ := by rw [hJ, hA0, sdiff_empty]
    have cross : ∀ p ∈ K, ∀ q ∈ K', G.Adj p q := by
      intro p hp q hq
      have hpq : p ≠ q := fun e => Finset.disjoint_left.mp hdisj hp (e ▸ hq)
      by_contra hG
      have : q ∈ K := GeneralPositionNordhausGaddum.comps_closed hK1 hp
        (hJu ▸ mem_univ q) ⟨hpq, hG⟩
      exact Finset.disjoint_left.mp hdisj this hq
    have nb : ∀ (L L' : Finset β), Disjoint L L' → L'.card = b → (∀ p ∈ L, ∀ q ∈ L', G.Adj p q) →
        ∀ p ∈ L, ∀ q, G.Adj p q → q ∈ L' := by
      intro L L' _ hL' hc p hp q hpq
      have h3 : L' = G.neighborFinset p := by
        refine eq_of_subset_of_card_le (fun r hr => (mem_neighborFinset _ _ _).mpr (hc p hp r hr))
          ?_
        rw [card_neighborFinset_eq_degree, hL']
        exact hGb p
      exact h3 ▸ (mem_neighborFinset _ _ _).mpr hpq
    refine Or.inr ⟨?_, K, eK, fun p q => ?_⟩
    · have := (mem_filter.mp hK).2
      rwa [eK] at this
    have mem' : ∀ q, q ∉ K → q ∈ K' := fun q hq => by
      have : q ∈ K ∪ K' := hun ▸ mem_univ q
      exact (mem_union.mp this).resolve_left hq
    have nm : ∀ q ∈ K', q ∉ K := fun q hq h => Finset.disjoint_left.mp hdisj h hq
    by_cases hp : p ∈ K <;> by_cases hq : q ∈ K
    · refine iff_of_false (fun h => ?_) (by simp [hp, hq])
      exact nm q (nb K K' hdisj eK' cross p hp q h) hq
    · exact iff_of_true (cross p hp q (mem' q hq)) (by simp [hp, hq])
    · exact iff_of_true (cross q hq p (mem' p hp)).symm (by simp [hp, hq])
    · refine iff_of_false (fun h => ?_) (by simp [hp, hq])
      exact hq (nb K' K hdisj.symm eK (fun r hr s hs => (cross s hs r hr).symm) p (mem' p hp) q h)

end

end KaulReinigerGraphPacking
