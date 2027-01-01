/-
Packings by paths with two edges: the edges a largest packing leaves over lie in
different components, which bounds their number.
-/
import Conjectures.UlamDecompositions.Shapes
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Sym.Card

namespace UlamDecompositions

open Finset

variable {n : ℕ}

/-- Disjoint parts of `G`, each of the shape `S`. -/
structure Packing (S : Finset (Sym2 (Fin n)) → Prop) (G : Finset (Sym2 (Fin n)))
    (K : Finset (Finset (Sym2 (Fin n)))) : Prop where
  sub : ∀ c ∈ K, c ⊆ G
  shape : ∀ c ∈ K, S c
  disj : ∀ c ∈ K, ∀ d ∈ K, c ≠ d → Disjoint c d

/-- The edges of `G` outside the parts. -/
def left (G : Finset (Sym2 (Fin n))) (K : Finset (Finset (Sym2 (Fin n)))) :
    Finset (Sym2 (Fin n)) :=
  G \ K.biUnion id

theorem mem_left {G : Finset (Sym2 (Fin n))} {K : Finset (Finset (Sym2 (Fin n)))} {e} :
    e ∈ left G K ↔ e ∈ G ∧ ∀ c ∈ K, e ∉ c := by
  simp [left]

variable {S : Finset (Sym2 (Fin n)) → Prop} {G : Finset (Sym2 (Fin n))}
  {K : Finset (Finset (Sym2 (Fin n)))}

theorem Packing.empty : Packing S G ∅ := ⟨by simp, by simp, by simp⟩

theorem Packing.mono {K'} (h : Packing S G K) (h' : K' ⊆ K) : Packing S G K' :=
  ⟨fun c hc => h.sub c (h' hc), fun c hc => h.shape c (h' hc),
    fun c hc d hd => h.disj c (h' hc) d (h' hd)⟩

theorem Packing.biUnion_sub (h : Packing S G K) : K.biUnion id ⊆ G :=
  biUnion_subset.2 h.sub

theorem Packing.card_biUnion {k : ℕ} (h : Packing S G K) (hk : ∀ c, S c → c.card = k) :
    (K.biUnion id).card = k * K.card := by
  refine (Finset.card_biUnion (t := id) (fun c hc d hd hcd => h.disj c hc d hd hcd)).trans ?_
  simp only [id]
  rw [sum_congr rfl (g := fun _ => k) (fun c hc => hk c (h.shape c hc)), sum_const, smul_eq_mul,
    mul_comm]

theorem Packing.card_left {k : ℕ} (h : Packing S G K) (hk : ∀ c, S c → c.card = k) :
    (left G K).card + k * K.card = G.card := by
  rw [← h.card_biUnion hk, left, card_sdiff_add_card_eq_card h.biUnion_sub]

/-- Add one part made of unused edges. -/
theorem Packing.insert (h : Packing S G K) {c : Finset (Sym2 (Fin n))} (hc : c ⊆ G) (hS : S c)
    (hd : ∀ d ∈ K, Disjoint c d) : Packing S G (insert c K) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [mem_insert, forall_eq_or_imp]
    exact ⟨hc, h.sub⟩
  · simp only [mem_insert, forall_eq_or_imp]
    exact ⟨hS, h.shape⟩
  · intro a ha b hb hab
    rcases mem_insert.1 ha with rfl | ha <;> rcases mem_insert.1 hb with hb' | hb
    · exact absurd hb'.symm hab
    · exact hd _ hb
    · exact hb' ▸ (hd _ ha).symm
    · exact h.disj a ha b hb hab

theorem exists_maxPacking (S : Finset (Sym2 (Fin n)) → Prop) (G : Finset (Sym2 (Fin n))) :
    ∃ K, Packing S G K ∧ ∀ K', Packing S G K' → K'.card ≤ K.card := by
  classical
  have key : ∀ K', Packing S G K' → K' ∈ G.powerset.powerset.filter (Packing S G) :=
    fun K' h => mem_filter.2 ⟨mem_powerset.2 fun c hc => mem_powerset.2 (h.sub c hc), h⟩
  obtain ⟨K, hK, hmax⟩ := exists_max_image (G.powerset.powerset.filter (Packing S G)) card
    ⟨∅, key _ Packing.empty⟩
  exact ⟨K, (mem_filter.1 hK).2, fun K' h => hmax _ (key _ h)⟩

theorem IsCherry.card {c : Finset (Sym2 (Fin n))} (h : IsCherry c) : c.card = 2 := by
  obtain ⟨a, b, d, hab, had, hbd, rfl⟩ := h
  exact card_pair fun h => hbd (Sym2.congr_right.1 h)

theorem IsTwo.card {c : Finset (Sym2 (Fin n))} (h : IsTwo c) : c.card = 2 := by
  obtain ⟨a, b, d, e, h, rfl⟩ := h
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  refine card_pair fun hc => ?_
  rcases Sym2.eq_iff.1 hc with ⟨h1, _⟩ | ⟨h1, _⟩
  exacts [h.1.2.1 h1, h.1.2.2 h1]

/-- Two edges at a common vertex form a path. -/
theorem isCherry_pair {e f : Sym2 (Fin n)} {v : Fin n} (he : ¬ e.IsDiag) (hf : ¬ f.IsDiag)
    (hef : e ≠ f) (hve : v ∈ e) (hvf : v ∈ f) : IsCherry {e, f} := by
  obtain ⟨x, rfl⟩ := Sym2.mem_iff_exists.1 hve
  obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hvf
  exact ⟨v, x, y, fun h => he (Sym2.mk_isDiag_iff.2 h), fun h => hf (Sym2.mk_isDiag_iff.2 h),
    fun h => hef (h ▸ rfl), rfl⟩

/-- The two edges of a path share a vertex. -/
theorem IsCherry.common {c : Finset (Sym2 (Fin n))} (h : IsCherry c) {g g' : Sym2 (Fin n)}
    (hg : g ∈ c) (hg' : g' ∈ c) : ∃ v, v ∈ g ∧ v ∈ g' := by
  obtain ⟨a, b, d, _, _, _, rfl⟩ := h
  refine ⟨a, ?_, ?_⟩
  · rcases mem_insert.1 hg with rfl | h
    · exact Sym2.mem_mk_left _ _
    · rw [mem_singleton.1 h]; exact Sym2.mem_mk_left _ _
  · rcases mem_insert.1 hg' with rfl | h
    · exact Sym2.mem_mk_left _ _
    · rw [mem_singleton.1 h]; exact Sym2.mem_mk_left _ _

/-- Exchange one path of a packing for two unused edges' worth of another. -/
theorem Packing.exchange (h : Packing S G K) {c d : Finset (Sym2 (Fin n))} (hc : c ∈ K)
    (hd : d ⊆ G) (hS : S d) (hdis : ∀ a ∈ K, a ≠ c → Disjoint d a) (hne : d.Nonempty) :
    Packing S G (Insert.insert d (K.erase c)) ∧ (Insert.insert d (K.erase c)).card = K.card := by
  refine ⟨(h.mono (erase_subset _ _)).insert hd hS fun a ha =>
    hdis a (mem_of_mem_erase ha) (ne_of_mem_erase ha), ?_⟩
  have : d ∉ K.erase c := fun hm => by
    obtain ⟨x, hx⟩ := hne
    exact disjoint_left.1 (hdis d (mem_of_mem_erase hm) (ne_of_mem_erase hm)) hx hx
  rw [card_insert_of_notMem this, card_erase_add_one hc]

/-- In a largest packing no path joins two different edges that are left over. -/
theorem left_not_joined (hG : ∀ e ∈ G, ¬ e.IsDiag) {u v : Fin n}
    (w : (graph G).Walk u v) :
    ∀ K, Packing IsCherry G K → (∀ K', Packing IsCherry G K' → K'.card ≤ K.card) →
      ∀ e ∈ left G K, ∀ f ∈ left G K, e ≠ f → u ∈ e → v ∈ f → False := by
  induction w with
  | nil =>
    intro K hK hmax e he f hf hef hue hvf
    have hc : IsCherry {e, f} :=
      isCherry_pair (hG _ (mem_left.1 he).1) (hG _ (mem_left.1 hf).1) hef hue hvf
    have hnew : {e, f} ∉ K := fun h => (mem_left.1 he).2 _ h (mem_insert_self _ _)
    have := hmax _ (hK.insert (c := {e, f})
      (insert_subset (mem_left.1 he).1 (singleton_subset_iff.2 (mem_left.1 hf).1)) hc
      fun d hd => by
        rw [disjoint_insert_left, disjoint_singleton_left]
        exact ⟨(mem_left.1 he).2 d hd, (mem_left.1 hf).2 d hd⟩)
    rw [card_insert_of_notMem hnew] at this
    omega
  | @cons u x v hadj w ih =>
    intro K hK hmax e he f hf hef hue hvf
    by_cases hxe : x ∈ e
    · exact ih K hK hmax e he f hf hef hxe hvf
    have hgG : s(u, x) ∈ G := by
      simp only [graph, SimpleGraph.fromEdgeSet_adj, mem_coe] at hadj
      exact hadj.1
    set g := s(u, x) with hg
    have hge : g ≠ e := fun h => hxe (h ▸ Sym2.mem_mk_right _ _)
    have hue' := Sym2.mem_mk_left u x
    by_cases hgL : g ∈ left G K
    · -- two left over edges at `u`
      have hc : IsCherry {e, g} := isCherry_pair (hG _ (mem_left.1 he).1) (hG _ hgG)
        hge.symm hue hue'
      have hnew : {e, g} ∉ K := fun h => (mem_left.1 he).2 _ h (mem_insert_self _ _)
      have := hmax _ (hK.insert (c := {e, g})
        (insert_subset (mem_left.1 he).1 (singleton_subset_iff.2 hgG)) hc
        fun d hd => by
          rw [disjoint_insert_left, disjoint_singleton_left]
          exact ⟨(mem_left.1 he).2 d hd, (mem_left.1 hgL).2 d hd⟩)
      rw [card_insert_of_notMem hnew] at this
      omega
    obtain ⟨c, hcK, hgc⟩ : ∃ c ∈ K, g ∈ c := by
      by_contra h
      exact hgL (mem_left.2 ⟨hgG, fun c hc hgc => h ⟨c, hc, hgc⟩⟩)
    -- the other edge of the path through `g`
    obtain ⟨g', hg'c, hg'g⟩ := exists_mem_ne
      (by rw [(hK.shape c hcK).card]; omega : 1 < c.card) g
    have hg'G : g' ∈ G := hK.sub c hcK hg'c
    have eother : ∀ a ∈ K, a ≠ c → e ∉ a := fun a ha _ => (mem_left.1 he).2 a ha
    have cdis : ∀ a ∈ K, a ≠ c → ∀ y ∈ c, y ∉ a := fun a ha hac y hy =>
      disjoint_left.1 (hK.disj c hcK a ha hac.symm) hy
    have fc : f ∉ c := (mem_left.1 hf).2 c hcK
    have ec : e ∉ c := (mem_left.1 he).2 c hcK
    -- replace the path `c` by the path formed by `e` and one edge of `c`
    have swap : ∀ a b : Sym2 (Fin n), a ∈ c → b ∈ c → a ≠ b → (∃ y, y ∈ e ∧ y ∈ a) →
        ∃ K', Packing IsCherry G K' ∧ (∀ K'', Packing IsCherry G K'' → K''.card ≤ K'.card) ∧
          b ∈ left G K' ∧ f ∈ left G K' := by
      intro a b hac hbc hab ⟨y, hye, hya⟩
      have haG : a ∈ G := hK.sub c hcK hac
      have hea : e ≠ a := fun h => ec (h ▸ hac)
      have hd : IsCherry {e, a} :=
        isCherry_pair (hG _ (mem_left.1 he).1) (hG _ haG) hea hye hya
      obtain ⟨hp, hcard⟩ := hK.exchange hcK (d := {e, a})
        (insert_subset (mem_left.1 he).1 (singleton_subset_iff.2 haG)) hd
        (fun k hk hkc => by
          rw [disjoint_insert_left, disjoint_singleton_left]
          exact ⟨eother k hk hkc, cdis k hk hkc a hac⟩)
        (insert_nonempty _ _)
      refine ⟨_, hp, fun K'' h => hcard ▸ hmax K'' h, ?_, ?_⟩
      · refine mem_left.2 ⟨hK.sub c hcK hbc, fun k hk => ?_⟩
        rcases mem_insert.1 hk with rfl | hk
        · rw [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => ec (h ▸ hbc), hab.symm⟩
        · exact cdis k (mem_of_mem_erase hk) (ne_of_mem_erase hk) b hbc
      · refine mem_left.2 ⟨(mem_left.1 hf).1, fun k hk => ?_⟩
        rcases mem_insert.1 hk with rfl | hk
        · rw [mem_insert, mem_singleton, not_or]
          exact ⟨hef.symm, fun h => fc (h ▸ hac)⟩
        · exact (mem_left.1 hf).2 k (mem_of_mem_erase hk)
    obtain ⟨y, hyg, hyg'⟩ := (hK.shape c hcK).common hgc hg'c
    have hg'f : g' ≠ f := fun h => fc (h ▸ hg'c)
    have hgf : g ≠ f := fun h => fc (h ▸ hgc)
    rcases Sym2.mem_iff.1 hyg with rfl | rfl
    · -- `g'` passes through the vertex shared with `e`
      obtain ⟨K', hp, hm, hb, hf'⟩ := swap g' g hg'c hgc hg'g ⟨y, hue, hyg'⟩
      exact ih K' hp hm g hb f hf' hgf (Sym2.mem_mk_right _ _) hvf
    · -- `g'` passes through the far end of `g`
      obtain ⟨K', hp, hm, hb, hf'⟩ := swap g g' hgc hg'c hg'g.symm ⟨u, hue, hue'⟩
      exact ih K' hp hm g' hb f hf' hg'f hyg' hvf

/-! ### Counting -/

/-- All edges inside a set of vertices. -/
def inside (X : Finset (Fin n)) : Finset (Sym2 (Fin n)) := X.offDiag.image Sym2.mk.uncurry

theorem mem_inside {X : Finset (Fin n)} {e : Sym2 (Fin n)} :
    e ∈ inside X ↔ (∀ v ∈ e, v ∈ X) ∧ ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [inside, mem_image, mem_offDiag, Prod.exists, Function.uncurry_apply_pair,
      Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff]
    constructor
    · rintro ⟨x, y, ⟨hx, hy, hxy⟩, h⟩
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [⟨⟨hx, hy⟩, hxy⟩, ⟨⟨hy, hx⟩, hxy.symm⟩]
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a, b, ⟨ha, hb, hab⟩, rfl⟩

theorem card_inside (X : Finset (Fin n)) : (inside X).card = X.card.choose 2 :=
  Sym2.card_image_offDiag X

theorem choose_two_merge {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    a.choose 2 + b.choose 2 ≤ 1 + (a + b - 2).choose 2 := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 2 := ⟨a - 2, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 2 := ⟨b - 2, by omega⟩
  have key : ∀ k, (k + 2).choose 2 * 2 = k * k + 3 * k + 2 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [show k + 1 + 2 = (k + 2) + 1 from rfl, Nat.choose_succ_succ', Nat.choose_one_right,
        add_mul, ih]
      ring
  rw [show x + 2 + (y + 2) - 2 = (x + y) + 2 by omega]
  have h1 := key x
  have h2 := key y
  have h3 := key (x + y)
  have h4 : (x + y) * (x + y) = x * x + y * y + 2 * (x * y) := by ring
  omega

/-- Merging groups of at least two vertices. -/
theorem sum_choose_two_le {ι : Type*} (s : Finset ι) (a : ι → ℕ) (ha : ∀ i ∈ s, 2 ≤ a i)
    (w : ℕ) (hw : 2 ≤ w) :
    ∑ i ∈ s, (a i).choose 2 + w.choose 2 ≤
      s.card + (w + ∑ i ∈ s, a i - 2 * s.card).choose 2 := by
  classical
  induction s using Finset.induction_on generalizing w with
  | empty => simp
  | insert i s hi ih =>
    have hai := ha i (mem_insert_self _ _)
    have hm := choose_two_merge hai hw
    have := ih (fun j hj => ha j (mem_insert_of_mem hj)) (a i + w - 2) (by omega)
    rw [sum_insert hi, sum_insert hi, card_insert_of_notMem hi]
    rw [show a i + w - 2 + ∑ i ∈ s, a i - 2 * s.card =
      w + (a i + ∑ i ∈ s, a i) - 2 * (s.card + 1) by omega] at this
    omega

/-- With `n − 1` edges a largest packing leaves at most `oddMax n` edges over. -/
theorem card_left_le (hn : 20 ≤ n) (hG : ∀ e ∈ G, ¬ e.IsDiag) (hGc : G.card = n - 1)
    (hK : Packing IsCherry G K) (hmax : ∀ K', Packing IsCherry G K' → K'.card ≤ K.card) :
    (left G K).card ≤ oddMax n := by
  classical
  obtain ⟨_, hm, hl, _, hmin⟩ := lastGroup_spec hn
  obtain ⟨ho, _, _, _⟩ := oddMax_spec hn
  have hpar := hK.card_left fun c hc => IsCherry.card hc
  set L := left G K with hL
  rcases L.eq_empty_or_nonempty with h0 | ⟨e₀, he₀⟩
  · simp [h0]
  -- the components of the edges left over
  let rep : Sym2 (Fin n) → Fin n := fun e => e.out.1
  have hrep : ∀ e : Sym2 (Fin n), rep e ∈ e := fun e => e.out_fst_mem
  let V : Sym2 (Fin n) → Finset (Fin n) := fun e => univ.filter ((graph G).Reachable (rep e))
  have hV : ∀ e x, x ∈ V e ↔ (graph G).Reachable (rep e) x := fun e x => by simp [V]
  have adj : ∀ a b : Fin n, s(a, b) ∈ G → (graph G).Adj a b := by
    intro a b h
    simp only [graph, SimpleGraph.fromEdgeSet_adj, mem_coe]
    exact ⟨h, fun hab => hG _ h (Sym2.mk_isDiag_iff.2 hab)⟩
  have two : ∀ e ∈ L, 2 ≤ (V e).card := by
    intro e he
    have heG := (mem_left.1 he).1
    obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 (hrep e)
    have ha : (graph G).Adj (rep e) y := adj _ _ (hy ▸ heG)
    exact one_lt_card.2 ⟨rep e, (hV _ _).2 .rfl, y, (hV _ _).2 ha.reachable, ha.ne⟩
  have disj : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → Disjoint (V e) (V f) := by
    intro e he f hf hef
    rw [disjoint_left]
    intro x hxe hxf
    obtain ⟨w⟩ := ((hV _ _).1 hxe).trans ((hV _ _).1 hxf).symm
    exact left_not_joined hG w K hK hmax e he f hf hef (hrep e) (hrep f)
  -- every edge lies in one component or in the remaining vertices
  set W : Finset (Fin n) := univ \ L.biUnion V with hW
  have cover : G ⊆ (L.erase e₀).biUnion (fun e => inside (V e)) ∪ inside (V e₀ ∪ W) := by
    intro g hg
    induction g using Sym2.ind with
    | _ a b =>
      have hab := adj a b hg
      have closed : ∀ e, a ∈ V e → ∀ v ∈ s(a, b), v ∈ V e := by
        intro e ha v hv
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact ha
        · exact (hV _ _).2 (((hV _ _).1 ha).trans hab.reachable)
      rw [mem_union, mem_biUnion]
      by_cases ha : ∃ e ∈ L, a ∈ V e
      · obtain ⟨e, he, hae⟩ := ha
        by_cases h : e = e₀
        · exact Or.inr (mem_inside.2
            ⟨fun v hv => mem_union_left _ (h ▸ closed e hae v hv), hG _ hg⟩)
        · exact Or.inl ⟨e, mem_erase.2 ⟨h, he⟩, mem_inside.2 ⟨closed e hae, hG _ hg⟩⟩
      · refine Or.inr (mem_inside.2 ⟨fun v hv => mem_union_right _ ?_, hG _ hg⟩)
        rw [hW, mem_sdiff, mem_biUnion]
        refine ⟨mem_univ _, fun ⟨e, he, hve⟩ => ha ⟨e, he, ?_⟩⟩
        rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact hve
        · exact (hV _ _).2 (((hV _ _).1 hve).trans hab.symm.reachable)
  have hsum : ∑ e ∈ L.erase e₀, (V e).card + (V e₀ ∪ W).card ≤ n := by
    have hd : Disjoint ((L.erase e₀).biUnion V) (V e₀ ∪ W) := by
      rw [disjoint_biUnion_left]
      intro e he
      rw [disjoint_union_right]
      refine ⟨disj e (mem_of_mem_erase he) e₀ he₀ (ne_of_mem_erase he), ?_⟩
      rw [hW]
      exact disjoint_sdiff.mono_left (subset_biUnion_of_mem V (mem_of_mem_erase he))
    rw [← card_biUnion fun e he f hf hef =>
      disj e (mem_of_mem_erase he) f (mem_of_mem_erase hf) hef, ← card_union_of_disjoint hd]
    exact (card_le_univ _).trans (by simp)
  have hlast : 2 ≤ (V e₀ ∪ W).card := (two e₀ he₀).trans (card_le_card subset_union_left)
  have hcount := (card_le_card cover).trans (card_union_le _ _)
  rw [card_inside, hGc] at hcount
  have hb := card_biUnion_le (s := L.erase e₀) (t := fun e => inside (V e))
  simp only [card_inside] at hb
  have hmerge := sum_choose_two_le (L.erase e₀) (fun e => (V e).card)
    (fun e he => two e (mem_of_mem_erase he)) _ hlast
  have hcard : (L.erase e₀).card + 1 = L.card := card_erase_add_one he₀
  have htwo : 2 * (L.erase e₀).card ≤ ∑ e ∈ L.erase e₀, (V e).card := by
    have := card_nsmul_le_sum (L.erase e₀) (fun e => (V e).card) 2
      (fun e he => two e (mem_of_mem_erase he))
    rw [smul_eq_mul] at this
    omega
  set h := n - 2 * (L.erase e₀).card with hh
  have hmono : ((V e₀ ∪ W).card + ∑ e ∈ L.erase e₀, (V e).card - 2 * (L.erase e₀).card).choose 2
      ≤ h.choose 2 := Nat.choose_le_choose 2 (by omega)
  have h2 : 2 ≤ h := by omega
  have hmain : n - 1 ≤ (L.erase e₀).card + h.choose 2 := by omega
  have hsq : n - 1 ≤ (h - 1) ^ 2 := by
    obtain ⟨d, hd⟩ : ∃ d, h = d + 2 := ⟨h - 2, by omega⟩
    have e1 : h.choose 2 * 2 ≤ (d + 2) * (d + 1) := by
      rw [hd, Nat.choose_two_right]
      exact Nat.div_mul_le_self _ _
    have e2 : (d + 2) * (d + 1) = d * d + 3 * d + 2 := by ring
    have e3 : (h - 1) ^ 2 = d * d + 2 * d + 1 := by
      rw [hd, show d + 2 - 1 = d + 1 from rfl]; ring
    omega
  have := hmin h (by omega) hsq (by omega)
  omega

/-- With at most `n − 1` edges, `m + leftover ≤ n − 1 + oddMax n`. -/
theorem card_left_le_of_le (hn : 20 ≤ n) (hG : ∀ e ∈ G, ¬ e.IsDiag) (hGc : G.card ≤ n - 1)
    (hK : Packing IsCherry G K) (hmax : ∀ K', Packing IsCherry G K' → K'.card ≤ K.card) :
    G.card + (left G K).card ≤ n - 1 + oddMax n := by
  classical
  have hGU : G ⊆ inside univ := fun e he => mem_inside.2 ⟨fun _ _ => mem_univ _, hG e he⟩
  have hroom : n - 1 ≤ (inside (univ : Finset (Fin n))).card := by
    rw [card_inside, card_univ, Fintype.card_fin, Nat.choose_two_right,
      Nat.le_div_iff_mul_le (by norm_num)]
    calc (n - 1) * 2 ≤ (n - 1) * n := Nat.mul_le_mul_left _ (by omega)
      _ = n * (n - 1) := mul_comm _ _
  obtain ⟨G', h1, h2, h3⟩ := exists_subsuperset_card_eq hGU hGc hroom
  have hG' : ∀ e ∈ G', ¬ e.IsDiag := fun e he => (mem_inside.1 (h2 he)).2
  obtain ⟨K', hK', hmax'⟩ := exists_maxPacking IsCherry G'
  have hl' := card_left_le hn hG' h3 hK' hmax'
  -- dropping the paths which use new edges
  have hres : Packing IsCherry G (K'.filter (· ⊆ G)) :=
    ⟨fun c hc => (mem_filter.1 hc).2, fun c hc => hK'.shape c (mem_filter.1 hc).1,
      fun c hc d hd => hK'.disj c (mem_filter.1 hc).1 d (mem_filter.1 hd).1⟩
  have hbad : (K'.filter fun c => ¬ c ⊆ G).card ≤ (G' \ G).card := by
    have hb : Packing IsCherry G' (K'.filter fun c => ¬ c ⊆ G) := hK'.mono (filter_subset _ _)
    have : ∀ c ∈ K'.filter (fun c => ¬ c ⊆ G), 1 ≤ (c \ G).card := by
      intro c hc
      rw [Nat.one_le_iff_ne_zero, Ne, card_eq_zero, sdiff_eq_empty_iff_subset]
      exact (mem_filter.1 hc).2
    have hsum := card_nsmul_le_sum _ (fun c => (c \ G).card) 1 this
    rw [smul_eq_mul, mul_one, ← card_biUnion fun c hc d hd hcd =>
      (hb.disj c hc d hd hcd).mono sdiff_subset sdiff_subset] at hsum
    exact hsum.trans (card_le_card (biUnion_subset.2 fun c hc =>
      sdiff_subset_sdiff (hb.sub c hc) Subset.rfl))
  have hsplit := card_filter_add_card_filter_not (s := K') (p := (· ⊆ G))
  have hle := hmax _ hres
  have e1 := hK.card_left fun c hc => IsCherry.card hc
  have e2 := hK'.card_left fun c hc => IsCherry.card hc
  rw [card_sdiff_of_subset h1] at hbad
  omega

end UlamDecompositions
