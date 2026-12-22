import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Tactic

/-!
# Bermond–Thomassen: sharp digon threshold and a triangle-rescue range

Formalization of `results/bermond-thomassen-digons/PROOF.md`.

A finite loopless digraph (opposite arcs allowed) is an irreflexive decidable relation
`adj : V → V → Prop` on a `Fintype V`; `outDeg adj v` is the number of `w` with `adj v w`.
Write `d = 2k - 1` (hypothesis `d + 1 = 2 * k`) and `|V| = d + r`.

* `digon_packing`: if every out-degree is at least `d` and `r (r - 1) < 2 d`, there are `k`
  pairwise vertex-disjoint digons (Part 1).
* `digon_range_sharp`: for every `r` with `r (r - 1) ≥ 2 d` there is a digraph with these
  degree and order parameters and no `k` disjoint digons (sharpness of Part 1).
* `triangle_rescue`: if `d ≥ 9` and `r (r - 1) < 4 d - 6`, there are either `k` disjoint digons
  or one directed triangle and `k - 1` digons, all vertex-disjoint (Part 2).

The Tutte–Berge barrier is derived from Mathlib's `SimpleGraph.tutte` direction
`SimpleGraph.exists_isTutteViolator` by adding universal vertices (`exists_barrier`); no
hypothesis beyond Mathlib is assumed.
-/

namespace BermondThomassenDigons

open Finset

lemma sum_sq_sub_le {ι : Type*} (I : Finset ι) (f : ι → ℕ) (hf : ∀ j ∈ I, 1 ≤ f j) :
    ∑ j ∈ I, (f j * f j - f j) ≤ (∑ j ∈ I, f j - I.card) * (∑ j ∈ I, f j - I.card + 1) := by
  set B := ∑ j ∈ I, (f j - 1) with hB
  have hBeq : ∑ j ∈ I, f j - I.card = B := by
    rw [hB, Finset.sum_tsub_distrib _ hf]; simp
  rw [hBeq]
  have h1 : ∀ j ∈ I, f j * f j - f j = (f j - 1) * (f j - 1) + (f j - 1) := by
    intro j hj
    obtain ⟨b, hb⟩ : ∃ b, f j = b + 1 := ⟨f j - 1, by have := hf j hj; omega⟩
    rw [hb, Nat.add_sub_cancel]
    have : (b + 1) * (b + 1) = b * b + b + (b + 1) := by ring
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← hB]
  have h2 : ∑ j ∈ I, (f j - 1) * (f j - 1) ≤ ∑ j ∈ I, (f j - 1) * B :=
    Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _ (by
      rw [hB]; exact Finset.single_le_sum (f := fun j => f j - 1) (fun _ _ => Nat.zero_le _) hj)
  rw [← Finset.sum_mul, ← hB] at h2
  nlinarith

lemma card_same_le_sum {α κ : Type*} [DecidableEq α] [DecidableEq κ] (W : Finset α)
    (c : α → κ) :
    (W.offDiag.filter (fun p => c p.1 = c p.2)).card ≤ ∑ j ∈ W.image c,
      ((W.filter (fun a => c a = j)).card * (W.filter (fun a => c a = j)).card -
        (W.filter (fun a => c a = j)).card) := by
  have hsub : W.offDiag.filter (fun p => c p.1 = c p.2) ⊆
      (W.image c).biUnion (fun j => (W.filter (fun a => c a = j)).offDiag) := by
    intro p hp
    simp only [mem_filter, mem_offDiag] at hp
    simp only [mem_biUnion, mem_image, mem_offDiag, mem_filter]
    exact ⟨c p.1, ⟨p.1, hp.1.1, rfl⟩, ⟨hp.1.1, rfl⟩, ⟨hp.1.2.1, hp.2.symm⟩, hp.1.2.2⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  simp only [offDiag_card, le_refl]

lemma card_same_le {α κ : Type*} [DecidableEq α] [DecidableEq κ] (W : Finset α) (c : α → κ) :
    (W.offDiag.filter (fun p => c p.1 = c p.2)).card ≤
      (W.card - (W.image c).card) * (W.card - (W.image c).card + 1) := by
  have hsub : W.offDiag.filter (fun p => c p.1 = c p.2) ⊆
      (W.image c).biUnion (fun j => (W.filter (fun a => c a = j)).offDiag) := by
    intro p hp
    simp only [mem_filter, mem_offDiag] at hp
    simp only [mem_biUnion, mem_image, mem_offDiag, mem_filter]
    exact ⟨c p.1, ⟨p.1, hp.1.1, rfl⟩, ⟨hp.1.1, rfl⟩, ⟨hp.1.2.1, hp.2.symm⟩, hp.1.2.2⟩
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  simp only [offDiag_card]
  have hW := card_eq_sum_card_image c W
  have := sum_sq_sub_le (W.image c) (fun j => (W.filter (fun a => c a = j)).card) (by
    intro j hj
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hj
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, rfl⟩⟩)
  simpa [← hW] using this

/-- Arc counting inside `W`. -/
lemma arc_bound {α κ : Type*} [DecidableEq α] [DecidableEq κ] (W : Finset α)
    (adj : α → α → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (c : α → κ)
    (hc : ∀ x ∈ W, ∀ y ∈ W, adj x y → adj y x → c x = c y) :
    2 * ((W ×ˢ W).filter (fun p => adj p.1 p.2)).card ≤
      W.card * W.card - W.card + (W.offDiag.filter (fun p => c p.1 = c p.2)).card := by
  set Arcs := (W ×ˢ W).filter (fun p => adj p.1 p.2)
  set A1 := Arcs.filter (fun p => ¬ c p.1 = c p.2)
  set A2 := Arcs.filter (fun p => c p.1 = c p.2)
  set Same := W.offDiag.filter (fun p => c p.1 = c p.2)
  set Diff := W.offDiag.filter (fun p => ¬ c p.1 = c p.2)
  have hsplit : A2.card + A1.card = Arcs.card := card_filter_add_card_filter_not _
  have hOD : Same.card + Diff.card = W.card * W.card - W.card := by
    rw [card_filter_add_card_filter_not, offDiag_card]
  have hA2 : A2.card ≤ Same.card := by
    apply card_le_card
    intro p hp
    simp only [A2, Arcs, Same, mem_filter, mem_product, mem_offDiag] at hp ⊢
    refine ⟨⟨hp.1.1.1, hp.1.1.2, ?_⟩, hp.2⟩
    intro h; have := hp.1.2; rw [h] at this; exact hirr _ this
  have hA1 : 2 * A1.card ≤ Diff.card := by
    have hdisj : Disjoint A1 (A1.image Prod.swap) := by
      rw [disjoint_left]
      intro p hp hp'
      obtain ⟨q, hq, rfl⟩ := mem_image.mp hp'
      simp only [A1, Arcs, mem_filter, mem_product, Prod.fst_swap, Prod.snd_swap] at hp hq
      exact hq.2 (hc _ hq.1.1.1 _ hq.1.1.2 hq.1.2 hp.1.2)
    have hcard : (A1.image Prod.swap).card = A1.card :=
      card_image_of_injective _ Prod.swap_injective
    have hsub : A1 ∪ A1.image Prod.swap ⊆ Diff := by
      intro p hp
      rcases mem_union.mp hp with hp | hp
      · simp only [A1, Arcs, Diff, mem_filter, mem_product, mem_offDiag] at hp ⊢
        refine ⟨⟨hp.1.1.1, hp.1.1.2, ?_⟩, hp.2⟩
        intro h; have := hp.1.2; rw [h] at this; exact hirr _ this
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp hp
        simp only [A1, Arcs, Diff, mem_filter, mem_product, mem_offDiag, Prod.fst_swap,
          Prod.snd_swap] at hq ⊢
        refine ⟨⟨hq.1.1.2, hq.1.1.1, ?_⟩, fun h => hq.2 h.symm⟩
        intro h; have := hq.1.2; rw [h] at this; exact hirr _ this
    have := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hcard] at this
    omega
  omega


/-- Out-degree of `v` in the digraph `adj`. -/
def outDeg {V : Type*} [Fintype V] (adj : V → V → Prop) [DecidableRel adj] (v : V) : ℕ :=
  (Finset.univ.filter (adj v)).card

lemma final_arith (d r s m t B : ℕ) (hm : m + s = d + r) (ht : s + r + 1 ≤ t) (htm : t ≤ m)
    (hB : B = m - t) (h : 2 * (m * (d - s)) ≤ m * m - m + B * (B + 1))
    (hr : r * (r - 1) < 2 * d) : False := by
  have h2s : 2 * s + 1 ≤ d := by omega
  have hBle : B + 2 * s + 1 ≤ d := by omega
  have hmm : m ≤ m * m := Nat.le_mul_self m
  have hrr : r * (r - 1) = r * r - r := Nat.mul_sub_one r r
  have hrr' : r ≤ r * r := Nat.le_mul_self r
  have hds : (↑(d - s) : ℤ) = (d : ℤ) - s := by push_cast [show s ≤ d by omega]; ring
  have hmz : (m : ℤ) = d + r - s := by omega
  have hr' : (r : ℤ) * r < 2 * d + r := by
    have : r * r < 2 * d + r := by omega
    exact_mod_cast this
  have h' : 2 * ((m : ℤ) * ((d : ℤ) - s)) ≤ (m : ℤ) * m - m + B * (B + 1) := by
    have : ((m * m - m : ℕ) : ℤ) = (m : ℤ) * m - m := by push_cast [hmm]; ring
    rw [← hds]; exact_mod_cast (by omega : 2 * (m * (d - s)) ≤ (m * m - m) + B * (B + 1))
  have hBz : (B : ℤ) + 2 * s + 1 ≤ d := by exact_mod_cast hBle
  have hss : (0 : ℤ) ≤ (s : ℤ) * ((s : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · simp [h0]
    · have : (1 : ℤ) ≤ s := by exact_mod_cast h0
      nlinarith
  have hsd : (0 : ℤ) ≤ (s : ℤ) * ((d : ℤ) - 2 * s - 1) := by
    apply mul_nonneg (by positivity); linarith
  have hBB : (B : ℤ) * (B + 1) ≤ ((d : ℤ) - 2 * s - 1) * ((d : ℤ) - 2 * s) := by
    have hB0 : (0 : ℤ) ≤ B := by positivity
    nlinarith
  rw [hmz] at h'
  nlinarith

/-- The counting half of the proof: a Tutte–Berge barrier in the digon graph is impossible. -/
lemma barrier_count {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (d r : ℕ)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (S : Finset V) (c : V → κ)
    (hc : ∀ x y, x ∉ S → y ∉ S → adj x y → adj y x → c x = c y) :
    Sᶜ.card + S.card = d + r ∧ 2 * (Sᶜ.card * (d - S.card)) ≤
      Sᶜ.card * Sᶜ.card - Sᶜ.card + (Sᶜ.offDiag.filter (fun p => c p.1 = c p.2)).card := by
  set W := Sᶜ with hWdef
  have hm : W.card + S.card = d + r := by
    rw [hWdef, card_compl, ← hcard]; have := S.card_le_univ; omega
  have harc := arc_bound W adj hirr c (fun x hx y hy hxy hyx =>
    hc x y (by simpa [hWdef] using hx) (by simpa [hWdef] using hy) hxy hyx)
  -- lower bound on arcs
  have hlow : W.card * (d - S.card) ≤ ((W ×ˢ W).filter (fun p => adj p.1 p.2)).card := by
    rw [card_filter, sum_product]
    have : ∀ x ∈ W, d - S.card ≤ ∑ y ∈ W, (if adj x y then 1 else 0) := by
      intro x _
      rw [← card_filter]
      change d - S.card ≤ (W.filter (adj x)).card
      have hsub : univ.filter (adj x) ⊆ W.filter (adj x) ∪ S := by
        intro y hy
        by_cases hyS : y ∈ S
        · exact mem_union_right _ hyS
        · exact mem_union_left _ (mem_filter.mpr ⟨by simpa [hWdef] using hyS,
            (mem_filter.mp hy).2⟩)
      have h1 := card_le_card hsub
      have h2 := card_union_le (W.filter (adj x)) S
      have h3 := hdeg x
      unfold outDeg at h3
      omega
    calc W.card * (d - S.card) = ∑ _x ∈ W, (d - S.card) := by simp
      _ ≤ _ := sum_le_sum this
  exact ⟨hm, by omega⟩

lemma no_barrier {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ]
    (adj : V → V → Prop) [DecidableRel adj] (hirr : ∀ v, ¬ adj v v) (d r : ℕ)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (hr : r * (r - 1) < 2 * d) (S : Finset V) (c : V → κ)
    (hc : ∀ x y, x ∉ S → y ∉ S → adj x y → adj y x → c x = c y)
    (hq : S.card + r + 1 ≤ (Sᶜ.image c).card) : False := by
  obtain ⟨hm, h⟩ := barrier_count adj hirr d r hdeg hcard S c hc
  have hsame := card_same_le Sᶜ c
  exact final_arith d r S.card Sᶜ.card (Sᶜ.image c).card _ hm hq card_image_le rfl
    (by omega) hr


universe u

/-- Relation underlying the augmented graph: two vertices of `V` are joined as in `J`;
every added vertex is universal. -/
def augRel {V : Type u} (J : SimpleGraph V) (t : ℕ) : V ⊕ Fin t → V ⊕ Fin t → Prop
  | Sum.inl a, Sum.inl b => J.Adj a b
  | _, _ => True

/-- `J` together with `t` added universal vertices. -/
def augGraph {V : Type u} (J : SimpleGraph V) (t : ℕ) : SimpleGraph (V ⊕ Fin t) where
  Adj x y := x ≠ y ∧ augRel J t x y
  symm := ⟨by
    intro x y ⟨h1, h2⟩
    refine ⟨h1.symm, ?_⟩
    rcases x with a | i <;> rcases y with b | j <;> simp_all [augRel, J.adj_comm]⟩
  loopless := ⟨fun x h => h.1 rfl⟩

lemma augGraph_adj_inl {V : Type u} (J : SimpleGraph V) (t : ℕ) (a b : V) :
    (augGraph J t).Adj (Sum.inl a) (Sum.inl b) ↔ J.Adj a b := by
  constructor
  · intro h; exact h.2
  · intro h; exact ⟨fun e => J.irrefl (by rw [Sum.inl_injective e] at h; exact h), h⟩

lemma augGraph_adj_inr {V : Type u} (J : SimpleGraph V) (t : ℕ) (x : V ⊕ Fin t) (i : Fin t)
    (h : x ≠ Sum.inr i) : (augGraph J t).Adj x (Sum.inr i) := by
  refine ⟨h, ?_⟩
  rcases x with a | j <;> simp [augRel]

/-- A perfect matching of the augmented graph yields `k` disjoint edges of `J`. -/
lemma edges_of_perfect {V : Type u} [Fintype V] [DecidableEq V] (J : SimpleGraph V) (k t : ℕ)
    (hn : Fintype.card V = 2 * k + t) (M : (augGraph J t).Subgraph) (hM : M.IsPerfectMatching) :
    ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧ ∀ i, J.Adj (a i) (b i) := by
  classical
  rw [SimpleGraph.Subgraph.isPerfectMatching_iff] at hM
  choose p hp huniq using hM
  have hpp : ∀ x, p (p x) = x := fun x => (huniq (p x) x (hp x).symm).symm
  have hpinj : Function.Injective p := fun x y h => by rw [← hpp x, h, hpp]
  have hpne : ∀ x, p x ≠ x := fun x h => (M.adj_sub (hp x)).1 (h.symm)
  let σ : V → V := fun v => Sum.elim id (fun _ => v) (p (Sum.inl v))
  let X : Finset V := univ.filter (fun v => (p (Sum.inl v)).isLeft)
  have hX : ∀ v ∈ X, p (Sum.inl v) = Sum.inl (σ v) := by
    intro v hv
    simp only [X, mem_filter, mem_univ, true_and] at hv
    rcases h : p (Sum.inl v) with w | j
    · simp [σ, h]
    · rw [h] at hv; simp at hv
  have hσX : ∀ v ∈ X, σ v ∈ X := by
    intro v hv
    simp only [X, mem_filter, mem_univ, true_and]
    rw [← hX v hv, hpp]; rfl
  have hσσ : ∀ v ∈ X, σ (σ v) = v := by
    intro v hv
    have h1 := hX (σ v) (hσX v hv)
    rw [← hX v hv, hpp] at h1
    exact (Sum.inl_injective h1).symm
  have hσne : ∀ v ∈ X, σ v ≠ v := by
    intro v hv h
    have := hpne (Sum.inl v)
    rw [hX v hv, h] at this; exact this rfl
  have hσadj : ∀ v ∈ X, J.Adj v (σ v) := by
    intro v hv
    have := M.adj_sub (hp (Sum.inl v))
    rw [hX v hv, augGraph_adj_inl] at this; exact this
  -- the complement of `X` is small
  have hXc : (univ.filter (fun v => ¬ (p (Sum.inl v)).isLeft)).card ≤ t := by
    have := card_le_card_of_injOn (fun v => p (Sum.inl v))
      (s := univ.filter (fun v => ¬ (p (Sum.inl v)).isLeft))
      (t := (univ : Finset (Fin t)).map Function.Embedding.inr) (by
        intro v hv
        rcases h : p (Sum.inl v) with w | j
        · simp [h] at hv
        · simp [h]) (fun v _ w _ h => Sum.inl_injective (hpinj h))
    simpa using this
  have hXcard : 2 * k ≤ X.card := by
    have := card_filter_add_card_filter_not (s := (univ : Finset V))
      (fun v => (p (Sum.inl v)).isLeft)
    rw [card_univ, hn] at this
    simp only [X]; omega
  let e := Fintype.equivFin V
  let R : Finset V := X.filter (fun v => e v < e (σ v))
  have hRX : ∀ v ∈ R, v ∈ X := fun v hv => (mem_filter.mp hv).1
  have hXR : X ⊆ R ∪ R.image σ := by
    intro v hv
    rcases lt_or_gt_of_ne (fun h => hσne v hv (e.injective h).symm) with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hv, h⟩)
    · refine mem_union_right _ (mem_image.mpr ⟨σ v, mem_filter.mpr ⟨hσX v hv, ?_⟩, hσσ v hv⟩)
      rw [hσσ v hv]; exact h
  have hRcard : k ≤ R.card := by
    have h1 := card_le_card hXR
    have h2 := card_union_le R (R.image σ)
    have h3 : (R.image σ).card ≤ R.card := card_image_le
    omega
  obtain ⟨R', hR'R, hR'card⟩ := exists_subset_card_eq hRcard
  let f : Fin k ≃ R' := (R'.equivFin.trans (finCongr hR'card)).symm
  have hfR : ∀ i, ((f i : R') : V) ∈ R := fun i => hR'R (f i).2
  refine ⟨fun i => (f i : V), fun i => σ (f i : V), ?_, fun i => hσadj _ (hRX _ (hfR i))⟩
  have hfinj : ∀ i j, ((f i : R') : V) = (f j : V) → i = j :=
    fun i j h => f.injective (Subtype.ext h)
  have hlt : ∀ i, e (f i : V) < e (σ (f i : V)) := fun i => (mem_filter.mp (hfR i)).2
  rintro (i | i) (j | j) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
  · rw [hfinj i j h]
  · exfalso
    have h1 := hlt i
    rw [h, hσσ _ (hRX _ (hfR j))] at h1
    exact lt_asymm h1 (hlt j)
  · exfalso
    have h2 := hlt j
    rw [← h, hσσ _ (hRX _ (hfR i))] at h2
    exact lt_asymm (hlt i) h2
  · have := congrArg σ h
    rw [hσσ _ (hRX _ (hfR i)), hσσ _ (hRX _ (hfR j))] at this
    rw [hfinj i j this]


/-- Tutte–Berge barrier, derived from Mathlib's Tutte theorem by adding `t` universal
vertices: if `J` has no `k` disjoint edges and `|V| = 2k + t`, there is a set `S` such that
`J - S` has at least `|S| + t + 2` components (encoded by a labelling `c` constant on edges). -/
lemma exists_barrier {V : Type u} [Fintype V] [DecidableEq V] (J : SimpleGraph V) (k t : ℕ)
    (hn : Fintype.card V = 2 * k + t)
    (hno : ¬ ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧ ∀ i, J.Adj (a i) (b i)) :
    ∃ (S : Finset V) (κ : Type u) (_ : DecidableEq κ) (c : V → κ),
      (∀ x y, x ∉ S → y ∉ S → J.Adj x y → c x = c y) ∧ S.card + t + 2 ≤ (Sᶜ.image c).card := by
  classical
  have hnoPM : ∀ M : (augGraph J t).Subgraph, ¬ M.IsPerfectMatching :=
    fun M hM => hno (edges_of_perfect J k t hn M hM)
  have heven : Even (Nat.card (V ⊕ Fin t)) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sum, hn, Fintype.card_fin]
    exact ⟨k + t, by ring⟩
  obtain ⟨u, hu⟩ := SimpleGraph.exists_isTutteViolator hnoPM heven
  unfold SimpleGraph.IsTutteViolator at hu
  set H := ((⊤ : (augGraph J t).Subgraph).deleteVerts u).coe with hH
  have hmemv : ∀ x, x ∈ ((⊤ : (augGraph J t).Subgraph).deleteVerts u).verts ↔ x ∉ u := by
    intro x; simp
  have hpar := (SimpleGraph.odd_ncard_oddComponents (G := H))
  have hNat : Nat.card ((⊤ : (augGraph J t).Subgraph).deleteVerts u).verts
      = (2 * k + t + t) - u.ncard := by
    rw [Nat.card_coe_set_eq, SimpleGraph.Subgraph.deleteVerts_verts,
      SimpleGraph.Subgraph.verts_top, Set.ncard_sdiff (Set.subset_univ u), Set.ncard_univ,
      Nat.card_eq_fintype_card, Fintype.card_sum, hn, Fintype.card_fin]
  by_cases hall : ∀ i : Fin t, Sum.inr i ∈ u
  swap
  · exfalso
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    let z : ((⊤ : (augGraph J t).Subgraph).deleteVerts u).verts := ⟨Sum.inr i, (hmemv _).2 hi⟩
    have hall_reach : ∀ x, H.connectedComponentMk x = H.connectedComponentMk z := by
      intro x
      by_cases hx : x = z
      · rw [hx]
      · apply SimpleGraph.ConnectedComponent.sound
        apply SimpleGraph.Adj.reachable
        simp only [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
          SimpleGraph.Subgraph.top_adj]
        refine ⟨by simp, (hmemv _).1 x.2, by simp, hi, augGraph_adj_inr J t x.1 i ?_⟩
        intro h; exact hx (Subtype.ext h)
    have hle : H.oddComponents.ncard ≤ 1 := by
      calc H.oddComponents.ncard ≤ ({H.connectedComponentMk z} : Set _).ncard := by
            apply Set.ncard_le_ncard _ (Set.finite_singleton _)
            intro C _
            induction C using SimpleGraph.ConnectedComponent.ind with
            | h x => simp [hall_reach x]
        _ = 1 := Set.ncard_singleton _
    have hu0 : u.ncard = 0 := by omega
    have hq1 : H.oddComponents.ncard = 1 := by omega
    rw [hq1, hNat, hu0] at hpar
    have : ¬ Odd (2 * k + t + t - 0) := by
      rw [Nat.not_odd_iff_even]; exact ⟨k + t, by omega⟩
    exact this (hpar.1 odd_one)
  · let S : Finset V := univ.filter (fun v => Sum.inl v ∈ u)
    have hu_eq : u = ↑(S.disjSum (univ : Finset (Fin t))) := by
      ext x; rcases x with v | i <;> simp [S, hall]
    have hucard : u.ncard = S.card + t := by
      rw [hu_eq, Set.ncard_coe_finset, card_disjSum, card_univ, Fintype.card_fin]
    let c : V → Option H.ConnectedComponent := fun v =>
      if h : Sum.inl v ∈ u then none else some (H.connectedComponentMk ⟨Sum.inl v, (hmemv _).2 h⟩)
    refine ⟨S, Option H.ConnectedComponent, inferInstance, c, ?_, ?_⟩
    · intro x y hx hy hxy
      have hx' : Sum.inl x ∉ u := by simpa [S] using hx
      have hy' : Sum.inl y ∉ u := by simpa [S] using hy
      simp only [c, hx', hy', dite_false, Option.some.injEq]
      apply SimpleGraph.ConnectedComponent.sound
      apply SimpleGraph.Adj.reachable
      simp only [hH, SimpleGraph.Subgraph.coe_adj, SimpleGraph.Subgraph.deleteVerts_adj,
        SimpleGraph.Subgraph.top_adj]
      exact ⟨by simp, hx', by simp, hy', (augGraph_adj_inl J t x y).2 hxy⟩
    · have hle : H.oddComponents.ncard ≤ (Sᶜ.image c).card := by
        rw [← Set.ncard_coe_finset]
        apply Set.ncard_le_ncard_of_injOn some
        · intro C _
          induction C using SimpleGraph.ConnectedComponent.ind with
          | h x =>
            obtain ⟨x, hx⟩ := x
            rcases x with v | i
            · have hv : Sum.inl v ∉ u := (hmemv _).1 hx
              simp only [coe_image, Set.mem_image, mem_coe, mem_compl]
              exact ⟨v, by simpa [S] using hv, by simp [c, hv]⟩
            · exact absurd (hall i) ((hmemv _).1 hx)
        · intro a _ b _ h; exact Option.some_injective _ h
      have hS : S.card ≤ 2 * k + t := by rw [← hn]; exact card_le_univ S
      rw [hNat, hucard] at hpar
      rw [hucard] at hu
      simp only [Nat.odd_iff] at hpar
      omega


/-- `adj` contains `k` pairwise vertex-disjoint digons: vertices `a i, b i` (`i < k`), all
`2k` of them distinct, with both arcs `a i → b i` and `b i → a i`. -/
def HasDisjointDigons {V : Type*} (adj : V → V → Prop) (k : ℕ) : Prop :=
  ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧ ∀ i, adj (a i) (b i) ∧ adj (b i) (a i)

/-- The digon graph: `x y` adjacent iff both opposite arcs are present. -/
def digonGraph {V : Type u} (adj : V → V → Prop) : SimpleGraph V where
  Adj x y := x ≠ y ∧ adj x y ∧ adj y x
  symm := ⟨fun _ _ ⟨h1, h2, h3⟩ => ⟨h1.symm, h3, h2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **Part 1 of the theorem (sharp digon threshold).**
Let `D` be a finite loopless digraph (opposite arcs allowed) on vertex type `V`, given by an
irreflexive relation `adj`. Let `d = 2k - 1`, `|V| = d + r`, and suppose every out-degree is at
least `d`. If `r (r - 1) < 2 d`, then `D` contains `k` pairwise vertex-disjoint digons. -/
theorem digon_packing {V : Type u} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (k d r : ℕ) (hd : d + 1 = 2 * k)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (hr : r * (r - 1) < 2 * d) :
    HasDisjointDigons adj k := by
  classical
  -- `r ≥ 1`
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hV : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
    have h1 : outDeg adj v ≤ Fintype.card V - 1 := by
      unfold outDeg
      have : univ.filter (adj v) ⊆ univ.erase v := by
        intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
        exact mem_erase.mpr ⟨fun h => hirr v (h ▸ hw), mem_univ _⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ] at this
      exact this
    have := hdeg v
    omega
  by_contra hno
  have hnoJ : ¬ ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧
      ∀ i, (digonGraph adj).Adj (a i) (b i) := by
    rintro ⟨a, b, hab, h⟩
    exact hno ⟨a, b, hab, fun i => ⟨(h i).2.1, (h i).2.2⟩⟩
  obtain ⟨S, κ, _, c, hc, hq⟩ := exists_barrier (digonGraph adj) k (r - 1) (by omega) hnoJ
  exact no_barrier adj hirr d r hdeg hcard hr S c
    (fun x y hx hy hxy hyx => hc x y hx hy ⟨fun h => hirr x (h ▸ hxy), hxy, hyx⟩) (by omega)


/-! ### Sharpness of the digon range -/

lemma card_lt_pairs (r : ℕ) :
    r * r - r ≤ 2 * ((univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)).card := by
  set L := (univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2)
  have hsub : (univ : Finset (Fin r)).offDiag ⊆ L ∪ L.image Prod.swap := by
    intro p hp
    rw [mem_offDiag] at hp
    rcases lt_or_gt_of_ne hp.2.2 with h | h
    · exact mem_union_left _ (by simp [L, h])
    · exact mem_union_right _ (mem_image.mpr ⟨p.swap, by simp [L, h], by simp⟩)
  have h1 := card_le_card hsub
  rw [offDiag_card, card_univ, Fintype.card_fin] at h1
  have h2 := card_union_le L (L.image Prod.swap)
  have h3 : (L.image Prod.swap).card ≤ L.card := card_image_le
  omega

/-- Adjacency of the sharpness construction on `Fin d ⊕ Fin r`: a bidirected clique on
`Fin d`, the transitive tournament on `Fin r`, and between the two sides every arc goes from
`Fin r` to `Fin d` except one arc `a → (g a).1` out of each `a : Fin d`. -/
def sharpAdj {d r : ℕ} (g : Fin d → Fin r × Fin r) : Fin d ⊕ Fin r → Fin d ⊕ Fin r → Bool
  | Sum.inl a, Sum.inl a' => decide (a ≠ a')
  | Sum.inl a, Sum.inr b => decide (b = (g a).1)
  | Sum.inr b, Sum.inl a => decide (b ≠ (g a).1)
  | Sum.inr b, Sum.inr b' => decide (b < b')

/-- **Sharpness of Part 1.** For every `d = 2k - 1` and every `r` with `r (r - 1) ≥ 2 d`,
there is a loopless digraph of order `d + r` with minimum out-degree at least `d` that does
not contain `k` pairwise vertex-disjoint digons. -/
theorem digon_range_sharp (k d r : ℕ) (hd : d + 1 = 2 * k) (hr : 2 * d ≤ r * (r - 1)) :
    ∃ (V : Type) (_ : Fintype V) (adj : V → V → Prop) (_ : DecidableRel adj),
      (∀ v, ¬ adj v v) ∧ Fintype.card V = d + r ∧ (∀ v, d ≤ outDeg adj v) ∧
        ¬ HasDisjointDigons adj k := by
  classical
  set L := (univ : Finset (Fin r × Fin r)).filter (fun p => p.1 < p.2) with hLdef
  have hL : d ≤ L.card := by
    have : r * r - r ≤ 2 * L.card := card_lt_pairs r
    have : r * (r - 1) = r * r - r := Nat.mul_sub_one r r
    omega
  let g : Fin d → Fin r × Fin r := fun a => (L.equivFin.symm (Fin.castLE hL a)).1
  have hgL : ∀ a, g a ∈ L := fun a => (L.equivFin.symm (Fin.castLE hL a)).2
  have hginj : Function.Injective g := by
    intro a a' h
    have := L.equivFin.symm.injective (Subtype.ext h)
    exact Fin.castLE_injective hL this
  have hglt : ∀ a, (g a).1 < (g a).2 := fun a => by simpa [L] using hgL a
  refine ⟨Fin d ⊕ Fin r, inferInstance, fun x y => sharpAdj g x y = true, inferInstance,
    ?_, ?_, ?_, ?_⟩
  · rintro (a | b) <;> simp [sharpAdj]
  · simp
  · rintro (a | b)
    · change d ≤ (univ.filter (fun y => sharpAdj g (Sum.inl a) y = true)).card
      have hsub : ((univ.erase a).disjSum {(g a).1}) ⊆
          univ.filter (fun y => sharpAdj g (Sum.inl a) y = true) := by
        rintro (a' | b) h
        · simp only [inl_mem_disjSum, mem_erase] at h
          simp [sharpAdj, Ne.symm h.1]
        · simp only [inr_mem_disjSum, mem_singleton] at h
          simp [sharpAdj, h]
      have := card_le_card hsub
      rw [card_disjSum, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin,
        card_singleton] at this
      omega
    · change d ≤ (univ.filter (fun y => sharpAdj g (Sum.inr b) y = true)).card
      set A := (univ : Finset (Fin d)).filter (fun a => ¬ (g a).1 = b)
      set B := (univ : Finset (Fin r)).filter (fun b' => b < b')
      have hsub : A.disjSum B ⊆ univ.filter (fun y => sharpAdj g (Sum.inr b) y = true) := by
        rintro (a | b') h
        · simp only [inl_mem_disjSum, A, mem_filter, mem_univ, true_and] at h
          simp [sharpAdj, Ne.symm h]
        · simp only [inr_mem_disjSum, B, mem_filter, mem_univ, true_and] at h
          simp [sharpAdj, h]
      have h1 := card_le_card hsub
      rw [card_disjSum] at h1
      have h2 : ((univ : Finset (Fin d)).filter (fun a => (g a).1 = b)).card + A.card = d := by
        have := card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
          (fun a => (g a).1 = b)
        rw [card_univ, Fintype.card_fin] at this
        convert this using 3
      have h3 : ((univ : Finset (Fin d)).filter (fun a => (g a).1 = b)).card ≤ B.card := by
        apply card_le_card_of_injOn (fun a => (g a).2)
        · intro a ha
          have ha' : (g a).1 = b := by simpa using ha
          have : b < (g a).2 := ha' ▸ hglt a
          simpa [B] using this
        · intro a ha a' ha' h
          simp at ha ha'
          exact hginj (Prod.ext (ha.trans ha'.symm) h)
      omega
  · rintro ⟨a, b, hab, hdig⟩
    have hleft : ∀ x y : Fin d ⊕ Fin r, sharpAdj g x y = true → sharpAdj g y x = true →
        x.isLeft = true := by
      rintro (a | b) (a' | b') h1 h2 <;> simp [sharpAdj] at h1 h2 ⊢
      · exact h1 h2
      · exact lt_asymm h1 h2
    have hsub : (univ : Finset (Fin k ⊕ Fin k)).image (Sum.elim a b) ⊆
        (univ : Finset (Fin d)).map Function.Embedding.inl := by
      intro x hx
      obtain ⟨z, _, rfl⟩ := mem_image.mp hx
      have hl : (Sum.elim a b z).isLeft = true := by
        rcases z with i | i
        · exact hleft _ _ (hdig i).1 (hdig i).2
        · exact hleft _ _ (hdig i).2 (hdig i).1
      rcases h : Sum.elim a b z with a' | b'
      · simp
      · rw [h] at hl; simp at hl
    have := card_le_card hsub
    rw [card_image_of_injective _ hab, card_univ, Fintype.card_sum, Fintype.card_fin,
      card_map, card_univ, Fintype.card_fin] at this
    omega

/-! ### Part 2: a triangle rescues the larger range -/

lemma dense_arith (M s t m β Same Cross Miss : ℕ) (hm2 : 2 ≤ m) (hMs : M + s = 2 * m)
    (ht : s + 2 ≤ t) (htM : t ≤ M) (hβ : β = M - t) (hSame : Same ≤ β * (β + 1))
    (hsplit : Same + Cross = M * M - M) (hCross : Cross ≤ 2 * Miss) (hMiss : Miss + 3 ≤ 2 * m) :
    False := by
  have hMM : M ≤ M * M := Nat.le_mul_self M
  have hβle : β + s + 2 ≤ M := by omega
  have h1 : (M : ℤ) * M - M ≤ β * (β + 1) + 2 * Miss := by
    have : M * M - M ≤ β * (β + 1) + 2 * Miss := by omega
    have h' : ((M * M - M : ℕ) : ℤ) = (M : ℤ) * M - M := by push_cast [hMM]; ring
    rw [← h']; exact_mod_cast this
  have hβz : (β : ℤ) + s + 2 ≤ M := by exact_mod_cast hβle
  have hMz : (M : ℤ) + s = 2 * m := by exact_mod_cast hMs
  have hMissz : (Miss : ℤ) + 3 ≤ 2 * m := by exact_mod_cast hMiss
  have hm2z : (2 : ℤ) ≤ m := by exact_mod_cast hm2
  have hβ0 : (0 : ℤ) ≤ β := by positivity
  have hs0 : (0 : ℤ) ≤ s := by positivity
  -- `M(M-1) - β(β+1) ≥ (M + β')(s+1)` with `β' = M - s - 2 ≥ β`
  have hkey : ((M : ℤ) - s - 2) * ((M : ℤ) - s - 1) ≥ (β : ℤ) * (β + 1) := by
    have h0 : (β : ℤ) ≤ M - s - 2 := by linarith
    nlinarith
  have hs1 : (s : ℤ) * (2 * m - 3 * s - 5 + (m - 2) - (m - 2)) ≥ 0 := by
    apply mul_nonneg hs0
    nlinarith
  nlinarith

/-- A loopless digraph on `2m` vertices missing at most `2m - 3` ordered arcs contains `m`
disjoint digons (proved via the Tutte–Berge barrier lemma above). -/
lemma dense_digons {α : Type u} [Fintype α] [DecidableEq α] (adj : α → α → Prop)
    [DecidableRel adj] (m : ℕ) (hm : 2 ≤ m)
    (hcard : Fintype.card α = 2 * m)
    (hmiss : ((univ : Finset α).offDiag.filter (fun p => ¬ adj p.1 p.2)).card + 3 ≤ 2 * m) :
    HasDisjointDigons adj m := by
  classical
  by_contra hno
  have hnoJ : ¬ ∃ a b : Fin m → α, Function.Injective (Sum.elim a b) ∧
      ∀ i, (digonGraph adj).Adj (a i) (b i) := by
    rintro ⟨a, b, hab, h⟩
    exact hno ⟨a, b, hab, fun i => ⟨(h i).2.1, (h i).2.2⟩⟩
  obtain ⟨S, κ, _, c, hc, hq⟩ := exists_barrier (digonGraph adj) m 0 (by omega) hnoJ
  set W := Sᶜ with hWdef
  have hsame := card_same_le W c
  set Same := W.offDiag.filter (fun p => c p.1 = c p.2)
  set Cross := W.offDiag.filter (fun p => ¬ c p.1 = c p.2)
  have hsplit : Same.card + Cross.card = W.card * W.card - W.card := by
    rw [card_filter_add_card_filter_not, offDiag_card]
  set Miss := (univ : Finset α).offDiag.filter (fun p => ¬ adj p.1 p.2)
  have hcross : Cross ⊆ Miss ∪ Miss.image Prod.swap := by
    intro p hp
    simp only [Cross, mem_filter, mem_offDiag] at hp
    by_cases h1 : adj p.1 p.2
    · by_cases h2 : adj p.2 p.1
      · exact absurd (hc p.1 p.2 (by simpa [hWdef] using hp.1.1) (by simpa [hWdef] using hp.1.2.1)
          ⟨hp.1.2.2, h1, h2⟩) hp.2
      · exact mem_union_right _ (mem_image.mpr ⟨p.swap, by
          simp [Miss, mem_offDiag, h2, Ne.symm hp.1.2.2], by simp⟩)
    · exact mem_union_left _ (by simp [Miss, mem_offDiag, h1, hp.1.2.2])
  have h1 : Cross.card ≤ 2 * Miss.card := by
    have := (card_le_card hcross).trans (card_union_le _ _)
    have h2 : (Miss.image Prod.swap).card ≤ Miss.card := card_image_le
    omega
  have hW : W.card + S.card = 2 * m := by
    rw [hWdef, card_compl, ← hcard]; have := S.card_le_univ; omega
  exact dense_arith W.card S.card (W.image c).card m _ Same.card Cross.card Miss.card hm hW
    (by omega) card_image_le rfl hsame hsplit h1 hmiss

lemma s_zero_arith (d r s m t : ℕ) (hm : m + s = d + r) (ht : s + r + 1 ≤ t) (htm : t ≤ m)
    (h : 2 * (m * (d - s)) ≤ m * m - m + (m - t) * (m - t + 1))
    (hr : r * (r - 1) + 6 < 4 * d) (hd9 : 9 ≤ d) : s = 0 := by
  by_contra hs
  have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs
  have h2s : 2 * s + 1 ≤ d := by omega
  set B := m - t with hB
  have hBle : B + 2 * s + 1 ≤ d := by omega
  have hmm : m ≤ m * m := Nat.le_mul_self m
  have hrr : r * (r - 1) = r * r - r := Nat.mul_sub_one r r
  have hrr' : r ≤ r * r := Nat.le_mul_self r
  have hds : (↑(d - s) : ℤ) = (d : ℤ) - s := by push_cast [show s ≤ d by omega]; ring
  have hmz : (m : ℤ) = d + r - s := by omega
  have hr' : (r : ℤ) * r + 6 < 4 * d + r := by
    have : r * r + 6 < 4 * d + r := by omega
    exact_mod_cast this
  have h' : 2 * ((m : ℤ) * ((d : ℤ) - s)) ≤ (m : ℤ) * m - m + B * (B + 1) := by
    have : ((m * m - m : ℕ) : ℤ) = (m : ℤ) * m - m := by push_cast [hmm]; ring
    rw [← hds]; exact_mod_cast (by omega : 2 * (m * (d - s)) ≤ (m * m - m) + B * (B + 1))
  have hBz : (B : ℤ) + 2 * s + 1 ≤ d := by exact_mod_cast hBle
  have hs1z : (1 : ℤ) ≤ s := by exact_mod_cast hs1
  have hd9z : (9 : ℤ) ≤ d := by exact_mod_cast hd9
  have hkey : (0 : ℤ) ≤ ((s : ℤ) - 1) * (2 * d - 6 - 3 * s) := by
    apply mul_nonneg (by linarith); linarith
  have hBB : (B : ℤ) * (B + 1) ≤ ((d : ℤ) - 2 * s - 1) * ((d : ℤ) - 2 * s) := by
    have hB0 : (0 : ℤ) ≤ B := by positivity
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
  rw [hmz] at h'
  linarith

lemma sum_sq_le_sq_sum {ι : Type*} (I : Finset ι) (b : ι → ℕ) :
    ∑ j ∈ I, b j * b j ≤ (∑ j ∈ I, b j) * (∑ j ∈ I, b j) := by
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj => Nat.mul_le_mul_left _
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj)

lemma sum_sq_split {ι : Type*} [DecidableEq ι] (I : Finset ι) (b : ι → ℕ) (j0 : ι)
    (hj0 : j0 ∈ I) :
    ∑ j ∈ I, b j * b j ≤ b j0 * b j0 + (∑ j ∈ I, b j - b j0) * (∑ j ∈ I, b j - b j0) := by
  rw [← Finset.add_sum_erase I _ hj0, ← Finset.add_sum_erase I b hj0, Nat.add_sub_cancel_left]
  exact Nat.add_le_add_left (sum_sq_le_sq_sum _ _) _

lemma capped_sq_sum {ι : Type*} [DecidableEq ι] (I : Finset ι) (b : ι → ℕ) (d : ℕ)
    (hcap : ∀ j ∈ I, b j + 2 ≤ d) (hB : ∑ j ∈ I, b j + 1 ≤ d) :
    ∑ j ∈ I, b j * b j ≤ (d - 2) * (d - 2) + 1 := by
  by_cases hsmall : ∑ j ∈ I, b j + 2 ≤ d
  · have := sum_sq_le_sq_sum I b
    have : (∑ j ∈ I, b j) * (∑ j ∈ I, b j) ≤ (d - 2) * (d - 2) :=
      Nat.mul_le_mul (by omega) (by omega)
    omega
  · have hBeq : ∑ j ∈ I, b j + 1 = d := by omega
    by_cases hex : ∃ j0 ∈ I, 1 ≤ b j0
    swap
    · push Not at hex
      have : ∑ j ∈ I, b j * b j = 0 :=
        Finset.sum_eq_zero fun j hj => by have := hex j hj; simp [show b j = 0 by omega]
      omega
    obtain ⟨j0, hj0, hb0⟩ := hex
    have h1 := sum_sq_split I b j0 hj0
    have h2 := hcap j0 hj0
    set M := b j0
    set S := ∑ j ∈ I, b j
    have hMS : M ≤ S := Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj0
    -- `M^2 + (S - M)^2 ≤ (d-2)^2 + 1` when `1 ≤ M ≤ d - 2`, `S = d - 1`
    have hz : (M : ℤ) * M + ((S : ℤ) - M) * ((S : ℤ) - M) ≤ ((d : ℤ) - 2) * ((d : ℤ) - 2) + 1 := by
      have hSz : (S : ℤ) + 1 = d := by exact_mod_cast hBeq
      have hMz : (M : ℤ) + 2 ≤ d := by exact_mod_cast h2
      have hM1 : (1 : ℤ) ≤ M := by exact_mod_cast hb0
      nlinarith [mul_nonneg (by linarith : (0 : ℤ) ≤ M - 1) (by linarith : (0 : ℤ) ≤ d - 2 - M)]
    have : ((M * M + (S - M) * (S - M) : ℕ) : ℤ) ≤ (((d - 2) * (d - 2) + 1 : ℕ) : ℤ) := by
      push_cast [hMS, show 2 ≤ d by omega]; linarith
    have := Int.ofNat_le.mp this
    omega

/-- Step 2 of Part 2: with an empty barrier, one class has exactly `d` vertices and every
other class is a singleton. -/
lemma big_class {V κ : Type*} [Fintype V] [DecidableEq V] [DecidableEq κ] (c : V → κ)
    (d r : ℕ) (hn : Fintype.card V = d + r)
    (hcount : 2 * ((d + r) * d) ≤ (d + r) * (d + r) - (d + r) +
      ((univ : Finset V).offDiag.filter (fun p => c p.1 = c p.2)).card)
    (ht : r + 1 ≤ ((univ : Finset V).image c).card) (hr : r * (r - 1) + 6 < 4 * d)
    (hd9 : 9 ≤ d) :
    ∃ j, ((univ : Finset V).filter (fun a => c a = j)).card = d ∧
      ∀ x, c x ≠ j → ∀ y, c y = c x → y = x := by
  set I := (univ : Finset V).image c
  set f : κ → ℕ := fun j => ((univ : Finset V).filter (fun a => c a = j)).card with hf
  have hsum : ∑ j ∈ I, f j = d + r := by
    rw [← hn, ← card_univ]; exact (card_eq_sum_card_image c univ).symm
  have hf1 : ∀ j ∈ I, 1 ≤ f j := by
    intro j hj
    obtain ⟨a, _, rfl⟩ := mem_image.mp hj
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hsame := card_same_le_sum (univ : Finset V) c
  set b : κ → ℕ := fun j => f j - 1 with hb
  have hbsum : ∑ j ∈ I, b j + I.card = d + r := by
    rw [← hsum, card_eq_sum_ones, ← sum_add_distrib]
    exact sum_congr rfl fun j hj => by have := hf1 j hj; simp only [hb]; omega
  have hfb : ∀ j ∈ I, f j * f j - f j = b j * b j + b j := by
    intro j hj
    obtain ⟨e, he⟩ : ∃ e, f j = e + 1 := ⟨f j - 1, by have := hf1 j hj; omega⟩
    show f j * f j - f j = (f j - 1) * (f j - 1) + (f j - 1)
    rw [he, Nat.add_sub_cancel]
    have : (e + 1) * (e + 1) = e * e + e + (e + 1) := by ring
    omega
  have hcapB : ∀ j ∈ I, f j ≤ d := by
    intro j hj
    have h1 : f j - 1 ≤ ∑ i ∈ I, b i :=
      Finset.single_le_sum (f := b) (fun _ _ => Nat.zero_le _) hj
    have := hf1 j hj
    omega
  obtain ⟨j0, hj0, hfj0⟩ : ∃ j0 ∈ I, f j0 = d := by
    by_contra hcon
    push Not at hcon
    have hcap : ∀ j ∈ I, b j + 2 ≤ d := by
      intro j hj; have := hcapB j hj; have := hcon j hj; have := hf1 j hj
      simp only [hb]; omega
    have hq := capped_sq_sum I b d hcap (by omega)
    have hS : ∑ j ∈ I, (f j * f j - f j) ≤ (d - 2) * (d - 2) + 1 + (d - 1) := by
      rw [sum_congr rfl hfb, sum_add_distrib]; omega
    have hsame' : ((univ : Finset V).offDiag.filter (fun p => c p.1 = c p.2)).card ≤
        (d - 2) * (d - 2) + 1 + (d - 1) := by
      exact hsame.trans hS
    -- arithmetic contradiction
    have hrr : r * (r - 1) = r * r - r := Nat.mul_sub_one r r
    have hrr' : r ≤ r * r := Nat.le_mul_self r
    have hdd : (d - 2) * (d - 2) + 4 * d = d * d + 4 := by
      obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
      simp only [Nat.add_sub_cancel]; ring
    have hnn : (d + r) * (d + r) = d * d + 2 * (d * r) + r * r := by ring
    have hnd : (d + r) * d = d * d + d * r := by ring
    have hle : d + r ≤ (d + r) * (d + r) := Nat.le_mul_self _
    omega
  refine ⟨j0, hfj0, ?_⟩
  -- the other classes are singletons
  have hrest : ∀ j ∈ I.erase j0, b j = 0 := by
    have h1 : ∑ j ∈ I.erase j0, b j + (I.erase j0).card + (b j0 + 1) = d + r := by
      rw [← hbsum, ← Finset.add_sum_erase I b hj0, card_erase_of_mem hj0]
      have := Finset.card_pos.mpr ⟨j0, hj0⟩
      omega
    have h2 : b j0 + 1 = d := by simp only [hb]; omega
    rw [card_erase_of_mem hj0] at h1
    have h3 : ∑ j ∈ I.erase j0, b j = 0 := by omega
    exact (Finset.sum_eq_zero_iff.mp h3)
  intro x hx y hy
  have hxI : c x ∈ I.erase j0 := mem_erase.mpr ⟨hx, mem_image_of_mem _ (mem_univ _)⟩
  have hfx : f (c x) = 1 := by
    have := hrest _ hxI; have := hf1 _ (mem_of_mem_erase hxI); simp only [hb] at *; omega
  obtain ⟨z, hz⟩ := card_eq_one.mp hfx
  have hxz : x ∈ ({z} : Finset V) := by rw [← hz]; simp
  have hyz : y ∈ ({z} : Finset V) := by rw [← hz]; simp [hy]
  rw [mem_singleton] at hxz hyz
  rw [hxz, hyz]

/-- One directed triangle `x → y → z → x` and `k - 1` digons `a i ⇄ b i`, all `2(k-1) + 3`
vertices distinct. -/
def HasTriangleAndDigons {V : Type*} (adj : V → V → Prop) (k : ℕ) : Prop :=
  ∃ (x y z : V) (a b : Fin (k - 1) → V),
    Function.Injective (Sum.elim (Sum.elim a b) ![x, y, z]) ∧
    adj x y ∧ adj y z ∧ adj z x ∧ ∀ i, adj (a i) (b i) ∧ adj (b i) (a i)

lemma double_count {V : Type*} (U W : Finset V) (R : V → V → Prop) [DecidableRel R] :
    ∑ u ∈ U, (W.filter (R u)).card = ∑ w ∈ W, (U.filter (fun u => R u w)).card := by
  simp only [card_filter]; exact sum_comm

/-- Steps 3–5 of Part 2: if all digons lie inside a set `A` of size `d`, there is a directed
triangle through one vertex of `A` and two outside vertices, and the rest of `A` has a
perfect digon matching. -/
lemma finish {V : Type u} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (k d r : ℕ) (hd : d + 1 = 2 * k) (hd9 : 9 ≤ d)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (hr : r * (r - 1) + 6 < 4 * d) (A : Finset V) (hAcard : A.card = d)
    (hA : ∀ x y, adj x y → adj y x → x ∈ A) : HasTriangleAndDigons adj k := by
  classical
  set B := Aᶜ with hBdef
  have hBcard : B.card = r := by rw [hBdef, card_compl]; omega
  have hpart : ∀ v, outDeg adj v = (A.filter (adj v)).card + (B.filter (adj v)).card := by
    intro v; unfold outDeg
    rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
      hBdef, union_compl]
  have hA' : ∀ x y, adj x y → adj y x → y ∈ A := fun x y h1 h2 => hA y x h2 h1
  have hBA : ∀ b ∈ B, b ∉ A := fun b hb => mem_compl.mp hb
  -- Z: arcs inside B
  set Z := ∑ b ∈ B, (B.filter (adj b)).card with hZdef
  have hZ : 2 * Z ≤ r * (r - 1) := by
    have hper : ∀ b ∈ B, (B.filter (adj b)).card + (B.filter (fun b' => adj b' b)).card
        ≤ r - 1 := by
      intro b hb
      have hdisj : Disjoint (B.filter (adj b)) (B.filter (fun b' => adj b' b)) := by
        rw [disjoint_left]; intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2
        exact hBA b hb (hA b x hx1.2 hx2.2)
      have hsub : B.filter (adj b) ∪ B.filter (fun b' => adj b' b) ⊆ B.erase b := by
        intro x hx
        rcases mem_union.mp hx with hx | hx <;> simp only [mem_filter] at hx
        · exact mem_erase.mpr ⟨fun h => hirr b (by rw [h] at hx; exact hx.2), hx.1⟩
        · exact mem_erase.mpr ⟨fun h => hirr b (by rw [h] at hx; exact hx.2), hx.1⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem hb, hBcard] at this
      exact this
    have hsum := sum_le_sum hper
    have hdc : ∑ b ∈ B, (B.filter (fun b' => adj b' b)).card = Z := (double_count B B adj).symm
    rw [sum_add_distrib, hdc, sum_const, hBcard, smul_eq_mul] at hsum
    omega
  -- X and Y: arcs between A and B
  set X := ∑ a ∈ A, (B.filter (adj a)).card with hXdef
  set Y := ∑ b ∈ B, (A.filter (adj b)).card with hYdef
  have hdcY : ∑ a ∈ A, (B.filter (fun b => adj b a)).card = Y := (double_count B A adj).symm
  have hXY : X + Y ≤ d * r := by
    have hper : ∀ a ∈ A, (B.filter (adj a)).card + (B.filter (fun b => adj b a)).card ≤ r := by
      intro a ha
      have hdisj : Disjoint (B.filter (adj a)) (B.filter (fun b => adj b a)) := by
        rw [disjoint_left]; intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2
        exact hBA x hx1.1 (hA' a x hx1.2 hx2.2)
      have := card_le_card (union_subset (filter_subset (adj a) B)
        (filter_subset (fun b => adj b a) B))
      rw [card_union_of_disjoint hdisj, hBcard] at this
      exact this
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, hdcY, sum_const, hAcard, smul_eq_mul] at hsum
    exact hsum
  have hYZ : d * r ≤ Y + Z := by
    have : ∑ b ∈ B, d ≤ ∑ b ∈ B, outDeg adj b := sum_le_sum fun b _ => hdeg b
    rw [sum_const, hBcard, smul_eq_mul] at this
    simp only [hpart, sum_add_distrib] at this
    rw [hYdef, hZdef]; linarith
  -- T: missing arcs inside A
  let Ta : V → ℕ := fun a => (A.filter (fun w => w ≠ a ∧ ¬ adj a w)).card
  set T := ∑ a ∈ A, Ta a with hTdef
  have hXT : d + T ≤ X := by
    have hper : ∀ a ∈ A, 1 + Ta a ≤ (B.filter (adj a)).card := by
      intro a ha
      have hdisj : Disjoint (A.filter (adj a)) (A.filter (fun w => w ≠ a ∧ ¬ adj a w)) := by
        rw [disjoint_left]; intro x hx1 hx2
        simp only [mem_filter] at hx1 hx2
        exact hx2.2.2 hx1.2
      have hsub : A.filter (adj a) ∪ A.filter (fun w => w ≠ a ∧ ¬ adj a w) ⊆ A.erase a := by
        intro x hx
        rcases mem_union.mp hx with hx | hx <;> simp only [mem_filter] at hx
        · exact mem_erase.mpr ⟨fun h => hirr a (by rw [h] at hx; exact hx.2), hx.1⟩
        · exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
      have := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem ha, hAcard] at this
      have h2 := hdeg a
      rw [hpart a] at h2
      simp only [Ta]
      omega
    have hsum := sum_le_sum hper
    rw [sum_add_distrib, sum_const, hAcard, smul_eq_mul, mul_one] at hsum
    exact hsum
  have hT : T + 4 ≤ d := by
    have hrr : r * (r - 1) = r * r - r := Nat.mul_sub_one r r
    have : d * r ≤ d * r := le_refl _
    omega
  -- the triangle
  obtain ⟨a0, ha0, hCa⟩ : ∃ a ∈ A, (B.filter (fun b => ¬ adj b a)).card ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hsplit : ∀ a ∈ A, (B.filter (fun b => adj b a)).card +
        (B.filter (fun b => ¬ adj b a)).card = r := by
      intro a _; rw [card_filter_add_card_filter_not, hBcard]
    have h1 : ∑ a ∈ A, ((B.filter (fun b => adj b a)).card +
        (B.filter (fun b => ¬ adj b a)).card) = d * r := by
      rw [sum_congr rfl hsplit, sum_const, hAcard, smul_eq_mul]
    rw [sum_add_distrib, hdcY] at h1
    have h2 : ∑ a ∈ A, 2 ≤ ∑ a ∈ A, (B.filter (fun b => ¬ adj b a)).card :=
      sum_le_sum fun a ha => hcon a ha
    rw [sum_const, hAcard, smul_eq_mul] at h2
    omega
  obtain ⟨b, hbB, hab⟩ : ∃ b ∈ B, adj a0 b := by
    have h := hdeg a0
    rw [hpart a0] at h
    have : (A.filter (adj a0)).card ≤ d - 1 := by
      have : A.filter (adj a0) ⊆ A.erase a0 := fun x hx => by
        simp only [mem_filter] at hx
        exact mem_erase.mpr ⟨fun h => hirr a0 (by rw [h] at hx; exact hx.2), hx.1⟩
      have := card_le_card this
      rwa [card_erase_of_mem ha0, hAcard] at this
    obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (B.filter (adj a0)).card by omega)
    exact ⟨b, (mem_filter.mp hb).1, (mem_filter.mp hb).2⟩
  have hba : ¬ adj b a0 := fun h => hBA b hbB (hA' a0 b hab h)
  obtain ⟨b', hb'B, hbb'⟩ : ∃ b' ∈ B, adj b b' := by
    have h := hdeg b
    rw [hpart b] at h
    have : (A.filter (adj b)).card ≤ d - 1 := by
      have : A.filter (adj b) ⊆ A.erase a0 := fun x hx => by
        simp only [mem_filter] at hx
        exact mem_erase.mpr ⟨fun h => hba (h ▸ hx.2), hx.1⟩
      have := card_le_card this
      rwa [card_erase_of_mem ha0, hAcard] at this
    obtain ⟨b', hb'⟩ := card_pos.mp (show 0 < (B.filter (adj b)).card by omega)
    exact ⟨b', (mem_filter.mp hb').1, (mem_filter.mp hb').2⟩
  have hbb : b ≠ b' := fun h => hirr b (h ▸ hbb')
  have hb'a : adj b' a0 := by
    by_contra hcon
    have : ({b, b'} : Finset V) ⊆ B.filter (fun x => ¬ adj x a0) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact mem_filter.mpr ⟨hbB, hba⟩
      · rw [mem_singleton.mp hx]; exact mem_filter.mpr ⟨hb'B, hcon⟩
    have := card_le_card this
    rw [card_pair hbb] at this
    omega
  -- the remaining digons inside `A.erase a0`
  set A' := A.erase a0 with hA'def
  have hA'card : A'.card = d - 1 := by rw [hA'def, card_erase_of_mem ha0, hAcard]
  have hk : 2 ≤ k - 1 := by omega
  have hmiss : ((univ : Finset A').offDiag.filter
      (fun p => ¬ adj (p.1 : V) (p.2 : V))).card + 3 ≤ 2 * (k - 1) := by
    have hTset : ((A ×ˢ A).filter (fun q => q.2 ≠ q.1 ∧ ¬ adj q.1 q.2)).card = T := by
      rw [card_filter, sum_product]
      exact sum_congr rfl fun a _ => (card_filter _ _).symm
    have hle : ((univ : Finset A').offDiag.filter (fun p => ¬ adj (p.1 : V) (p.2 : V))).card
        ≤ ((A ×ˢ A).filter (fun q => q.2 ≠ q.1 ∧ ¬ adj q.1 q.2)).card := by
      apply card_le_card_of_injOn (fun p => ((p.1 : V), (p.2 : V)))
      · intro p hp
        simp only [coe_filter, mem_offDiag, mem_univ, true_and, Set.mem_ofPred_eq] at hp
        simp only [coe_filter, mem_product, Set.mem_ofPred_eq]
        refine ⟨⟨mem_of_mem_erase p.1.2, mem_of_mem_erase p.2.2⟩, ?_, hp.2⟩
        intro h; exact hp.1 (Subtype.ext h.symm)
      · intro p _ q _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) (Subtype.ext h.2)
    omega
  obtain ⟨a', b'', hinj, hdig⟩ := dense_digons (fun x y : A' => adj (x : V) (y : V)) (k - 1) hk
    (by rw [Fintype.card_coe, hA'card]; omega) hmiss
  refine ⟨a0, b, b', fun i => (a' i : V), fun i => (b'' i : V), ?_, hab, hbb', hb'a,
    fun i => hdig i⟩
  have hinner : Function.Injective (Sum.elim (fun i => (a' i : V)) (fun i => (b'' i : V))) := by
    have := Subtype.val_injective.comp hinj
    rwa [Sum.comp_elim] at this
  have ha0b : a0 ≠ b := fun h => hBA b hbB (h ▸ ha0)
  have ha0b' : a0 ≠ b' := fun h => hBA b' hb'B (h ▸ ha0)
  have htri : Function.Injective ![a0, b, b'] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  refine hinner.sumElim htri ?_
  have hmemA' : ∀ z, Sum.elim (fun i => (a' i : V)) (fun i => (b'' i : V)) z ∈ A' := by
    rintro (i | i) <;> simp
  intro z w h
  have hz := hmemA' z
  rw [h] at hz
  have hzA := mem_of_mem_erase hz
  have hza := ne_of_mem_erase hz
  fin_cases w
  · exact hza rfl
  · exact hBA b hbB hzA
  · exact hBA b' hb'B hzA

/-- **Part 2 of the theorem (triangle rescue).**
Let `D` be a finite loopless digraph (opposite arcs allowed) given by an irreflexive relation
`adj` on `V`. Let `d = 2k - 1 ≥ 9`, `|V| = d + r`, and suppose every out-degree is at least `d`.
If `r (r - 1) < 4 d - 6`, then `D` contains `k` pairwise vertex-disjoint directed cycles; more
precisely, either `k` disjoint digons, or one directed triangle and `k - 1` digons, all
pairwise vertex-disjoint. -/
theorem triangle_rescue {V : Type u} [Fintype V] (adj : V → V → Prop) [DecidableRel adj]
    (hirr : ∀ v, ¬ adj v v) (k d r : ℕ) (hd : d + 1 = 2 * k) (hd9 : 9 ≤ d)
    (hdeg : ∀ v, d ≤ outDeg adj v) (hcard : Fintype.card V = d + r)
    (hr : r * (r - 1) < 4 * d - 6) :
    HasDisjointDigons adj k ∨ HasTriangleAndDigons adj k := by
  classical
  by_cases hno : HasDisjointDigons adj k
  · exact Or.inl hno
  right
  have hr' : r * (r - 1) + 6 < 4 * d := by omega
  have hr1 : 1 ≤ r := by
    by_contra h0
    have hV : 0 < Fintype.card V := by omega
    obtain ⟨v⟩ := Fintype.card_pos_iff.mp hV
    have h1 : outDeg adj v ≤ Fintype.card V - 1 := by
      unfold outDeg
      have : univ.filter (adj v) ⊆ univ.erase v := by
        intro w hw; simp only [mem_filter, mem_univ, true_and] at hw
        exact mem_erase.mpr ⟨fun h => hirr v (h ▸ hw), mem_univ _⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ] at this
      exact this
    have := hdeg v
    omega
  have hnoJ : ¬ ∃ a b : Fin k → V, Function.Injective (Sum.elim a b) ∧
      ∀ i, (digonGraph adj).Adj (a i) (b i) := by
    rintro ⟨a, b, hab, h⟩
    exact hno ⟨a, b, hab, fun i => ⟨(h i).2.1, (h i).2.2⟩⟩
  obtain ⟨S, κ, _, c, hc, hq⟩ := exists_barrier (digonGraph adj) k (r - 1) (by omega) hnoJ
  have hc' : ∀ x y, x ∉ S → y ∉ S → adj x y → adj y x → c x = c y :=
    fun x y hx hy hxy hyx => hc x y hx hy ⟨fun h => hirr x (h ▸ hxy), hxy, hyx⟩
  obtain ⟨hm, hcount⟩ := barrier_count adj hirr d r hdeg hcard S c hc'
  have hsame := card_same_le Sᶜ c
  have hs0 : S.card = 0 := s_zero_arith d r S.card Sᶜ.card (Sᶜ.image c).card hm (by omega)
    card_image_le (by omega) hr' hd9
  have hS : S = ∅ := card_eq_zero.mp hs0
  subst hS
  simp only [compl_empty, card_univ, hcard, card_empty, Nat.sub_zero, Nat.add_zero] at hm hcount hq
  obtain ⟨j, hj, hsingle⟩ := big_class c d r hcard hcount (by omega) hr' hd9
  refine finish adj hirr k d r hd hd9 hdeg hcard hr' _ hj ?_
  intro x y hxy hyx
  by_contra hx
  have hx' : c x ≠ j := by simpa using hx
  have hyx' := hsingle x hx' y (hc' y x (notMem_empty _) (notMem_empty _) hyx hxy)
  exact hirr x (hyx' ▸ hxy)


end BermondThomassenDigons
