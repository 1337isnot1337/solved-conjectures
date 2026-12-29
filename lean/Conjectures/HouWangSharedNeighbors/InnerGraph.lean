import Conjectures.HouWangSharedNeighbors.GraphBound
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The graphs of permitted pairs

On `q` points there is a graph with `⌊q e / 2⌋` edges and maximum degree at most `e`, for each
`e < q`. For odd `q` we join points of `ℤ / q` whose sum is `2x` for some `x` in a set `X` of size
`e`. This gives degree `e`, or `e - 1` at the points of `X`. We repair the points of `X` by pairs
`{v, -v}`, or, for even `q`, by one more point.
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

noncomputable section

section odd

variable {s : ℕ}

lemma double_inj {x y : ZMod (2 * s + 1)} (h : 2 * x = 2 * y) : x = y := by
  have h0 : ((2 * s + 1 : ℕ) : ZMod (2 * s + 1)) = 0 := ZMod.natCast_self _
  push_cast at h0
  linear_combination ((s : ZMod (2 * s + 1)) + 1) * h - (x - y) * h0

lemma sum_nb (X : Finset (ZMod (2 * s + 1))) (v : ZMod (2 * s + 1)) :
    (univ.filter fun j => v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x).card = (X.erase v).card := by
  symm
  refine card_bij (fun x _ => 2 * x - v) (fun x hx => ?_) (fun x _ y _ h => ?_) fun j hj => ?_
  · obtain ⟨hne, hx⟩ := mem_erase.mp hx
    refine mem_filter.mpr ⟨mem_univ _, fun h => hne (double_inj ?_), x, hx, by ring⟩
    linear_combination -h
  · exact double_inj (by linear_combination h)
  · obtain ⟨-, hne, x, hx, h⟩ := mem_filter.mp hj
    refine ⟨x, mem_erase.mpr ⟨fun hxv => hne ?_, hx⟩, by rw [← h]; ring⟩
    rw [hxv] at h; linear_combination -h

lemma symmetric_set : ∀ e, 2 * e ≤ 2 * s → ∃ Y : Finset (ZMod (2 * s + 1)),
    Y.card = 2 * e ∧ 0 ∉ Y ∧ ∀ y ∈ Y, -y ∈ Y := by
  intro e
  induction e with
  | zero => exact fun _ => ⟨∅, by simp, by simp, by simp⟩
  | succ e ih =>
    intro he
    obtain ⟨Y, h1, h2, h3⟩ := ih (by omega)
    obtain ⟨y, hy⟩ : ∃ y, y ∉ insert 0 Y := by
      by_contra hcon; push Not at hcon
      have := card_le_card (show univ ⊆ insert 0 Y from fun v _ => hcon v)
      rw [card_univ, ZMod.card, card_insert_of_notMem h2] at this; omega
    rw [mem_insert, not_or] at hy
    have hn : -y ∉ Y := fun h => hy.2 (by simpa using h3 _ h)
    have hyn : y ≠ -y := fun h => hy.1 (double_inj (by linear_combination h))
    refine ⟨insert y (insert (-y) Y), ?_, ?_, ?_⟩
    · rw [card_insert_of_notMem, card_insert_of_notMem hn, h1]
      · omega
      · rw [mem_insert, not_or]; exact ⟨hyn, hy.2⟩
    · simp only [mem_insert, not_or]
      exact ⟨Ne.symm hy.1, fun h => hy.1 (by simpa using h.symm), h2⟩
    · intro z hz
      simp only [mem_insert] at hz ⊢
      rcases hz with rfl | rfl | hz
      exacts [Or.inr (Or.inl rfl), Or.inl (neg_neg _), Or.inr (Or.inr (h3 z hz))]

lemma graph_odd {e : ℕ} (he : e < 2 * s + 1) : ∃ G : SimpleGraph (ZMod (2 * s + 1)),
    (∀ v, (nb G v).card ≤ e) ∧ (2 * s + 1) * e ≤ ∑ v, (nb G v).card + 1 := by
  obtain ⟨Y, h1, h2, h3⟩ := symmetric_set (s := s) (e / 2) (by omega)
  obtain ⟨X, hYX, hX, h0⟩ : ∃ X, Y ⊆ X ∧ X.card = e ∧ 0 ∉ X := by
    rcases Nat.even_or_odd' e with ⟨e', rfl | rfl⟩
    · exact ⟨Y, subset_rfl, by omega, h2⟩
    · obtain ⟨y, hy⟩ : ∃ y, y ∉ insert 0 Y := by
        by_contra hcon; push Not at hcon
        have := card_le_card (show univ ⊆ insert 0 Y from fun v _ => hcon v)
        rw [card_univ, ZMod.card, card_insert_of_notMem h2] at this; omega
      rw [mem_insert, not_or] at hy
      exact ⟨insert y Y, subset_insert _ _, by rw [card_insert_of_notMem hy.2]; omega, by
        rw [mem_insert, not_or]; exact ⟨Ne.symm hy.1, h2⟩⟩
  let G : SimpleGraph (ZMod (2 * s + 1)) :=
    { Adj := fun i j => (i ≠ j ∧ ∃ x ∈ X, i + j = 2 * x) ∨ (i ∈ Y ∧ j = -i)
      symm := ⟨fun i j h => h.elim
        (fun ⟨h, x, hx, h'⟩ => Or.inl ⟨h.symm, x, hx, by rw [add_comm j i, h']⟩)
        fun ⟨h, h'⟩ => Or.inr ⟨h' ▸ h3 i h, by rw [h', neg_neg]⟩⟩
      loopless := ⟨fun i h => h.elim (fun h => h.1 rfl) fun ⟨h, h'⟩ =>
        h2 ((double_inj (by linear_combination h') : i = 0) ▸ h)⟩ }
  have hdeg : ∀ v, (nb G v).card + (if v ∈ X \ Y then 1 else 0) = e := by
    intro v
    have hs : nb G v = (univ.filter fun j => v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x) ∪
        (if v ∈ Y then {-v} else ∅) := by
      ext j
      rw [mem_nb, mem_union, mem_filter]
      change (_ ∨ _) ↔ _
      by_cases hv : v ∈ Y <;> simp [hv]
    have hd : Disjoint (univ.filter fun j => v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x)
        (if v ∈ Y then {-v} else ∅) := by
      split_ifs
      · rw [disjoint_singleton_right]; intro h
        obtain ⟨-, -, x, hx, h⟩ := mem_filter.mp h
        exact h0 ((double_inj (by linear_combination -h) : x = 0) ▸ hx)
      · exact disjoint_empty_right _
    rw [hs, card_union_of_disjoint hd, sum_nb]
    by_cases hv : v ∈ Y
    · have := card_pos.mpr ⟨v, hYX hv⟩
      rw [card_erase_of_mem (hYX hv)]; simp [hv]; omega
    · by_cases hv' : v ∈ X
      · have := card_pos.mpr ⟨v, hv'⟩
        rw [card_erase_of_mem hv']; simp [hv, hv']; omega
      · rw [erase_eq_of_notMem hv']; simp [hv, hv', hX]
  refine ⟨G, fun v => by have := hdeg v; omega, ?_⟩
  have h4 := sum_congr rfl fun v (_ : v ∈ univ) => hdeg v
  rw [sum_add_distrib, sum_const, card_univ, ZMod.card, smul_eq_mul, sum_ite_mem, univ_inter,
    sum_const, smul_eq_mul, mul_one, card_sdiff_of_subset hYX, hX, h1] at h4
  omega

lemma graph_even {e : ℕ} (he : e ≤ 2 * s + 1) : ∃ G : SimpleGraph (Option (ZMod (2 * s + 1))),
    ∀ v, (nb G v).card = e := by
  obtain ⟨X, -, hX⟩ := exists_subset_card_eq (s := (univ : Finset (ZMod (2 * s + 1)))) (n := e)
    (by rw [card_univ, ZMod.card]; exact he)
  let R : Option (ZMod (2 * s + 1)) → Option (ZMod (2 * s + 1)) → Prop
    | some i, some j => i ≠ j ∧ ∃ x ∈ X, i + j = 2 * x
    | some i, none => i ∈ X
    | none, some i => i ∈ X
    | none, none => False
  let G : SimpleGraph (Option (ZMod (2 * s + 1))) :=
    { Adj := R
      symm := ⟨fun i j h => by
        rcases i with _ | i <;> rcases j with _ | j
        · exact h
        · exact h
        · exact h
        · obtain ⟨h, x, hx, h'⟩ := h
          exact ⟨h.symm, x, hx, by rw [add_comm j i, h']⟩⟩
      loopless := ⟨fun i h => by
        rcases i with _ | i
        · exact h
        · exact h.1 rfl⟩ }
  refine ⟨G, fun v => ?_⟩
  rcases v with _ | v
  · have : nb G none = X.image some := by
      ext j; rw [mem_nb, mem_image]
      rcases j with _ | j
      · change False ↔ _; simp
      · change j ∈ X ↔ _; simp
    rw [this, card_image_of_injective _ (Option.some_injective _), hX]
  · have hs : nb G (some v) = ((univ.filter fun j => v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x).image some) ∪
        (if v ∈ X then {none} else ∅) := by
      ext j; rw [mem_nb, mem_union, mem_image]
      rcases j with _ | j
      · change v ∈ X ↔ _
        by_cases hv : v ∈ X <;> simp [hv]
      · change (v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x) ↔ _
        by_cases hv : v ∈ X <;> simp [hv]
    have hd : Disjoint ((univ.filter fun j => v ≠ j ∧ ∃ x ∈ X, v + j = 2 * x).image some)
        (if v ∈ X then {none} else ∅) := by
      split_ifs <;> simp
    rw [hs, card_union_of_disjoint hd, card_image_of_injective _ (Option.some_injective _), sum_nb]
    by_cases hv : v ∈ X
    · have := card_pos.mpr ⟨v, hv⟩
      rw [card_erase_of_mem hv]; simp [hv]; omega
    · rw [erase_eq_of_notMem hv]; simp [hv, hX]

end odd

/-- A graph on a type gives pairs in a set of the same size. -/
lemma transport {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (W : Finset (Fin n))
    (hW : Fintype.card V = W.card) (G : SimpleGraph V) {e : ℕ} (hG : ∀ v, (nb G v).card ≤ e)
    (hs : W.card * e ≤ ∑ v, (nb G v).card + 1) : ∃ J ⊆ W.powersetCard 2,
      J.card = W.card * e / 2 ∧ ∀ w ∈ W, (J.filter (w ∈ ·)).card ≤ e := by
  let f : V ≃ W := Fintype.equivOfCardEq (by rw [hW, Fintype.card_coe])
  let g : V ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype _)
  have hg : ∀ v, g v ∈ W := fun v => (f v).2
  refine ⟨(prs G).image (image g), fun P hP => ?_, ?_, fun w hw => ?_⟩
  · obtain ⟨P', hP', rfl⟩ := mem_image.mp hP
    refine mem_powersetCard.mpr ⟨fun x hx => ?_, by
      rw [card_image_of_injective _ g.injective, prs_card_two hP']⟩
    obtain ⟨v, -, rfl⟩ := mem_image.mp hx; exact hg v
  · rw [card_image_of_injective _ (image_injective g.injective)]
    have h1 := handshake G
    have h2 := sum_le_card_nsmul univ _ e fun v _ => hG v
    rw [card_univ, hW, smul_eq_mul] at h2
    omega
  · obtain ⟨v, hv⟩ := f.surjective ⟨w, hw⟩
    have hv : g v = w := congrArg Subtype.val hv
    refine le_trans (card_le_card (t := (nb G v).image fun u => image g {v, u}) fun P hP => ?_)
      (card_image_le.trans (hG v))
    obtain ⟨hP, hwP⟩ := mem_filter.mp hP
    obtain ⟨P', hP', rfl⟩ := mem_image.mp hP
    rw [← hv, mem_image] at hwP
    obtain ⟨v', hv', h⟩ := hwP
    rw [g.injective h] at hv'
    obtain ⟨a, b, hab, rfl⟩ := mem_prs.mp hP'
    rcases (by simpa using hv' : v = a ∨ v = b) with rfl | rfl
    · exact mem_image.mpr ⟨b, mem_nb.mpr hab, rfl⟩
    · exact mem_image.mpr ⟨a, mem_nb.mpr hab.symm, by rw [pair_comm]⟩

/-- The graphs of permitted pairs exist. -/
lemma exists_inner {n : ℕ} (W : Finset (Fin n)) {e : ℕ} (he : e < W.card) :
    ∃ J ⊆ W.powersetCard 2, J.card = W.card * e / 2 ∧ ∀ w ∈ W, (J.filter (w ∈ ·)).card ≤ e := by
  obtain ⟨s, hs | hs⟩ := Nat.even_or_odd' W.card
  · obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    obtain ⟨G, hG⟩ := graph_even (s := s) (e := e) (by omega)
    have hc : Fintype.card (Option (ZMod (2 * s + 1))) = W.card := by
      rw [Fintype.card_option, ZMod.card]; omega
    refine transport W hc G (fun v => (hG v).le) ?_
    rw [sum_congr rfl fun v _ => hG v, sum_const, card_univ, hc, smul_eq_mul]; omega
  · obtain ⟨G, h1, h2⟩ := graph_odd (s := s) (e := e) (by omega)
    exact transport W (by rw [ZMod.card, hs]) G h1 (by rw [hs]; exact h2)

end

end HouWangSharedNeighbors
