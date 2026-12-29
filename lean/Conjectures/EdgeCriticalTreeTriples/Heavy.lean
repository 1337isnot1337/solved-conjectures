import Conjectures.EdgeCriticalTreeTriples.Embed
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Heavy pairs

Repeated deletion of vertices of small degree, and the resulting linear bounds for the number of
heavy pairs, triples of heavy pairs and triples without heavy pairs.
-/

namespace EdgeCriticalTreeTriples

open Finset

section deletion
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Deleting vertices of degree below `d` from a symmetric relation costs at most `2d` ordered
pairs each and ends with a set of minimum degree at least `d`. -/
theorem exists_prune (Γ : Finset (V × V)) (hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ) (d : ℕ) :
    ∃ S : Finset V, (∀ x ∈ S, d ≤ #{y ∈ S | (x, y) ∈ Γ}) ∧
      #{p ∈ Γ | ¬ (p.1 ∈ S ∧ p.2 ∈ S)} ≤ 2 * d * Fintype.card V := by
  have main : ∀ (m : ℕ) (S₀ : Finset V), #S₀ = m → ∃ S ⊆ S₀,
      (∀ x ∈ S, d ≤ #{y ∈ S | (x, y) ∈ Γ}) ∧
      #{p ∈ Γ | (p.1 ∈ S₀ ∧ p.2 ∈ S₀) ∧ ¬ (p.1 ∈ S ∧ p.2 ∈ S)} ≤ 2 * d * m := by
    intro m
    induction m with
    | zero =>
      intro S₀ h
      rw [card_eq_zero] at h
      subst h
      exact ⟨∅, subset_rfl, by simp, by simp⟩
    | succ m ih =>
      intro S₀ h
      by_cases hS : ∀ x ∈ S₀, d ≤ #{y ∈ S₀ | (x, y) ∈ Γ}
      · refine ⟨S₀, subset_rfl, hS, ?_⟩
        rw [filter_eq_empty_iff.2 (by tauto)]; simp
      · push Not at hS
        obtain ⟨x, hx, hd⟩ := hS
        obtain ⟨S, hSS, h1, h2⟩ := ih (S₀.erase x) (by rw [card_erase_of_mem hx, h]; rfl)
        refine ⟨S, hSS.trans (erase_subset _ _), h1, ?_⟩
        have hsub : {p ∈ Γ | (p.1 ∈ S₀ ∧ p.2 ∈ S₀) ∧ ¬ (p.1 ∈ S ∧ p.2 ∈ S)} ⊆
            {p ∈ Γ | (p.1 ∈ S₀.erase x ∧ p.2 ∈ S₀.erase x) ∧ ¬ (p.1 ∈ S ∧ p.2 ∈ S)} ∪
            (({y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (x, y)) ∪
              {y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (y, x)) := by
          rintro ⟨a, b⟩ hp
          simp only [mem_filter] at hp
          simp only [mem_union, mem_filter, mem_erase, mem_image, Prod.mk.injEq]
          by_cases ha : a = x
          · subst ha; exact .inr (.inl ⟨b, ⟨hp.2.1.2, hp.1⟩, rfl, rfl⟩)
          · by_cases hb : b = x
            · subst hb; exact .inr (.inr ⟨a, ⟨hp.2.1.1, hΓ _ _ hp.1⟩, rfl, rfl⟩)
            · exact .inl ⟨hp.1, ⟨⟨ha, hp.2.1.1⟩, hb, hp.2.1.2⟩, hp.2.2⟩
        have c1 := (card_le_card hsub).trans (card_union_le _ _)
        have c2 := card_union_le ({y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (x, y))
          ({y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (y, x))
        have c3 : #({y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (x, y)) ≤ _ := card_image_le
        have c4 : #({y ∈ S₀ | (x, y) ∈ Γ}.image fun y => (y, x)) ≤ _ := card_image_le
        have : 2 * d * (m + 1) = 2 * d * m + 2 * d := by ring
        omega
  obtain ⟨S, -, h1, h2⟩ := main _ univ rfl
  exact ⟨S, h1, by simpa using h2⟩

/-- If every nonempty vertex set has a vertex of degree below `d`, there are at most `2dn`
ordered pairs. -/
theorem card_le_of_degenerate (Γ : Finset (V × V)) (hΓ : ∀ x y, (x, y) ∈ Γ → (y, x) ∈ Γ) (d : ℕ)
    (h : ∀ S : Finset V, S.Nonempty → ∃ x ∈ S, #{y ∈ S | (x, y) ∈ Γ} < d) :
    #Γ ≤ 2 * d * Fintype.card V := by
  obtain ⟨S, h1, h2⟩ := exists_prune Γ hΓ d
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simpa using h2
  · obtain ⟨x, hx, hx'⟩ := h S hS
    have := h1 x hx; omega

/-- The corresponding bound for families of sets. -/
theorem card_le_of_peel (𝓗 : Finset (Finset V)) (C : ℕ) (hne : ∀ h ∈ 𝓗, h.Nonempty)
    (h : ∀ S : Finset V, S.Nonempty → ∃ v ∈ S, #{h ∈ 𝓗 | h ⊆ S ∧ v ∈ h} ≤ C) :
    #𝓗 ≤ C * Fintype.card V := by
  have main : ∀ (m : ℕ) (S : Finset V), #S = m → #{h ∈ 𝓗 | h ⊆ S} ≤ C * m := by
    intro m
    induction m with
    | zero =>
      intro S hS
      rw [card_eq_zero] at hS
      subst hS
      rw [filter_eq_empty_iff.2]
      · simp
      · intro h hh hs; exact (hne h hh).ne_empty (subset_empty.1 hs)
    | succ m ih =>
      intro S hS
      obtain ⟨v, hv, hC⟩ := h S (card_pos.1 (by omega))
      have h1 := ih (S.erase v) (by rw [card_erase_of_mem hv, hS]; rfl)
      have hsub : {h ∈ 𝓗 | h ⊆ S} ⊆ {h ∈ 𝓗 | h ⊆ S.erase v} ∪ {h ∈ 𝓗 | h ⊆ S ∧ v ∈ h} := by
        intro e he
        simp only [mem_filter, mem_union, subset_erase] at he ⊢
        tauto
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [mul_add, mul_one]; omega
  simpa using main _ univ rfl

end deletion

section heavy
variable {α V : Type*} [Fintype α] [DecidableEq α] [Fintype V] [DecidableEq V]
  {T : SimpleGraph α} {H : Finset (Finset V)} {M : ℕ}

/-- A pair is heavy when it lies in at least `M` triples. -/
abbrev Hv (H : Finset (Finset V)) (M : ℕ) (x y : V) : Prop := M ≤ codeg H x y

lemma Hv.symm {x y : V} (h : Hv H M x y) : Hv H M y x := by
  unfold Hv; rwa [codeg_comm]

lemma codeg_self (hH : IsTripleSystem H) (x : V) : codeg H x x = 0 := by
  unfold codeg
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z _ h
  exact (triple_ne hH h).1 rfl

lemma Hv.ne (hH : IsTripleSystem H) (hM : 0 < M) {x y : V} (h : Hv H M x y) : x ≠ y := by
  rintro rfl
  unfold Hv at h
  rw [codeg_self hH] at h; omega

omit [Fintype V] in
/-- A triple through two given vertices. -/
lemma exists_eq_triple (hH : IsTripleSystem H) {h : Finset V} (hh : h ∈ H) {x y : V}
    (hx : x ∈ h) (hy : y ∈ h) (hxy : x ≠ y) : ∃ z, h = {x, y, z} := by
  have h1 : #((h.erase x).erase y) = 1 := by
    rw [card_erase_of_mem (mem_erase.2 ⟨hxy.symm, hy⟩), card_erase_of_mem hx, hH h hh]
  obtain ⟨z, hz⟩ := card_eq_one.1 h1
  refine ⟨z, ?_⟩
  rw [← hz, insert_erase (mem_erase.2 ⟨hxy.symm, hy⟩), insert_erase hx]

omit [Fintype V] in
lemma exists_eq_triple₁ (hH : IsTripleSystem H) {h : Finset V} (hh : h ∈ H) {x : V}
    (hx : x ∈ h) : ∃ y z, h = {x, y, z} := by
  have h1 : #(h.erase x) = 2 := by rw [card_erase_of_mem hx, hH h hh]
  obtain ⟨y, z, -, hz⟩ := card_eq_two.1 h1
  exact ⟨y, z, by rw [← hz, insert_erase hx]⟩

lemma card_through_le (hH : IsTripleSystem H) {x y : V} (hxy : x ≠ y) :
    #{h ∈ H | x ∈ h ∧ y ∈ h} ≤ codeg H x y := by
  unfold codeg
  refine le_trans (card_le_card ?_)
    (card_image_le (s := {z | {x, y, z} ∈ H}) (f := fun z => {x, y, z}))
  intro h hh
  rw [mem_filter] at hh
  obtain ⟨z, rfl⟩ := exists_eq_triple hH hh.1 hh.2.1 hh.2.2 hxy
  exact mem_image.2 ⟨z, by simp [hh.1], rfl⟩

/-- The constant used as threshold for heavy pairs is at least `|α| + |α|²`. -/
def Big (α : Type*) [Fintype α] (M : ℕ) : Prop :=
  Fintype.card α + Fintype.card α * Fintype.card α ≤ M

omit [DecidableEq α] in
lemma Big.pos [Nonempty α] (hM : Big α M) : 0 < M :=
  lt_of_lt_of_le Fintype.card_pos (le_trans (Nat.le_add_right _ _) hM)

/-- The heavy pairs contain no copy of the tree. -/
theorem heavy_degenerate (hT : T.IsTree) (hfree : ExpansionFree T H) (hM : Big α M)
    (S : Finset V) (hS : S.Nonempty) : ∃ x ∈ S, #{y ∈ S | Hv H M x y} ≤ Fintype.card α := by
  classical
  by_contra! hcon
  obtain ⟨ρ, par, f, -, h1, h2, h3⟩ := tree_greedy hT (S : Set V) (by simpa using hS)
    (Hv H M) (· = ·) (fun _ _ => Eq.symm) (by
      intro s hs used hu _
      obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt (hcon s hs))
      rw [mem_filter] at hy
      exact ⟨y, hy.1, hy.2, fun u hu h => hy' (h ▸ hu)⟩)
  refine hfree.2 (complete f (fun a b h => by_contra fun h' => h3 a b h' h)
    (univ.filter fun p : α × α => T.Adj p.1 p.2) ∅ (fun a b h => .inl (by simpa using h))
    (empty_subset _) (fun _ => f ρ) (by simp) (by simp) (by simp) fun e he _ => ?_)
  refine le_trans (Nat.add_le_add_left ?_ _) (hM.trans ?_)
  · refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod]
  · rcases h2 _ _ (mem_filter.1 he).2 with ⟨h, h'⟩ | ⟨h, h'⟩
    · rw [h']; exact h1 _ h
    · rw [h']; exact (h1 _ h).symm

/-- There are `O(n)` ordered heavy pairs. -/
theorem card_heavy_le (hT : T.IsTree) (hfree : ExpansionFree T H) (hM : Big α M) :
    #{p : V × V | Hv H M p.1 p.2} ≤ 2 * (Fintype.card α + 1) * Fintype.card V := by
  refine card_le_of_degenerate _ (fun x y h => ?_) _ fun S hS => ?_
  · simp only [mem_filter, mem_univ, true_and] at h ⊢; exact h.symm
  · obtain ⟨x, hx, h⟩ := heavy_degenerate hT hfree hM S hS
    exact ⟨x, hx, by simpa using Nat.lt_succ_of_le h⟩

/-- There are `O(n)` triples with three heavy pairs. -/
theorem card_heavyTriples_le (hT : T.IsTree) (hfree : ExpansionFree T H) (hM : Big α M) :
    #{h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → Hv H M x y} ≤
      Fintype.card α * Fintype.card α * Fintype.card V := by
  refine card_le_of_peel _ _ (fun h hh => ?_) fun S hS => ?_
  · rw [← card_pos, hfree.1 h (mem_filter.1 hh).1]; norm_num
  · obtain ⟨x, hx, hc⟩ := heavy_degenerate hT hfree hM S hS
    refine ⟨x, hx, ?_⟩
    set N := {y ∈ S | Hv H M x y}
    refine le_trans (card_le_card (t := (N ×ˢ N).image fun p => {x, p.1, p.2}) ?_) ?_
    · intro h hh
      simp only [mem_filter] at hh
      obtain ⟨y, z, rfl⟩ := exists_eq_triple₁ hfree.1 hh.1.1 hh.2.2
      have hne := triple_ne hfree.1 hh.1.1
      have hs := hh.2.1
      simp only [insert_subset_iff, singleton_subset_iff] at hs
      refine mem_image.2 ⟨(y, z), ?_, rfl⟩
      simp only [mem_product, N, mem_filter]
      exact ⟨⟨hs.2.1, hh.1.2 x (by simp) y (by simp) hne.1⟩, hs.2.2,
        hh.1.2 x (by simp) z (by simp) hne.2.1⟩
    · refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul hc hc

/-- There are `O(n)` triples without a heavy pair. -/
theorem card_lightTriples_le (hT : T.IsTree) (hfree : ExpansionFree T H) :
    #{h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → ¬ Hv H M x y} ≤
      2 * Fintype.card α * M * Fintype.card V := by
  classical
  refine card_le_of_peel _ _ (fun h hh => ?_) fun S hS => ?_
  · rw [← card_pos, hfree.1 h (mem_filter.1 hh).1]; norm_num
  by_contra hcon₀
  set Λ := {h ∈ H | ∀ x ∈ h, ∀ y ∈ h, x ≠ y → ¬ Hv H M x y} with hΛ
  have hcon : ∀ v ∈ S, 2 * Fintype.card α * M < #{h ∈ Λ | h ⊆ S ∧ v ∈ h} := fun v hv => by
    by_contra h; exact hcon₀ ⟨v, hv, not_lt.1 h⟩
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨ρ, par, f, -, h1, h2, h3⟩ := tree_greedy hT {p : V × V | p.1 ∈ S} ⟨(x₀, x₀), hx₀⟩
    (fun p q => {p.1, q.1, q.2} ∈ H)
    (fun p q => p.1 = q.1 ∨ p.1 = q.2 ∨ p.2 = q.1 ∨ p.2 = q.2)
    (by rintro p q (h | h | h | h) <;> simp [h]) (by
      rintro ⟨x, p⟩ hx used hu _
      let Q := used.image Prod.fst ∪ used.image Prod.snd
      have hQ : #Q ≤ 2 * Fintype.card α := by
        refine (card_union_le _ _).trans ?_
        have e1 : #(used.image Prod.fst) ≤ #used := card_image_le
        have e2 : #(used.image Prod.snd) ≤ #used := card_image_le
        omega
      let Bad := (Q.erase x).biUnion fun q => {h ∈ Λ | x ∈ h ∧ q ∈ h}
      have hBad : #Bad ≤ 2 * Fintype.card α * M := by
        refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ M ?_).trans ?_)
        · intro q hq
          by_contra! hlt
          obtain ⟨h, hh⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hlt)
          simp only [Λ, mem_filter] at hh
          have hxq : x ≠ q := (mem_erase.1 hq).1.symm
          have := hh.1.2 x hh.2.1 q hh.2.2 hxq
          have h2 : #{h ∈ Λ | x ∈ h ∧ q ∈ h} ≤ #{h ∈ H | x ∈ h ∧ q ∈ h} :=
            card_le_card (filter_subset_filter _ (filter_subset _ _))
          exact this (hlt.le.trans (h2.trans (card_through_le hfree.1 hxq)))
        · rw [smul_eq_mul]
          exact Nat.mul_le_mul_right _ ((card_le_card (erase_subset _ _)).trans hQ)
      obtain ⟨h, hh, hh'⟩ := exists_mem_notMem_of_card_lt_card (hBad.trans_lt (hcon x hx))
      rw [mem_filter] at hh
      have hhH : h ∈ H := (mem_filter.1 hh.1).1
      obtain ⟨y, z, rfl⟩ := exists_eq_triple₁ hfree.1 hhH hh.2.2
      have hne := triple_ne hfree.1 hhH
      have hs := hh.2.1
      simp only [insert_subset_iff, singleton_subset_iff] at hs
      have hav : ∀ q ∈ Q, q ≠ y ∧ q ≠ z := by
        intro q hq
        constructor <;> rintro rfl
        · exact hh' (mem_biUnion.2 ⟨q, mem_erase.2 ⟨hne.1.symm, hq⟩,
            mem_filter.2 ⟨hh.1, by simp, by simp⟩⟩)
        · exact hh' (mem_biUnion.2 ⟨q, mem_erase.2 ⟨hne.2.1.symm, hq⟩,
            mem_filter.2 ⟨hh.1, by simp, by simp⟩⟩)
      refine ⟨(y, z), hs.2.1, hhH, fun u hu => ?_⟩
      have a1 := hav u.1 (mem_union_left _ (mem_image_of_mem _ hu))
      have a2 := hav u.2 (mem_union_right _ (mem_image_of_mem _ hu))
      simp only [not_or]
      exact ⟨a1.1, a1.2, a2.1, a2.2⟩)
  refine hfree.2 (containsExpansion_of_parent ρ par h2 (fun a => (f a).1) (fun a => (f a).2)
    ?_ ?_ ?_ h1)
  · intro a b h; exact by_contra fun h' => h3 a b h' (.inl h)
  · intro a b _ _ h; exact by_contra fun h' => h3 a b h' (.inr (.inr (.inr h)))
  · intro a ha b h
    by_cases hab : a = b
    · subst hab
      exact (triple_ne hfree.1 (h1 a ha)).2.2 h.symm
    · exact h3 a b hab (.inr (.inr (.inl h)))

end heavy

end EdgeCriticalTreeTriples
