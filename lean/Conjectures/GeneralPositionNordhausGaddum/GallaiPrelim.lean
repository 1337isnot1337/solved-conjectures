import Conjectures.GeneralPositionNordhausGaddum.Matching

/-!
# Preliminaries for Gallai's theorem

Generic lemmas: transferring colourings to vertex-valued ones, counting colour classes, the
closed-set lower bound for chromatic numbers, bookkeeping of components after deleting vertices
from one component, and factor-criticality of the components left by a maximum barrier.
-/

open Finset

namespace GeneralPositionNordhausGaddum

open SimpleGraph

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-! ## Colourings -/

/-- Number of singleton colour classes of `g` on `C`. -/
def singSet {α : Type*} (C : Finset V) (g : V → α) : Finset V :=
  C.filter (fun v => ∀ w ∈ C, g w = g v → w = v)

def sing {α : Type*} (C : Finset V) (g : V → α) : ℕ := (singSet C g).card

lemma mem_singSet {α : Type*} {C : Finset V} {g : V → α} {v : V} :
    v ∈ singSet C g ↔ v ∈ C ∧ ∀ w ∈ C, g w = g v → w = v := mem_filter

lemma exists_rep {α : Type*} [DecidableEq α] (C : Finset V) (g : V → α) :
    ∃ g' : V → V, ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v) := by
  let g' : V → V := fun v => if h : ∃ u ∈ C, g u = g v then h.choose else v
  have hg : ∀ v ∈ C, g (g' v) = g v := by
    intro v hv
    have h : ∃ u ∈ C, g u = g v := ⟨v, hv, rfl⟩
    simp only [g', h, ↓reduceDIte]
    exact h.choose_spec.2
  refine ⟨g', fun u hu v hv => ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hg u hu, ← hg v hv, h]
  · have hu' : ∃ x ∈ C, g x = g u := ⟨u, hu, rfl⟩
    have hv' : ∃ x ∈ C, g x = g v := ⟨v, hv, rfl⟩
    simp only [g', hu', hv', ↓reduceDIte]
    have : (fun x => x ∈ C ∧ g x = g u) = (fun x => x ∈ C ∧ g x = g v) := by
      funext x; rw [h]
    simp only [this]

lemma card_image_pair {α β : Type*} [DecidableEq α] [DecidableEq β] (C : Finset V)
    (g : V → α) (g' : V → β) (h : ∀ u ∈ C, ∀ v ∈ C, g u = g v → g' u = g' v) :
    (C.image (fun v => (g v, g' v))).card = (C.image g).card := by
  have : C.image g = (C.image (fun v => (g v, g' v))).image Prod.fst := by
    rw [image_image]; rfl
  rw [this]; symm; apply card_image_of_injOn
  rintro ⟨a, b⟩ hab ⟨c, e⟩ hce heq
  simp only [coe_image, Set.mem_image, mem_coe, Prod.mk.injEq] at hab hce
  obtain ⟨u, hu, rfl, rfl⟩ := hab
  obtain ⟨v, hv, rfl, rfl⟩ := hce
  simp only at heq
  simp [heq, h u hu v hv heq]

lemma card_image_congr {α β : Type*} [DecidableEq α] [DecidableEq β] {C : Finset V}
    {g : V → α} {g' : V → β} (h : ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v)) :
    (C.image g').card = (C.image g).card := by
  rw [← card_image_pair C g g' (fun u hu v hv e => (h u hu v hv).mpr e),
    ← card_image_pair C g' g (fun u hu v hv e => (h u hu v hv).mp e)]
  have : C.image (fun v => (g' v, g v)) = (C.image (fun v => (g v, g' v))).image Prod.swap := by
    rw [image_image]; rfl
  rw [this, card_image_of_injective _ Prod.swap_injective]

lemma sing_congr {α β : Type*} [DecidableEq α] [DecidableEq β] {C : Finset V}
    {g : V → α} {g' : V → β} (h : ∀ u ∈ C, ∀ v ∈ C, (g' u = g' v ↔ g u = g v)) :
    sing C g' = sing C g := by
  unfold sing
  congr 1
  ext v
  simp only [mem_singSet]
  constructor
  · rintro ⟨hv, h1⟩; exact ⟨hv, fun w hw he => h1 w hw ((h w hw v hv).mpr he)⟩
  · rintro ⟨hv, h1⟩; exact ⟨hv, fun w hw he => h1 w hw ((h w hw v hv).mp he)⟩

lemma card_add_sing_le {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α)
    (hfib : ∀ c, (X.filter (fun v => h v = c)).card ≤ 2) :
    X.card + (X.filter (fun v => ∀ w ∈ X, h w = h v → w = v)).card ≤ 2 * (X.image h).card := by
  set E := X.filter (fun v => ∀ w ∈ X, h w = h v → w = v)
  have hE : E.card = ((X.image h).filter (fun c => (X.filter (fun v => h v = c)).card = 1)).card
      := by
    rw [card_eq_sum_card_image h E]
    rw [card_eq_sum_ones, sum_filter]
    have hsub : E.image h ⊆ X.image h := image_subset_image (filter_subset _ _)
    rw [← sum_subset hsub]
    · apply sum_congr rfl
      intro c hc
      simp only [mem_image] at hc
      obtain ⟨v, hv, rfl⟩ := hc
      have hvX : v ∈ X := (mem_filter.mp hv).1
      have hfib : X.filter (fun w => h w = h v) = {v} := by
        ext w; simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hw, hwv⟩; exact (mem_filter.mp hv).2 w hw hwv
        · rintro rfl; exact ⟨hvX, rfl⟩
      have hfibE : E.filter (fun w => h w = h v) = {v} := by
        ext w; simp only [mem_filter, mem_singleton, E]
        constructor
        · rintro ⟨⟨hw, _⟩, hwv⟩; exact (mem_filter.mp hv).2 w hw hwv
        · rintro rfl; exact ⟨(mem_filter.mp hv), rfl⟩
      rw [hfib, hfibE]; simp
    · intro c hc hc'
      simp only [mem_image, not_exists, not_and] at hc'
      refine ite_eq_right_iff.mpr fun h1 => ?_
      exfalso
      obtain ⟨v, hv⟩ := card_eq_one.mp h1
      have hvX : v ∈ X.filter (fun w => h w = c) := by rw [hv]; exact mem_singleton_self v
      simp only [mem_filter] at hvX
      apply hc' v _ hvX.2
      simp only [E, mem_filter]
      refine ⟨hvX.1, fun w hw hwv => ?_⟩
      have : w ∈ X.filter (fun w => h w = c) := mem_filter.mpr ⟨hw, hwv.trans hvX.2⟩
      rw [hv] at this; exact mem_singleton.mp this
  rw [hE, card_eq_sum_card_image h X, card_eq_sum_ones (filter _ _), sum_filter, ← sum_add_distrib,
    mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  have := hfib c
  split_ifs with h1 <;> omega

/-- Closed-set lower bound: if `g` is an optimal colouring of `J[C]` and `X ⊆ C` is a union of
colour classes, then `χ(J[X]) ≥` the number of classes in `X`. -/
lemma card_image_le_chiOn_of_closed {J : SimpleGraph V} {α : Type*} [DecidableEq α]
    {C X : Finset V} {g : V → α} (hg : Proper J C g) (hopt : (C.image g).card ≤ chiOn J C)
    (hXC : X ⊆ C) (hcl : ∀ v ∈ X, ∀ w ∈ C, g w = g v → w ∈ X) :
    (X.image g).card ≤ chiOn J X := by
  obtain ⟨h, hh, hhc⟩ := exists_optimal J X
  let c : V → V ⊕ α := fun v => if v ∈ X then Sum.inl (h v) else Sum.inr (g v)
  have hc : Proper J C c := by
    intro u hu v hv huv
    simp only [c]
    by_cases hux : u ∈ X <;> by_cases hvx : v ∈ X <;> simp only [hux, hvx, ↓reduceIte, ne_eq,
      reduceCtorEq, not_false_eq_true, Sum.inl.injEq, Sum.inr.injEq]
    · exact hh u hux v hvx huv
    · exact hg u hu v hv huv
  have h1 := chiOn_le_card_image c hc
  have h2 : (C.image c).card ≤ (X.image h).card + ((C \ X).image g).card := by
    calc (C.image c).card ≤ ((X.image h).map Function.Embedding.inl ∪
          ((C \ X).image g).map Function.Embedding.inr).card := by
            apply card_le_card
            intro y hy
            simp only [mem_image] at hy
            obtain ⟨v, hv, rfl⟩ := hy
            simp only [c, mem_union, mem_map, mem_image, Function.Embedding.inl_apply,
              Function.Embedding.inr_apply]
            by_cases hvx : v ∈ X
            · left; exact ⟨h v, ⟨v, hvx, rfl⟩, by simp [hvx]⟩
            · right; exact ⟨g v, ⟨v, mem_sdiff.mpr ⟨hv, hvx⟩, rfl⟩, by simp [hvx]⟩
      _ ≤ _ := (card_union_le _ _).trans (by simp)
  have h3 : (C.image g).card = (X.image g).card + ((C \ X).image g).card := by
    rw [← card_union_of_disjoint, ← image_union, union_sdiff_of_subset hXC]
    rw [Finset.disjoint_left]
    intro y hy hy'
    simp only [mem_image] at hy hy'
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨w, hw, hwv⟩ := hy'
    exact (mem_sdiff.mp hw).2 (hcl v hv w (mem_sdiff.mp hw).1 hwv)
  omega

lemma fib_pairColor_le_two {N : SimpleGraph V} (X : Finset V) (c : Sym2 V) :
    (X.filter (fun v => pairColor N v = c)).card ≤ 2 := by
  induction c using Sym2.ind with
  | h a b =>
    refine (card_le_card ?_).trans (card_le_two (a := a) (b := b))
    intro v hv
    simp only [mem_filter] at hv
    have : v ∈ s(a, b) := by rw [← hv.2]; exact Sym2.mem_mk_left _ _
    simp only [Sym2.mem_iff] at this
    simp only [mem_insert, mem_singleton]; exact this

/-- Exact count of the colours of a matching colouring on a closed set. -/
lemma card_image_pairColor {J N : SimpleGraph V} {S X : Finset V} (hN : IsMatchingOn J S N)
    (hX : ∀ v ∈ X, ∀ w, N.Adj v w → w ∈ X) :
    2 * (X.image (pairColor N)).card + (covered N X).card = 2 * X.card := by
  show 2 * (X.image (pairColor N)).card + (X.filter (fun v => ∃ w, N.Adj v w)).card = 2 * X.card
  have h1 := hN.two_mul_card_image_pairColor_le X hX
  have h2 := card_add_sing_le X (pairColor N) (fun c => fib_pairColor_le_two X c)
  have hsub : X.filter (fun v => ¬∃ w, N.Adj v w) ⊆
      X.filter (fun v => ∀ w ∈ X, pairColor N w = pairColor N v → w = v) := by
    intro v hv
    simp only [mem_filter] at hv ⊢
    refine ⟨hv.1, fun w _ hwv => ?_⟩
    by_contra hne
    exact hv.2 ⟨w, (hN.adj_of_pairColor_eq (Ne.symm hne) hwv.symm)⟩
  have h3 := card_le_card hsub
  have h4 := card_filter_add_card_filter_not (s := X) (fun v => ∃ w, N.Adj v w)
  omega

lemma three_mul_card_image_le {α : Type*} [DecidableEq α] (X : Finset V) (h : V → α)
    (hfib : ∀ v ∈ X, 3 ≤ (X.filter (fun w => h w = h v)).card) :
    3 * (X.image h).card ≤ X.card := by
  rw [card_eq_sum_card_image h X, mul_comm, ← smul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro c hc
  simp only [mem_image] at hc
  obtain ⟨v, hv, rfl⟩ := hc
  exact hfib v hv

/-- A set whose vertices are all matched inside it has even size. -/
lemma even_card_of_matched {J : SimpleGraph V} {S X : Finset V} {N : SimpleGraph V}
    (hN : IsMatchingOn J S N) (hX : ∀ v ∈ X, ∃ w ∈ X, N.Adj v w) : Even X.card := by
  have hcl : ∀ v ∈ X, ∀ w, N.Adj v w → w ∈ X := by
    intro v hv w hw
    obtain ⟨w', hw', h'⟩ := hX v hv
    rw [hN.uniq hw h']; exact hw'
  have h1 := hN.two_mul_card_image_pairColor_le X hcl
  have h2 : (X.filter (fun v => ∃ w, N.Adj v w)) = X := by
    apply filter_true_of_mem; intro v hv; obtain ⟨w, _, h⟩ := hX v hv; exact ⟨w, h⟩
  rw [h2] at h1
  have h3 := card_le_two_mul_card_image X (pairColor N) (by
    intro c; exact fib_pairColor_le_two X c)
  exact ⟨(X.image (pairColor N)).card, by omega⟩


/-! ## Components after deleting vertices from one component -/

section BK

variable {J : SimpleGraph V}

lemma not_mem_of_reachIn {T K : Finset V} (hK : K ∈ comps J T) {v b : V} (hv : v ∉ K)
    (h : ReachIn J T v b) : b ∉ K := by
  intro hb
  exact hv ((ReachIn.of_comps hK hb h.symm).mem hb)

lemma compOf_sdiff_of_mem {T K Y : Finset V} (hK : K ∈ comps J T) {v : V} (hv : v ∈ K \ Y) :
    compOf J (T \ Y) v = compOf J (K \ Y) v := by
  have hKT := comps_subset hK
  have key : ∀ w, ReachIn J (T \ Y) v w → ReachIn J (K \ Y) v w := by
    intro w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      have hb := ih.mem hv
      have hcK : _ ∈ K := comps_closed hK (mem_sdiff.mp hb).1 (mem_sdiff.mp hbc.2.1).1 hbc.2.2
      exact ih.tail ⟨hb, mem_sdiff.mpr ⟨hcK, (mem_sdiff.mp hbc.2.1).2⟩, hbc.2.2⟩
  ext w
  simp only [mem_compOf]
  constructor
  · rintro ⟨_, h⟩; exact ⟨(key w h).mem hv, key w h⟩
  · rintro ⟨hw, h⟩
    exact ⟨sdiff_subset_sdiff hKT le_rfl hw, h.mono (sdiff_subset_sdiff hKT le_rfl)⟩

lemma compOf_sdiff_of_not_mem {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) {v : V}
    (hvT : v ∈ T) (hv : v ∉ K) : compOf J (T \ Y) v = compOf J T v := by
  have key : ∀ w, ReachIn J T v w → ReachIn J (T \ Y) v w := by
    intro w h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      have hcK : c ∉ K := not_mem_of_reachIn hK hv (hab.tail hbc)
      have hbK : b ∉ K := not_mem_of_reachIn hK hv hab
      exact ih.tail ⟨mem_sdiff.mpr ⟨hbc.1, fun h => hbK (hY h)⟩,
        mem_sdiff.mpr ⟨hbc.2.1, fun h => hcK (hY h)⟩, hbc.2.2⟩
  have hvTY : v ∈ T \ Y := mem_sdiff.mpr ⟨hvT, fun h => hv (hY h)⟩
  ext w
  simp only [mem_compOf]
  constructor
  · rintro ⟨hw, h⟩; exact ⟨(mem_sdiff.mp hw).1, h.mono sdiff_subset⟩
  · rintro ⟨_, h⟩; exact ⟨(key w h).mem hvTY, key w h⟩

lemma comps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) :
    comps J (T \ Y) = (comps J T).erase K ∪ comps J (K \ Y) := by
  have hKT := comps_subset hK
  ext L
  simp only [mem_union, mem_erase, mem_comps]
  constructor
  · rintro ⟨v, hv, rfl⟩
    by_cases hvK : v ∈ K
    · right
      have hv' : v ∈ K \ Y := mem_sdiff.mpr ⟨hvK, (mem_sdiff.mp hv).2⟩
      exact ⟨v, hv', (compOf_sdiff_of_mem hK hv').symm⟩
    · left
      rw [compOf_sdiff_of_not_mem hK hY (mem_sdiff.mp hv).1 hvK]
      refine ⟨fun h => hvK (h ▸ self_mem_compOf (mem_sdiff.mp hv).1), v, (mem_sdiff.mp hv).1, rfl⟩
  · rintro (⟨hne, v, hvT, rfl⟩ | ⟨v, hv, rfl⟩)
    · have hvK : v ∉ K := by
        intro hvK
        exact hne (comps_eq_compOf hK hvK).symm
      exact ⟨v, mem_sdiff.mpr ⟨hvT, fun h => hvK (hY h)⟩, compOf_sdiff_of_not_mem hK hY hvT hvK⟩
    · exact ⟨v, sdiff_subset_sdiff hKT le_rfl hv, compOf_sdiff_of_mem hK hv⟩

lemma disjoint_comps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) :
    Disjoint ((comps J T).erase K) (comps J (K \ Y)) := by
  rw [Finset.disjoint_left]
  intro L hL hL'
  obtain ⟨hne, hLT⟩ := mem_erase.mp hL
  obtain ⟨x, hx⟩ := comps_nonempty hL'
  have hxK : x ∈ K := (mem_sdiff.mp (comps_subset hL' hx)).1
  exact Finset.disjoint_left.mp (comps_disjoint hLT hK hne) hx hxK

lemma card_oddComps_sdiff {T K Y : Finset V} (hK : K ∈ comps J T) (hY : Y ⊆ K) :
    (oddComps J (T \ Y)).card + (if Odd K.card then 1 else 0) =
      (oddComps J T).card + (oddComps J (K \ Y)).card := by
  unfold oddComps
  rw [comps_sdiff hK hY, filter_union, card_union_of_disjoint
    (disjoint_filter_filter (disjoint_comps_sdiff hK)), filter_erase]
  split_ifs with h
  · have : K ∈ (comps J T).filter (fun K => Odd K.card) := mem_filter.mpr ⟨hK, h⟩
    rw [card_erase_of_mem this]
    have := card_pos.mpr ⟨K, this⟩
    omega
  · rw [erase_eq_of_notMem (s := (comps J T).filter (fun K => Odd K.card))
      (fun h' => h (mem_filter.mp h').2)]
    omega

lemma oddComps_nonempty {S : Finset V} (hS : Odd S.card) : (oddComps J S).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hev : Even (∑ K ∈ comps J S, K.card) := by
    apply Finset.even_sum
    intro K hK
    by_contra hK'
    have : K ∈ oddComps J S := mem_filter.mpr ⟨hK, Nat.not_even_iff_odd.mp hK'⟩
    rw [h] at this; simp at this
  rw [sum_card_comps] at hev
  exact (Nat.not_even_iff_odd.mpr hS) hev

end BK

end

end GeneralPositionNordhausGaddum
