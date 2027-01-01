import Conjectures.CommonDecompositions.Mid
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite

/-!
# Matchings of common sizes (Section 7)

If `E ≤ 1000 n` and all degrees are at most `D`, then `D + O(√n)` common matchings suffice:
a greedy proper edge coloring is balanced by exchanging colors along components of the union of
two color classes.
-/

namespace CommonDecompositions

open Finset

set_option linter.unusedSectionVars false

/-- Greedy coloring: each item meets fewer than `K` earlier items. -/
lemma exists_coloring {α : Type*} [DecidableEq α] (s : Finset α) (R : α → α → Prop)
    [DecidableRel R] (hR : ∀ a b, R a b → R b a) (rank : α → ℕ) (K : ℕ) (hK : 0 < K)
    (h : ∀ a ∈ s, (s.filter fun b => b ≠ a ∧ R a b ∧ rank b ≤ rank a).card < K) :
    ∃ c : α → Fin K, ∀ a ∈ s, ∀ b ∈ s, a ≠ b → R a b → c a ≠ c b := by
  induction s using Finset.strongInduction with
  | _ s ih =>
  rcases s.eq_empty_or_nonempty with rfl | hs
  · exact ⟨fun _ => ⟨0, hK⟩, by simp⟩
  obtain ⟨a, ha, hmax⟩ := exists_max_image s rank hs
  obtain ⟨c, hc⟩ := ih (s.erase a) (erase_ssubset ha) fun x hx =>
    (card_le_card (filter_subset_filter _ (erase_subset _ _))).trans_lt
      (h x (mem_of_mem_erase hx))
  set used := (s.filter fun b => b ≠ a ∧ R a b ∧ rank b ≤ rank a).image c with hu
  obtain ⟨k, hk⟩ : ∃ k : Fin K, k ∉ used := by
    by_contra hcon
    push Not at hcon
    have h1 := card_le_card (show (univ : Finset (Fin K)) ⊆ used from fun k _ => hcon k)
    rw [card_univ, Fintype.card_fin] at h1
    exact absurd (h1.trans card_image_le) (not_le.2 (h a ha))
  have huse : ∀ b ∈ s, b ≠ a → R a b → c b ≠ k := fun b hb hba hab heq =>
    hk (heq ▸ mem_image_of_mem _ (mem_filter.2 ⟨hb, hba, hab, hmax b hb⟩))
  refine ⟨Function.update c a k, fun x hx y hy hxy hRxy => ?_⟩
  rcases eq_or_ne x a with hxa | hxa <;> rcases eq_or_ne y a with hya | hya
  · exact absurd (hxa.trans hya.symm) hxy
  · subst hxa
    rw [Function.update_self, Function.update_of_ne hya]
    exact (huse y hy hya hRxy).symm
  · subst hya
    rw [Function.update_self, Function.update_of_ne hxa]
    exact huse x hx hxa (hR _ _ hRxy)
  · rw [Function.update_of_ne hxa, Function.update_of_ne hya]
    exact hc x (mem_erase.2 ⟨hxa, hx⟩) y (mem_erase.2 ⟨hya, hy⟩) hxy hRxy

variable {V : Type*} [DecidableEq V] [Fintype V]

def Meets (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

instance : DecidableRel (Meets (V := V)) := fun _ _ => Fintype.decidableExistsFintype

lemma Meets.symm {e f : Sym2 V} (h : Meets e f) : Meets f e :=
  let ⟨v, h1, h2⟩ := h
  ⟨v, h2, h1⟩

lemma isMatching_iff_not_meets {M : Finset (Sym2 V)} :
    IsMatching M ↔ Loopless M ∧ ∀ e ∈ M, ∀ f ∈ M, Meets e f → e = f :=
  and_congr_right fun _ => ⟨fun h e he f hf ⟨v, h1, h2⟩ => h e he f hf v h1 h2,
    fun h e he f hf v h1 h2 => h e he f hf ⟨v, h1, h2⟩⟩

/-- In the union of two matchings, a set closed under meeting carries at most one more edge of
the first than of the second, and some such set carries exactly one more. -/
lemma exists_closed {M N : Finset (Sym2 V)} (hM : IsMatching M) (hN : IsMatching N)
    (hMN : Disjoint M N) (h : N.card < M.card) :
    ∃ S ⊆ M ∪ N, (∀ e ∈ S, ∀ f ∈ M ∪ N, Meets e f → f ∈ S) ∧
      (S ∩ M).card = (S ∩ N).card + 1 := by
  classical
  set U := M ∪ N with hU
  let H : SimpleGraph U :=
    { Adj := fun e f => e ≠ f ∧ Meets e.1 f.1
      symm := ⟨fun _ _ h => ⟨Ne.symm h.1, Meets.symm h.2⟩⟩
      loopless := ⟨fun _ h => h.1 rfl⟩ }
  set A : Finset U := univ.filter fun e => e.1 ∈ M with hA
  set B : Finset U := univ.filter fun e => e.1 ∈ N with hB
  have hcardA : A.card = M.card := by
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun a _ b _ hab => Subtype.ext hab) fun x hx => ?_
    exact ⟨⟨x, mem_union_left _ hx⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
  have hcardB : B.card = N.card := by
    refine card_bij (fun e _ => e.1) (fun e he => (mem_filter.1 he).2)
      (fun a _ b _ hab => Subtype.ext hab) fun x hx => ?_
    exact ⟨⟨x, mem_union_right _ hx⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩
  have : ∃ c : H.ConnectedComponent, (B.filter (H.connectedComponentMk · = c)).card <
      (A.filter (H.connectedComponentMk · = c)).card := by
    by_contra hcon
    push Not at hcon
    have h1 := card_eq_sum_card_fiberwise (s := A) (t := univ) (f := H.connectedComponentMk)
      fun _ _ => mem_univ _
    have h2 := card_eq_sum_card_fiberwise (s := B) (t := univ) (f := H.connectedComponentMk)
      fun _ _ => mem_univ _
    have := sum_le_sum (s := univ) fun c _ => hcon c
    omega
  obtain ⟨c, hc⟩ := this
  set C : Finset U := univ.filter (H.connectedComponentMk · = c) with hC
  have hAB : ∀ e : U, e ∈ A ↔ e ∉ B := by
    intro e
    simp only [hA, hB, mem_filter, mem_univ, true_and]
    constructor
    · exact fun h1 h2 => disjoint_left.1 hMN h1 h2
    · intro h1
      exact (mem_union.1 e.2).resolve_right h1
  have hfA : A.filter (H.connectedComponentMk · = c) = C ∩ A := by
    ext; simp [hC, and_comm]
  have hfB : B.filter (H.connectedComponentMk · = c) = C ∩ B := by
    ext; simp [hC, and_comm]
  rw [hfA, hfB] at hc
  have hle : (C ∩ A).card ≤ (C ∩ B).card + 1 := by
    have hconn := c.connected_toSimpleGraph.card_vert_le_card_edgeSet_add_one
    have hvert : Nat.card c.supp = C.card := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_of_subtype C fun x => by
        simp [hC, SimpleGraph.ConnectedComponent.mem_supp_iff]
    have hsplit : C.card = (C ∩ A).card + (C ∩ B).card := by
      rw [← card_union_of_disjoint]
      · congr 1
        ext e
        have := hAB e
        simp only [mem_union, mem_inter]
        tauto
      · refine disjoint_of_subset_left inter_subset_right
          (disjoint_of_subset_right inter_subset_right ?_)
        rw [disjoint_left]
        exact fun e he => (hAB e).1 he
    have hdeg : ∀ f ∈ C ∩ B, (univ.filter (H.Adj f)).card ≤ 2 := by
      intro f hf
      have hfN : f.1 ∈ N := (mem_filter.1 (mem_inter.1 hf).2).2
      have hmem : ∀ g ∈ univ.filter (H.Adj f), g.1 ∈ M ∧ ∃ v, v ∈ f.1 ∧ v ∈ g.1 := by
        intro g hg
        obtain ⟨hfg, v, h1, h2⟩ := (mem_filter.1 hg).2
        refine ⟨(mem_union.1 g.2).resolve_right fun h => hfg ?_, v, h1, h2⟩
        exact Subtype.ext (hN.2 _ hfN _ h v h1 h2)
      obtain ⟨x, hx⟩ := f
      induction x with
      | _ a b =>
        have h1 : ∀ v : V, ((univ.filter (H.Adj ⟨s(a, b), hx⟩)).filter fun g => v ∈ g.1).card
            ≤ 1 := by
          intro v
          refine card_le_one.2 fun g hg g' hg' => ?_
          rw [mem_filter] at hg hg'
          exact Subtype.ext (hM.2 _ (hmem g hg.1).1 _ (hmem g' hg'.1).1 v hg.2 hg'.2)
        have h2 : univ.filter (H.Adj ⟨s(a, b), hx⟩) ⊆
            ((univ.filter (H.Adj ⟨s(a, b), hx⟩)).filter fun g => a ∈ g.1) ∪
              ((univ.filter (H.Adj ⟨s(a, b), hx⟩)).filter fun g => b ∈ g.1) := by
          intro g hg
          obtain ⟨-, v, hv, hvg⟩ := hmem g hg
          rw [mem_union]
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          exacts [Or.inl (mem_filter.2 ⟨hg, hvg⟩), Or.inr (mem_filter.2 ⟨hg, hvg⟩)]
        exact (card_le_card h2).trans ((card_union_le _ _).trans (Nat.add_le_add (h1 a) (h1 b)))
    have hedge : Nat.card c.toSimpleGraph.edgeSet ≤ 2 * (C ∩ B).card := by
      set E := (C ∩ B).biUnion fun f => (univ.filter (H.Adj f)).image fun g => s(f, g) with hE
      have hEc : E.card ≤ 2 * (C ∩ B).card := by
        refine card_biUnion_le.trans ?_
        rw [mul_comm, ← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun f hf => card_image_le.trans (hdeg f hf)
      refine le_trans ?_ hEc
      rw [← Nat.card_eq_finsetCard]
      have hmap : ∀ z ∈ c.toSimpleGraph.edgeSet, Sym2.map Subtype.val z ∈ E := by
        intro z hz
        induction z with
        | _ x y =>
          rw [SimpleGraph.mem_edgeSet] at hz
          have hadj : H.Adj x.1 y.1 := hz
          have hx : x.1 ∈ C := mem_filter.2 ⟨mem_univ _, x.2⟩
          have hy : y.1 ∈ C := mem_filter.2 ⟨mem_univ _, y.2⟩
          rw [Sym2.map_mk, hE, mem_biUnion]
          by_cases hxB : x.1 ∈ B
          · exact ⟨x.1, mem_inter.2 ⟨hx, hxB⟩,
              mem_image.2 ⟨y.1, mem_filter.2 ⟨mem_univ _, hadj⟩, rfl⟩⟩
          have hyB : y.1 ∈ B := by
            by_contra hyB
            have hxM : x.1.1 ∈ M := (mem_filter.1 ((hAB _).2 hxB)).2
            have hyM : y.1.1 ∈ M := (mem_filter.1 ((hAB _).2 hyB)).2
            obtain ⟨hne, v, h1, h2⟩ := hadj
            exact hne (Subtype.ext (hM.2 _ hxM _ hyM v h1 h2))
          exact ⟨y.1, mem_inter.2 ⟨hy, hyB⟩,
            mem_image.2 ⟨x.1, mem_filter.2 ⟨mem_univ _, hadj.symm⟩, Sym2.eq_swap⟩⟩
      refine Nat.card_le_card_of_injective (fun z => (⟨_, hmap z.1 z.2⟩ : E)) fun z w h => ?_
      exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
    change Nat.card c.supp ≤ _ at hconn
    omega
  refine ⟨C.image Subtype.val, fun e he => ?_, fun e he f hf hef => ?_, ?_⟩
  · obtain ⟨x, _, rfl⟩ := mem_image.1 he
    exact x.2
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    refine mem_image.2 ⟨⟨f, hf⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    rw [← (mem_filter.1 hx).2]
    by_cases h : x = ⟨f, hf⟩
    · rw [h]
    · exact SimpleGraph.ConnectedComponent.sound (SimpleGraph.Adj.reachable
        (show H.Adj ⟨f, hf⟩ x from ⟨Ne.symm h, hef.symm⟩))
  · have key : ∀ (P : Finset (Sym2 V)) (Q : Finset U), (∀ e : U, e ∈ Q ↔ e.1 ∈ P) → P ⊆ U →
        (C.image Subtype.val ∩ P).card = (C ∩ Q).card := by
      intro P Q hQ _
      have : C.image Subtype.val ∩ P = (C ∩ Q).image Subtype.val := by
        ext e
        simp only [mem_inter, mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, he⟩
          exact ⟨x, ⟨hx, (hQ x).2 he⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxQ⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, (hQ x).1 hxQ⟩
      rw [this, card_image_of_injective _ Subtype.val_injective]
    rw [key M A (fun e => by simp [hA]) subset_union_left,
      key N B (fun e => by simp [hB]) subset_union_right]
    omega

def Proper {K : ℕ} (G : Finset (Sym2 V)) (c : Sym2 V → Fin K) : Prop :=
  ∀ e ∈ G, ∀ f ∈ G, e ≠ f → Meets e f → c e ≠ c f

def cl {K : ℕ} (G : Finset (Sym2 V)) (c : Sym2 V → Fin K) (i : Fin K) : Finset (Sym2 V) :=
  G.filter (c · = i)

lemma isMatching_cl {K : ℕ} {G : Finset (Sym2 V)} (hG : Loopless G) {c : Sym2 V → Fin K}
    (hc : Proper G c) (i : Fin K) : IsMatching (cl G c i) := by
  rw [isMatching_iff_not_meets]
  refine ⟨hG.mono (filter_subset _ _), fun e he f hf hef => ?_⟩
  rw [cl, mem_filter] at he hf
  by_contra h
  exact hc e he.1 f hf.1 h hef (he.2.trans hf.2.symm)

lemma sum_card_cl {K : ℕ} (G : Finset (Sym2 V)) (c : Sym2 V → Fin K) :
    ∑ i, (cl G c i).card = G.card :=
  (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm

/-- A proper coloring can be balanced. -/
lemma exists_balanced {K : ℕ} {G : Finset (Sym2 V)} (hG : Loopless G) {c₀ : Sym2 V → Fin K}
    (h₀ : Proper G c₀) :
    ∃ c : Sym2 V → Fin K, Proper G c ∧ ∀ i j, (cl G c i).card ≤ (cl G c j).card + 1 := by
  classical
  obtain ⟨c, hc, hmin⟩ := exists_min_image (univ.filter fun c : Sym2 V → Fin K => Proper G c)
    (fun c => ∑ i, (cl G c i).card ^ 2) ⟨c₀, mem_filter.2 ⟨mem_univ _, h₀⟩⟩
  rw [mem_filter] at hc
  replace hc := hc.2
  refine ⟨c, hc, fun i j => ?_⟩
  by_contra hlt
  push Not at hlt
  have hij : i ≠ j := by rintro rfl; omega
  have hdis : Disjoint (cl G c i) (cl G c j) := by
    rw [disjoint_left]
    exact fun e h1 h2 => hij ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2)
  obtain ⟨S, hS, hclosed, hcount⟩ := exists_closed (isMatching_cl hG hc i)
    (isMatching_cl hG hc j) hdis (by omega)
  set c' : Sym2 V → Fin K := fun e => if e ∈ S then Equiv.swap i j (c e) else c e with hc'
  have hUG : cl G c i ∪ cl G c j ⊆ G := union_subset (filter_subset _ _) (filter_subset _ _)
  have hcS : ∀ e ∈ S, c e = i ∨ c e = j := by
    intro e he
    rcases mem_union.1 (hS he) with h | h
    exacts [Or.inl (mem_filter.1 h).2, Or.inr (mem_filter.1 h).2]
  have hp' : Proper G c' := by
    intro e he f hf hef hm
    have out : ∀ e ∈ S, ∀ f ∈ G, f ∉ S → Meets e f → Equiv.swap i j (c e) ≠ c f := by
      intro e he f hf hfS hm h
      apply hfS
      refine hclosed e he f ?_ hm
      rw [mem_union, cl, cl, mem_filter, mem_filter]
      rcases hcS e he with h' | h' <;> rw [h'] at h
      · rw [Equiv.swap_apply_left] at h
        exact Or.inr ⟨hf, h.symm⟩
      · rw [Equiv.swap_apply_right] at h
        exact Or.inl ⟨hf, h.symm⟩
    simp only [hc']
    by_cases h1 : e ∈ S <;> by_cases h2 : f ∈ S <;> simp only [h1, h2, ite_true, ite_false]
    · exact fun h => hc e he f hf hef hm ((Equiv.swap i j).injective h)
    · exact out e h1 f hf h2 hm
    · exact (out f h2 e he h1 hm.symm).symm
    · exact hc e he f hf hef hm
  have hk : ∀ k, k ≠ i → k ≠ j → cl G c' k = cl G c k := by
    intro k hki hkj
    refine filter_congr fun e _ => ?_
    simp only [hc']
    by_cases h : e ∈ S
    · rw [ite_eq_left h]
      rcases hcS e h with h' | h' <;> rw [h']
      · rw [Equiv.swap_apply_left]
        exact iff_of_false (Ne.symm hkj) (Ne.symm hki)
      · rw [Equiv.swap_apply_right]
        exact iff_of_false (Ne.symm hki) (Ne.symm hkj)
    · rw [ite_eq_right h]
  have hmove : ∀ a b : Fin K, a ≠ b → Equiv.swap i j a = b → Equiv.swap i j b = a →
      (∀ e ∈ S, c e = a ∨ c e = b) →
      (cl G c' a).card + (S ∩ cl G c a).card = (cl G c a).card + (S ∩ cl G c b).card := by
    intro a b hab hsa hsb hS2
    have h1 : cl G c' a = (cl G c a \ S) ∪ (S ∩ cl G c b) := by
      ext e
      simp only [cl, mem_union, mem_sdiff, mem_inter, mem_filter, hc']
      by_cases h : e ∈ S
      · have heG := hUG (hS h)
        rcases hS2 e h with h' | h'
        · simp [h, heG, h', hsa, hab, hab.symm]
        · simp [h, heG, h', hsb, hab.symm]
      · simp [h]
    have h2 : Disjoint (cl G c a \ S) (S ∩ cl G c b) :=
      disjoint_of_subset_right inter_subset_left sdiff_disjoint
    rw [h1, card_union_of_disjoint h2, inter_comm S (cl G c a)]
    have := card_sdiff_add_card_inter (cl G c a) S
    omega
  have hi := hmove i j hij (Equiv.swap_apply_left _ _) (Equiv.swap_apply_right _ _) hcS
  have hj := hmove j i hij.symm (Equiv.swap_apply_right _ _) (Equiv.swap_apply_left _ _)
    fun e he => (hcS e he).symm
  have hlt' : ∑ k, (cl G c' k).card ^ 2 < ∑ k, (cl G c k).card ^ 2 := by
    have split : ∀ f : Fin K → ℕ, ∑ k, f k = f i + f j + ∑ k ∈ (univ.erase i).erase j, f k := by
      intro f
      rw [← add_sum_erase univ f (mem_univ i),
        ← add_sum_erase (univ.erase i) f (mem_erase.2 ⟨hij.symm, mem_univ _⟩), add_assoc]
    have hrest : ∑ k ∈ (univ.erase i).erase j, (cl G c' k).card ^ 2 =
        ∑ k ∈ (univ.erase i).erase j, (cl G c k).card ^ 2 := by
      refine sum_congr rfl fun k hk' => ?_
      rw [mem_erase, mem_erase] at hk'
      rw [hk k hk'.2.1 hk'.1]
    rw [split (fun k => (cl G c' k).card ^ 2), split (fun k => (cl G c k).card ^ 2), hrest]
    refine Nat.add_lt_add_right ?_ _
    have e1 : (cl G c' i).card + 1 = (cl G c i).card := by omega
    have e2 : (cl G c' j).card = (cl G c j).card + 1 := by omega
    rw [e2, ← e1]
    have : (cl G c j).card < (cl G c' i).card := by omega
    nlinarith
  exact absurd (hmin c' (mem_filter.2 ⟨mem_univ _, hp'⟩)) (not_le.2 hlt')

/-- A proper coloring with `K` colors gives `K` matchings of prescribed sizes. -/
lemma exists_matching_parts {K E : ℕ} (hK : 0 < K) {G : Finset (Sym2 V)} (hG : Loopless G)
    (hE : G.card = E) {c₀ : Sym2 V → Fin K} (h₀ : Proper G c₀) :
    ∃ P : Fin K → Finset (Sym2 V), Splits G P ∧ ∀ i, IsMatching (P i) ∧
      (P i).card = E / K + if (i : ℕ) < E % K then 1 else 0 := by
  classical
  obtain ⟨c, hc, hbal⟩ := exists_balanced hG h₀
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨i₀, -, hi₀⟩ := exists_min_image univ (fun i => (cl G c i).card) univ_nonempty
  set q := (cl G c i₀).card with hq
  set L := univ.filter fun i => (cl G c i).card = q + 1 with hL
  have hsize : ∀ i, (cl G c i).card = q + if i ∈ L then 1 else 0 := by
    intro i
    have h1 := hbal i i₀
    have h2 := hi₀ i (mem_univ _)
    by_cases h : i ∈ L
    · rw [ite_eq_left h]; exact (mem_filter.1 h).2
    · rw [ite_eq_right h]
      have : (cl G c i).card ≠ q + 1 := fun e => h (mem_filter.2 ⟨mem_univ _, e⟩)
      omega
  have hsum : E = K * q + L.card := by
    have h1 := sum_card_cl G c
    rw [sum_congr rfl (fun i _ => hsize i), sum_add_distrib, sum_const, card_univ,
      Fintype.card_fin, smul_eq_mul, sum_boole, filter_univ_mem] at h1
    simpa [hE] using h1.symm
  have hLK : L.card < K := by
    have : i₀ ∉ L := fun h => by
      have := (mem_filter.1 h).2
      omega
    have := card_lt_card (ssubset_univ_iff.2 fun h : L = univ => this (by rw [h]; exact mem_univ i₀))
    simpa using this
  have hqE : E / K = q := by
    rw [hsum, Nat.mul_add_div hK, Nat.div_eq_of_lt hLK, add_zero]
  have hrE : E % K = L.card := by
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt hLK]
  set I := univ.filter fun i : Fin K => (i : ℕ) < E % K with hI
  have hIc : I.card = L.card := by
    have : E % K < K := Nat.mod_lt _ hK
    rw [← hrE]
    have h1 : I.card = (range (E % K)).card := by
      refine card_bij (fun i _ => (i : ℕ)) (fun i hi => mem_range.2 (mem_filter.1 hi).2)
        (fun a _ b _ h => Fin.ext h) fun b hb => ?_
      rw [mem_range] at hb
      exact ⟨⟨b, by omega⟩, mem_filter.2 ⟨mem_univ _, hb⟩, rfl⟩
    rw [h1, card_range]
  let e : {x // x ∈ I} ≃ {x // x ∈ L} := Finset.equivOfCardEq hIc
  let π : Equiv.Perm (Fin K) := e.extendSubtype
  have hπ : ∀ i, π i ∈ L ↔ i ∈ I := by
    intro i
    by_cases h : i ∈ I
    · exact iff_of_true (Equiv.extendSubtype_mem e i h) h
    · exact iff_of_false (Equiv.extendSubtype_not_mem e i h) h
  refine ⟨fun i => cl G c (π i), ⟨fun i j hij => ?_, fun x => ?_⟩, fun i => ⟨?_, ?_⟩⟩
  · show Disjoint (cl G c (π i)) (cl G c (π j))
    rw [disjoint_left]
    exact fun x h1 h2 => hij (π.injective ((mem_filter.1 h1).2.symm.trans (mem_filter.1 h2).2))
  · constructor
    · intro hx
      exact ⟨π.symm (c x), mem_filter.2 ⟨hx, by simp⟩⟩
    · rintro ⟨i, hi⟩
      exact (mem_filter.1 hi).1
  · exact isMatching_cl hG hc _
  · rw [hsize, hqE]
    congr 1
    exact if_congr ((hπ i).trans (by simp [hI])) rfl rfl

/-- A greedy proper coloring with `D + 4001 r` colors, where `n ≤ r²`. -/
lemma exists_proper {D r : ℕ} {G : Finset (Sym2 V)} (hG : Loopless G) (hr : 0 < r)
    (hn : Fintype.card V ≤ r * r) (hE : G.card ≤ 1000 * Fintype.card V)
    (hD : ∀ v, deg G v ≤ D) : ∃ c : Sym2 V → Fin (D + 4001 * r), Proper G c := by
  classical
  set H := univ.filter fun v => r < deg G v with hH
  have hHc : H.card ≤ 2000 * r := by
    have h1 : H.card * r ≤ ∑ v ∈ H, deg G v := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 hv).2.le
    have h2 : ∑ v ∈ H, deg G v ≤ 2 * G.card :=
      (sum_le_sum_of_subset (subset_univ _)).trans (sum_deg hG).le
    have h3 : H.card * r ≤ (2000 * r) * r := by
      have : 2 * G.card ≤ 2000 * r * r := by
        rw [mul_assoc]; omega
      omega
    exact Nat.le_of_mul_le_mul_right h3 hr
  set rank : Sym2 V → ℕ := fun e =>
    if ∀ v ∈ e, v ∈ H then 0 else if ∃ v ∈ e, v ∈ H then 1 else 2 with hrank
  obtain ⟨c, hc⟩ := exists_coloring G Meets (fun _ _ h => h.symm) rank (D + 4001 * r) (by omega)
    fun e he => by
      induction e with
      | _ a b =>
        set X := G.filter fun f => f ≠ s(a, b) ∧ Meets s(a, b) f ∧ rank f ≤ rank s(a, b) with hX
        have hcov : ∀ A B : Finset (Sym2 V), (∀ f ∈ X, a ∈ f → f ∈ A) → (∀ f ∈ X, b ∈ f → f ∈ B) →
            X.card ≤ A.card + B.card := by
          intro A B hA hB
          refine (card_le_card fun f hf => ?_).trans (card_union_le A B)
          obtain ⟨v, hv, hvf⟩ := (mem_filter.1 hf).2.2.1
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          exacts [mem_union_left _ (hA f hf hvf), mem_union_right _ (hB f hf hvf)]
        have all : ∀ v : V, ∀ f ∈ X, v ∈ f → f ∈ G.filter (v ∈ ·) := fun v f hf hvf =>
          mem_filter.2 ⟨(mem_filter.1 hf).1, hvf⟩
        have low : ∀ v : V, v ∉ H → deg G v ≤ r := fun v hv => by
          by_contra h
          exact hv (mem_filter.2 ⟨mem_univ _, by omega⟩)
        have mem2 : ∀ x y : V, (∀ v ∈ s(x, y), v ∈ H) ↔ x ∈ H ∧ y ∈ H := by simp
        by_cases hab : a ∈ H ∧ b ∈ H
        · have h0 : rank s(a, b) = 0 := ite_eq_left ((mem2 a b).2 hab)
          have high : ∀ v : V, v ∈ H → ∀ f ∈ X, v ∈ f → f ∈ H.image fun w => s(v, w) := by
            intro v hv f hf hvf
            have h1 := (mem_filter.1 hf).2.2.2
            rw [h0, Nat.le_zero] at h1
            have h2 : ∀ w ∈ f, w ∈ H := by
              by_contra h
              simp only [hrank, ite_eq_right h] at h1
              split at h1 <;> omega
            obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 hvf
            exact mem_image_of_mem _ (h2 w (Sym2.mem_mk_right _ _))
          have := hcov _ _ (high a hab.1) (high b hab.2)
          have h1 := card_image_le (s := H) (f := fun w => s(a, w))
          have h2 := card_image_le (s := H) (f := fun w => s(b, w))
          omega
        · have key : a ∉ H ∧ b ∉ H ∨ deg G a ≤ r ∨ deg G b ≤ r := by
            rcases not_and_or.1 hab with h | h
            exacts [Or.inr (Or.inl (low _ h)), Or.inr (Or.inr (low _ h))]
          have h1 := hcov _ _ (all a) (all b)
          have ha := hD a
          have hb := hD b
          unfold deg at key ha hb low
          rcases key with ⟨h2, h3⟩ | h2 | h2
          · have := low a h2
            have := low b h3
            omega
          · omega
          · omega
  exact ⟨c, fun e he f hf hef hm => hc e he f hf hef hm⟩

/-- Section 7: at most `D + 4001 r` common matchings finish every graph with `E ≤ 1000 n`
edges and degrees at most `D`. -/
lemma can_matchings {E D r : ℕ} (hr : 0 < r) (hn : Fintype.card V ≤ r * r)
    (hE : E ≤ 1000 * Fintype.card V) : Can (cls V E D) (D + 4001 * r) := by
  set K := D + 4001 * r with hK
  have hK0 : 0 < K := by omega
  have := Can.of_types (V := V) (ι := Fin K) (F := cls V E D)
    (fun P => ∀ i, IsMatching (P i) ∧ (P i).card = E / K + if (i : ℕ) < E % K then 1 else 0)
    (fun G ⟨hG, hGE, hGD⟩ => by
      obtain ⟨c, hc⟩ := exists_proper (D := D) hG hr hn (hGE ▸ hE) hGD
      exact exists_matching_parts hK0 hG hGE hc)
    (fun P P' h h' i => matching_iso (h i).1 (h' i).1 ((h i).2.trans (h' i).2.symm))
  simpa using this

end CommonDecompositions
