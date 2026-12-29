import Conjectures.HouWangSharedNeighbors.Rich
import Mathlib.Data.Finset.Max

/-!
# Members without many savings

A member of a family whose subsets gain few points in their closures has a very restricted pattern
of rich pairs. One savings bound gives a rich spanning star, the other gives a single rich pair
joined to all other points by rich triples (or two disjoint rich pairs in a member of size four).
-/

open Finset

namespace HouWangSharedNeighbors

open scoped Classical

set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {F : Finset (Finset V)} {L : ℕ}
  {c : Finset V → Finset V} {E : Finset V}

private lemma three_le {S : Finset V} {a b d : V} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d) : 3 ≤ S.card := by
  have h : ({a, b, d} : Finset V) ⊆ S := by
    intro v; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption
  have h' : ({a, b, d} : Finset V).card = 3 := by simp [*]
  exact h' ▸ card_le_card h

private lemma four_le {S : Finset V} {a b d e : V} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (he : e ∈ S) (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (hbd : b ≠ d) (hbe : b ≠ e)
    (hde : d ≠ e) : 4 ≤ S.card := by
  have h : ({a, b, d, e} : Finset V) ⊆ S := by
    intro v; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl | rfl) <;> assumption
  have h' : ({a, b, d, e} : Finset V).card = 4 := by simp [*]
  exact h' ▸ card_le_card h

private lemma five_le {S : Finset V} {a b d e f : V} (ha : a ∈ S) (hb : b ∈ S) (hd : d ∈ S)
    (he : e ∈ S) (hf : f ∈ S) (hab : a ≠ b) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    5 ≤ S.card := by
  have h : ({a, b, d, e, f} : Finset V) ⊆ S := by
    intro v; simp only [mem_insert, mem_singleton]
    rintro (rfl | rfl | rfl | rfl | rfl) <;> assumption
  have h' : ({a, b, d, e, f} : Finset V).card = 5 := by simp [*]
  exact h' ▸ card_le_card h

private lemma pair_sub {a b : V} (ha : a ∈ E) (hb : b ∈ E) : ({a, b} : Finset V) ⊆ E := by
  intro v; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl) <;> assumption

private lemma triple_sub {a b d : V} (ha : a ∈ E) (hb : b ∈ E) (hd : d ∈ E) :
    ({a, b, d} : Finset V) ⊆ E := by
  intro v; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl) <;> assumption

/-- A pair whose closure has no third point is rich. -/
private lemma rich_pair (hc : ∀ P, cover F L P ⊆ c P) (hE : E ∈ F) {a b : V} (ha : a ∈ E)
    (hb : b ∈ E) (h : ∀ w ∈ cl c E {a, b}, w = a ∨ w = b) : Rich F L {a, b} := by
  have : cl c E {a, b} = {a, b} := by
    apply Subset.antisymm
    · intro w hw; simpa using h w hw
    · exact subset_cl (pair_sub ha hb)
  rw [← this]; exact cl_closed.rich hc hE

/-- **Rich spanning star.** -/
theorem rich_spanning_star (hc : ∀ P, cover F L P ⊆ c P) (hE : E ∈ F) (h4 : 4 ≤ E.card)
    (h1 : ∀ S ⊆ E, 2 ≤ S.card → S.card ≤ 3 → (cl c E S).card < S.card + 2)
    (h2 : ∀ x ∈ E, ∀ y ∈ E, ∀ u ∈ E, ∀ v ∈ E, x ≠ y → u ≠ v → x ≠ u → x ≠ v → y ≠ u → y ≠ v →
      Rich F L {x, y} → ¬ Rich F L {u, v})
    (h3 : ∀ x ∈ E, ∀ y ∈ E, x ≠ y → Rich F L {x, y} → ∀ S ⊆ E, x ∈ S → y ∈ S →
      3 ≤ S.card → S.card ≤ 4 → (cl c E S).card ≤ S.card) :
    ∃ x ∈ E, ∀ v ∈ E, v ≠ x → Rich F L {x, v} := by
  have avoid : ∀ S : Finset V, S.card ≤ 3 → ∃ v ∈ E, v ∉ S := by
    intro S hS; by_contra hcon; push Not at hcon
    have := card_le_card (show E ⊆ S from hcon); omega
  by_cases hR : ∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ Rich F L {x, y}
  · obtain ⟨x, hx, y, hy, hxy, hrxy⟩ := hR
    have key : ∀ u ∈ E, u ≠ x → u ≠ y → Rich F L {x, u} ∨ Rich F L {y, u} := by
      intro u hu hux huy
      by_contra hcon; push Not at hcon
      have hS : ({x, y, u} : Finset V) ⊆ E := triple_sub hx hy hu
      have hScard : ({x, y, u} : Finset V).card = 3 := by simp [hxy, hux.symm, huy.symm]
      have hSc : cl c E {x, y, u} = {x, y, u} := (eq_of_subset_of_card_le (subset_cl hS)
        (h3 x hx y hy hxy hrxy _ hS (by simp) (by simp) (by omega) (by omega))).symm
      have hSclosed : Closed c E {x, y, u} := hSc ▸ cl_closed
      have hyC : y ∈ cl c E {x, u} := by
        by_contra hn
        refine hcon.1 (rich_pair hc hE hx hu fun w hw => ?_)
        have := cl_min (K := {x, y, u}) (by intro v; simp; tauto) hSclosed hw
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        exacts [Or.inl rfl, absurd hw hn, Or.inr rfl]
      have hxC : x ∈ cl c E {y, u} := by
        by_contra hn
        refine hcon.2 (rich_pair hc hE hy hu fun w hw => ?_)
        have := cl_min (K := {x, y, u}) (by intro v; simp; tauto) hSclosed hw
        simp only [mem_insert, mem_singleton] at this
        rcases this with rfl | rfl | rfl
        exacts [absurd hw hn, Or.inl rfl, Or.inr rfl]
      obtain ⟨v, hv, hvS⟩ := avoid {x, y, u} (by omega)
      simp only [mem_insert, mem_singleton, not_or] at hvS
      obtain ⟨hvx, hvy, hvu⟩ := hvS
      have huvE := pair_sub hu hv
      have huv2 : ({u, v} : Finset V).card = 2 := card_pair (Ne.symm hvu)
      have huvc := h1 {u, v} huvE (by omega) (by omega)
      have huC : u ∈ cl c E {u, v} := subset_cl huvE (by simp)
      have hvC : v ∈ cl c E {u, v} := subset_cl huvE (by simp)
      have hw : ∃ w ∈ cl c E {u, v}, w ≠ u ∧ w ≠ v := by
        by_contra hn; push Not at hn
        exact h2 x hx y hy u hu v hv hxy (Ne.symm hvu) (Ne.symm hux) (Ne.symm hvx) (Ne.symm huy)
          (Ne.symm hvy) hrxy (rich_pair hc hE hu hv fun w hw => by
            by_cases h : w = u
            exacts [Or.inl h, Or.inr (hn w hw h)])
      obtain ⟨w, hw, hwu, hwv⟩ := hw
      have hwxy : w = x ∨ w = y := by
        by_contra hn; push Not at hn
        set S : Finset V := {x, y, u, v} with hSdef
        have hS4 : S.card = 4 := by
          simp [hSdef, hxy, hux.symm, huy.symm, Ne.symm hvx, Ne.symm hvy, Ne.symm hvu]
        have hSE : S ⊆ E := by
          intro z; simp only [hSdef, mem_insert, mem_singleton]
          rintro (rfl | rfl | rfl | rfl) <;> assumption
        have h5 := h3 x hx y hy hxy hrxy S hSE (by simp [hSdef]) (by simp [hSdef]) (by omega)
          (by omega)
        have hsub := subset_cl (c := c) hSE
        have hwS : w ∈ cl c E S := cl_min (Subset.trans (by intro z; simp [hSdef]; tauto) hsub)
          cl_closed hw
        have := five_le (hsub (by simp [hSdef] : x ∈ S)) (hsub (by simp [hSdef] : y ∈ S))
          (hsub (by simp [hSdef] : u ∈ S)) (hsub (by simp [hSdef] : v ∈ S)) hwS hxy
          (Ne.symm hux) (Ne.symm hvx) (Ne.symm hn.1) (Ne.symm huy) (Ne.symm hvy) (Ne.symm hn.2)
          (Ne.symm hvu) (Ne.symm hwu) (Ne.symm hwv)
        omega
      have hboth : x ∈ cl c E {u, v} ∧ y ∈ cl c E {u, v} := by
        rcases hwxy with rfl | rfl
        · exact ⟨hw, cl_min (pair_sub hw huC) cl_closed hyC⟩
        · exact ⟨cl_min (pair_sub hw huC) cl_closed hxC, hw⟩
      have := four_le hboth.1 hboth.2 huC hvC hxy (Ne.symm hux) (Ne.symm hvx) (Ne.symm huy)
        (Ne.symm hvy) (Ne.symm hvu)
      omega
    by_cases hall : ∀ v ∈ E, v ≠ x → Rich F L {x, v}
    · exact ⟨x, hx, hall⟩
    · push Not at hall
      obtain ⟨u, hu, hux, hnu⟩ := hall
      have huy : u ≠ y := by rintro rfl; exact hnu hrxy
      have hyu := (key u hu hux huy).resolve_left hnu
      refine ⟨y, hy, fun v hv hvy => ?_⟩
      by_cases hvx : v = x
      · subst hvx; rwa [pair_comm]
      by_cases hvu : v = u
      · subst hvu; exact hyu
      refine (key v hv hvx hvy).resolve_left fun h => ?_
      exact h2 x hx v hv y hy u hu (Ne.symm hvx) (Ne.symm huy) hxy (Ne.symm hux) hvy hvu h hyu
  · push Not at hR
    exfalso
    have third : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → ∃ w ∈ cl c E {a, b}, w ≠ a ∧ w ≠ b := by
      intro a ha b hb hab; by_contra hn; push Not at hn
      exact hR a ha b hb hab (rich_pair hc hE ha hb fun w hw => by
        by_cases h : w = a
        exacts [Or.inl h, Or.inr (hn w hw h)])
    obtain ⟨a, ha, -⟩ := avoid ∅ (by simp)
    obtain ⟨b, hb, hba⟩ := avoid {a} (by simp)
    simp only [mem_singleton] at hba
    obtain ⟨w, hw, hwa, hwb⟩ := third a ha b hb (Ne.symm hba)
    have habE := pair_sub ha hb
    have hK := h1 {a, b} habE (by rw [card_pair (Ne.symm hba)])
      (by rw [card_pair (Ne.symm hba)]; norm_num)
    rw [card_pair (Ne.symm hba)] at hK
    have haK : a ∈ cl c E {a, b} := subset_cl habE (by simp)
    have hbK : b ∈ cl c E {a, b} := subset_cl habE (by simp)
    obtain ⟨u, hu, huK⟩ := avoid (cl c E {a, b}) (by omega)
    have hua : u ≠ a := fun h => huK (h ▸ haK)
    have hub : u ≠ b := fun h => huK (h ▸ hbK)
    have huw : u ≠ w := fun h => huK (h ▸ hw)
    obtain ⟨z, hz, hza, hzu⟩ := third a ha u hu (Ne.symm hua)
    have hauE := pair_sub ha hu
    have haA : a ∈ cl c E {a, u} := subset_cl hauE (by simp)
    have huA : u ∈ cl c E {a, u} := subset_cl hauE (by simp)
    have hKa := h1 {a, u} hauE (by rw [card_pair (Ne.symm hua)])
      (by rw [card_pair (Ne.symm hua)]; norm_num)
    rw [card_pair (Ne.symm hua)] at hKa
    have hzK : z ∉ cl c E {a, b} := by
      intro hzK
      obtain ⟨z', hz', hza', hzz'⟩ := third a ha z (cl_subset hz) (Ne.symm hza)
      have h5 : z' ∈ cl c E {a, b} := cl_min (pair_sub haK hzK) cl_closed hz'
      have h6 : z' ∈ cl c E {a, u} := cl_min (pair_sub haA hz) cl_closed hz'
      have hz'u : z' ≠ u := fun h => huK (h ▸ h5)
      have := four_le haA huA hz h6 (Ne.symm hua) (Ne.symm hza) (Ne.symm hza') (Ne.symm hzu)
        (Ne.symm hz'u) (Ne.symm hzz')
      omega
    have hSE : ({a, b, u} : Finset V) ⊆ E := triple_sub ha hb hu
    have hS3 : ({a, b, u} : Finset V).card = 3 := by simp [Ne.symm hba, Ne.symm hua, Ne.symm hub]
    have h7 := h1 _ hSE (by omega) (by omega)
    have hsub := subset_cl (c := c) hSE
    have haS := hsub (by simp : a ∈ ({a, b, u} : Finset V))
    have hbS := hsub (by simp : b ∈ ({a, b, u} : Finset V))
    have huS := hsub (by simp : u ∈ ({a, b, u} : Finset V))
    have hwS := cl_min (pair_sub haS hbS) cl_closed hw
    have hzS := cl_min (pair_sub haS huS) cl_closed hz
    have hzb : z ≠ b := fun h => hzK (h ▸ hbK)
    have hzw : z ≠ w := fun h => hzK (h ▸ hw)
    have := five_le haS hbS huS hwS hzS (Ne.symm hba) (Ne.symm hua) (Ne.symm hwa) (Ne.symm hza)
      (Ne.symm hub) (Ne.symm hwb) (Ne.symm hzb) huw (Ne.symm hzu) (Ne.symm hzw)
    omega

/-- **One rich pair, or two when the uniformity is four.** Here singletons are not rich, and `c`
also offers the rich neighbours of a point. -/
theorem rich_pair_pattern (hc : ∀ P, cover F L P ⊆ c P) (hE : E ∈ F) (h4 : 4 ≤ E.card)
    (hN : ∀ x y, x ≠ y → Rich F L {x, y} → y ∈ c {x})
    (hs : ∀ v ∈ E, ¬ Rich F L {v})
    (h1 : ∀ S ⊆ E, 1 ≤ S.card → S.card ≤ 3 → (cl c E S).card < S.card + 3) :
    (∃ x ∈ E, ∃ y ∈ E, x ≠ y ∧ Rich F L {x, y} ∧ ∀ v ∈ E, v ≠ x → v ≠ y →
      Rich F L {v, x, y} ∧ ¬ Rich F L {x, v} ∧ ¬ Rich F L {y, v}) ∨
    (E.card = 4 ∧ ∃ x y u v, x ≠ y ∧ u ≠ v ∧ Rich F L {x, y} ∧ Rich F L {u, v} ∧
      E = {x, y} ∪ {u, v}) := by
  have sing : ∀ v ∈ E, ({v} : Finset V) ⊆ E := fun v hv => singleton_subset_iff.mpr hv
  have self : ∀ v ∈ E, v ∈ cl c E {v} := fun v hv => subset_cl (sing v hv) (by simp)
  have two : ∀ v ∈ E, 2 ≤ (cl c E {v}).card := by
    intro v hv
    by_contra hn
    have : cl c E {v} = {v} := (eq_of_subset_of_card_le (subset_cl (sing v hv))
      (by simp; omega)).symm
    exact hs v hv (this ▸ cl_closed.rich hc hE)
  have three : ∀ v ∈ E, (cl c E {v}).card ≤ 3 := by
    intro v hv
    have := h1 {v} (sing v hv) (by simp) (by simp)
    simp at this; omega
  have mono1 : ∀ {v : V} {K : Finset V}, v ∈ K → Closed c E K → cl c E {v} ⊆ K := fun hv hK =>
    cl_min (singleton_subset_iff.mpr hv) hK
  have hne : E.Nonempty := card_pos.mp (by omega)
  obtain ⟨v₀, hv₀, hmin⟩ := exists_min_image E (fun v => (cl c E {v}).card) hne
  set K := cl c E {v₀} with hK
  have hKeq : ∀ z ∈ K, cl c E {z} = K := fun z hz =>
    eq_of_subset_of_card_le (mono1 hz cl_closed) (hmin z (cl_subset hz))
  have hmeet : ∀ v z, z ∈ K → z ∈ cl c E {v} → K ⊆ cl c E {v} := fun v z hz hz' => by
    rw [← hKeq z hz]; exact mono1 hz' cl_closed
  have hKE : K ⊆ E := cl_subset
  have hv₀K : v₀ ∈ K := self v₀ hv₀
  -- closures of two starting points
  have pairS : ∀ a ∈ E, ∀ b ∈ E, a ≠ b → (cl c E {a} ∪ cl c E {b}).card ≤ 4 := by
    intro a ha b hb hab
    have hS := pair_sub ha hb
    have h := h1 {a, b} hS (by rw [card_pair hab]; norm_num) (by rw [card_pair hab]; norm_num)
    rw [card_pair hab] at h
    have hsub : cl c E {a} ∪ cl c E {b} ⊆ cl c E {a, b} :=
      union_subset (mono1 (subset_cl hS (by simp)) cl_closed)
        (mono1 (subset_cl hS (by simp)) cl_closed)
    have := card_le_card hsub; omega
  have hK2 : K.card = 2 := by
    have h2 := two v₀ hv₀
    have h3 := three v₀ hv₀
    rw [← hK] at h2 h3
    by_contra hne2
    have hK3 : K.card = 3 := by omega
    obtain ⟨v, hv, hvK⟩ : ∃ v ∈ E, v ∉ K := by
      by_contra hcon; push Not at hcon
      have := card_le_card (show E ⊆ K from hcon); omega
    by_cases hd : ∃ z ∈ K, z ∈ cl c E {v}
    · obtain ⟨z, hz, hz'⟩ := hd
      have := card_le_card (insert_subset (self v hv) (hmeet v z hz hz'))
      rw [card_insert_of_notMem hvK] at this
      have := three v hv; omega
    · push Not at hd
      have h5 := pairS v₀ hv₀ v hv (fun h => hvK (h ▸ hv₀K))
      rw [card_union_of_disjoint (disjoint_left.mpr hd)] at h5
      have := hmin v hv
      omega
  obtain ⟨x, y, hxy, hKxy⟩ := card_eq_two.mp hK2
  have hxK : x ∈ K := by rw [hKxy]; simp
  have hyK : y ∈ K := by rw [hKxy]; simp
  have hrK : Rich F L K := cl_closed.rich hc hE
  by_cases hall : ∀ v ∈ E, v ∉ K → K ⊆ cl c E {v}
  · left
    refine ⟨x, hKE hxK, y, hKE hyK, hxy, hKxy ▸ hrK, fun v hv hvx hvy => ?_⟩
    have hvK : v ∉ K := by rw [hKxy]; simp [hvx, hvy]
    have hcl : cl c E {v} = {v, x, y} := by
      rw [← hKxy]
      exact (eq_of_subset_of_card_le (insert_subset (self v hv) (hall v hv hvK))
        (by rw [card_insert_of_notMem hvK, hK2]; exact three v hv)).symm
    refine ⟨hcl ▸ cl_closed.rich hc hE, fun h => hvK ?_, fun h => hvK ?_⟩
    · rw [← hKeq x hxK]
      exact cl_closed.2 v hv (mem_biUnion.mpr ⟨{x}, mem_powerset.mpr
        (singleton_subset_iff.mpr (self x (hKE hxK))), hN x v (Ne.symm hvx) h⟩)
    · rw [← hKeq y hyK]
      exact cl_closed.2 v hv (mem_biUnion.mpr ⟨{y}, mem_powerset.mpr
        (singleton_subset_iff.mpr (self y (hKE hyK))), hN y v (Ne.symm hvy) h⟩)
  · right
    push Not at hall
    obtain ⟨v, hv, hvK, hnot⟩ := hall
    set Q := cl c E {v} with hQ
    have hdis : Disjoint K Q := by
      rw [disjoint_left]; intro z hz hz'; exact hnot (hmeet v z hz hz')
    have hvv : v₀ ≠ v := fun h => hvK (h ▸ hv₀K)
    have hQ2 : Q.card = 2 := by
      have h5 := pairS v₀ hv₀ v hv hvv
      rw [card_union_of_disjoint hdis] at h5
      have := two v hv
      rw [← hQ] at this
      omega
    have hQeq : ∀ z ∈ Q, cl c E {z} = Q := fun z hz =>
      eq_of_subset_of_card_le (mono1 hz cl_closed) (by rw [hQ2]; exact two z (cl_subset hz))
    have hKQ : (K ∪ Q).card = 4 := by rw [card_union_of_disjoint hdis]; omega
    have hKQE : K ∪ Q ⊆ E := union_subset hKE cl_subset
    have hEeq : E = K ∪ Q := by
      by_contra hneq
      obtain ⟨u, hu, huKQ⟩ : ∃ u ∈ E, u ∉ K ∪ Q := by
        by_contra hcon; push Not at hcon
        exact hneq (Subset.antisymm hcon hKQE)
      have huK : u ∉ K := fun h => huKQ (mem_union_left _ h)
      have huQ : u ∉ Q := fun h => huKQ (mem_union_right _ h)
      have huv₀ : v₀ ≠ u := fun h => huK (h ▸ hv₀K)
      have huv : v ≠ u := fun h => huQ (h ▸ self v hv)
      have hS := triple_sub hv₀ hv hu
      have hS3 : ({v₀, v, u} : Finset V).card = 3 := by simp [*]
      have h6 := h1 {v₀, v, u} hS (by omega) (by omega)
      have hsub : insert u (K ∪ Q) ⊆ cl c E {v₀, v, u} :=
        insert_subset (subset_cl hS (by simp)) (union_subset
          (mono1 (subset_cl hS (by simp)) cl_closed) (mono1 (subset_cl hS (by simp)) cl_closed))
      have hcard : (insert u (K ∪ Q)).card = 5 := by rw [card_insert_of_notMem huKQ, hKQ]
      have heq : insert u (K ∪ Q) = cl c E {v₀, v, u} := eq_of_subset_of_card_le hsub (by omega)
      have huC : cl c E {u} ⊆ insert u (K ∪ Q) := by
        rw [heq]; exact mono1 (subset_cl hS (by simp)) cl_closed
      obtain ⟨z, hz, hzu⟩ : ∃ z ∈ cl c E {u}, z ≠ u := by
        by_contra hcon; push Not at hcon
        have := card_le_card (show cl c E {u} ⊆ {u} from fun z hz => by simpa using hcon z hz)
        have := two u hu
        simp at *; omega
      rcases mem_union.mp ((mem_insert.mp (huC hz)).resolve_left hzu) with hz' | hz'
      · have h7 := hmeet u z hz' hz
        have h8 := pairS v hv u hu huv
        rw [← hQ] at h8
        have h9 : insert u (K ∪ Q) ⊆ Q ∪ cl c E {u} := insert_subset
          (mem_union_right _ (self u hu)) (union_subset (h7.trans subset_union_right)
            subset_union_left)
        have := card_le_card h9; omega
      · have h7 : Q ⊆ cl c E {u} := by rw [← hQeq z hz']; exact mono1 hz cl_closed
        have h8 := pairS v₀ hv₀ u hu huv₀
        rw [← hK] at h8
        have h9 : insert u (K ∪ Q) ⊆ K ∪ cl c E {u} := insert_subset
          (mem_union_right _ (self u hu)) (union_subset subset_union_left
            (h7.trans subset_union_right))
        have := card_le_card h9; omega
    obtain ⟨a, b, hab, hQab⟩ := card_eq_two.mp hQ2
    refine ⟨by rw [hEeq]; exact hKQ, x, y, a, b, hxy, hab, hKxy ▸ hrK, ?_, by
      rw [← hKxy, ← hQab]; exact hEeq⟩
    rw [← hQab]; exact cl_closed.rich hc hE

end

end HouWangSharedNeighbors
