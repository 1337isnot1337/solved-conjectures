import Conjectures.KaulReinigerGraphPacking.LeafClass

/-!
# Kaul–Reiniger, Question 7: forests one step beyond the leaf bound

For a forest `H`, `b = Δ(G)` and `ℓ*(H) = ∑ (d(z) - 2)₊`:

* `leaf_bound_classification`: if `3 b + ℓ*(H) = n + 1`, with `n` odd or `b ≥ 2`, then `G` and
  `H` do not pack if and only if `G` is a disjoint union of at least two triangles and `H` is one
  of the two forests of `TriangleForest`.
* `packs_of_leaf_bound`: they pack if `b ≥ 2` and `3 b + ℓ*(H) ≤ n`.
* `exists_leaf_bound_sharp`: the exceptions occur for every `n = 3 k` with `k ≥ 2`.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable {G : SimpleGraph β} {H : SimpleGraph α} {u v : α} {f : α ≃ β}

/-- A reversible state whose two sides coincide: the positions of `sideD` together with that of
`v` form a clique component, and there is a packing unless `H` is exceptional. -/
lemma reversible_equal (s : Setting G H u v) (F : Facts G H f u v)
    (hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t)
    (heq : sideS G f u v = (sideD G f v).erase u) :
    G.maxDegree = 2 ∧ IsCliqueUnion G 2 ∧ 6 ≤ Fintype.card α ∧ TriangleForest H := by
  have hGb : ∀ p, G.degree p ≤ G.maxDegree := G.degree_le_maxDegree
  set D := sideD G f v with hD
  set S := sideS G f u v with hS
  have huD : u ∈ D := F.sole.u_D
  have hvD : v ∉ D := F.sole.v_D
  have huS : u ∉ S := F.sole.u_S
  have hvS : v ∉ S := v_S
  have SD : ∀ x ∈ S, x ∈ D ∧ x ≠ u := fun x hx => by
    rw [heq] at hx
    exact ⟨mem_of_mem_erase hx, ne_of_mem_erase hx⟩
  have DS : D = insert u S := by rw [heq, insert_erase huD]
  have hSc : S.card + 1 = G.maxDegree := F.Sc
  have hA : Half H G.maxDegree u v S S := by
    have h := F.half s hrev
    rwa [← hD, ← heq, ← hS] at h
  have indep : ∀ a ∈ S, ∀ a' ∈ S, ¬ H.Adj a a' := fun a ha a' ha' h =>
    hA.waste_two ha ha' h ha ha'
  have hPS : ∀ a ∈ sideS G f u v, ∀ p ∈ sideD G f v, p ≠ u → ¬ H.Adj a p := by
    intro a ha p hp hpu
    rw [← hS] at ha
    rw [← hD] at hp
    exact indep a ha p (heq.symm ▸ mem_erase.mpr ⟨hpu, hp⟩)
  have ex : ∀ y ∈ D, Facts G H ((Equiv.swap u y).trans f) u v ∧
      sideD G ((Equiv.swap u y).trans f) v = D ∧
      ∀ w, w ∈ sideS G ((Equiv.swap u y).trans f) u v ↔
        w ≠ v ∧ G.Adj (f y) (f (Equiv.swap u y w)) := fun y hy => F.exchange s hPS hy
  -- membership of `y'` in the side of the exchanged state at `y`
  have self : ∀ y ∈ S, y ∈ sideS G ((Equiv.swap u y).trans f) u v := by
    intro y hy
    rw [(ex y (SD y hy).1).2.2, Equiv.swap_apply_right]
    refine ⟨fun e => hvS (e ▸ hy), (mem_covT.mp ?_).symm⟩
    exact mem_of_mem_erase (hS ▸ hy)
  -- a reversible exchanged state has the same side
  have rev_eq : ∀ y ∈ D, (∀ t ∈ sideS G ((Equiv.swap u y).trans f) u v, ¬ H.Adj v t) →
      sideS G ((Equiv.swap u y).trans f) u v = S := by
    intro y hy hr
    obtain ⟨F', hD', _⟩ := ex y hy
    have h := F'.half s hr
    rw [hD', ← heq] at h
    refine (eq_of_subset_of_card_le (fun a ha => ?_) ?_).symm
    · by_contra hn
      obtain ⟨p, hp, hpa⟩ := (F'.swapped s hr).cover a (fun e => hvS (e ▸ ha)) (hA.indep a ha) hn
      rw [hD', ← heq] at hp
      exact indep p hp a ha hpa
    · have := h.card
      omega
  have all_rev : ∀ y ∈ D, ∀ t ∈ sideS G ((Equiv.swap u y).trans f) u v, ¬ H.Adj v t := by
    intro y hy
    by_contra hn
    push Not at hn
    obtain ⟨t, ht, hvt⟩ := hn
    obtain ⟨F', hD', hS'⟩ := ex y hy
    have yu : y ≠ u := by
      intro e
      subst e
      rw [show (Equiv.swap y y).trans f = f by simp, ← hS] at ht
      exact hrev t ht hvt
    have yS : y ∈ S := heq.symm ▸ mem_erase.mpr ⟨yu, hy⟩
    have sub : S ⊆ sideS G ((Equiv.swap u y).trans f) u v := by
      intro y' hy'
      obtain ⟨y'D, y'u⟩ := SD y' hy'
      by_cases hr : ∀ t ∈ sideS G ((Equiv.swap u y').trans f) u v, ¬ H.Adj v t
      · by_cases e : y' = y
        · exact e ▸ self y yS
        have h1 : y ∈ sideS G ((Equiv.swap u y').trans f) u v := by
          rw [rev_eq y' y'D hr]; exact yS
        rw [(ex y' y'D).2.2, Equiv.swap_apply_of_ne_of_ne yu (Ne.symm e)] at h1
        rw [hS', Equiv.swap_apply_of_ne_of_ne y'u e]
        exact ⟨fun h => hvS (h ▸ hy'), h1.2.symm⟩
      · push Not at hr
        obtain ⟨t', ht', hvt'⟩ := hr
        obtain ⟨F'', hD'', _⟩ := ex y' y'D
        have e := F'.fixed_unique F'' s ht hvt ht' hvt' (hD''.trans hD'.symm)
        exact e ▸ self y' hy'
    have e : S = sideS G ((Equiv.swap u y).trans f) u v :=
      eq_of_subset_of_card_le sub (by have := F'.Sc; omega)
    rw [← e] at ht
    exact hrev t ht hvt
  have adjS : ∀ y ∈ D, ∀ w, w = v ∨ w ∈ S → G.Adj (f y) (f (Equiv.swap u y w)) := by
    intro y hy w hw
    rcases hw with e | hw
    · have h := (ex y hy).1.sole.conf
      have huv : u ≠ v := s.adj.ne
      have vy : v ≠ y := fun e => hvD (e ▸ hy)
      rw [e, Equiv.swap_apply_of_ne_of_ne huv.symm vy]
      rwa [Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne huv.symm vy] at h
    · rw [← rev_eq y hy (all_rev y hy)] at hw
      exact (((ex y hy).2.2 w).mp hw).2
  have adjSS : ∀ y ∈ S, ∀ y' ∈ S, y ≠ y' → G.Adj (f y) (f y') := by
    intro y hy y' hy' hne
    have := adjS y (SD y hy).1 y' (Or.inr hy')
    rwa [Equiv.swap_apply_of_ne_of_ne (SD y' hy').2 hne.symm] at this
  have adju : ∀ y ∈ S, G.Adj (f u) (f y) := fun y hy =>
    mem_covT.mp (mem_of_mem_erase (hS ▸ hy))
  have adjv : ∀ y ∈ D, G.Adj (f v) (f y) := fun y hy => mem_covT.mp hy
  have clique : ∀ x ∈ insert v D, ∀ y ∈ insert v D, x ≠ y → G.Adj (f x) (f y) := by
    intro x hx y hy hne
    rcases mem_insert.mp hx with ex' | hx <;> rcases mem_insert.mp hy with ey | hy
    · exact absurd (ex'.trans ey.symm) hne
    · exact ex' ▸ adjv y hy
    · exact ey ▸ (adjv x hx).symm
    rw [DS, mem_insert] at hx hy
    rcases hx with ex' | hx <;> rcases hy with ey | hy
    · exact absurd (ex'.trans ey.symm) hne
    · exact ex' ▸ adju y hy
    · exact ey ▸ (adju x hx).symm
    · exact adjSS x hx y hy hne
  -- the clique component and the packing around it
  set U := (insert v D).image f with hU
  set T := insert v S with hT
  have hUc : U.card = G.maxDegree + 1 := by
    rw [hU, card_image_of_injective _ f.injective, card_insert_of_notMem hvD, F.Dc]
  have hTc : T.card = G.maxDegree := by rw [hT, card_insert_of_notMem hvS]; exact hSc
  have uv : u ≠ v := s.adj.ne
  have uT : u ∉ T := fun h => (mem_insert.mp h).elim uv huS
  have Tind : ∀ t ∈ T, ∀ t' ∈ T, ¬ H.Adj t t' := by
    intro t ht t' ht' h
    rcases mem_insert.mp ht with e | ht <;> rcases mem_insert.mp ht' with e' | ht'
    · exact H.irrefl (e ▸ e' ▸ h)
    · exact hA.indep t' ht' (e ▸ h)
    · exact hA.indep t ht (e' ▸ h.symm)
    · exact indep t ht t' ht' h
  have cover : ∀ x ∉ T, ∃ t ∈ T, H.Adj t x := by
    intro x hx
    rw [hT, mem_insert, not_or] at hx
    by_cases hvx : H.Adj v x
    · exact ⟨v, mem_insert_self _ _, hvx⟩
    obtain ⟨a, ha, h⟩ := hA.cover x hx.1 hvx hx.2
    exact ⟨a, mem_insert_of_mem ha, h⟩
  have hcW := F.sole.card_W
  rw [← hD, F.Dc] at hcW
  have hWS := (F.sole.counts s).2.2.2
  rw [← hD, ← hS] at hWS
  have hbasic := F.basic
  rw [← hS] at hbasic
  have hTcc := card_add_card_compl T
  have hsumT : ∑ t ∈ T, H.degree t = H.degree v + ∑ t ∈ S, H.degree t := by
    rw [hT, sum_insert hvS]
  have hv2 := s.parent
  set μ := ∑ t ∈ T, H.degree t - Tᶜ.card with hμ
  have hμ' : ∑ t ∈ T, H.degree t = Tᶜ.card + μ := by omega
  have hbud : μ + ∑ t ∈ T, (2 - H.degree t) + ∑ z ∈ Tᶜ, (H.degree z - 2) ≤ 1 := by
    have h1 : ∑ t ∈ T, (2 - H.degree t) = ∑ t ∈ S, (2 - H.degree t) := by
      rw [hT, sum_insert hvS, show 2 - H.degree v = 0 by omega, zero_add]
    rw [← hT] at hbasic
    omega
  have gU : ∀ x, f x ∈ U ↔ x ∈ insert u T := by
    intro x
    rw [hU, f.injective.mem_finset_image, DS, hT, Finset.insert_comm]
  obtain ⟨h1, h2, h3, h4⟩ := clique_case s.card s.forest hGb s.two U hUc (fun p hp q hq hpq => by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hq
      exact clique x hx y hy fun e => hpq (congrArg f e)) T hTc (mem_insert_self _ _) Tind cover
    hμ' hbud s.adj s.leaf s.parent f gU (fun x y hx hy h hG => by
      have := F.sole.uniq x y h hG
      rw [Sym2.eq_iff] at this
      rcases this with ⟨e, _⟩ | ⟨e, _⟩
      · exact hx (e ▸ mem_insert_self _ _)
      · exact hx (e ▸ mem_insert_of_mem (mem_insert_self _ _))) s.no
  exact ⟨h1, h2, h3, h4⟩

/-! ## The minimal forest -/

/-- An edge-minimal obstruction at or below the leaf bound is exceptional. -/
lemma leaf_core (hcard : Fintype.card α = Fintype.card β) (hf : IsDegenerate H 1)
    (hb2 : 2 ≤ G.maxDegree) (hbound : 3 * G.maxDegree + leafExcess H ≤ Fintype.card α + 1)
    (hno : ¬ Packs G H) (hmin : ∀ u v, H.Adj u v → Packs G (H.deleteEdges {s(u, v)})) :
    G.maxDegree = 2 ∧ IsCliqueUnion G 2 ∧ 6 ≤ Fintype.card α ∧ TriangleForest H := by
  set b := G.maxDegree with hb
  -- `H` is not a matching
  obtain ⟨v, hv⟩ : ∃ v, 2 ≤ H.degree v := by
    by_contra hc
    push Not at hc
    have h1 : topSum H b ≤ b := topSum_le H fun s hs =>
      (sum_le_sum fun x _ => Nat.lt_succ_iff.mp (hc x)).trans
        (by rw [sum_const, smul_eq_mul, mul_one]; exact hs)
    have h2 := topSum_one_le_maxDegree G
    rw [← hb] at h2
    exact hno (packs_of_topSum_lt G H hcard 1 hf (by rw [← hb]; omega))
  -- a leaf whose neighbour has degree at least two
  obtain ⟨u, v, huv, hu1, hv2⟩ : ∃ u v, H.Adj u v ∧ H.degree u = 1 ∧ 2 ≤ H.degree v := by
    by_contra h
    push Not at h
    refine hf.no_core (univ.filter (fun y => 2 ≤ H.degree y))
      ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩ fun y hy => ?_
    have hy2 := (mem_filter.mp hy).2
    have nb : ∀ z, H.Adj y z → z ∈ univ.filter (fun y => 2 ≤ H.degree y) := by
      intro z hyz
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      have h1 := (H.degree_pos_iff_exists_adj z).mpr ⟨y, hyz.symm⟩
      by_contra h2
      have := h z y hyz.symm (by omega)
      omega
    rw [← card_neighborFinset_eq_degree] at hy2
    obtain ⟨a, ha, a', ha', haa⟩ := one_lt_card.mp hy2
    rw [mem_neighborFinset] at ha ha'
    exact ⟨a, nb a ha, a', nb a' ha', ha, ha', haa⟩
  obtain ⟨f, hsole⟩ := exists_sole hno huv (hmin u v huv)
  have s : Setting G H u v := ⟨hcard, hf, hb ▸ hb2, hb ▸ hbound, huv, hu1, hv2, hno⟩
  by_cases hcase : ∃ g : α ≃ β, Facts G H g u v ∧ ∀ t ∈ sideS G g u v, ¬ H.Adj v t
  · obtain ⟨g, F, hrev⟩ := hcase
    by_cases heq : sideS G g u v = (sideD G g v).erase u
    · exact reversible_equal s F hrev heq
    · exact (reversible_distinct s F hrev heq).elim
  · push Not at hcase
    exact (no_reversible s (hsole.facts s) hcase).elim

/-! ## Restoring the edges -/

/-- The leaf excess is monotone. -/
lemma leafExcess_mono {H' : SimpleGraph α} (h : H' ≤ H) : leafExcess H' ≤ leafExcess H :=
  sum_le_sum fun z _ => Nat.sub_le_sub_right (degree_mono h z) 2

/-- The centre of an exceptional forest accounts for all of its leaf excess. -/
lemma le_leafExcess_of_star {c x y : α} (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y)
    (hc : ∀ z, z ≠ c → z ≠ x → z ≠ y → H.Adj c z) :
    Fintype.card α ≤ H.degree c + 3 ∧ Fintype.card α ≤ leafExcess H + 5 := by
  have h1 : univ \ {c, x, y} ⊆ H.neighborFinset c := fun z hz => by
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz
    exact (mem_neighborFinset _ _ _).mpr (hc z hz.1 hz.2.1 hz.2.2)
  have h2 := card_sdiff_add_card_eq_card (subset_univ {c, x, y})
  rw [card_insert_of_notMem (by simp [hcx, hcy]), card_pair hxy, card_univ] at h2
  have h3 := card_le_card h1
  rw [card_neighborFinset_eq_degree] at h3
  have h4 : H.degree c - 2 ≤ leafExcess H :=
    single_le_sum (f := fun z => H.degree z - 2) (fun _ _ => Nat.zero_le _) (mem_univ c)
  omega

/-- A forest containing the joined tree is that tree. -/
lemma joined_of_forest (hf : IsDegenerate H 1) (h6 : 6 ≤ Fintype.card α) {c x y w : α}
    (hcx : c ≠ x) (hcy : c ≠ y) (hxy : x ≠ y) (hwc : w ≠ c) (hwx : w ≠ x) (hwy : w ≠ y)
    (hc : ∀ z, z ≠ c → z ≠ x → z ≠ y → H.Adj c z) (exy : H.Adj x y) (ewx : H.Adj w x) :
    StarEdgeJoined H c x y w := by
  set n := Fintype.card α with hn
  set low : α → ℕ := fun z => 1 + (if z = x then 1 else 0) + (if z = w then 1 else 0)
    + (if z = c then n - 4 else 0) with hlow
  have two : ∀ z p q, H.Adj z p → H.Adj z q → p ≠ q → 2 ≤ H.degree z := by
    intro z p q hp hq hpq
    rw [← card_neighborFinset_eq_degree]
    exact one_lt_card.mpr ⟨p, (mem_neighborFinset _ _ _).mpr hp, q,
      (mem_neighborFinset _ _ _).mpr hq, hpq⟩
  have hdc := (le_leafExcess_of_star hcx hcy hxy hc).1
  rw [← hn] at hdc
  have le : ∀ z, low z ≤ H.degree z := by
    intro z
    by_cases zc : z = c
    · subst zc
      simp only [hlow, ite_eq_right hcx, ite_eq_right hwc.symm, ite_true]
      omega
    by_cases zx : z = x
    · subst zx
      simp only [hlow, ite_true, ite_eq_right hwx.symm, ite_eq_right zc]
      exact two z y w exy ewx.symm hwy.symm
    by_cases zw : z = w
    · subst zw
      simp only [hlow, ite_true, ite_eq_right zx, ite_eq_right zc]
      exact two z c x (hc z hwc hwx hwy).symm ewx hcx
    simp only [hlow, ite_eq_right zc, ite_eq_right zx, ite_eq_right zw, add_zero]
    refine (H.degree_pos_iff_exists_adj z).mpr ?_
    by_cases zy : z = y
    · exact ⟨x, zy ▸ exy.symm⟩
    · exact ⟨c, (hc z zc zx zy).symm⟩
  have hsum : ∑ z, low z = n + 1 + 1 + (n - 4) := by
    simp only [hlow, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
    rw [sum_const, card_univ, smul_eq_mul, mul_one, ← hn]
  have hforest : ∑ z, H.degree z + 2 ≤ 2 * n := by
    have h1 := hf.forest_sum_le univ ⟨c, mem_univ _⟩
    have h2 : ∑ x, (univ.filter (H.Adj x)).card = ∑ x, H.degree x :=
      sum_congr rfl fun x _ => by
        rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    rwa [h2, card_univ, ← hn] at h1
  have eq : ∀ z, H.degree z = low z := by
    intro z
    by_contra h
    have h1 : ∑ z, low z < ∑ z, H.degree z :=
      sum_lt_sum (fun z _ => le z) ⟨z, mem_univ _, lt_of_le_of_ne (le z) (Ne.symm h)⟩
    omega
  -- the neighbourhoods
  have only1 : ∀ z p q, H.degree z = 1 → H.Adj z p → H.Adj z q → q = p := by
    intro z p q h hp hq
    rw [← card_neighborFinset_eq_degree] at h
    exact card_le_one.mp h.le q ((mem_neighborFinset _ _ _).mpr hq) p
      ((mem_neighborFinset _ _ _).mpr hp)
  have star : ∀ z b, z ≠ c → z ≠ x → z ≠ y → z ≠ w → H.Adj z b → b = c := by
    intro z b zc zx zy zw h
    refine only1 z c b ?_ (hc z zc zx zy).symm h
    rw [eq z]
    simp only [hlow, ite_eq_right zc, ite_eq_right zx, ite_eq_right zw, add_zero]
  have atw : ∀ b, H.Adj w b → b = c ∨ b = x := fun b h =>
    eq_or_eq_of_degree_le_two (by
      rw [eq w]
      simp only [hlow, ite_eq_right hwx, ite_eq_right hwc, ite_true, add_zero, le_refl])
      (hc w hwc hwx hwy).symm ewx hcx h
  have atx : ∀ b, H.Adj x b → b = y ∨ b = w := fun b h =>
    eq_or_eq_of_degree_le_two (by
      rw [eq x]
      simp only [hlow, ite_eq_right hwx.symm, ite_eq_right hcx.symm, ite_true, add_zero, le_refl])
      exy ewx.symm hwy.symm h
  have aty : ∀ b, H.Adj y b → b = x := fun b h => by
    refine only1 y x b ?_ exy.symm h
    rw [eq y]
    simp only [hlow, ite_eq_right hcy.symm, ite_eq_right hxy.symm, ite_eq_right hwy.symm, add_zero]
  have atc : ∀ b, H.Adj c b → b ≠ x ∧ b ≠ y := by
    refine fun b h => ⟨fun e => ?_, fun e => ?_⟩
    · rcases atx c (e ▸ h.symm) with h' | h'
      exacts [hcy h', hwc h'.symm]
    · exact hcx (aty c (e ▸ h.symm))
  intro a b
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    have key : ∀ a b, H.Adj a b → a = c ∨ a = x → s(a, b) = s(x, y) ∨ s(a, b) = s(w, x) ∨
        ∃ z, z ≠ c ∧ z ≠ x ∧ z ≠ y ∧ s(a, b) = s(c, z) := by
      rintro a b h (e | e) <;> subst e
      · exact Or.inr (Or.inr ⟨b, h.ne', (atc b h).1, (atc b h).2, rfl⟩)
      · rcases atx b h with e | e <;> subst e
        exacts [Or.inl rfl, Or.inr (Or.inl Sym2.eq_swap)]
    by_cases ha : a = c ∨ a = x
    · exact key a b h ha
    by_cases hb : b = c ∨ b = x
    · rw [Sym2.eq_swap]
      exact key b a h.symm hb
    rw [not_or] at ha hb
    exfalso
    have notw : a ≠ w := fun e => (atw b (e ▸ h)).elim hb.1 hb.2
    by_cases ay : a = y
    · exact hb.2 (aty b (ay ▸ h))
    exact hb.1 (star a b ha.1 ha.2 ay notw h)
  · rintro ⟨_, h | h | ⟨z, z1, z2, z3, h⟩⟩ <;> rw [Sym2.eq_iff] at h <;>
      rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
    exacts [exy, exy.symm, ewx, ewx.symm, hc z z1 z2 z3, (hc z z1 z2 z3).symm]

/-- A forest at or below the bound containing an exceptional forest is itself exceptional. -/
lemma triangleForest_of_le {H' : SimpleGraph α} (hf : IsDegenerate H 1) (hle : H' ≤ H)
    (h6 : 6 ≤ Fintype.card α) (hbound : leafExcess H + 5 ≤ Fintype.card α)
    (h : TriangleForest H') : TriangleForest H := by
  obtain ⟨c, x, y, hcx, hcy, hxy, h⟩ := h
  have base : (∀ a b, a ≠ b → (s(a, b) = s(x, y) ∨
      ∃ z, z ≠ c ∧ z ≠ x ∧ z ≠ y ∧ s(a, b) = s(c, z)) → H'.Adj a b) := by
    intro a b hab h'
    rcases h with h | ⟨w, _, _, _, h⟩
    · exact (h a b).mpr ⟨hab, h'⟩
    · exact (h a b).mpr ⟨hab, h'.imp id Or.inr⟩
  have hc : ∀ z, z ≠ c → z ≠ x → z ≠ y → H.Adj c z := fun z z1 z2 z3 =>
    hle (base c z z1.symm (Or.inr ⟨z, z1, z2, z3, rfl⟩))
  have exy : H.Adj x y := hle (base x y hxy (Or.inl rfl))
  rcases h with h | ⟨w, hwc, hwx, hwy, h⟩
  swap
  · refine ⟨c, x, y, hcx, hcy, hxy, ?_⟩
    exact Or.inr ⟨w, hwc, hwx, hwy, joined_of_forest hf h6 hcx hcy hxy hwc hwx hwy hc exy
      (hle ((h w x).mpr ⟨hwx, Or.inr (Or.inl rfl)⟩))⟩
  by_cases heq : ∀ a b, H.Adj a b → H'.Adj a b
  · have : H = H' := le_antisymm heq hle
    exact ⟨c, x, y, hcx, hcy, hxy, Or.inl (this ▸ h)⟩
  push Not at heq
  obtain ⟨a, b, hab, hn⟩ := heq
  -- the new edge joins an end of the single edge to a leaf of the star
  have cdeg : ∀ e, e = x ∨ e = y → ¬ H.Adj e c := by
    intro e he hec
    have h1 : insert e (univ \ {c, x, y}) ⊆ H.neighborFinset c := by
      intro z hz
      rw [mem_neighborFinset]
      rcases mem_insert.mp hz with rfl | hz
      · exact hec.symm
      simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hz
      exact hc z hz.1 hz.2.1 hz.2.2
    have h2 := card_sdiff_add_card_eq_card (subset_univ {c, x, y})
    rw [card_insert_of_notMem (by simp [hcx, hcy]), card_pair hxy, card_univ] at h2
    have h3 := card_le_card h1
    rw [card_insert_of_notMem (by
      rcases he with rfl | rfl <;> simp), card_neighborFinset_eq_degree] at h3
    have h4 : H.degree c - 2 ≤ leafExcess H :=
      single_le_sum (f := fun z => H.degree z - 2) (fun _ _ => Nat.zero_le _) (mem_univ c)
    omega
  have fin : ∀ e w, e = x ∨ e = y → H.Adj e w → w ≠ x → w ≠ y → TriangleForest H := by
    intro e w he hew wx wy
    have wc : w ≠ c := fun h' => cdeg e he (h' ▸ hew)
    rcases he with e' | e' <;> rw [e'] at hew
    · exact ⟨c, x, y, hcx, hcy, hxy, Or.inr ⟨w, wc, wx, wy,
        joined_of_forest hf h6 hcx hcy hxy wc wx wy hc exy hew.symm⟩⟩
    · exact ⟨c, y, x, hcy, hcx, hxy.symm, Or.inr ⟨w, wc, wy, wx,
        joined_of_forest hf h6 hcy hcx hxy.symm wc wy wx
          (fun z z1 z2 z3 => hc z z1 z3 z2) exy.symm hew.symm⟩⟩
  have noxy : ¬ ((a = x ∨ a = y) ∧ (b = x ∨ b = y)) := by
    rintro ⟨ha, hb⟩
    have e : s(a, b) = s(x, y) := by
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd hab H.irrefl, rfl, Sym2.eq_swap, absurd hab H.irrefl]
    exact hn (base a b hab.ne (Or.inl e))
  by_cases ha : a = x ∨ a = y
  · have hb : ¬ (b = x ∨ b = y) := fun hb => noxy ⟨ha, hb⟩
    rw [not_or] at hb
    exact fin a b ha hab hb.1 hb.2
  by_cases hb : b = x ∨ b = y
  · rw [not_or] at ha
    exact fin b a hb hab.symm ha.1 ha.2
  -- otherwise the edge closes a triangle at the centre
  rw [not_or] at ha hb
  exfalso
  by_cases ac : a = c
  · have bc : b ≠ c := fun e => hab.ne (ac.trans e.symm)
    exact hn (base a b hab.ne (Or.inr ⟨b, bc, hb.1, hb.2, by rw [ac]⟩))
  by_cases bc : b = c
  · exact hn (base a b hab.ne (Or.inr ⟨a, ac, ha.1, ha.2, by rw [bc, Sym2.eq_swap]⟩))
  exact hf.not_triangle (hc a ac ha.1 ha.2) hab (hc b bc hb.1 hb.2)

/-! ## The classification -/

/-- **Packing below the leaf bound.** If `Δ(G) ≥ 2` and `3 Δ(G) + ℓ*(H) ≤ n` for a forest `H`,
then `G` and `H` pack. -/
theorem packs_of_leaf_bound (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hH : H.IsAcyclic) (hb : 2 ≤ G.maxDegree)
    (h : 3 * G.maxDegree + leafExcess H ≤ Fintype.card α) : Packs G H := by
  by_contra hno
  obtain ⟨H', hle, hno', hmin⟩ := exists_minimal hno
  have hm := leafExcess_mono hle
  obtain ⟨h2, _, _, c, x, y, hcx, hcy, hxy, hex⟩ := leaf_core hcard
    ((isDegenerate_one_of_isAcyclic hH).anti hle) hb (by omega) hno' hmin
  have hc : ∀ z, z ≠ c → z ≠ x → z ≠ y → H'.Adj c z := fun z z1 z2 z3 => by
    rcases hex with h | ⟨w, _, _, _, h⟩
    · exact (h c z).mpr ⟨z1.symm, Or.inr ⟨z, z1, z2, z3, rfl⟩⟩
    · exact (h c z).mpr ⟨z1.symm, Or.inr (Or.inr ⟨z, z1, z2, z3, rfl⟩)⟩
  have := (le_leafExcess_of_star hcx hcy hxy hc).2
  omega

/-- A forest has leaf excess at most `n - 2` minus the number of vertices of degree at least two,
unless it has no edges. -/
lemma leafExcess_add_le (hf : IsDegenerate H 1) :
    leafExcess H = 0 ∨
      leafExcess H + (univ.filter (fun x => 2 ≤ H.degree x)).card + 2 ≤ Fintype.card α := by
  set N := univ.filter (fun x => 1 ≤ H.degree x) with hN
  have zero : ∀ x ∉ N, H.degree x = 0 := fun x hx => by
    simp only [hN, mem_filter, mem_univ, true_and] at hx
    omega
  rcases N.eq_empty_or_nonempty with h | h
  · refine Or.inl (sum_eq_zero fun x _ => ?_)
    have := zero x (by rw [h]; exact notMem_empty _)
    omega
  refine Or.inr ?_
  have h1 := hf.forest_sum_le N h
  have h2 : ∑ x ∈ N, (N.filter (H.Adj x)).card = ∑ x ∈ N, H.degree x := by
    refine sum_congr rfl fun x _ => ?_
    rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    refine congrArg card (Finset.ext fun y => ?_)
    simp only [hN, mem_filter, mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨(H.degree_pos_iff_exists_adj y).mpr ⟨x, h.symm⟩, h⟩⟩
  have h3 : leafExcess H = ∑ x ∈ N, (H.degree x - 2) := by
    refine (sum_subset (subset_univ N) fun x _ hx => ?_).symm
    have := zero x hx
    omega
  have h4 : univ.filter (fun x => 2 ≤ H.degree x) = N.filter (fun x => 2 ≤ H.degree x) := by
    ext x
    simp only [hN, mem_filter, mem_univ, true_and]
    omega
  have h5 : ∑ x ∈ N, (H.degree x - 2) + (N.filter (fun x => 2 ≤ H.degree x)).card + N.card
      ≤ ∑ x ∈ N, H.degree x := by
    rw [card_filter, card_eq_sum_ones N, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun x hx => ?_
    have := (mem_filter.mp (hN ▸ hx)).2
    split_ifs <;> omega
  have h6 := card_le_univ N
  rw [h4, h3]
  omega

/-- The exceptional forests do not pack with a union of triangles. -/
lemma TriangleForest.not_packs
    (hG : IsCliqueUnion G 2) (h : TriangleForest H) : ¬ Packs G H := by
  rintro ⟨f, hf⟩
  obtain ⟨c, x, y, hcx, hcy, hxy, h⟩ := h
  have hc : ∀ z, z ≠ c → z ≠ x → z ≠ y → H.Adj c z := fun z z1 z2 z3 => by
    rcases h with h | ⟨w, _, _, _, h⟩
    · exact (h c z).mpr ⟨z1.symm, Or.inr ⟨z, z1, z2, z3, rfl⟩⟩
    · exact (h c z).mpr ⟨z1.symm, Or.inr (Or.inr ⟨z, z1, z2, z3, rfl⟩)⟩
  have exy : H.Adj x y := by
    rcases h with h | ⟨w, _, _, _, h⟩
    · exact (h x y).mpr ⟨hxy, Or.inl rfl⟩
    · exact (h x y).mpr ⟨hxy, Or.inl rfl⟩
  obtain ⟨q, r, hqr, hN⟩ := card_eq_two.mp
    (show (G.neighborFinset (f c)).card = 2 by rw [card_neighborFinset_eq_degree, hG.1])
  have hq : G.Adj (f c) q := (mem_neighborFinset _ _ _).mp (hN ▸ mem_insert_self _ _)
  have hr : G.Adj (f c) r := (mem_neighborFinset _ _ _).mp
    (hN ▸ mem_insert_of_mem (mem_singleton_self _))
  have gqr : G.Adj q r := hG.2 q (f c) r hq.symm hr hqr
  have pre : ∀ p, G.Adj (f c) p → f.symm p = x ∨ f.symm p = y := by
    intro p hp
    by_contra hn
    rw [not_or] at hn
    have ne : f.symm p ≠ c := fun e => by
      rw [← e, f.apply_symm_apply] at hp
      exact G.irrefl hp
    refine hf c _ (hc _ ne hn.1 hn.2) ?_
    rwa [f.apply_symm_apply]
  have ne : f.symm q ≠ f.symm r := fun e => hqr (f.symm.injective e)
  have adj : H.Adj (f.symm q) (f.symm r) := by
    rcases pre q hq with e | e <;> rcases pre r hr with e' | e' <;> rw [e, e'] at ne ⊢
    exacts [absurd rfl ne, exy, exy.symm, absurd rfl ne]
  refine hf _ _ adj ?_
  rwa [f.apply_symm_apply, f.apply_symm_apply]

/-- Both exceptional forests have leaf excess `n - 5`, so with `Δ(G) = 2` they satisfy
`3 Δ(G) + ℓ*(H) = n + 1`. -/
lemma TriangleForest.leafExcess_add_five (h6 : 6 ≤ Fintype.card α) (h : TriangleForest H) :
    leafExcess H + 5 = Fintype.card α := by
  obtain ⟨c, x, y, hcx, hcy, hxy, h⟩ := h
  have facts : (∀ z, z ≠ c → z ≠ x → z ≠ y → H.Adj c z) ∧ (∀ z, H.Adj c z → z ≠ x ∧ z ≠ y) ∧
      ∀ z, z ≠ c → H.degree z ≤ 2 := by
    have small : ∀ (z p q : α), (∀ b, H.Adj z b → b = p ∨ b = q) → H.degree z ≤ 2 := by
      intro z p q hz
      rw [← card_neighborFinset_eq_degree]
      refine (card_le_card (t := {p, q}) fun b hb => ?_).trans card_le_two
      rw [mem_insert, mem_singleton]
      exact hz b ((mem_neighborFinset _ _ _).mp hb)
    rcases h with h | ⟨w, hwc, hwx, hwy, h⟩
    · refine ⟨fun z z1 z2 z3 => (h c z).mpr ⟨z1.symm, Or.inr ⟨z, z1, z2, z3, rfl⟩⟩,
        fun z hz => ?_, fun z zc => small z (if z = x then y else if z = y then x else c) c
          fun b hb => ?_⟩
      · obtain ⟨_, e | ⟨t, _, t2, t3, e⟩⟩ := (h c z).mp hz <;> rw [Sym2.eq_iff] at e <;> grind
      · obtain ⟨_, e | ⟨t, t1, t2, t3, e⟩⟩ := (h z b).mp hb <;> rw [Sym2.eq_iff] at e <;> grind
    · refine ⟨fun z z1 z2 z3 => (h c z).mpr ⟨z1.symm, Or.inr (Or.inr ⟨z, z1, z2, z3, rfl⟩)⟩,
        fun z hz => ?_, fun z zc => small z (if z = x then y else if z = y then x else c)
          (if z = x then w else x) fun b hb => ?_⟩
      · obtain ⟨_, e | e | ⟨t, _, t2, t3, e⟩⟩ := (h c z).mp hz <;> rw [Sym2.eq_iff] at e <;> grind
      · obtain ⟨_, e | e | ⟨t, t1, t2, t3, e⟩⟩ := (h z b).mp hb <;> rw [Sym2.eq_iff] at e <;>
          grind
  obtain ⟨hc, hc', hsmall⟩ := facts
  have low := (le_leafExcess_of_star hcx hcy hxy hc).2
  have h1 : H.neighborFinset c ⊆ univ \ {c, x, y} := fun z hz => by
    rw [mem_neighborFinset] at hz
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or]
    exact ⟨hz.ne', hc' z hz⟩
  have h2 := card_sdiff_add_card_eq_card (subset_univ {c, x, y})
  rw [card_insert_of_notMem (by simp [hcx, hcy]), card_pair hxy, card_univ] at h2
  have h3 := card_le_card h1
  rw [card_neighborFinset_eq_degree] at h3
  have h4 : leafExcess H = H.degree c - 2 :=
    sum_eq_single c (fun z _ hz => by have := hsmall z hz; omega)
      (fun h => absurd (mem_univ _) h)
  omega

/-- **Sharpness one step beyond the forest packing bound** (Kaul–Reiniger, Question 7). Let `G`
and `H` have `n` vertices, `b = Δ(G)`, let `H` be a forest with `3 b + ℓ*(H) = n + 1`, and let
`n` be odd or `b ≥ 2`. Then `G` and `H` do not pack if and only if `G` is a disjoint union of at
least two triangles and `H` is a star with `n - 3` leaves together with a single edge, possibly
with one further edge from a star leaf to an end of that edge. -/
theorem leaf_bound_classification (G : SimpleGraph β) (H : SimpleGraph α)
    (hcard : Fintype.card α = Fintype.card β) (hH : H.IsAcyclic)
    (hodd : Odd (Fintype.card α) ∨ 2 ≤ G.maxDegree)
    (h : 3 * G.maxDegree + leafExcess H = Fintype.card α + 1) :
    ¬ Packs G H ↔
      IsCliqueUnion G 2 ∧ 6 ≤ Fintype.card α ∧ TriangleForest H := by
  refine ⟨fun hno => ?_, fun h => h.2.2.not_packs h.1⟩
  have hf := isDegenerate_one_of_isAcyclic hH
  have hb : 2 ≤ G.maxDegree := by
    by_contra hb
    have key := leafExcess_add_le hf
    have none : (univ.filter (fun x => 2 ≤ H.degree x)).card = 0 → leafExcess H = 0 := by
      intro h0
      refine sum_eq_zero fun x _ => ?_
      have := filter_eq_empty_iff.mp (card_eq_zero.mp h0) (mem_univ x)
      omega
    have n2 : Fintype.card α ≠ 2 := by
      intro e
      rcases hodd with ⟨k, hk⟩ | h'
      exacts [by omega, hb h']
    omega
  obtain ⟨H', hle, hno', hmin⟩ := exists_minimal hno
  have hm := leafExcess_mono hle
  have hf' := hf.anti hle
  obtain ⟨h2, hG, h6, hex⟩ := leaf_core hcard hf' hb (by omega) hno' hmin
  refine ⟨hG, h6, triangleForest_of_le hf hle h6 ?_ hex⟩
  omega

/-! ## The exceptions occur -/

/-- For every `k ≥ 2` there is an exceptional pair on `3 k` vertices, so the bound of
`packs_of_leaf_bound` cannot be raised, also at arbitrarily large odd orders. -/
theorem exists_leaf_bound_sharp (k : ℕ) (hk : 2 ≤ k) :
    ∃ G H : SimpleGraph (Fin (3 * k)), H.IsAcyclic ∧ G.maxDegree = 2 ∧
      3 * G.maxDegree + leafExcess H = 3 * k + 1 ∧ ¬ Packs G H := by
  obtain ⟨G, hG⟩ : ∃ G : SimpleGraph (Fin (3 * k)),
      G = fromRel fun i j => i.val / 3 = j.val / 3 := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : SimpleGraph (Fin (3 * k)),
      H = fromRel fun a b => (a.val = 1 ∧ b.val = 2) ∨ (a.val = 0 ∧ 3 ≤ b.val) := ⟨_, rfl⟩
  have Gadj : ∀ i j, G.Adj i j ↔ i.val ≠ j.val ∧ i.val / 3 = j.val / 3 := by
    intro i j
    rw [hG, fromRel_adj, Ne, Fin.ext_iff]
    exact and_congr_right fun _ => ⟨fun h => h.elim id Eq.symm, Or.inl⟩
  have Hadj : ∀ a b, H.Adj a b ↔ (a.val = 1 ∧ b.val = 2) ∨ (a.val = 2 ∧ b.val = 1) ∨
      (a.val = 0 ∧ 3 ≤ b.val) ∨ (b.val = 0 ∧ 3 ≤ a.val) := by
    intro a b
    rw [hH, fromRel_adj, Ne, Fin.ext_iff]
    omega
  have clique : IsCliqueUnion G 2 := by
    refine ⟨fun i => ?_, fun p q r hpq hqr hpr => ?_⟩
    · have hi := i.isLt
      set a : Fin (3 * k) := ⟨3 * (i.val / 3), by omega⟩ with ha
      set b : Fin (3 * k) := ⟨3 * (i.val / 3) + 1, by omega⟩ with hb
      set c : Fin (3 * k) := ⟨3 * (i.val / 3) + 2, by omega⟩ with hc
      have e : G.neighborFinset i = ({a, b, c} : Finset (Fin (3 * k))).erase i := by
        ext j
        rw [mem_neighborFinset, Gadj, mem_erase, mem_insert, mem_insert, mem_singleton]
        simp only [Ne, Fin.ext_iff, ha, hb, hc]
        omega
      have mi : i ∈ ({a, b, c} : Finset (Fin (3 * k))) := by
        rw [mem_insert, mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, ha, hb,
          hc]
        dsimp only
        omega
      have c3 : ({a, b, c} : Finset (Fin (3 * k))).card = 3 := by
        rw [card_insert_of_notMem, card_pair]
        · rw [Ne, Fin.ext_iff, hb, hc]; dsimp only; omega
        · rw [mem_insert, mem_singleton, Fin.ext_iff, Fin.ext_iff, ha, hb, hc]; dsimp only; omega
      rw [← card_neighborFinset_eq_degree]
      refine (congrArg card ?_).trans (show (({a, b, c} : Finset (Fin (3 * k))).erase i).card = 2 by
        rw [card_erase_of_mem mi, c3])
      convert e
    · rw [Gadj] at hpq hqr ⊢
      exact ⟨fun h => hpr (Fin.ext h), hpq.2.trans hqr.2⟩
  have maxd : G.maxDegree = 2 := by
    have : Nonempty (Fin (3 * k)) := ⟨⟨0, by omega⟩⟩
    obtain ⟨p, hp⟩ := G.exists_maximal_degree_vertex
    rw [hp]
    convert clique.1 p
  set c : Fin (3 * k) := ⟨0, by omega⟩ with hc
  set x : Fin (3 * k) := ⟨1, by omega⟩ with hx
  set y : Fin (3 * k) := ⟨2, by omega⟩ with hy
  have vc : c.val = 0 := by rw [hc]
  have vx : x.val = 1 := by rw [hx]
  have vy : y.val = 2 := by rw [hy]
  have one : ∀ a, a ≠ c → H.degree a ≤ 1 := by
    intro a ha
    rw [← card_neighborFinset_eq_degree]
    refine card_le_one.mpr fun p hp q hq => Fin.ext ?_
    rw [mem_neighborFinset, Hadj] at hp hq
    rw [Ne, Fin.ext_iff, hc] at ha
    dsimp only at ha
    omega
  have acyc : H.IsAcyclic := by
    refine isAcyclic_of_isDegenerate_one fun W hW => ?_
    by_cases h : ∃ a ∈ W, a ≠ c
    · obtain ⟨a, ha, hac⟩ := h
      exact ⟨a, ha, (filter_adj_card_le_degree H W a).trans (one a hac)⟩
    · push Not at h
      obtain ⟨a, ha⟩ := hW
      refine ⟨a, ha, ?_⟩
      rw [filter_false_of_mem fun b hb hab => hab.ne ((h a ha).trans (h b hb).symm), card_empty]
      exact Nat.zero_le _
  have tri : TriangleForest H := by
    refine ⟨c, x, y, by simp [hc, hx], by simp [hc, hy], by simp [hx, hy], Or.inl fun a b => ?_⟩
    have ha := a.isLt
    have hb := b.isLt
    constructor
    · intro h
      refine ⟨h.ne, ?_⟩
      rw [Hadj] at h
      rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩ | ⟨e, e'⟩
      · exact Or.inl (by rw [show a = x from Fin.ext e, show b = y from Fin.ext e'])
      · exact Or.inl (by rw [show a = y from Fin.ext e, show b = x from Fin.ext e', Sym2.eq_swap])
      · refine Or.inr ⟨b, ?_, ?_, ?_, by rw [show a = c from Fin.ext e]⟩ <;>
          rw [Ne, Fin.ext_iff] <;> simp only [hc, hx, hy, Fin.val_mk] <;> omega
      · refine Or.inr ⟨a, ?_, ?_, ?_, by rw [show b = c from Fin.ext e, Sym2.eq_swap]⟩ <;>
          rw [Ne, Fin.ext_iff] <;> simp only [hc, hx, hy, Fin.val_mk] <;> omega
    · rintro ⟨_, h | ⟨z, z1, z2, z3, h⟩⟩ <;> rw [Sym2.eq_iff] at h <;> rw [Hadj] <;>
        rcases h with ⟨e, e'⟩ | ⟨e, e'⟩ <;> rw [e, e']
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
      all_goals
        rw [Ne, Fin.ext_iff] at z1 z2 z3
        rw [vc] at z1 ⊢
        rw [vx] at z2
        rw [vy] at z3
        omega
  have excess : leafExcess H = 3 * k - 5 := by
    have d0 : H.degree c = 3 * k - 3 := by
      have e : H.neighborFinset c = univ \ {c, x, y} := by
        ext j
        rw [mem_neighborFinset, Hadj, mem_sdiff, mem_insert, mem_insert, mem_singleton,
          Fin.ext_iff, Fin.ext_iff, Fin.ext_iff, hc, hx, hy]
        dsimp only
        simp only [mem_univ, true_and]
        omega
      rw [← card_neighborFinset_eq_degree, e, card_sdiff_of_subset (subset_univ _), card_univ,
        Fintype.card_fin, card_insert_of_notMem (by simp [hc, hx, hy]),
        card_pair (by simp [hx, hy])]
    rw [leafExcess, sum_eq_single c (fun a _ ha => by have := one a ha; omega)
      (fun h => absurd (mem_univ _) h), d0]
    omega
  exact ⟨G, H, acyc, maxd, by omega, tri.not_packs clique⟩

end

end KaulReinigerGraphPacking
