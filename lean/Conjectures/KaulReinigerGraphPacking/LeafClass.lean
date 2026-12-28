import Conjectures.KaulReinigerGraphPacking.Leaf

/-!
# The classification at the leaf bound

`leaf_bound_classification`: for a forest `H` with `3 Δ(G) + ℓ*(H) = n + 1`, with `n` odd or
`Δ(G) ≥ 2`, the graphs do not pack if and only if `G` is a disjoint union of at least two
triangles and `H` is one of the two forests of `TriangleForest`.
`packs_of_leaf_bound`: they pack whenever `Δ(G) ≥ 2` and `3 Δ(G) + ℓ*(H) ≤ n`.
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

/-- The positions of two label sets which are completely joined, each of order `Δ`, form a
component. -/
lemma bipartite_component {b : ℕ} (hb : ∀ p, G.degree p ≤ b) (g : α ≃ β) (D T : Finset α)
    (hDc : D.card = b) (hTc : T.card = b) (hDT : Disjoint D T)
    (hadj : ∀ y ∈ D, ∀ t ∈ T, G.Adj (g y) (g t)) :
    (D.image g).card = b ∧ (T.image g).card = b ∧ Disjoint (D.image g) (T.image g) ∧
      (∀ p ∈ D.image g, ∀ q ∈ D.image g, ¬ G.Adj p q) ∧
      (∀ p ∈ T.image g, ∀ q ∈ T.image g, ¬ G.Adj p q) ∧
      ∀ p q, G.Adj p q → (p ∈ D.image g ∪ T.image g ↔ q ∈ D.image g ∪ T.image g) := by
  have hXc : (D.image g).card = b := by rw [card_image_of_injective _ g.injective, hDc]
  have hYc : (T.image g).card = b := by rw [card_image_of_injective _ g.injective, hTc]
  have hXY : Disjoint (D.image g) (T.image g) := (disjoint_image g.injective).mpr hDT
  have nX : ∀ p ∈ D.image g, ∀ q, G.Adj p q → q ∈ T.image g := by
    intro p hp q h
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hp
    have e : T.image g = G.neighborFinset (g y) := by
      refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
      · obtain ⟨t, ht, rfl⟩ := mem_image.mp hr
        exact (mem_neighborFinset _ _ _).mpr (hadj y hy t ht)
      · rw [card_neighborFinset_eq_degree, hYc]; exact hb _
    exact e ▸ (mem_neighborFinset _ _ _).mpr h
  have nY : ∀ p ∈ T.image g, ∀ q, G.Adj p q → q ∈ D.image g := by
    intro p hp q h
    obtain ⟨t, ht, rfl⟩ := mem_image.mp hp
    have e : D.image g = G.neighborFinset (g t) := by
      refine eq_of_subset_of_card_le (fun r hr => ?_) ?_
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hr
        exact (mem_neighborFinset _ _ _).mpr (hadj y hy t ht).symm
      · rw [card_neighborFinset_eq_degree, hXc]; exact hb _
    exact e ▸ (mem_neighborFinset _ _ _).mpr h
  have key : ∀ p q, G.Adj p q → p ∈ D.image g ∪ T.image g → q ∈ D.image g ∪ T.image g := by
    intro p q h hp
    rcases mem_union.mp hp with hp | hp
    · exact mem_union_right _ (nX p hp q h)
    · exact mem_union_left _ (nY p hp q h)
  exact ⟨hXc, hYc, hXY, fun p hp q hq h => Finset.disjoint_left.mp hXY hq (nX p hp q h),
    fun p hp q hq h => Finset.disjoint_left.mp hXY (nY p hp q h) hq,
    fun p q h => ⟨key p q h, key q p h.symm⟩⟩

/-! ## No reversible state -/

/-- If no state can be reversed, there is a packing. -/
lemma no_reversible (s : Setting G H u v) (F : Facts G H f u v)
    (hcase : ∀ g : α ≃ β, Facts G H g u v → ∃ t ∈ sideS G g u v, H.Adj v t) : False := by
  have hGb : ∀ p, G.degree p ≤ G.maxDegree := G.degree_le_maxDegree
  have huv : u ≠ v := s.adj.ne
  obtain ⟨t, ht, hvt⟩ := hcase f F
  set D := sideD G f v with hD
  set S := sideS G f u v with hS
  obtain ⟨nb, dj, deg, far, cov⟩ := F.fixed s ht hvt
  rw [← hD, ← hS] at nb
  rw [← hS] at dj deg far cov
  have huD : u ∈ D := F.sole.u_D
  have hvD : v ∉ D := F.sole.v_D
  have huS : u ∉ S := F.sole.u_S
  have hvS : v ∉ S := v_S
  have hDK : ∀ x ∈ D, H.Adj v x → x = u := F.sole.D_nbr
  have hPS : ∀ a ∈ S, ∀ p ∈ D, p ≠ u → ¬ H.Adj a p := by
    intro a ha p hp _ h
    rcases nb a ha p h with e | ⟨h1, _⟩
    · exact hvD (e ▸ hp)
    · exact h1 hp
  -- after any exchange, `S` is unchanged
  have key : ∀ y ∈ D, ∀ w, G.Adj (f y) (f w) ↔ Equiv.swap u y w ∈ insert v S := by
    intro y hy w
    obtain ⟨F', hD', hS'⟩ := F.exchange s hPS hy
    obtain ⟨t', ht', hvt'⟩ := hcase _ F'
    have e := F.fixed_unique F' s ht hvt ht' hvt' hD'
    have conf := F'.sole.conf
    have hmem : Equiv.swap u y w ∈ covT G ((Equiv.swap u y).trans f) u ↔
        G.Adj (f y) (f w) := by
      rw [mem_covT, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_self]
    have hT : insert v S = covT G ((Equiv.swap u y).trans f) u := by
      rw [hS, ← e]
      exact insert_erase (mem_covT.mpr conf)
    rw [hT, hmem]
  set P := D.erase u with hP
  have hPc : P.card = S.card := by
    have h1 := card_erase_add_one huD
    rw [← hP, F.Dc] at h1
    have := F.Sc
    rw [← hS] at this
    omega
  have PD : ∀ x ∈ P, x ∈ D ∧ x ≠ u := fun x hx => ⟨mem_of_mem_erase hx, ne_of_mem_erase hx⟩
  -- `P` and `S` are disjoint
  have hPSd : Disjoint P S := by
    rw [Finset.disjoint_left]
    intro i hiP hiS
    have sub : P ⊆ S := by
      intro j hj
      by_contra hjS
      obtain ⟨jD, ju⟩ := PD j hj
      obtain ⟨iD, iu⟩ := PD i hiP
      have ij : i ≠ j := fun e => hjS (e ▸ hiS)
      have h1 : G.Adj (f j) (f i) := by
        rw [key j jD, Equiv.swap_apply_of_ne_of_ne iu ij]
        exact mem_insert_of_mem hiS
      have h2 := h1.symm
      rw [key i iD, Equiv.swap_apply_of_ne_of_ne ju ij.symm] at h2
      rcases mem_insert.mp h2 with e | h2
      · exact hvD (e ▸ jD)
      · exact hjS h2
    have e : P = S := eq_of_subset_of_card_le sub hPc.ge
    have tP : t ∈ P := e.symm ▸ ht
    obtain ⟨tD, tu⟩ := PD t tP
    exact tu (hDK t tD hvt)
  set T := insert v S with hT
  have hTc : T.card = G.maxDegree := by
    rw [hT, card_insert_of_notMem hvS]
    exact F.Sc
  have hDT : Disjoint D T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rcases mem_insert.mp hxT with e | hxS
    · exact hvD (e ▸ hx)
    · have xu : x ≠ u := fun e => huS (e ▸ hxS)
      exact Finset.disjoint_left.mp hPSd (mem_erase.mpr ⟨xu, hx⟩) hxS
  have hadj : ∀ y ∈ D, ∀ z ∈ T, G.Adj (f y) (f z) := by
    intro y hy z hz
    have zu : z ≠ u := fun e => Finset.disjoint_left.mp hDT huD (e ▸ hz)
    have zy : z ≠ y := fun e => Finset.disjoint_left.mp hDT hy (e ▸ hz)
    rw [key y hy, Equiv.swap_apply_of_ne_of_ne zu zy]
    exact hz
  -- the structure of `H` around the component
  have vone : ∀ a ∈ S, H.Adj v a → a = t := fun a ha h => dj a ha t ht v h.symm hvt.symm
  have SW : ∀ a ∈ S, a ∉ D := fun a ha h =>
    Finset.disjoint_left.mp hDT h (mem_insert_of_mem ha)
  have hmatch : ∀ z ∈ T, (T.filter (H.Adj z)).card = 1 := by
    intro z hz
    rcases mem_insert.mp hz with e | hzS
    · rw [e]
      refine card_eq_one.mpr ⟨t, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_insert_of_mem ht, hvt⟩, fun a ha => ?_⟩⟩
      obtain ⟨haT, h⟩ := mem_filter.mp ha
      rcases mem_insert.mp haT with e' | haS
      · exact absurd (e' ▸ h) H.irrefl
      · exact vone a haS h
    by_cases hzt : z = t
    · rw [hzt]
      refine card_eq_one.mpr ⟨v, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_insert_self _ _, hvt.symm⟩, fun a ha => ?_⟩⟩
      obtain ⟨haT, h⟩ := mem_filter.mp ha
      rcases mem_insert.mp haT with e' | haS
      · exact e'
      rcases nb a haS t h.symm with e' | ⟨_, h2⟩
      · exact absurd (e' ▸ hvt) H.irrefl
      · exact absurd hvt h2
    obtain ⟨a, haS, haz⟩ := cov z (Or.inr ⟨SW z hzS, fun h => hzt (vone z hzS h)⟩)
    refine card_eq_one.mpr ⟨a, eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_insert_of_mem haS, haz.symm⟩, fun a' ha' => ?_⟩⟩
    obtain ⟨haT, h⟩ := mem_filter.mp ha'
    rcases mem_insert.mp haT with e' | ha'S
    · exact absurd (vone z hzS (e' ▸ h).symm) hzt
    · exact dj a' ha'S a haS z h.symm haz
  have hcross : ∀ x ∈ D, ∀ z ∈ T, H.Adj x z → x = u ∧ z = v := by
    intro x hx z hz h
    rcases mem_insert.mp hz with e | hzS
    · exact ⟨hDK x hx (e ▸ h).symm, e⟩
    rcases nb z hzS x h.symm with e | ⟨h1, _⟩
    · exact absurd (e ▸ hx) hvD
    · exact absurd hx h1
  have hout : ∀ x ∉ D ∪ T, (T.filter (H.Adj x)).card = 1 := by
    intro x hx
    rw [mem_union, not_or, hT, mem_insert, not_or] at hx
    obtain ⟨xD, xv, xS⟩ := hx
    by_cases hvx : H.Adj v x
    · refine card_eq_one.mpr ⟨v, eq_singleton_iff_unique_mem.mpr
        ⟨mem_filter.mpr ⟨mem_insert_self _ _, hvx.symm⟩, fun a ha => ?_⟩⟩
      obtain ⟨haT, h⟩ := mem_filter.mp ha
      rcases mem_insert.mp haT with e | haS
      · exact e
      rcases nb a haS x h.symm with e | ⟨_, h2⟩
      · exact absurd e xv
      · exact absurd hvx h2
    obtain ⟨a, haS, hax⟩ := cov x (Or.inr ⟨xD, hvx⟩)
    refine card_eq_one.mpr ⟨a, eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_insert_of_mem haS, hax.symm⟩, fun a' ha' => ?_⟩⟩
    obtain ⟨haT, h⟩ := mem_filter.mp ha'
    rcases mem_insert.mp haT with e | ha'S
    · exact absurd (e ▸ h).symm hvx
    · exact dj a' ha'S a haS x h.symm hax
  have hdout : ∀ x ∉ T, H.degree x ≤ 2 := by
    intro x hx
    rw [hT, mem_insert, not_or] at hx
    exact far x hx.2 hx.1
  have hdT : ∀ z ∈ T, 2 ≤ H.degree z := by
    intro z hz
    rcases mem_insert.mp hz with e | hzS
    · exact e ▸ s.parent
    · exact deg z hzS
  refine s.no (bipartite_case s.card s.forest hGb s.two f D T F.Dc hTc hDT hadj huD
    (mem_insert_self _ _) (mem_insert_of_mem ht) hvt s.adj s.leaf hmatch hcross hout hdout hdT
    fun x y hx hy h hG => ?_)
  have := F.sole.uniq x y h hG
  rw [Sym2.eq_iff] at this
  rcases this with ⟨e, _⟩ | ⟨e, _⟩
  · exact hx (mem_union_left _ (e ▸ huD))
  · exact hx (mem_union_right _ (e ▸ mem_insert_self _ _))

/-! ## A reversible state -/

/-- The reversed direction of a reversible state. -/
lemma Facts.swapped (F : Facts G H f u v) (s : Setting G H u v)
    (hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t) :
    Half H G.maxDegree u v ((sideD G f v).erase u) (sideS G f u v) := by
  obtain ⟨h', hD', hS'⟩ := F.sole.turn s hrev
  have h := (h'.facts s).half s (fun t ht htv => by
    rw [hS'] at ht
    exact ne_of_mem_erase ht (F.sole.D_nbr t (mem_of_mem_erase ht) htv))
  rwa [hS', hD', erase_insert F.sole.u_S] at h

/-- If every cover of the remaining positions, by vertices whose neighbourhoods avoid them,
contains `X`, then every member of `X` is placed next to all of `sideD`. -/
lemma cross_adj (s : Setting G H u v) (F : Facts G H f u v) (P S : Finset α)
    (hS : S = sideS G f u v) (hP : P = (sideD G f v).erase u)
    (hSP : Half H G.maxDegree u v S P) (noSP : ∀ a ∈ S, ∀ p ∈ P, ¬ H.Adj a p)
    (X : Finset α) (hX : X = S \ P)
    (claim : ∀ A : Finset α,
      (∀ w ∉ sideD G f v, w ≠ v → ¬ H.Adj v w → ∃ a ∈ A, H.Adj a w) →
      (∀ a ∈ A, ∀ w, H.Adj a w → w = v ∨ (w ∉ sideD G f v ∧ ¬ H.Adj v w)) → X ⊆ A) :
    ∀ y ∈ sideD G f v, ∀ x ∈ X, G.Adj (f y) (f x) := by
  intro y hy x hx
  have hPS : ∀ a ∈ sideS G f u v, ∀ p ∈ sideD G f v, p ≠ u → ¬ H.Adj a p := by
    intro a ha p hp hpu
    exact noSP a (hS.symm ▸ ha) p (hP.symm ▸ mem_erase.mpr ⟨hpu, hp⟩)
  obtain ⟨F', hD', hS'⟩ := F.exchange s hPS hy
  have hxS : x ∈ S := by rw [hX] at hx; exact (mem_sdiff.mp hx).1
  have hxP : x ∉ P := by rw [hX] at hx; exact (mem_sdiff.mp hx).2
  have hxu : x ≠ u := fun e => hSP.uA (e ▸ hxS)
  have hxv : x ≠ v := fun e => hSP.vA (e ▸ hxS)
  have hxD : x ∉ sideD G f v := fun h => hxP (hP.symm ▸ mem_erase.mpr ⟨hxu, h⟩)
  have hxy : x ≠ y := fun e => hxD (e ▸ hy)
  have mem : x ∈ sideS G ((Equiv.swap u y).trans f) u v := by
    by_cases hrev : ∀ t ∈ sideS G ((Equiv.swap u y).trans f) u v, ¬ H.Adj v t
    · have half := F'.swapped s hrev
      rw [hD', ← hP] at half
      by_contra hn
      obtain ⟨p, hp, hpx⟩ := half.cover x hxv (hSP.indep x hxS) hn
      exact noSP x hxS p hp hpx.symm
    · push Not at hrev
      obtain ⟨t, ht, hvt⟩ := hrev
      have nb := (F'.fixed s ht hvt).1
      rw [hD'] at nb
      exact claim _ (fun w hwD hwv hvw => F'.sole.coverS s w (hD'.symm ▸ hwD) hwv hvw) nb hx
  have := ((hS' x).mp mem).2
  rwa [Equiv.swap_apply_of_ne_of_ne hxu hxy] at this

/-- The deficiency bound: each edge leaving `Q` from `A \ B` costs one unit, as does each
further wasted incidence. -/
lemma Half.deficit {b : ℕ} {A B : Finset α} (h : Half H b u v A B) (Q : Finset α)
    (_hQ : A \ B ⊆ Q)
    (hI : ∀ w, w ≠ v → ¬ H.Adj v w → w ∉ B → w ∉ Q → ∃ i ∈ A, i ∈ B ∧ H.Adj i w)
    (E : Finset (α × α))
    (hE : ∀ e ∈ E, e.1 ∈ A ∧ H.Adj e.1 e.2 ∧ (e.1 ∈ B ∨ e.2 ∈ Q))
    (hc : ∀ e ∈ E, e.2 = v ∨ H.Adj v e.2 ∨ e.2 ∈ B ∨
      ∃ a ∈ A, H.Adj a e.2 ∧ (a ∈ B ∨ e.2 ∈ Q) ∧ (a, e.2) ∉ E) :
    ∑ x ∈ A \ B, ((2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card) + E.card
      + ∑ z ∈ (insert v A)ᶜ, (H.degree z - 2) ≤ 1 := by
  set EX := ((A \ B) ×ˢ Qᶜ).filter (fun p => H.Adj p.1 p.2) with hEX
  have memX : ∀ p : α × α, p ∈ EX ↔ (p.1 ∈ A \ B ∧ p.2 ∉ Q) ∧ H.Adj p.1 p.2 := fun p => by
    rw [hEX, mem_filter, mem_product, mem_compl]
  have hXc : EX.card = ∑ x ∈ A \ B, (Qᶜ.filter (H.Adj x)).card := by
    rw [card_filter, sum_product]
    exact sum_congr rfl fun t _ => (card_filter _ _).symm
  have hd : Disjoint EX E := by
    rw [Finset.disjoint_left]
    intro p hp hpE
    obtain ⟨⟨h1, h2⟩, _⟩ := (memX p).mp hp
    rcases (hE p hpE).2.2 with h | h
    exacts [(mem_sdiff.mp h1).2 h, h2 h]
  have notX : ∀ a w : α, (a ∈ B ∨ w ∈ Q) → (a, w) ∉ EX := fun a w h hm => by
    obtain ⟨⟨h1, h2⟩, _⟩ := (memX _).mp hm
    rcases h with h | h
    exacts [(mem_sdiff.mp h1).2 h, h2 h]
  have key := h.excess (EX ∪ E) (fun e he => by
    rcases mem_union.mp he with he | he
    · obtain ⟨⟨h1, _⟩, h2⟩ := (memX e).mp he
      exact ⟨(mem_sdiff.mp h1).1, h2⟩
    · exact ⟨(hE e he).1, (hE e he).2.1⟩) (fun w hwv hvw hwB => by
    have : ∃ a ∈ A, H.Adj a w ∧ (a ∈ B ∨ w ∈ Q) ∧ (a, w) ∉ E := by
      by_cases hw : ∃ e ∈ E, e.2 = w
      · obtain ⟨e, he, rfl⟩ := hw
        rcases hc e he with h' | h' | h' | h'
        exacts [absurd h' hwv, absurd h' hvw, absurd h' hwB, h']
      have nE : ∀ a, (a, w) ∉ E := fun a ha => hw ⟨_, ha, rfl⟩
      by_cases hwQ : w ∈ Q
      · obtain ⟨a, ha, haw⟩ := h.cover w hwv hvw hwB
        exact ⟨a, ha, haw, Or.inr hwQ, nE a⟩
      · obtain ⟨i, hi, hiB, hiw⟩ := hI w hwv hvw hwB hwQ
        exact ⟨i, hi, hiw, Or.inl hiB, nE i⟩
    obtain ⟨a, ha, haw, h1, h2⟩ := this
    exact ⟨a, ha, haw, fun hm => (mem_union.mp hm).elim (notX a w h1) h2⟩)
  rw [card_union_of_disjoint hd, hXc] at key
  have h2 : ∑ x ∈ A \ B, (2 - H.degree x) ≤ ∑ x ∈ A, (2 - H.degree x) :=
    sum_le_sum_of_subset sdiff_subset
  rw [sum_add_distrib]
  omega

/-- The degree inside `Q` and the edges leaving it. -/
lemma card_adj_add_compl (H : SimpleGraph α) (Q : Finset α) (x : α) :
    (Q.filter (H.Adj x)).card + (Qᶜ.filter (H.Adj x)).card = H.degree x := by
  rw [← card_union_of_disjoint (disjoint_filter_filter disjoint_compl_right), ← filter_union,
    union_compl, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

/-- The two neighbours of a vertex of degree at most two. -/
lemma eq_or_eq_of_degree_le_two {x p q r : α} (h : H.degree x ≤ 2) (hp : H.Adj x p)
    (hq : H.Adj x q) (hpq : p ≠ q) (hr : H.Adj x r) : r = p ∨ r = q := by
  by_contra hc
  rw [not_or] at hc
  have h3 : ({r, p, q} : Finset α) ⊆ H.neighborFinset x := by
    intro z hz
    rw [mem_insert, mem_insert, mem_singleton] at hz
    rw [mem_neighborFinset]
    rcases hz with e | e | e <;> rw [e] <;> assumption
  have h4 := card_le_card h3
  rw [card_insert_of_notMem, card_pair hpq, card_neighborFinset_eq_degree] at h4
  · omega
  · rw [mem_insert, mem_singleton, not_or]
    exact hc

/-- The path structure on `X ∪ J0` forces every member of `X` into any set whose members
cover the positions outside `D` without meeting them. -/
lemma force_mem {H : SimpleGraph α} {v : α} (Q X Y J0 D A : Finset α)
    (def1 : ∑ x ∈ X, (2 - (Q.filter (H.Adj x)).card) = 1)
    (dv : ∀ x ∈ X, (Q.filter (H.Adj x)).card = 1 + (J0.filter (H.Adj x)).card)
    (d2 : ∀ x ∈ X, (Q.filter (H.Adj x)).card ≤ 2)
    (mX : ∀ x ∈ X, ∃ x' ∈ X, H.Adj x x') (mY : ∀ y ∈ Y, ∃ y' ∈ Y, H.Adj y y')
    (jY : ∀ j ∈ J0, ∃ y ∈ Y, H.Adj y j) (xy : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y)
    (jdeg : ∀ j ∈ J0, H.degree j ≤ 2) (XJ : ∀ x ∈ X, x ∉ J0)
    (tot : ∑ x ∈ X, ((2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card) ≤ 1)
    (vD : v ∉ D) (YD : Y ⊆ D) (Xf : ∀ x ∈ X, x ∉ D ∧ x ≠ v ∧ ¬ H.Adj v x)
    (Jf : ∀ j ∈ J0, j ∉ D ∧ j ≠ v ∧ ¬ H.Adj v j)
    (cov : ∀ w ∉ D, w ≠ v → ¬ H.Adj v w → ∃ a ∈ A, H.Adj a w)
    (nb : ∀ a ∈ A, ∀ w, H.Adj a w → w = v ∨ (w ∉ D ∧ ¬ H.Adj v w)) : X ⊆ A := by
  have yout : ∀ y ∈ Y, y ∉ A := by
    intro y hy hyA
    obtain ⟨y', hy', h⟩ := mY y hy
    rcases nb y hyA y' h with e | ⟨h1, _⟩
    · exact vD (e ▸ YD hy')
    · exact h1 (YD hy')
  have first : ∀ x ∈ X, ∀ j ∈ J0, H.Adj x j → x ∈ A := by
    intro x hx j hj hxj
    obtain ⟨y, hy, hyj⟩ := jY j hj
    obtain ⟨a, ha, haj⟩ := cov j (Jf j hj).1 (Jf j hj).2.1 (Jf j hj).2.2
    rcases eq_or_eq_of_degree_le_two (jdeg j hj) hxj.symm hyj.symm (xy x hx y hy) haj.symm with
      e | e
    · exact e ▸ ha
    · exact absurd (e ▸ ha) (yout y hy)
  have Jne : ∀ x ∈ X, (Q.filter (H.Adj x)).card ≠ 1 → x ∈ A := by
    intro x hx h
    have : (J0.filter (H.Adj x)).card ≠ 0 := fun e => h (by rw [dv x hx, e])
    obtain ⟨j, hj⟩ := card_ne_zero.mp this
    obtain ⟨hj, hxj⟩ := mem_filter.mp hj
    exact first x hx j hj hxj
  intro x hx
  by_cases h1 : (Q.filter (H.Adj x)).card ≠ 1
  · exact Jne x hx h1
  rw [not_not] at h1
  obtain ⟨x1, hx1, hxx⟩ := mX x hx
  have h2 : (Q.filter (H.Adj x1)).card ≠ 1 := by
    intro h2
    have := sum_le_sum_of_subset (f := fun x => 2 - (Q.filter (H.Adj x)).card)
      (show {x, x1} ⊆ X from insert_subset hx (singleton_subset_iff.mpr hx1))
    rw [sum_pair hxx.ne, def1] at this
    omega
  have x1A := Jne x1 hx1 h2
  have : (J0.filter (H.Adj x1)).card ≠ 0 := fun e => h2 (by rw [dv x1 hx1, e])
  obtain ⟨j, hj⟩ := card_ne_zero.mp this
  obtain ⟨hj, hx1j⟩ := mem_filter.mp hj
  have out : (Qᶜ.filter (H.Adj x1)).card = 0 := by
    have h3 := sum_le_sum_of_subset (f := fun x => (2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card)
      (show {x, x1} ⊆ X from insert_subset hx (singleton_subset_iff.mpr hx1))
    rw [sum_pair hxx.ne] at h3
    have h4 := card_adj_add_compl H Q x
    omega
  have deg1 : H.degree x1 ≤ 2 := by
    have h4 := card_adj_add_compl H Q x1
    have := d2 x1 hx1
    omega
  obtain ⟨a, ha, hax⟩ := cov x1 (Xf x1 hx1).1 (Xf x1 hx1).2.1 (Xf x1 hx1).2.2
  have xj : x ≠ j := fun e => XJ x hx (e ▸ hj)
  rcases eq_or_eq_of_degree_le_two deg1 hxx.symm hx1j xj hax.symm with e | e
  · exact e ▸ ha
  obtain ⟨y, hy, hyj⟩ := jY j hj
  rcases nb j (e ▸ ha) y hyj.symm with e' | ⟨h3, _⟩
  · exact absurd (e' ▸ YD hy) vD
  · exact absurd (YD hy) h3

set_option maxHeartbeats 1000000 in
-- the path, the two adjacency claims and the packing share one context
/-- A reversible state with different neighbourhoods gives a packing. -/
lemma reversible_distinct (s : Setting G H u v) (F : Facts G H f u v)
    (hrev : ∀ t ∈ sideS G f u v, ¬ H.Adj v t)
    (hne : sideS G f u v ≠ (sideD G f v).erase u) : False := by
  have hGb : ∀ p, G.degree p ≤ G.maxDegree := G.degree_le_maxDegree
  have huv : u ≠ v := s.adj.ne
  set D := sideD G f v with hD
  set S := sideS G f u v with hS
  set P := D.erase u with hP
  have huD : u ∈ D := F.sole.u_D
  have hvD : v ∉ D := F.sole.v_D
  have huS : u ∉ S := F.sole.u_S
  have hvS : v ∉ S := v_S
  have huP : u ∉ P := notMem_erase _ _
  have hvP : v ∉ P := fun h => hvD (mem_of_mem_erase h)
  have PD : ∀ p ∈ P, p ∈ D := fun p hp => mem_of_mem_erase hp
  have hSc : S.card + 1 = G.maxDegree := F.Sc
  have hPc : P.card + 1 = G.maxDegree := by rw [hP, card_erase_add_one huD]; exact F.Dc
  have hA : Half H G.maxDegree u v S P := F.half s hrev
  have hB : Half H G.maxDegree u v P S := F.swapped s hrev
  set X := S \ P with hX
  set Y := P \ S with hY
  have hq : X.card = Y.card := by
    have h1 := card_sdiff_add_card_inter S P
    have h2 := card_sdiff_add_card_inter P S
    rw [inter_comm] at h2
    rw [hX, hY]
    omega
  have Xne : X.Nonempty := by
    rw [hX, sdiff_nonempty]
    intro h
    exact hne (eq_of_subset_of_card_le h (by omega))
  have Yne : Y.Nonempty := card_pos.mp (hq ▸ card_pos.mpr Xne)
  set J := (insert v (H.neighborFinset v) ∪ S ∪ P)ᶜ with hJ
  set J0 := J.filter (fun j => ∀ i ∈ S ∩ P, ¬ H.Adj i j) with hJ0
  set Q := X ∪ Y ∪ J0 with hQ
  have memJ : ∀ j, j ∈ J ↔ j ≠ v ∧ ¬ H.Adj v j ∧ j ∉ S ∧ j ∉ P := fun j => by
    rw [hJ, mem_compl, mem_union, mem_union, mem_insert, mem_neighborFinset]
    tauto
  have XS : ∀ x ∈ X, x ∈ S ∧ x ∉ P := fun x hx => mem_sdiff.mp hx
  have YP : ∀ y ∈ Y, y ∈ P ∧ y ∉ S := fun y hy => mem_sdiff.mp hy
  have J0J : ∀ j ∈ J0, j ∈ J := fun j hj => (mem_filter.mp hj).1
  have XQ : X ⊆ Q := subset_union_left.trans subset_union_left
  have YQ : Y ⊆ Q := subset_union_right.trans subset_union_left
  have JQ : J0 ⊆ Q := subset_union_right
  have dXY : Disjoint X Y := disjoint_sdiff_sdiff
  have dQ : Disjoint (X ∪ Y) J0 := by
    rw [Finset.disjoint_left]
    intro z hz hj
    obtain ⟨_, _, h1, h2⟩ := (memJ z).mp (J0J z hj)
    rcases mem_union.mp hz with hz | hz
    exacts [h1 (XS z hz).1, h2 (YP z hz).1]
  have hIS : ∀ w, w ≠ v → ¬ H.Adj v w → w ∉ P → w ∉ Q → ∃ i ∈ S, i ∈ P ∧ H.Adj i w := by
    intro w hwv hvw hwP hwQ
    have hwS : w ∉ S := fun h => hwQ (XQ (mem_sdiff.mpr ⟨h, hwP⟩))
    have : w ∉ J0 := fun h => hwQ (JQ h)
    rw [hJ0, mem_filter, not_and] at this
    have := this ((memJ w).mpr ⟨hwv, hvw, hwS, hwP⟩)
    push Not at this
    obtain ⟨i, hi, h⟩ := this
    exact ⟨i, (mem_inter.mp hi).1, (mem_inter.mp hi).2, h⟩
  have hIP : ∀ w, w ≠ v → ¬ H.Adj v w → w ∉ S → w ∉ Q → ∃ i ∈ P, i ∈ S ∧ H.Adj i w := by
    intro w hwv hvw hwS hwQ
    have hwP : w ∉ P := fun h => hwQ (YQ (mem_sdiff.mpr ⟨h, hwS⟩))
    obtain ⟨i, h1, h2, h3⟩ := hIS w hwv hvw hwP hwQ
    exact ⟨i, h2, h1, h3⟩
  set d : α → ℕ := fun x => (Q.filter (H.Adj x)).card with hd
  have defle : ∀ x, 2 - d x ≤ (2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card := fun x => by
    have := card_adj_add_compl H Q x
    change 2 - (Q.filter (H.Adj x)).card ≤ _
    omega
  have base_S := hA.deficit Q XQ hIS ∅ (by simp) (by simp)
  have base_P := hB.deficit Q YQ hIP ∅ (by simp) (by simp)
  rw [card_empty, add_zero, ← hX] at base_S
  rw [card_empty, add_zero, ← hY] at base_P
  have le_X : ∑ x ∈ X, (2 - d x) ≤ ∑ x ∈ X, ((2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card) :=
    sum_le_sum fun x _ => defle x
  have le_Y : ∑ x ∈ Y, (2 - d x) ≤ ∑ x ∈ Y, ((2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card) :=
    sum_le_sum fun x _ => defle x
  -- every member of `J0` has a neighbour in `X` and one in `Y`
  have J0X : ∀ j ∈ J0, ∃ x ∈ X, H.Adj x j := by
    intro j hj
    obtain ⟨h1, h2, _, h4⟩ := (memJ j).mp (J0J j hj)
    obtain ⟨a, ha, haj⟩ := hA.cover j h1 h2 h4
    exact ⟨a, mem_sdiff.mpr ⟨ha, fun h => (mem_filter.mp hj).2 a (mem_inter.mpr ⟨ha, h⟩) haj⟩,
      haj⟩
  have J0Y : ∀ j ∈ J0, ∃ y ∈ Y, H.Adj y j := by
    intro j hj
    obtain ⟨h1, h2, h3, _⟩ := (memJ j).mp (J0J j hj)
    obtain ⟨a, ha, haj⟩ := hB.cover j h1 h2 h3
    exact ⟨a, mem_sdiff.mpr ⟨ha, fun h => (mem_filter.mp hj).2 a (mem_inter.mpr ⟨h, ha⟩) haj⟩,
      haj⟩
  have split : ∀ x, d x = (X.filter (H.Adj x)).card + (Y.filter (H.Adj x)).card
      + (J0.filter (H.Adj x)).card := by
    intro x
    change (Q.filter (H.Adj x)).card = _
    rw [hQ, filter_union, filter_union,
      card_union_of_disjoint (by rw [← filter_union]; exact disjoint_filter_filter dQ),
      card_union_of_disjoint (disjoint_filter_filter dXY)]
  have pos : ∀ (Z : Finset α) (x z : α), z ∈ Z → H.Adj x z → 1 ≤ (Z.filter (H.Adj x)).card :=
    fun Z x z hz h => card_pos.mpr ⟨z, mem_filter.mpr ⟨hz, h⟩⟩
  have dJ : ∀ j ∈ J0, 2 ≤ d j := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := J0X j hj
    obtain ⟨y, hy, hyj⟩ := J0Y j hj
    have h1 := pos X j x hx hxj.symm
    have h2 := pos Y j y hy hyj.symm
    rw [split]
    omega
  -- the forest on `Q` has deficiency at least two
  have Qne : Q.Nonempty := Xne.mono XQ
  have forest := s.forest.forest_sum_le Q Qne
  change ∑ x ∈ Q, d x + 2 ≤ 2 * Q.card at forest
  have bal : ∑ x ∈ Q, d x + ∑ x ∈ Q, (2 - d x) = 2 * Q.card + ∑ x ∈ Q, (d x - 2) := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by omega
  have sumQ : ∀ g : α → ℕ, ∑ x ∈ Q, g x = ∑ x ∈ X, g x + ∑ x ∈ Y, g x + ∑ x ∈ J0, g x := by
    intro g
    rw [hQ, sum_union dQ, sum_union dXY]
  have J00 : ∑ x ∈ J0, (2 - d x) = 0 := sum_eq_zero fun j hj => by
    have := dJ j hj
    omega
  have dX1 : ∑ x ∈ X, (2 - d x) = 1 := by
    have := sumQ fun x => 2 - d x
    omega
  have dY1 : ∑ x ∈ Y, (2 - d x) = 1 := by
    have := sumQ fun x => 2 - d x
    omega
  have excess0 : ∑ x ∈ Q, (d x - 2) = 0 := by
    have := sumQ fun x => 2 - d x
    omega
  have tree : ∑ x ∈ Q, d x + 2 = 2 * Q.card := by
    have := sumQ fun x => 2 - d x
    omega
  have d2 : ∀ x ∈ Q, d x ≤ 2 := by
    intro x hx
    have := sum_eq_zero_iff.mp excess0 x hx
    omega
  have farS : ∀ z ∉ S, z ≠ v → H.degree z ≤ 2 := by
    intro z hz hzv
    have h1 := sum_eq_zero_iff.mp (show ∑ z ∈ (insert v S)ᶜ, (H.degree z - 2) = 0 by omega) z
      (mem_compl.mpr fun h => (mem_insert.mp h).elim hzv hz)
    omega
  have farP : ∀ z ∉ P, z ≠ v → H.degree z ≤ 2 := by
    intro z hz hzv
    have h1 := sum_eq_zero_iff.mp (show ∑ z ∈ (insert v P)ᶜ, (H.degree z - 2) = 0 by omega) z
      (mem_compl.mpr fun h => (mem_insert.mp h).elim hzv hz)
    omega
  -- no further incidence can be wasted
  have noE_S : ∀ a w : α, a ∈ S → H.Adj a w → (a ∈ P ∨ w ∈ Q) →
      (w = v ∨ H.Adj v w ∨ w ∈ P ∨ ∃ a' ∈ S, H.Adj a' w ∧ (a' ∈ P ∨ w ∈ Q) ∧ a' ≠ a) →
      False := by
    intro a w ha haw h1 h2
    have := hA.deficit Q XQ hIS {(a, w)} (fun e he => by
      rw [mem_singleton] at he
      subst he
      exact ⟨ha, haw, h1⟩) (fun e he => by
      rw [mem_singleton] at he
      subst he
      rcases h2 with h | h | h | ⟨a', h3, h4, h5, h6⟩
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inl h)),
        Or.inr (Or.inr (Or.inr ⟨a', h3, h4, h5, by simp [h6]⟩))])
    rw [card_singleton, ← hX] at this
    omega
  have noE_P : ∀ a w : α, a ∈ P → H.Adj a w → (a ∈ S ∨ w ∈ Q) → w ∈ S → False := by
    intro a w ha haw h1 h2
    have := hB.deficit Q YQ hIP {(a, w)} (fun e he => by
      rw [mem_singleton] at he
      subst he
      exact ⟨ha, haw, h1⟩) (fun e he => by
      rw [mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inl h2)))
    rw [card_singleton, ← hY] at this
    omega
  have noSP : ∀ a ∈ S, ∀ p ∈ P, ¬ H.Adj a p := by
    intro a ha p hp h
    by_cases haP : a ∈ P
    · exact noE_S a p ha h (Or.inl haP) (Or.inr (Or.inr (Or.inl hp)))
    by_cases hpS : p ∈ S
    · exact noE_P p a hp h.symm (Or.inl hpS) ha
    exact noE_S a p ha h (Or.inr (YQ (mem_sdiff.mpr ⟨hp, hpS⟩)))
      (Or.inr (Or.inr (Or.inl hp)))
  have mateX : ∀ x ∈ X, ∃ x', X.filter (H.Adj x) = {x'} := by
    intro x hx
    obtain ⟨hxS, hxP⟩ := XS x hx
    obtain ⟨a, ha, hax⟩ := hA.cover x (fun e => hvS (e ▸ hxS)) (hA.indep x hxS) hxP
    have haP : a ∉ P := fun h => noSP x hxS a h hax.symm
    refine ⟨a, eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha, haP⟩, hax.symm⟩, fun a' ha' => ?_⟩⟩
    obtain ⟨haX, h⟩ := mem_filter.mp ha'
    by_contra hc
    exact noE_S a' x (XS a' haX).1 h.symm (Or.inr (XQ hx))
      (Or.inr (Or.inr (Or.inr ⟨a, ha, hax, Or.inr (XQ hx), Ne.symm hc⟩)))
  have mateY : ∀ y ∈ Y, ∃ y', Y.filter (H.Adj y) = {y'} := by
    intro y hy
    obtain ⟨hyP, hyS⟩ := YP y hy
    obtain ⟨a, ha, hay⟩ := hB.cover y (fun e => hvP (e ▸ hyP)) (hB.indep y hyP) hyS
    have haS : a ∉ S := fun h => noSP a h y hyP hay
    refine ⟨a, eq_singleton_iff_unique_mem.mpr
      ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨ha, haS⟩, hay.symm⟩, fun a' ha' => ?_⟩⟩
    obtain ⟨haY, h⟩ := mem_filter.mp ha'
    by_contra hc
    have := hB.deficit Q YQ hIP {(a', y)} (fun e he => by
      rw [mem_singleton] at he
      subst he
      exact ⟨(YP a' haY).1, h.symm, Or.inr (YQ hy)⟩) (fun e he => by
      rw [mem_singleton] at he
      subst he
      exact Or.inr (Or.inr (Or.inr ⟨a, ha, hay, Or.inr (YQ hy), by simp [Ne.symm hc]⟩)))
    rw [card_singleton, ← hY] at this
    omega
  have noXY : ∀ x ∈ X, Y.filter (H.Adj x) = ∅ := fun x hx =>
    filter_false_of_mem fun y hy => noSP x (XS x hx).1 y (YP y hy).1
  have noYX : ∀ y ∈ Y, X.filter (H.Adj y) = ∅ := fun y hy =>
    filter_false_of_mem fun x hx h => noSP x (XS x hx).1 y (YP y hy).1 h.symm
  have dXv : ∀ x ∈ X, d x = 1 + (J0.filter (H.Adj x)).card := by
    intro x hx
    obtain ⟨x', h⟩ := mateX x hx
    rw [split, h, noXY x hx, card_singleton, card_empty, add_zero]
  have dYv : ∀ y ∈ Y, d y = 1 + (J0.filter (H.Adj y)).card := by
    intro y hy
    obtain ⟨y', h⟩ := mateY y hy
    rw [split, h, noYX y hy, card_singleton, card_empty, zero_add]
  have degJ : ∀ j ∈ J0, H.degree j ≤ d j := by
    intro j hj
    obtain ⟨h1, _, h3, _⟩ := (memJ j).mp (J0J j hj)
    exact (farS j h3 h1).trans (dJ j hj)
  have oneJ : ∀ j ∈ J0, (X.filter (H.Adj j)).card = 1 ∧ (Y.filter (H.Adj j)).card = 1 := by
    intro j hj
    obtain ⟨x, hx, hxj⟩ := J0X j hj
    obtain ⟨y, hy, hyj⟩ := J0Y j hj
    have h1 := pos X j x hx hxj.symm
    have h2 := pos Y j y hy hyj.symm
    have h3 := d2 j (JQ hj)
    rw [split] at h3
    omega
  -- `|J0| = |X| - 1`
  have swapsum : ∀ Z : Finset α, ∑ x ∈ Z, (J0.filter (H.Adj x)).card
      = ∑ j ∈ J0, (Z.filter (H.Adj j)).card := by
    intro Z
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by simp only [H.adj_comm]
  have hJc : J0.card + 1 = X.card := by
    have h1 : ∑ x ∈ X, d x = X.card + J0.card := by
      rw [sum_congr rfl dXv, sum_add_distrib, swapsum,
        sum_congr rfl (fun j hj => (oneJ j hj).1)]
      simp
    have h2 : ∑ x ∈ Y, d x = Y.card + J0.card := by
      rw [sum_congr rfl dYv, sum_add_distrib, swapsum,
        sum_congr rfl (fun j hj => (oneJ j hj).2)]
      simp
    have h3 : ∑ j ∈ J0, d j = J0.card * 2 := by
      rw [← smul_eq_mul, ← sum_const]
      refine sum_congr rfl fun j hj => ?_
      have := dJ j hj
      have := d2 j (JQ hj)
      omega
    have h4 : Q.card = X.card + Y.card + J0.card := by
      rw [hQ, card_union_of_disjoint dQ, card_union_of_disjoint dXY]
    have := sumQ d
    omega
  have X2 : 2 ≤ X.card := by
    obtain ⟨x, hx⟩ := Xne
    obtain ⟨x', h⟩ := mateX x hx
    obtain ⟨h1, h2⟩ := mem_filter.mp (h ▸ mem_singleton_self x')
    exact one_lt_card.mpr ⟨x, hx, x', h1, h2.ne⟩
  have dXY' : ∀ x ∈ X, ∀ y ∈ Y, x ≠ y := fun x hx y hy e =>
    Finset.disjoint_left.mp dXY hx (e ▸ hy)
  have mX' : ∀ x ∈ X, ∃ x' ∈ X, H.Adj x x' := fun x hx => by
    obtain ⟨x', h⟩ := mateX x hx
    exact ⟨x', mem_filter.mp (h ▸ mem_singleton_self x')⟩
  have mY' : ∀ y ∈ Y, ∃ y' ∈ Y, H.Adj y y' := fun y hy => by
    obtain ⟨y', h⟩ := mateY y hy
    exact ⟨y', mem_filter.mp (h ▸ mem_singleton_self y')⟩
  have jdeg : ∀ j ∈ J0, H.degree j ≤ 2 := fun j hj => (degJ j hj).trans (d2 j (JQ hj))
  have XJ : ∀ x ∈ X, x ∉ J0 := fun x hx h =>
    Finset.disjoint_left.mp dQ (mem_union_left _ hx) h
  have YJ : ∀ y ∈ Y, y ∉ J0 := fun y hy h =>
    Finset.disjoint_left.mp dQ (mem_union_right _ hy) h
  -- the reversed state
  obtain ⟨h', hD', hS'⟩ := F.sole.turn s hrev
  rw [← hS] at hD'
  rw [← hD, ← hP] at hS'
  have F' := h'.facts s
  set f' := (Equiv.swap u v).trans f with hf'
  set D' := insert u S with hDi
  have vD' : v ∉ D' := fun h => (mem_insert.mp h).elim (fun e => huv e.symm) hvS
  have XD : ∀ x ∈ X, x ∉ D ∧ x ≠ v ∧ ¬ H.Adj v x := by
    intro x hx
    obtain ⟨hxS, hxP⟩ := XS x hx
    exact ⟨fun h => hxP (mem_erase.mpr ⟨fun e => huS (e ▸ hxS), h⟩), fun e => hvS (e ▸ hxS),
      hA.indep x hxS⟩
  have YD' : ∀ y ∈ Y, y ∉ D' ∧ y ≠ v ∧ ¬ H.Adj v y := by
    intro y hy
    obtain ⟨hyP, hyS⟩ := YP y hy
    exact ⟨fun h => (mem_insert.mp h).elim (fun e => huP (e ▸ hyP)) hyS, fun e => hvP (e ▸ hyP),
      hB.indep y hyP⟩
  have JD : ∀ j ∈ J0, j ∉ D ∧ j ≠ v ∧ ¬ H.Adj v j := by
    intro j hj
    obtain ⟨h1, h2, _, h4⟩ := (memJ j).mp (J0J j hj)
    exact ⟨fun h => h4 (mem_erase.mpr ⟨fun e => h2 (e ▸ s.adj.symm), h⟩), h1, h2⟩
  have JD' : ∀ j ∈ J0, j ∉ D' ∧ j ≠ v ∧ ¬ H.Adj v j := by
    intro j hj
    obtain ⟨h1, h2, h3, _⟩ := (memJ j).mp (J0J j hj)
    exact ⟨fun h => (mem_insert.mp h).elim (fun e => h2 (e ▸ s.adj.symm)) h3, h1, h2⟩
  have YsubD : Y ⊆ D := fun y hy => PD y (YP y hy).1
  have XsubD' : X ⊆ D' := fun x hx => mem_insert_of_mem (XS x hx).1
  have adjX : ∀ y ∈ D, ∀ x ∈ X, G.Adj (f y) (f x) := by
    refine cross_adj s F P S hS (by rw [hP, hD]) hA noSP X hX fun A cov nb => ?_
    rw [← hD] at cov nb
    exact force_mem Q X Y J0 D A dX1 dXv (fun x hx => d2 x (XQ hx)) mX' mY' J0Y dXY' jdeg XJ
      (by omega) hvD YsubD XD JD cov nb
  have adjY : ∀ y ∈ D', ∀ x ∈ Y, G.Adj (f' y) (f' x) := by
    have e1 : D'.erase u = S := by rw [hDi, erase_insert huS]
    have := cross_adj s F' S P hS'.symm (by rw [hD', e1]) hB
      (fun a ha p hp h => noSP p hp a ha h.symm) Y hY
    rw [hD'] at this
    refine this fun A cov nb => ?_
    exact force_mem Q Y X J0 D' A dY1 dYv (fun y hy => d2 y (YQ hy)) mY' mX' J0X
      (fun y hy x hx e => dXY' x hx y hy e.symm) jdeg YJ (by omega) vD' XsubD' YD' JD' cov nb
  have f'o : ∀ z, z ≠ u → z ≠ v → f' z = f z := fun z h1 h2 => by
    simp [hf', Equiv.swap_apply_of_ne_of_ne h1 h2]
  have f'u : f' u = f v := by simp [hf']
  have Yu : ∀ y ∈ Y, y ≠ u := fun y hy e => huP (e ▸ (YP y hy).1)
  have Yv : ∀ y ∈ Y, y ≠ v := fun y hy e => hvP (e ▸ (YP y hy).1)
  have adjYS : ∀ a ∈ S, ∀ y ∈ Y, G.Adj (f a) (f y) := by
    intro a ha y hy
    have := adjY a (mem_insert_of_mem ha) y hy
    rwa [f'o a (fun e => huS (e ▸ ha)) (fun e => hvS (e ▸ ha)), f'o y (Yu y hy) (Yv y hy)] at this
  have adjYv : ∀ y ∈ Y, G.Adj (f v) (f y) := by
    intro y hy
    have := adjY u (mem_insert_self _ _) y hy
    rwa [f'u, f'o y (Yu y hy) (Yv y hy)] at this
  -- `S` and `P` are disjoint
  have hPSd : Disjoint S P := by
    rw [Finset.disjoint_left]
    intro i hiS hiP
    have hPS : ∀ a ∈ sideS G f u v, ∀ p ∈ sideD G f v, p ≠ u → ¬ H.Adj a p := by
      intro a ha p hp hpu
      rw [← hS] at ha
      rw [← hD] at hp
      exact noSP a ha p (mem_erase.mpr ⟨hpu, hp⟩)
    obtain ⟨Fi, hDi', hSi⟩ := F.exchange s hPS (show i ∈ sideD G f v by rw [← hD]; exact PD i hiP)
    have iu : i ≠ u := fun e => huS (e ▸ hiS)
    have Ymem : ∀ y ∈ Y, y ∈ sideS G ((Equiv.swap u i).trans f) u v := by
      intro y hy
      have iy : y ≠ i := fun e => (YP y hy).2 (e ▸ hiS)
      rw [hSi, Equiv.swap_apply_of_ne_of_ne (Yu y hy) iy]
      exact ⟨Yv y hy, adjYS i hiS y hy⟩
    obtain ⟨y1, hy1⟩ := Yne
    obtain ⟨y2, hy2, h12⟩ := mY' y1 hy1
    have := Fi.excess {(y1, y2), (y2, y1)} (fun e he => by
      rw [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      exacts [⟨Ymem y1 hy1, h12⟩, ⟨Ymem y2 hy2, h12.symm⟩]) (fun w hwD hwv hvw => by
      obtain ⟨a, ha, haw⟩ := Fi.sole.coverS s w hwD hwv hvw
      refine ⟨a, ha, haw, ?_⟩
      rw [hDi', ← hD] at hwD
      rw [mem_insert, mem_singleton, Prod.mk.injEq, Prod.mk.injEq]
      rintro (⟨_, e⟩ | ⟨_, e⟩)
      exacts [hwD (e ▸ YsubD hy2), hwD (e ▸ YsubD hy1)])
    rw [card_pair fun e => h12.ne (Prod.ext_iff.mp e).1] at this
    omega
  have eX : X = S := sdiff_eq_self_of_disjoint hPSd
  have eY : Y = P := sdiff_eq_self_of_disjoint hPSd.symm
  have I0 : S ∩ P = ∅ := disjoint_iff_inter_eq_empty.mp hPSd
  have eJ : J0 = J := by
    rw [hJ0, I0]
    exact filter_true_of_mem fun _ _ => by simp
  -- the balanced bipartite component
  set T := insert v S with hT
  have hTc : T.card = G.maxDegree := by rw [hT, card_insert_of_notMem hvS]; exact hSc
  have Dc : D.card = G.maxDegree := F.Dc
  have hDT : Disjoint D T := by
    rw [Finset.disjoint_left]
    intro x hx hxT
    rcases mem_insert.mp hxT with e | hxS
    · exact hvD (e ▸ hx)
    · exact (XD x (eX.symm ▸ hxS)).1 hx
  have hadj : ∀ y ∈ D, ∀ t ∈ T, G.Adj (f y) (f t) := by
    intro y hy t ht
    rcases mem_insert.mp ht with e | htS
    · exact e ▸ (mem_covT.mp hy).symm
    · exact adjX y hy t (eX.symm ▸ htS)
  obtain ⟨hXc, hYc, hXY, indX, indY, hcl⟩ :=
    bipartite_component hGb f D T Dc hTc hDT hadj
  have b3 : 3 ≤ G.maxDegree := by
    rw [eX] at X2
    omega
  -- `H` outside the component is a path and a star
  have Xc : X.card = S.card := by rw [eX]
  have Qc : Q.card = 3 * G.maxDegree - 4 := by
    rw [hQ, card_union_of_disjoint dQ, card_union_of_disjoint dXY]
    omega
  have outQ : ∀ x ∈ Q, ∀ w, H.Adj x w → w ∉ Q → d x ≤ 1 ∧ x ∈ X ∪ Y ∧ H.Adj v w := by
    intro x hx w hxw hw
    have h1 := card_adj_add_compl H Q x
    have h2 : 0 < (Qᶜ.filter (H.Adj x)).card :=
      card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_compl.mpr hw, hxw⟩⟩
    have key : ∀ Z : Finset α, x ∈ Z → (∑ x ∈ Z, (2 - d x) = 1) →
        ∑ x ∈ Z, ((2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card) ≤ 1 → d x ≤ 1 := by
      intro Z hxZ hZ1 hZ
      by_contra hc
      obtain ⟨x0, hx0, hd0⟩ := exists_ne_zero_of_sum_ne_zero (show ∑ x ∈ Z, (2 - d x) ≠ 0 by omega)
      have ne : x0 ≠ x := fun e => by rw [e] at hd0; omega
      have h3 := sum_le_sum_of_subset (f := fun x => (2 - H.degree x) + (Qᶜ.filter (H.Adj x)).card)
        (show {x0, x} ⊆ Z from insert_subset hx0 (singleton_subset_iff.mpr hxZ))
      rw [sum_pair ne] at h3
      have h4 := card_adj_add_compl H Q x0
      change d x0 + _ = _ at h4
      change d x + _ = _ at h1
      omega
    have hxXY : x ∈ X ∪ Y := by
      rcases mem_union.mp (hQ ▸ hx) with h | hj
      · exact h
      have h3 := jdeg x hj
      have h4 := dJ x hj
      change d x + _ = _ at h1
      omega
    refine ⟨?_, hxXY, ?_⟩
    · rcases mem_union.mp hxXY with h | h
      · exact key X h dX1 (by omega)
      · exact key Y h dY1 (by omega)
    by_contra hvw
    have wv : w ≠ v := by
      intro e
      rcases mem_union.mp hxXY with h | h
      · exact (XD x h).2.2 (e ▸ hxw.symm)
      · exact (YD' x h).2.2 (e ▸ hxw.symm)
    have wS : w ∉ S := fun h => hw (XQ (eX.symm ▸ h))
    have wP : w ∉ P := fun h => hw (YQ (eY.symm ▸ h))
    exact hw (JQ (eJ.symm ▸ (memJ w).mpr ⟨wv, hvw, wS, wP⟩))
  have dpos : ∀ x ∈ Q, 1 ≤ d x := by
    intro x hx
    rcases mem_union.mp (hQ ▸ hx) with h | hj
    · rcases mem_union.mp h with h | h
      · rw [dXv x h]; omega
      · rw [dYv x h]; omega
    · exact le_trans (by omega) (dJ x hj)
  obtain ⟨a, haQ, ha1, haout⟩ : ∃ a ∈ Q, d a ≤ 1 ∧
      ∀ x ∈ Q, ∀ w, H.Adj x w → w ∉ Q → x = a := by
    by_cases h : ∃ x ∈ Q, ∃ w ∉ Q, H.Adj x w
    swap
    · obtain ⟨x, hx, hx1⟩ : ∃ x ∈ X, d x ≤ 1 := by
        by_contra hc
        push Not at hc
        have : ∑ x ∈ X, (2 - d x) = 0 := sum_eq_zero fun x hx => by
          have := hc x hx
          omega
        omega
      exact ⟨x, XQ hx, hx1, fun y hy w h' hw => absurd ⟨y, hy, w, hw, h'⟩ h⟩
    obtain ⟨a, haQ, w, hw, haw⟩ := h
    obtain ⟨ha1, haXY, hvw⟩ := outQ a haQ w haw hw
    refine ⟨a, haQ, ha1, fun x hx w' hxw' hw' => ?_⟩
    by_contra hxa
    obtain ⟨hx1, hxXY, hvw'⟩ := outQ x hx w' hxw' hw'
    have oneX : ∀ Z : Finset α, (∑ x ∈ Z, (2 - d x) = 1) → ∀ p ∈ Z, ∀ q ∈ Z, d p ≤ 1 → d q ≤ 1 →
        p = q := by
      intro Z hZ p hp q hq h1 h2
      by_contra hpq
      have := sum_le_sum_of_subset (f := fun x => 2 - d x)
        (show {p, q} ⊆ Z from insert_subset hp (singleton_subset_iff.mpr hq))
      rw [sum_pair hpq, hZ] at this
      omega
    have vQ : v ∉ Q := fun h => by
      rcases mem_union.mp (hQ ▸ h) with h | h
      · rcases mem_union.mp h with h | h
        exacts [(XD v h).2.1 rfl, (YD' v h).2.1 rfl]
      · exact (JD v h).2.1 rfl
    have nQ : ∀ z, H.Adj v z → z ∉ Q := by
      intro z hz h
      rcases mem_union.mp (hQ ▸ h) with h | h
      · rcases mem_union.mp h with h | h
        exacts [(XD z h).2.2 hz, (YD' z h).2.2 hz]
      · exact (JD z h).2.2 hz
    have ww : w ≠ w' := by
      intro e
      subst e
      have h3 : H.degree w ≤ 2 := by
        have hwv : w ≠ v := hvw.ne'
        by_cases h : w ∈ S
        · exact farP w (fun h' => Finset.disjoint_left.mp hPSd h h') hwv
        · exact farS w h hwv
      have av : a ≠ v := fun e => vQ (e ▸ haQ)
      have xv : x ≠ v := fun e => vQ (e ▸ hx)
      rcases eq_or_eq_of_degree_le_two h3 haw.symm hvw.symm av hxw'.symm with e | e
      exacts [hxa e, xv e]
    -- otherwise `H` has a cycle
    refine s.forest.no_core (Q ∪ {v, w, w'}) ⟨v, mem_union_right _ (mem_insert_self _ _)⟩
      fun z hz => ?_
    have mQ : ∀ z ∈ Q, z ∈ Q ∪ {v, w, w'} := fun z hz => mem_union_left _ hz
    have mv : v ∈ Q ∪ {v, w, w'} := mem_union_right _ (mem_insert_self _ _)
    have mw : w ∈ Q ∪ {v, w, w'} :=
      mem_union_right _ (mem_insert_of_mem (mem_insert_self _ _))
    have mw' : w' ∈ Q ∪ {v, w, w'} :=
      mem_union_right _ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
    have nb1 : ∀ z ∈ Q, ∃ y ∈ Q, H.Adj z y := by
      intro z hz
      obtain ⟨y, hy⟩ := card_pos.mp (dpos z hz)
      exact ⟨y, mem_filter.mp hy⟩
    rcases mem_union.mp hz with hzQ | hz
    · by_cases hza : z = a
      · obtain ⟨y, hy, h⟩ := nb1 a haQ
        rw [hza]
        exact ⟨y, mQ y hy, w, mw, h, haw, fun e => hw (e ▸ hy)⟩
      by_cases hzx : z = x
      · obtain ⟨y, hy, h⟩ := nb1 x hx
        rw [hzx]
        exact ⟨y, mQ y hy, w', mw', h, hxw', fun e => hw' (e ▸ hy)⟩
      have h2 : 1 < d z := by
        have h1 := dpos z hzQ
        by_contra hc
        have dz : d z ≤ 1 := by omega
        have XorY : ∀ p ∈ Q, d p ≤ 1 → p ∈ X ∨ p ∈ Y := by
          intro p hp h
          rcases mem_union.mp (hQ ▸ hp) with h' | h'
          · exact mem_union.mp h'
          · have := dJ p h'; omega
        rcases XorY z hzQ dz with hz' | hz' <;> rcases XorY a haQ ha1 with ha' | ha' <;>
          rcases XorY x hx hx1 with hx' | hx'
        all_goals first
          | exact hza (oneX X dX1 z hz' a ha' dz ha1)
          | exact hzx (oneX X dX1 z hz' x hx' dz hx1)
          | exact hxa (oneX X dX1 x hx' a ha' hx1 ha1)
          | exact hza (oneX Y dY1 z hz' a ha' dz ha1)
          | exact hzx (oneX Y dY1 z hz' x hx' dz hx1)
          | exact hxa (oneX Y dY1 x hx' a ha' hx1 ha1)
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp h2
      obtain ⟨hp, h1⟩ := mem_filter.mp hp
      obtain ⟨hq, h3⟩ := mem_filter.mp hq
      exact ⟨p, mQ p hp, q, mQ q hq, h1, h3, hpq⟩
    rw [mem_insert, mem_insert, mem_singleton] at hz
    rcases hz with e | e | e <;> rw [e]
    · exact ⟨w, mw, w', mw', hvw, hvw', ww⟩
    · exact ⟨v, mv, a, mQ a haQ, hvw.symm, haw.symm, fun e => vQ (e ▸ haQ)⟩
    · exact ⟨v, mv, x, mQ x hx, hvw'.symm, hxw'.symm, fun e => vQ (e ▸ hx)⟩
  obtain ⟨l, hl, hlQ, hhd, hladj⟩ := exists_path_list s.forest Q a haQ ha1 d2 tree
  have hlen : l.length = 3 * G.maxDegree - 4 := by
    rw [← List.toFinset_card_of_nodup hl, hlQ, Qc]
  obtain ⟨A0, B, A0l, Bl, dAB, A0c, Bc, aA, noAB, noO⟩ := path_split l hl b3 hlen hladj a hhd
  rw [hlQ] at A0l Bl noO
  have uQ : u ∉ Q := fun h => by
    rcases mem_union.mp (hQ ▸ h) with h | h
    · rcases mem_union.mp h with h | h
      exacts [huS (XS u h).1, huP (YP u h).1]
    · exact ((memJ u).mp (J0J u h)).2.1 s.adj.symm
  have vQ : v ∉ Q := fun h => by
    rcases mem_union.mp (hQ ▸ h) with h | h
    · rcases mem_union.mp h with h | h
      exacts [(XD v h).2.1 rfl, (YD' v h).2.1 rfl]
    · exact (JD v h).2.1 rfl
  have vQadj : ∀ z ∈ Q, ¬ H.Adj v z := by
    intro z h
    rcases mem_union.mp (hQ ▸ h) with h | h
    · rcases mem_union.mp h with h | h
      exacts [(XD z h).2.2, (YD' z h).2.2]
    · exact (JD z h).2.2
  set A := insert u (insert v A0) with hAd
  have hAc : A.card = G.maxDegree := by
    rw [hAd, card_insert_of_notMem, card_insert_of_notMem fun h => vQ (A0l h), A0c]
    · omega
    · rw [mem_insert, not_or]
      exact ⟨huv, fun h => uQ (A0l h)⟩
  have dAB' : Disjoint A B := by
    rw [hAd, disjoint_insert_left, disjoint_insert_left]
    exact ⟨fun h => uQ (Bl h), fun h => vQ (Bl h), dAB⟩
  have noAB' : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y := by
    intro x hx y hy h
    rcases mem_insert.mp hx with e | hx
    · exact vQ (s.only y (e ▸ h) ▸ Bl hy)
    rcases mem_insert.mp hx with e | hx
    · exact vQadj y (Bl hy) (e ▸ h)
    · exact noAB x hx y hy h
  set R := (A ∪ B)ᶜ with hR
  have Rmem : ∀ z ∈ R, (z ∈ Q ∧ z ∉ A0 ∧ z ∉ B) ∨ (z ∉ Q ∧ H.Adj v z) := by
    intro z hz
    rw [hR, mem_compl, mem_union, not_or, hAd, mem_insert, mem_insert, not_or, not_or] at hz
    obtain ⟨⟨zu, zv, zA⟩, zB⟩ := hz
    by_cases hzQ : z ∈ Q
    · exact Or.inl ⟨hzQ, zA, zB⟩
    refine Or.inr ⟨hzQ, ?_⟩
    by_contra hvz
    have zS : z ∉ S := fun h => hzQ (XQ (eX.symm ▸ h))
    have zP : z ∉ P := fun h => hzQ (YQ (eY.symm ▸ h))
    exact hzQ (JQ (eJ.symm ▸ (memJ z).mpr ⟨zv, hvz, zS, zP⟩))
  have Rind : ∀ x ∈ R, ∀ y ∈ R, ¬ H.Adj x y := by
    intro x hx y hy h
    rcases Rmem x hx with ⟨xQ, xA, xB⟩ | ⟨xQ, hvx⟩ <;>
      rcases Rmem y hy with ⟨yQ, yA, yB⟩ | ⟨yQ, hvy⟩
    · exact noO x xQ xA xB y yQ yA yB h
    · exact xA (haout x xQ y h yQ ▸ aA)
    · exact yA (haout y yQ x h.symm xQ ▸ aA)
    · exact s.forest.not_triangle hvx h hvy
  have hOc : R.card ≤ (D.image f ∪ T.image f)ᶜ.card := by
    have h1 := card_add_card_compl (A ∪ B)
    have h2 := card_add_card_compl (D.image f ∪ T.image f)
    rw [card_union_of_disjoint dAB', ← hR] at h1
    rw [card_union_of_disjoint hXY, ← s.card] at h2
    omega
  obtain ⟨g2, hg2, mem2⟩ := exists_indep_place (G := G) R (D.image f ∪ T.image f)ᶜ hOc Rind f
  exact s.no (packs_sides s.card (D.image f) (T.image f) hXY indX indY hcl A B dAB'
    (by rw [hAc, hXc]) (by rw [Bc, hYc]) noAB' g2 hg2
    fun z hz => mem_compl.mp (mem2 z (mem_compl.mpr hz)))

end

end KaulReinigerGraphPacking
