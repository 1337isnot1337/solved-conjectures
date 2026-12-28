import Conjectures.KaulReinigerGraphPacking.Forest

/-!
# Moving a leaf: the equality case for forests of maximum degree at least two

`core` shows that an edge-minimal obstruction with a vertex of degree at least two is the star
family. The argument moves a leaf `u`, whose edge to its parent `v` is the only conflict.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## Exchanges preserving the sole conflict -/

/-- Exchange the leaf `u` with a label at a neighbour of the position of its parent `v`. -/
lemma Sole.move {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v x : α}
    (h : Sole G H f u v) (leaf : ∀ y, H.Adj u y → y = v) (hxv : x ≠ v)
    (hx : G.Adj (f x) (f v)) (hxC : x ≠ u → x ∉ covC G H f u) :
    Sole G H ((Equiv.swap u x).trans f) u v := by
  by_cases hxu : x = u
  · subst hxu
    simpa using h
  have hC := hxC hxu
  have huv : u ≠ v := h.adj.ne
  have gu : (Equiv.swap u x).trans f u = f x := by simp
  have gx : (Equiv.swap u x).trans f x = f u := by simp
  have go : ∀ c, c ≠ u → c ≠ x → (Equiv.swap u x).trans f c = f c := fun c h1 h2 => by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨h.adj, by rw [gu, go v huv.symm hxv.symm]; exact hx, fun a b hab hG => ?_⟩
  by_cases au : a = u
  · subst au; rw [leaf b hab]
  by_cases bu : b = u
  · subst bu; rw [leaf a hab.symm, Sym2.eq_swap]
  have key : ∀ c, c ≠ u → H.Adj x c →
      ¬ G.Adj ((Equiv.swap u x).trans f x) ((Equiv.swap u x).trans f c) := by
    intro c hcu hxc hG
    rw [gx, go c hcu hxc.ne'] at hG
    exact hC (mem_covC.mpr ⟨c, hG, hxc.symm⟩)
  by_cases ax : a = x
  · subst ax; exact absurd hG (key b bu hab)
  by_cases bx : b = x
  · subst bx; exact absurd hG.symm (key a au hab.symm)
  rw [go a au ax, go b bu bx] at hG
  have := h.uniq a b hab hG
  rw [Sym2.eq_iff] at this
  rcases this with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e au
  · exact absurd e bu

/-- Exchange the leaf `u` with its parent `v`. -/
lemma Sole.reverse {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v : α}
    (h : Sole G H f u v) (leaf : ∀ y, H.Adj u y → y = v) (hv : v ∉ covC G H f u) :
    Sole G H ((Equiv.swap u v).trans f) u v := by
  have gu : (Equiv.swap u v).trans f u = f v := by simp
  have gv : (Equiv.swap u v).trans f v = f u := by simp
  have go : ∀ c, c ≠ u → c ≠ v → (Equiv.swap u v).trans f c = f c := fun c h1 h2 => by
    simp [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨h.adj, by rw [gu, gv]; exact h.conf.symm, fun a b hab hG => ?_⟩
  by_cases au : a = u
  · subst au; rw [leaf b hab]
  by_cases bu : b = u
  · subst bu; rw [leaf a hab.symm, Sym2.eq_swap]
  have key : ∀ c, c ≠ u → H.Adj v c →
      ¬ G.Adj ((Equiv.swap u v).trans f v) ((Equiv.swap u v).trans f c) := by
    intro c hcu hvc hG
    rw [gv, go c hcu hvc.ne'] at hG
    exact hv (mem_covC.mpr ⟨c, hG, hvc.symm⟩)
  by_cases av : a = v
  · subst av; exact absurd hG (key b bu hab)
  by_cases bv : b = v
  · subst bv; exact absurd hG.symm (key a au hab.symm)
  rw [go a au av, go b bu bv] at hG
  have := h.uniq a b hab hG
  rw [Sym2.eq_iff] at this
  rcases this with ⟨e, _⟩ | ⟨_, e⟩
  · exact absurd e au
  · exact absurd e bu

lemma covT_swap (G : SimpleGraph β) (f : α ≃ β) (u x y z : α) (h : Equiv.swap u x y = z) :
    ∀ w, w ∈ covT G ((Equiv.swap u x).trans f) y ↔ Equiv.swap u x w ∈ covT G f z := by
  intro w
  rw [mem_covT, mem_covT, Equiv.trans_apply, Equiv.trans_apply, h]

/-- A set of labels containing both or neither of `u`, `x` is preserved by their exchange. -/
lemma swap_mem_iff {s : Finset α} {u x : α} (h : u ∈ s ↔ x ∈ s) (w : α) :
    Equiv.swap u x w ∈ s ↔ w ∈ s := by
  rcases eq_or_ne w u with rfl | hu
  · rw [Equiv.swap_apply_left]; exact h.symm
  rcases eq_or_ne w x with rfl | hx
  · rw [Equiv.swap_apply_right]; exact h
  rw [Equiv.swap_apply_of_ne_of_ne hu hx]

/-! ## The state of a moved leaf -/

/-- The equalities forced by a sole conflict at a leaf. -/
structure LeafState (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u v : α) : Prop where
  cardT : (covT G f u).card = G.maxDegree
  cardD : (covT G f v).card = G.maxDegree
  memC : ∀ x, x ∈ covC G H f u ↔ (x ∉ covT G f v ∧ x ≠ v) ∨ x = u
  disj : ∀ t ∈ covT G f u, ∀ t' ∈ covT G f u, ∀ w, H.Adj t w → H.Adj t' w → t = t'
  sum : ∑ t ∈ covT G f u, H.degree t + G.maxDegree = Fintype.card α
  maxT : ∀ x ∉ covT G f u, ∀ t ∈ covT G f u, H.degree x ≤ H.degree t
  posT : ∀ t ∈ covT G f u, 1 ≤ H.degree t

lemma Sole.leafState {G : SimpleGraph β} {H : SimpleGraph α} {f : α ≃ β} {u v : α}
    (h : Sole G H f u v) (leaf : ∀ y, H.Adj u y → y = v) (hno : ¬ Packs G H)
    (hS : topSum H G.maxDegree + G.maxDegree = Fintype.card α)
    (hsupp : Fintype.card α < (univ.filter (fun x => 1 ≤ H.degree x)).card + G.maxDegree) :
    LeafState G H f u v := by
  set b := G.maxDegree with hb
  have hB : covB G H f u = covT G f v := by
    ext x
    rw [mem_covB, mem_covT]
    constructor
    · rintro ⟨a, ha, hG⟩
      rw [leaf a ha] at hG
      exact hG.symm
    · exact fun hG => ⟨v, h.adj, hG.symm⟩
  have h1 := h.card_le hno
  have hDb : (covT G f v).card ≤ b := (card_covT_le G f v).trans (G.degree_le_maxDegree _)
  have hTb : (covT G f u).card ≤ b := (card_covT_le G f u).trans (G.degree_le_maxDegree _)
  have hC := card_covC_le G H f u
  have hTS := le_topSum H hTb
  rw [hB] at h1
  have eD : (covT G f v).card = b := by omega
  have eC : (covC G H f u).card = ∑ t ∈ covT G f u, H.degree t := by omega
  have eS : ∑ t ∈ covT G f u, H.degree t = topSum H b := by omega
  have eT : (covT G f u).card = b := by
    by_contra hne
    have hlt : (covT G f u).card < b := by omega
    have : ∃ x ∉ covT G f u, 1 ≤ H.degree x := by
      by_contra hc
      push Not at hc
      have h2 : univ.filter (fun x => 1 ≤ H.degree x) ⊆ covT G f u := fun x hx => by
        by_contra hxT
        have := hc x hxT
        have := (mem_filter.mp hx).2
        omega
      have h3 : (univ.filter (fun x => 1 ≤ H.degree x)).card
          ≤ ∑ t ∈ covT G f u, H.degree t := by
        refine (card_eq_sum_ones _).trans_le ?_
        exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans (sum_le_sum_of_subset h2)
      omega
    obtain ⟨x, hx, hdx⟩ := this
    have := sum_degree_lt_topSum hlt hx hdx
    omega
  have hmax : ∀ x ∉ covT G f u, ∀ t ∈ covT G f u, H.degree x ≤ H.degree t := by
    intro x hx t ht
    by_contra hc
    have hxe : x ∉ (covT G f u).erase t := fun h => hx (mem_of_mem_erase h)
    have h2 := le_topSum H (s := insert x ((covT G f u).erase t)) (k := b) (by
      rw [card_insert_of_notMem hxe, card_erase_add_one ht, eT])
    rw [sum_insert hxe] at h2
    have h3 := sum_erase_add _ (fun y => H.degree y) ht
    omega
  have hpos : ∀ t ∈ covT G f u, 1 ≤ H.degree t := by
    intro t ht
    by_contra hc
    have h2 : univ.filter (fun x => 1 ≤ H.degree x) ⊆ covT G f u := fun x hx => by
      by_contra hxT
      have := hmax x hxT t ht
      have := (mem_filter.mp hx).2
      omega
    have h3 : (univ.filter (fun x => 1 ≤ H.degree x)).card
        ≤ ∑ t ∈ covT G f u, H.degree t := by
      refine (card_eq_sum_ones _).trans_le ?_
      exact (sum_le_sum fun x hx => (mem_filter.mp hx).2).trans (sum_le_sum_of_subset h2)
    omega
  have hvD : v ∉ covT G f v := fun h => G.irrefl (mem_covT.mp h)
  have huD : u ∈ covT G f v := mem_covT.mpr h.conf.symm
  have huC : u ∈ covC G H f u := (mem_inter.mp h.u_mem).2
  have hsub : univ.erase v ⊆ covT G f v ∪ covC G H f u := by
    intro x hx
    rw [mem_union, ← hB]
    exact h.cover hno (ne_of_mem_erase hx)
  have h2 := card_le_card hsub
  rw [card_erase_of_mem (mem_univ _), card_univ] at h2
  have h3 := card_union_add_card_inter (covT G f v) (covC G H f u)
  have h4 : 0 < (covT G f v ∩ covC G H f u).card :=
    card_pos.mpr ⟨u, mem_inter.mpr ⟨huD, huC⟩⟩
  have hun : univ.erase v = covT G f v ∪ covC G H f u :=
    eq_of_subset_of_card_le hsub (by
      rw [card_erase_of_mem (mem_univ _), card_univ]; omega)
  have hint : covT G f v ∩ covC G H f u = {u} := by
    refine (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_inter.mpr ⟨huD, huC⟩))
      ?_).symm
    rw [card_singleton]
    omega
  refine ⟨eT, eD, fun x => ?_, ?_, by omega, hmax, hpos⟩
  · constructor
    · intro hx
      by_cases hxu : x = u
      · exact Or.inr hxu
      refine Or.inl ⟨fun hxD => hxu ?_, fun e => ?_⟩
      · exact mem_singleton.mp (hint ▸ mem_inter.mpr ⟨hxD, hx⟩)
      · have : x ∈ univ.erase v := hun ▸ mem_union_right _ hx
        exact ne_of_mem_erase this e
    · rintro (⟨hxD, hxv⟩ | rfl)
      · have : x ∈ covT G f v ∪ covC G H f u := hun ▸ mem_erase.mpr ⟨hxv, mem_univ _⟩
        exact (mem_union.mp this).resolve_left hxD
      · exact huC
  · have h5 := pairwise_of_card_biUnion (covT G f u) (fun t => H.neighborFinset t) (by
      simp only [card_neighborFinset_eq_degree]
      exact eC.ge)
    exact fun t ht t' ht' w hw hw' => h5 t ht t' ht' w ((mem_neighborFinset _ _ _).mpr hw)
      ((mem_neighborFinset _ _ _).mpr hw')

/-- What we know when there are fewer than `b` vertices of degree at least two (the set `R`):
they are the centres of stars, and the mates of the remaining vertices are prescribed. -/
structure FewState (G : SimpleGraph β) (H : SimpleGraph α) (f : α ≃ β) (u v : α) (R : Finset α) :
    Prop where
  sub : ∀ t ∈ R, t ≠ v → t ∈ covT G f v
  mates : ∀ y ∈ covT G f v, y ∉ R → ∀ z, z ∈ covT G f y ↔ Equiv.swap u y z ∈ covT G f u
  adj : ∀ t ∈ R, ∀ a, a ∈ covT G f v ∨ a = v → a ≠ t → G.Adj (f t) (f a)

/-! ## The core of the argument -/

set_option maxHeartbeats 2000000 in
-- one long case analysis sharing the same placement and its exchanges

/-- An edge-minimal obstruction with a vertex of degree at least two belongs to the star
family. -/
lemma core {G : SimpleGraph β} {H : SimpleGraph α} (hcard : Fintype.card α = Fintype.card β)
    (hf1 : IsDegenerate H 1) (hb2 : 2 ≤ G.maxDegree)
    (hS : topSum H G.maxDegree + G.maxDegree = Fintype.card α)
    (hsupp : Fintype.card α < (univ.filter (fun x => 1 ≤ H.degree x)).card + G.maxDegree)
    (hno : ¬ Packs G H) {u v : α} (huv : H.Adj u v) (hu1 : H.degree u = 1) (hv2 : 2 ≤ H.degree v)
    (hmin : Packs G (H.deleteEdges {s(u, v)})) :
    IsCliqueUnion G G.maxDegree ∧ 2 * (G.maxDegree + 1) ≤ Fintype.card α ∧
      ∃ c, H.degree c = Fintype.card α - 2 * G.maxDegree + 1 ∧ (∀ x, x ≠ c → H.degree x = 1) := by
  set b := G.maxDegree with hb
  set n := Fintype.card α with hn
  have hGb : ∀ p, G.degree p ≤ b := G.degree_le_maxDegree
  have leaf : ∀ y, H.Adj u y → y = v := by
    intro y hy
    rw [← card_neighborFinset_eq_degree] at hu1
    exact card_le_one.mp hu1.le y ((mem_neighborFinset _ _ _).mpr hy) v
      ((mem_neighborFinset _ _ _).mpr huv)
  obtain ⟨f, hsole⟩ := exists_sole hno huv hmin
  have state : ∀ g : α ≃ β, Sole G H g u v → LeafState G H g u v := fun g hg =>
    hg.leafState leaf hno hS hsupp
  set D := covT G f v with hD
  set T := covT G f u with hT
  have S := state f hsole
  have huD : u ∈ D := mem_covT.mpr hsole.conf.symm
  have hvD : v ∉ D := fun h => G.irrefl (mem_covT.mp h)
  have hvT : v ∈ T := mem_covT.mpr hsole.conf
  have huT : u ∉ T := fun h => G.irrefl (mem_covT.mp h)
  have hDc : D.card = b := S.cardD
  have hTc : T.card = b := S.cardT
  have hvC : v ∉ covC G H f u := by
    rw [S.memC, not_or]
    exact ⟨fun h => h.2 rfl, huv.ne'⟩
  have hDC : ∀ x ∈ D, x ≠ u → x ∉ covC G H f u := fun x hx hxu => by
    rw [S.memC, not_or]
    exact ⟨fun h => h.1 hx, hxu⟩
  have memN : ∀ w, w ∈ covC G H f u ↔ ∃ t ∈ T, H.Adj t w := fun w => by
    rw [mem_covC]
    exact ⟨fun ⟨t, h1, h2⟩ => ⟨t, mem_covT.mpr h1, h2⟩,
      fun ⟨t, h1, h2⟩ => ⟨t, mem_covT.mp h1, h2⟩⟩
  have mv : ∀ y ∈ D, Sole G H ((Equiv.swap u y).trans f) u v := fun y hy =>
    hsole.move leaf (fun e => hvD (e ▸ hy)) (mem_covT.mp hy).symm (hDC y hy)
  -- after `mv`, the positions next to `v` and the set `C` are unchanged
  have mvD : ∀ y ∈ D, covT G ((Equiv.swap u y).trans f) v = D := by
    intro y hy
    ext w
    have hyv : y ≠ v := fun e => hvD (e ▸ hy)
    rw [covT_swap G f u y v v (Equiv.swap_apply_of_ne_of_ne huv.ne' hyv.symm)]
    exact swap_mem_iff (iff_of_true huD hy) w
  have mvC : ∀ y ∈ D, covC G H ((Equiv.swap u y).trans f) u = covC G H f u := by
    intro y hy
    ext w
    rw [(state _ (mv y hy)).memC, S.memC, mvD y hy]
  have memTy : ∀ y z, z ∈ covT G ((Equiv.swap u y).trans f) u ↔ Equiv.swap u y z ∈ covT G f y :=
    fun y z => covT_swap G f u y u y (Equiv.swap_apply_left _ _) z
  set R := univ.filter (fun x => 2 ≤ H.degree x) with hR
  have memR : ∀ x, x ∈ R ↔ 2 ≤ H.degree x := fun x => by simp [hR]
  have hvR : v ∈ R := (memR v).mpr hv2
  have huR : u ∉ R := by rw [memR]; omega
  -- `T` contains the non-leaves, or consists of non-leaves
  have manyT : b ≤ R.card → ∀ g : α ≃ β, Sole G H g u v → ∀ t ∈ covT G g u, t ∈ R := by
    intro hRb g hg t ht
    rw [memR]
    by_contra hc
    have : ¬ R ⊆ covT G g u := by
      intro hsub
      have h1 : R ⊆ (covT G g u).erase t := fun x hx =>
        mem_erase.mpr ⟨fun e => hc ((memR t).mp (e ▸ hx)), hsub hx⟩
      have h2 := card_le_card h1
      have h3 := card_erase_add_one ht
      rw [(state g hg).cardT] at h3
      omega
    obtain ⟨x, hxR, hxT⟩ := not_subset.mp this
    have := (state g hg).maxT x hxT t ht
    have := (memR x).mp hxR
    omega
  have fewT : R.card < b → ∀ g : α ≃ β, Sole G H g u v → R ⊆ covT G g u := by
    intro hRb g hg x hx
    by_contra hxT
    have h1 : covT G g u ⊆ R.erase x := fun t ht => by
      refine mem_erase.mpr ⟨fun e => hxT (e ▸ ht), (memR t).mpr ?_⟩
      have := (state g hg).maxT x hxT t ht
      have := (memR x).mp hx
      omega
    have h2 := card_le_card h1
    have h3 := card_erase_add_one hx
    rw [(state g hg).cardT] at h2
    omega
  -- the facts about few non-leaves, for every state
  have few : R.card < b → ∀ g : α ≃ β, Sole G H g u v → FewState G H g u v R := by
    intro hRb g hg
    have Sg := state g hg
    set Dg := covT G g v with hDg
    have huDg : u ∈ Dg := mem_covT.mpr hg.conf.symm
    have hvDg : v ∉ Dg := fun h => G.irrefl (mem_covT.mp h)
    have hvCg : v ∉ covC G H g u := by
      rw [Sg.memC, not_or]
      exact ⟨fun h => h.2 rfl, huv.ne'⟩
    have hDCg : ∀ x ∈ Dg, x ≠ u → x ∉ covC G H g u := fun x hx hxu => by
      rw [Sg.memC, not_or]
      exact ⟨fun h => h.1 hx, hxu⟩
    have mvg : ∀ y ∈ Dg, Sole G H ((Equiv.swap u y).trans g) u v := fun y hy =>
      hg.move leaf (fun e => hvDg (e ▸ hy)) (mem_covT.mp hy).symm (hDCg y hy)
    have sub : ∀ t ∈ R, t ≠ v → t ∈ Dg := by
      intro t ht htv
      have h1 := fewT hRb _ (hg.reverse leaf hvCg) ht
      rw [covT_swap G g u v u v (Equiv.swap_apply_left _ _)] at h1
      have htu : t ≠ u := fun e => huR (e ▸ ht)
      rwa [Equiv.swap_apply_of_ne_of_ne htu htv] at h1
    set W := univ.filter (fun w => w ∉ Dg ∧ w ≠ v ∧ ∀ t ∈ R, ¬ H.Adj t w) with hW
    -- the set `T` of any state with the same `D` is `R` together with the mates of `W`
    have char : ∀ g' : α ≃ β, Sole G H g' u v → covT G g' v = Dg → ∀ z,
        z ∈ covT G g' u ↔ z ∈ R ∨ ∃ w ∈ W, H.Adj z w := by
      intro g' hg' hD' z
      have S' := state g' hg'
      have hR' := fewT hRb g' hg'
      have huRv : ∀ t ∈ R, H.Adj t u → t = v := fun t _ h => leaf t h.symm
      constructor
      · intro hz
        by_cases hzR : z ∈ R
        · exact Or.inl hzR
        refine Or.inr ?_
        have hz1 := S'.posT z hz
        obtain ⟨w, hzw⟩ := (H.degree_pos_iff_exists_adj z).mp (by omega)
        have hwC : w ∈ covC G H g' u := mem_covC.mpr ⟨z, mem_covT.mp hz, hzw⟩
        have hwR : ∀ t ∈ R, ¬ H.Adj t w := fun t ht htw =>
          hzR (S'.disj t (hR' ht) z hz w htw hzw ▸ ht)
        rw [S'.memC, hD'] at hwC
        rcases hwC with ⟨h1, h2⟩ | rfl
        · exact ⟨w, mem_filter.mpr ⟨mem_univ _, h1, h2, hwR⟩, hzw⟩
        · exact absurd (huv.symm) (hwR v hvR)
      · rintro (hzR | ⟨w, hw, hzw⟩)
        · exact hR' hzR
        obtain ⟨_, hwD, hwv, hwR⟩ := mem_filter.mp hw
        have hwC : w ∈ covC G H g' u := by
          rw [S'.memC, hD']
          exact Or.inl ⟨hwD, hwv⟩
        obtain ⟨t, ht, htw⟩ := mem_covC.mp hwC
        have hwR' : w ∉ R := fun h => hwD (sub w h hwv)
        have htz : z = t := by
          have hw1 : H.degree w ≤ 1 := by
            have := (memR w).not.mp hwR'
            omega
          rw [← card_neighborFinset_eq_degree] at hw1
          exact card_le_one.mp hw1 z ((mem_neighborFinset _ _ _).mpr hzw.symm) t
            ((mem_neighborFinset _ _ _).mpr htw.symm)
        rw [htz]
        exact mem_covT.mpr ht
    have mates : ∀ y ∈ Dg, y ∉ R → ∀ z, z ∈ covT G g y ↔ Equiv.swap u y z ∈ covT G g u := by
      intro y hy hyR z
      have hyv : y ≠ v := fun e => hvDg (e ▸ hy)
      have hD' : covT G ((Equiv.swap u y).trans g) v = Dg := by
        ext w
        rw [covT_swap G g u y v v (Equiv.swap_apply_of_ne_of_ne huv.ne' hyv.symm)]
        exact swap_mem_iff (iff_of_true huDg hy) w
      have h1 : ∀ w, w ∈ covT G ((Equiv.swap u y).trans g) u ↔ w ∈ covT G g u := fun w => by
        rw [char _ (mvg y hy) hD', char g hg rfl]
      have h2 := covT_swap G g u y u y (Equiv.swap_apply_left _ _) (Equiv.swap u y z)
      rw [Equiv.swap_apply_self] at h2
      exact h2.symm.trans (h1 _)
    refine ⟨sub, mates, fun t ht a ha hat => ?_⟩
    have htR := fewT hRb g hg ht
    have htu : t ≠ u := fun e => huR (e ▸ ht)
    have key : ∀ y ∈ Dg, y ∉ R → G.Adj (g t) (g y) := by
      intro y hy hyR
      have hty : t ≠ y := fun e => hyR (e ▸ ht)
      have : t ∈ covT G g y := by
        rw [mates y hy hyR, Equiv.swap_apply_of_ne_of_ne htu hty]
        exact htR
      exact (mem_covT.mp this).symm
    rcases ha with ha | rfl
    swap
    · by_cases htv : t = a
      · exact absurd htv.symm hat
      exact (mem_covT.mp (sub t ht htv))
        |>.symm
    by_cases haR : a ∈ R
    swap
    · exact key a ha haR
    by_cases htv : t = v
    · subst htv
      exact mem_covT.mp ha
    have htD := sub t ht htv
    have h1 := fewT hRb _ (mvg t htD) haR
    rw [covT_swap G g u t u t (Equiv.swap_apply_left _ _)] at h1
    have hau : a ≠ u := fun e => huR (e ▸ haR)
    rw [Equiv.swap_apply_of_ne_of_ne hau hat] at h1
    exact mem_covT.mp h1
  -- the labels whose neighbourhood positions are determined
  set D' := D.filter (fun y => b ≤ R.card ∨ y ∉ R) with hD'
  have huD' : u ∈ D' := mem_filter.mpr ⟨huD, Or.inr huR⟩
  have hNy : ∀ y ∈ D', ∀ z, z ∈ covT G f y ↔ Equiv.swap u y z ∈ T := by
    intro y hy z
    obtain ⟨hyD, hy'⟩ := mem_filter.mp hy
    by_cases hRb : b ≤ R.card
    swap
    · exact (few (not_le.mp hRb) f hsole).mates y hyD (hy'.resolve_left hRb) z
    have hg := mv y hyD
    have Sg := state _ hg
    have hTy : covT G ((Equiv.swap u y).trans f) u = T := by
      refine hf1.cover_unique (fun a ha => (memR a).mp (manyT hRb _ hg a ha))
        (fun a ha => (memR a).mp (manyT hRb f hsole a ha)) Sg.disj S.disj fun w => ?_
      have h1 : w ∈ covC G H ((Equiv.swap u y).trans f) u ↔ w ∈ covC G H f u := by
        rw [mvC y hyD]
      rw [mem_covC, mem_covC] at h1
      have h3 : (∃ t ∈ T, H.Adj t w) ↔ ∃ t, G.Adj (f u) (f t) ∧ H.Adj t w :=
        exists_congr fun t => and_congr_left' mem_covT
      have h4 : (∃ t ∈ covT G ((Equiv.swap u y).trans f) u, H.Adj t w) ↔
          ∃ t, G.Adj ((Equiv.trans (Equiv.swap u y) f) u)
            ((Equiv.trans (Equiv.swap u y) f) t) ∧ H.Adj t w :=
        exists_congr fun t => and_congr_left' mem_covT
      exact h4.trans (h1.trans h3.symm)
    have h2 := memTy y (Equiv.swap u y z)
    rw [hTy, Equiv.swap_apply_self] at h2
    exact h2.symm
  have dich : (∀ y ∈ D', y ∉ T) ∨ (∀ z ∈ D', z ≠ u → z ∈ T) := by
    by_contra hc
    rw [not_or] at hc
    obtain ⟨h1, h2⟩ := hc
    push Not at h1 h2
    obtain ⟨y, hy, hyT⟩ := h1
    obtain ⟨z, hz, hzu, hzT⟩ := h2
    have hyu : y ≠ u := fun e => huT (e ▸ hyT)
    have hyz : y ≠ z := fun e => hzT (e ▸ hyT)
    have h3 : y ∈ covT G f z := by
      rw [hNy z hz, Equiv.swap_apply_of_ne_of_ne hyu hyz]
      exact hyT
    have h4 : z ∈ covT G f y := mem_covT.mpr (mem_covT.mp h3).symm
    rw [hNy y hy, Equiv.swap_apply_of_ne_of_ne hzu hyz.symm] at h4
    exact hzT h4
  -- the neighbourhood of `v` in `H` avoids `D`
  have hNvD : ∀ w, H.Adj v w → w ∈ D → w = u := by
    intro w hvw hwD
    by_contra hwu
    exact hDC w hwD hwu ((memN w).mpr ⟨v, hvT, hvw⟩)
  have hCmem : ∀ w, w ∈ covC G H f u ↔ (w ∉ D ∧ w ≠ v) ∨ w = u := S.memC
  -- the reversed state
  have hrev := hsole.reverse leaf hvC
  set r := (Equiv.swap u v).trans f with hr
  have Sr := state r hrev
  have memTr : ∀ z, z ∈ covT G r u ↔ Equiv.swap u v z ∈ D := fun z =>
    covT_swap G f u v u v (Equiv.swap_apply_left _ _) z
  have memDr : ∀ z, z ∈ covT G r v ↔ Equiv.swap u v z ∈ T := fun z =>
    covT_swap G f u v v u (Equiv.swap_apply_right _ _) z
  have memTr' : ∀ z, z ∈ covT G r u ↔ (z ∈ D ∧ z ≠ u) ∨ z = v := by
    intro z
    rw [memTr]
    by_cases h1 : z = u
    · subst h1
      rw [Equiv.swap_apply_left]
      exact iff_of_false hvD (by simp [huv.ne])
    by_cases h2 : z = v
    · subst h2
      rw [Equiv.swap_apply_right]
      exact iff_of_true huD (Or.inr rfl)
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [h1, h2]
  have memDr' : ∀ z, z ∈ covT G r v ↔ (z ∈ T ∧ z ≠ v) ∨ z = u := by
    intro z
    rw [memDr]
    by_cases h1 : z = u
    · subst h1
      rw [Equiv.swap_apply_left]
      exact iff_of_true hvT (Or.inr rfl)
    by_cases h2 : z = v
    · subst h2
      rw [Equiv.swap_apply_right]
      exact iff_of_false huT (by simp [huv.ne'])
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
    simp [h1, h2]
  obtain ⟨d, hdD, hdu⟩ : ∃ d ∈ D, d ≠ u := exists_mem_ne (by omega) u
  -- in the case `D' ∩ T = ∅` with many non-leaves we find a core in the forest
  have manyA : b ≤ R.card → (∀ y ∈ D', y ∉ T) → False := by
    intro hRb hA
    have hD'D : D' = D := by
      rw [hD', filter_true_of_mem]
      exact fun _ _ => Or.inl hRb
    rw [hD'D] at hA hNy
    set W := univ.filter (fun w => w ∉ D ∧ w ∉ T ∧ ¬ H.Adj v w) with hW
    have memW : ∀ w, w ∈ W ↔ w ∉ D ∧ w ∉ T ∧ ¬ H.Adj v w := fun w => by simp [hW]
    -- the sets `D \ {u}` of centres
    have hcD : ∀ x ∈ D, x ≠ u → 2 ≤ H.degree x ∧ x ∈ covT G r u := by
      intro x hx hxu
      have h1 : x ∈ covT G r u := (memTr' x).mpr (Or.inl ⟨hx, hxu⟩)
      exact ⟨(memR x).mp (manyT hRb r hrev x h1), h1⟩
    have hnbD : ∀ x ∈ D, x ≠ u → ∀ w, H.Adj x w → (w ∈ D ∧ w ≠ u) ∨ w ∈ W := by
      intro x hx hxu w hxw
      have hxr := (hcD x hx hxu).2
      have hwC : w ∈ covC G H r u := mem_covC.mpr ⟨x, mem_covT.mp hxr, hxw⟩
      have hvr : v ∈ covT G r u := (memTr' v).mpr (Or.inr rfl)
      have hxv : x ≠ v := fun e => hvD (e ▸ hx)
      have hNv : ¬ H.Adj v w := fun h => hxv (Sr.disj x hxr v hvr w hxw h)
      have hwu : w ≠ u := fun e => hNv (e ▸ huv.symm)
      have hwT : w ∉ T := by
        intro hwT
        rw [Sr.memC, memDr'] at hwC
        rcases hwC with ⟨h1, h2⟩ | h
        · exact h1 (Or.inl ⟨hwT, h2⟩)
        · exact hwu h
      by_cases hwD : w ∈ D
      · exact Or.inl ⟨hwD, hwu⟩
      · exact Or.inr ((memW w).mpr ⟨hwD, hwT, hNv⟩)
    have hcT : ∀ x ∈ T, x ≠ v → 2 ≤ H.degree x := fun x hx _ =>
      (memR x).mp (manyT hRb f hsole x hx)
    have hnbT : ∀ x ∈ T, x ≠ v → ∀ w, H.Adj x w → (w ∈ T ∧ w ≠ v) ∨ w ∈ W := by
      intro x hx hxv w hxw
      have hNv : ¬ H.Adj v w := fun h => hxv (S.disj x hx v hvT w hxw h)
      have hwC : w ∈ covC G H f u := (memN w).mpr ⟨x, hx, hxw⟩
      have hwu : w ≠ u := fun e => hNv (e ▸ huv.symm)
      have hwD : w ∉ D ∧ w ≠ v := ((hCmem w).mp hwC).resolve_right hwu
      by_cases hwT : w ∈ T
      · exact Or.inl ⟨hwT, hwD.2⟩
      · exact Or.inr ((memW w).mpr ⟨hwD.1, hwT, hNv⟩)
    have two : ∀ x, 2 ≤ H.degree x → ∃ y z, H.Adj x y ∧ H.Adj x z ∧ y ≠ z := by
      intro x hx
      rw [← card_neighborFinset_eq_degree] at hx
      obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hx
      exact ⟨y, z, (mem_neighborFinset _ _ _).mp hy, (mem_neighborFinset _ _ _).mp hz, hyz⟩
    refine hf1.no_core (D.erase u ∪ T.erase v ∪ W)
      ⟨d, mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨hdu, hdD⟩))⟩ fun x hx => ?_
    have inD : ∀ w, w ∈ D → w ≠ u → w ∈ D.erase u ∪ T.erase v ∪ W := fun w h1 h2 =>
      mem_union_left _ (mem_union_left _ (mem_erase.mpr ⟨h2, h1⟩))
    have inT : ∀ w, w ∈ T → w ≠ v → w ∈ D.erase u ∪ T.erase v ∪ W := fun w h1 h2 =>
      mem_union_left _ (mem_union_right _ (mem_erase.mpr ⟨h2, h1⟩))
    have inW : ∀ w, w ∈ W → w ∈ D.erase u ∪ T.erase v ∪ W := fun w h => mem_union_right _ h
    rw [mem_union, mem_union, mem_erase, mem_erase] at hx
    rcases hx with (⟨hxu, hx⟩ | ⟨hxv, hx⟩) | hx
    · obtain ⟨y, z, hy, hz, hyz⟩ := two x (hcD x hx hxu).1
      have m : ∀ w, H.Adj x w → w ∈ D.erase u ∪ T.erase v ∪ W := fun w hw =>
        (hnbD x hx hxu w hw).elim (fun h => inD w h.1 h.2) (inW w)
      exact ⟨y, m y hy, z, m z hz, hy, hz, hyz⟩
    · obtain ⟨y, z, hy, hz, hyz⟩ := two x (hcT x hx hxv)
      have m : ∀ w, H.Adj x w → w ∈ D.erase u ∪ T.erase v ∪ W := fun w hw =>
        (hnbT x hx hxv w hw).elim (fun h => inT w h.1 h.2) (inW w)
      exact ⟨y, m y hy, z, m z hz, hy, hz, hyz⟩
    · obtain ⟨hxD, hxT, hxv⟩ := (memW x).mp hx
      have hxv' : x ≠ v := fun e => hxT (e ▸ hvT)
      have hxu : x ≠ u := fun e => hxD (e ▸ huD)
      have hxC : x ∈ covC G H f u := (hCmem x).mpr (Or.inl ⟨hxD, hxv'⟩)
      obtain ⟨t, ht, htx⟩ := (memN x).mp hxC
      have htv : t ≠ v := fun e => hxv (e ▸ htx)
      have hxCr : x ∈ covC G H r u := by
        rw [Sr.memC, memDr']
        refine Or.inl ⟨fun h => ?_, hxv'⟩
        rcases h with h | h
        · exact hxT h.1
        · exact hxu h
      obtain ⟨t', ht', htx'⟩ := mem_covC.mp hxCr
      have ht'D : t' ∈ D ∧ t' ≠ u := by
        rcases (memTr' t').mp (mem_covT.mpr ht') with h | h
        · exact h
        · exact absurd (h ▸ htx') hxv
      refine ⟨t, inT t ht htv, t', inD t' ht'D.1 ht'D.2, htx.symm, htx'.symm, fun e => ?_⟩
      exact hA t' ht'D.1 (e ▸ ht)
  -- in the case `D' ∩ T = ∅` with few non-leaves we find a packing
  have fewA : R.card < b → (∀ y ∈ D', y ∉ T) → False := by
    intro hRb hA
    have F := few hRb f hsole
    have Fr := few hRb r hrev
    have hRT := fewT hRb f hsole
    have memD' : ∀ y, y ∈ D' ↔ y ∈ D ∧ y ∉ R := fun y => by
      rw [hD', mem_filter]
      simp [not_le.mpr hRb]
    set W := univ.filter (fun w => w ∉ D ∧ w ≠ v ∧ ∀ t ∈ R, ¬ H.Adj t w) with hW
    have memW : ∀ w, w ∈ W ↔ w ∉ D ∧ w ≠ v ∧ ∀ t ∈ R, ¬ H.Adj t w := fun w => by simp [hW]
    set Z := T \ R with hZ
    have leafZ : ∀ z ∈ Z, H.degree z = 1 := fun z hz => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp hz
      have := S.posT z h1
      have := (memR z).not.mp h2
      omega
    have hRD : ∀ t ∈ R, t ≠ v → t ∈ D := F.sub
    -- every vertex of `W` has a unique neighbour, which lies in `Z`
    have Wmate : ∀ w ∈ W, H.degree w = 1 ∧ ∃ z ∈ Z, H.Adj z w := by
      intro w hw
      obtain ⟨hwD, hwv, hwR⟩ := (memW w).mp hw
      have hwC : w ∈ covC G H f u := (hCmem w).mpr (Or.inl ⟨hwD, hwv⟩)
      obtain ⟨t, ht, htw⟩ := (memN w).mp hwC
      have htR : t ∉ R := fun h => hwR t h htw
      have hwR' : w ∉ R := fun h => hwD (hRD w h hwv)
      have h1 : 1 ≤ H.degree w := (H.degree_pos_iff_exists_adj w).mpr ⟨t, htw.symm⟩
      have h2 := (memR w).not.mp hwR'
      exact ⟨by omega, t, mem_sdiff.mpr ⟨ht, htR⟩, htw⟩
    have uniq : ∀ x, H.degree x = 1 → ∀ y y', H.Adj x y → H.Adj x y' → y = y' := by
      intro x hx y y' h1 h2
      rw [← card_neighborFinset_eq_degree] at hx
      exact card_le_one.mp hx.le y ((mem_neighborFinset _ _ _).mpr h1) y'
        ((mem_neighborFinset _ _ _).mpr h2)
    have Zmate : ∀ z ∈ Z, ∃ w ∈ W, H.Adj z w := by
      intro z hz
      obtain ⟨hzT, hzR⟩ := mem_sdiff.mp hz
      obtain ⟨w, hzw⟩ := (H.degree_pos_iff_exists_adj z).mp (by have := leafZ z hz; omega)
      have hwC : w ∈ covC G H f u := (memN w).mpr ⟨z, hzT, hzw⟩
      have hwR : ∀ t ∈ R, ¬ H.Adj t w := fun t ht htw =>
        hzR (S.disj t (hRT ht) z hzT w htw hzw ▸ ht)
      rcases (hCmem w).mp hwC with ⟨h1, h2⟩ | h
      · exact ⟨w, (memW w).mpr ⟨h1, h2, hwR⟩, hzw⟩
      · exact absurd (h ▸ huv.symm) (hwR v hvR)
    have hZc : Z.card + R.card = b := by
      rw [hZ, card_sdiff_of_subset hRT, hTc]
      have := card_le_card hRT
      omega
    have hZW : Z = W := by
      have hsub : Z ⊆ W := by
        intro z hz
        obtain ⟨hzT, hzR⟩ := mem_sdiff.mp hz
        obtain ⟨w, hw, hzw⟩ := Zmate z hz
        have hzD : z ∉ D := fun h => hA z ((memD' z).mpr ⟨h, hzR⟩) hzT
        refine (memW z).mpr ⟨hzD, fun e => hzR (e ▸ hvR), fun t ht htz => ?_⟩
        have := uniq z (leafZ z hz) _ _ hzw htz.symm
        exact ((memW w).mp hw).2.2 v hvR (by
          have hwR : w ∈ R := this ▸ ht
          have := (memR w).mp hwR
          have := (Wmate w hw).1
          omega)
      refine eq_of_subset_of_card_le hsub ?_
      have ex : ∀ w : W, ∃ z ∈ Z, H.Adj z w.1 := fun w => (Wmate w.1 w.2).2
      choose m hm1 hm2 using ex
      have := card_le_card_of_injOn (s := W.attach) (t := Z) m (fun w _ => hm1 w)
        (fun a _ b' _ e => Subtype.ext (uniq (m a) (leafZ _ (hm1 a)) _ _ (hm2 a)
          (e ▸ hm2 b')))
      rwa [card_attach] at this
    have WD : ∀ w ∈ W, w ∉ D ∧ w ≠ v := fun w hw => ⟨((memW w).mp hw).1, ((memW w).mp hw).2.1⟩
    have Wu : ∀ w ∈ W, w ≠ u := fun w hw e => (WD w hw).1 (e ▸ huD)
    have hTsplit : ∀ t ∈ T, t ∈ R ∨ t ∈ W := fun t ht => by
      by_cases h : t ∈ R
      · exact Or.inl h
      · exact Or.inr (hZW ▸ mem_sdiff.mpr ⟨ht, h⟩)
    obtain ⟨z0, hz0⟩ : Z.Nonempty := card_pos.mp (by omega)
    have hz0W : z0 ∈ W := hZW ▸ hz0
    -- only one non-leaf
    have hR1 : R = {v} := by
      refine eq_singleton_iff_unique_mem.mpr ⟨hvR, fun t ht => ?_⟩
      by_contra htv
      have htD := hRD t ht htv
      have htu : t ≠ u := fun e => huR (e ▸ ht)
      have htz : t ≠ z0 := fun e => (mem_sdiff.mp hz0).2 (e ▸ ht)
      have h1 : G.Adj (r t) (r z0) := Fr.adj t ht z0 (Or.inl ((memDr' z0).mpr
        (Or.inl ⟨(mem_sdiff.mp hz0).1, (WD z0 hz0W).2⟩))) htz.symm
      rw [hr, Equiv.trans_apply, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne htu htv,
        Equiv.swap_apply_of_ne_of_ne (Wu z0 hz0W) (WD z0 hz0W).2] at h1
      -- but all `b` neighbours of `t` already lie in `D ∪ {v}`
      have h2 : (insert v D).erase t ⊆ covT G f t := by
        intro a ha
        obtain ⟨hat, ha⟩ := mem_erase.mp ha
        rw [mem_insert] at ha
        exact mem_covT.mpr (F.adj t ht a ha.symm hat)
      have h3 : (insert v D).erase t = covT G f t := by
        refine eq_of_subset_of_card_le h2 ?_
        rw [card_erase_of_mem (mem_insert_of_mem htD), card_insert_of_notMem hvD, hDc]
        exact (card_covT_le G f t).trans (hGb _)
      have h4 : z0 ∈ covT G f t := mem_covT.mpr h1
      rw [← h3, mem_erase, mem_insert] at h4
      rcases h4.2 with h | h
      · exact (WD z0 hz0W).2 h
      · exact (WD z0 hz0W).1 h
    set P := D.erase u with hP
    have hPc : P.card + 1 = b := by rw [hP, card_erase_add_one huD, hDc]
    have hD'D : D' = D := by
      ext y
      rw [memD', hR1, mem_singleton]
      exact and_iff_left_of_imp fun hy e => hvD (e ▸ hy)
    rw [hD'D] at hA hNy
    have hZc' : Z.card + 1 = b := by rw [← hZc, hR1, card_singleton]
    have hTeq : T = insert v W := by
      ext t
      rw [mem_insert]
      constructor
      · intro ht
        rcases hTsplit t ht with h | h
        · exact Or.inl (mem_singleton.mp (hR1 ▸ h))
        · exact Or.inr h
      · rintro (rfl | h)
        · exact hvT
        · exact (mem_sdiff.mp (hZW ▸ h : t ∈ Z)).1
    have hvW : v ∉ W := fun h => (WD v h).2 rfl
    -- the vertices of `P` are matched among themselves
    have Pmate : ∀ p ∈ P, H.degree p = 1 ∧ ∀ q, H.Adj p q → q ∈ P := by
      intro p hp
      obtain ⟨hpu, hpD⟩ := mem_erase.mp hp
      have hpv : p ≠ v := fun e => hvD (e ▸ hpD)
      have hpr : p ∈ covT G r u := (memTr' p).mpr (Or.inl ⟨hpD, hpu⟩)
      have hpR : p ∉ R := by rw [hR1, mem_singleton]; exact hpv
      have hpT : p ∉ T := hA p hpD
      have hpd : H.degree p = 1 := by
        have h1 := Sr.posT p hpr
        have h2 := (memR p).not.mp hpR
        omega
      refine ⟨hpd, fun q hpq => ?_⟩
      have hqC : q ∈ covC G H r u := mem_covC.mpr ⟨p, mem_covT.mp hpr, hpq⟩
      have hvr : v ∈ covT G r u := (memTr' v).mpr (Or.inr rfl)
      have hNv : ¬ H.Adj v q := fun h => hpv (Sr.disj p hpr v hvr q hpq h)
      have hqu : q ≠ u := fun e => hNv (e ▸ huv.symm)
      rw [Sr.memC, memDr'] at hqC
      obtain ⟨hqT, hqv⟩ := hqC.resolve_right hqu
      have hqT' : q ∉ T := fun h => hqT (Or.inl ⟨h, hqv⟩)
      have hqD : q ∈ D := by
        by_contra hqD
        have hqW : q ∈ W := (memW q).mpr ⟨hqD, hqv, fun t ht => by
          rw [hR1, mem_singleton] at ht
          exact ht ▸ hNv⟩
        exact hqT' (hTeq ▸ mem_insert_of_mem hqW)
      exact mem_erase.mpr ⟨hqu, hqD⟩
    have Wclosed : ∀ w ∈ W, ∀ q, H.Adj w q → q ∈ W := by
      intro w hw q hwq
      obtain ⟨z, hz, hzw⟩ := (Wmate w hw).2
      have : z = q := uniq w (Wmate w hw).1 _ _ hzw.symm hwq
      exact this ▸ hZW ▸ hz
    have hPW : Disjoint P W := Finset.disjoint_left.mpr fun p hp hw =>
      (WD p hw).1 (mem_of_mem_erase hp)
    obtain ⟨w', hw', hzw'⟩ := Zmate z0 hz0
    have hz0d : H.degree z0 = 1 := leafZ z0 hz0
    have hpairsub : {z0, w'} ⊆ W := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      exacts [hz0W, hw']
    have hpair : ({z0, w'} : Finset α).card = 2 := card_pair hzw'.ne
    obtain ⟨l1, hl1, l2, hl2, hl⟩ : ∃ l1 ∈ H.neighborFinset v, ∃ l2 ∈ H.neighborFinset v,
        l1 ≠ l2 := one_lt_card.mp (by rw [card_neighborFinset_eq_degree]; omega)
    rw [mem_neighborFinset] at hl1 hl2
    have hlW : ∀ l, H.Adj v l → l ∉ W := fun l h hw => ((memW l).mp hw).2.2 v hvR h
    have hlP : ∀ l, H.Adj v l → l ∉ P := fun l h hp => by
      obtain ⟨hlu, hlD⟩ := mem_erase.mp hp
      exact hlu (hNvD l h hlD)
    set I₁ := insert z0 P with hI1
    set I₂ := insert v (insert l1 (insert l2 (W \ {z0, w'}))) with hI2
    have hz0P : z0 ∉ P := fun h => Finset.disjoint_left.mp hPW h hz0W
    have c1 : I₁.card = (D.map f.toEmbedding).card := by
      rw [hI1, card_insert_of_notMem hz0P, card_map, hPc, hDc]
    have hwsub := card_sdiff_add_card_eq_card hpairsub
    have hWc : W.card + 1 = b := hZW ▸ hZc'
    have hWc2 : 2 ≤ W.card := hpair ▸ card_le_card hpairsub
    have c2 : I₂.card = (T.map f.toEmbedding).card := by
      have m1 : l2 ∉ W \ {z0, w'} := fun h => hlW l2 hl2 (mem_sdiff.mp h).1
      have m2 : l1 ∉ insert l2 (W \ {z0, w'}) := by
        rw [mem_insert, not_or]
        exact ⟨hl, fun h => hlW l1 hl1 (mem_sdiff.mp h).1⟩
      have m3 : v ∉ insert l1 (insert l2 (W \ {z0, w'})) := by
        rw [mem_insert, mem_insert, not_or, not_or]
        exact ⟨hl1.ne, hl2.ne, fun h => hvW (mem_sdiff.mp h).1⟩
      rw [hI2, card_insert_of_notMem m3, card_insert_of_notMem m2, card_insert_of_notMem m1,
        card_map, hTc]
      omega
    have mI2 : ∀ y ∈ I₂, y = v ∨ H.Adj v y ∨ (y ∈ W ∧ y ≠ z0 ∧ y ≠ w') := by
      intro y hy
      rw [hI2, mem_insert, mem_insert, mem_insert, mem_sdiff, mem_insert, mem_singleton,
        not_or] at hy
      rcases hy with rfl | rfl | rfl | h
      exacts [Or.inl rfl, Or.inr (Or.inl hl1), Or.inr (Or.inl hl2), Or.inr (Or.inr h)]
    have h12 : ∀ x ∈ I₁, ∀ y ∈ I₂, ¬ H.Adj x y := by
      intro x hx y hy hxy
      rw [hI1, mem_insert] at hx
      rcases hx with rfl | hx
      · have e : y = w' := uniq _ hz0d _ _ hxy hzw'
        rcases mI2 y hy with h | h | h
        · exact (WD w' hw').2 (e.symm.trans h)
        · exact hlW y h (e ▸ hw')
        · exact h.2.2 e
      · have hyP := (Pmate x hx).2 y hxy
        rcases mI2 y hy with h | h | h
        · exact hvD (h ▸ mem_of_mem_erase hyP)
        · exact hlP y h hyP
        · exact Finset.disjoint_left.mp hPW hyP h.1
    have hdisj : Disjoint I₁ I₂ := by
      rw [Finset.disjoint_left]
      intro x hx hx2
      rw [hI1, mem_insert] at hx
      rcases mI2 x hx2 with h | h | h
      · rcases hx with hx | hx
        · exact (WD z0 hz0W).2 (hx.symm.trans h)
        · exact hvD (h ▸ mem_of_mem_erase hx)
      · rcases hx with hx | hx
        · exact hlW x h (hx ▸ hz0W)
        · exact hlP x h hx
      · rcases hx with hx | hx
        · exact h.2.1 hx
        · exact Finset.disjoint_left.mp hPW hx h.1
    -- `D` and `T` form a component `K_{b,b}`
    have DT : ∀ y ∈ D, covT G f y = T := by
      intro y hy
      ext z
      rw [hNy y hy]
      exact swap_mem_iff (iff_of_false huT (hA y hy)) z
    have TD : ∀ t ∈ T, covT G f t = D := by
      intro t ht
      symm
      refine eq_of_subset_of_card_le (fun y hy => ?_) ((card_covT_le G f t).trans
        ((hGb _).trans hDc.ge))
      have : t ∈ covT G f y := DT y hy ▸ ht
      exact mem_covT.mpr (mem_covT.mp this).symm
    have mapmem : ∀ (s : Finset α) (p : β), p ∈ s.map f.toEmbedding ↔ f.symm p ∈ s :=
      fun s p => mem_map_equiv
    have nb : ∀ p q, G.Adj p q → (f.symm p ∈ D → f.symm q ∈ T) ∧ (f.symm p ∈ T → f.symm q ∈ D) := by
      intro p q hpq
      constructor
      · intro h
        rw [← DT _ h, mem_covT]
        simpa using hpq
      · intro h
        rw [← TD _ h, mem_covT]
        simpa using hpq
    refine hno (packs_two_sides hcard I₁ I₂ (D.map f.toEmbedding) (T.map f.toEmbedding) hdisj
      ?_ c1 c2 ?_ ?_ ?_ h12 ?_)
    · rw [disjoint_map, Finset.disjoint_left]
      exact fun y hy => hA y hy
    · intro p hp q hq hpq
      rw [mapmem] at hp hq
      exact hA _ hq ((nb p q hpq).1 hp)
    · intro p hp q hq hpq
      rw [mapmem] at hp hq
      exact hA _ ((nb p q hpq).2 hp) hq
    · intro p q hpq
      rw [mem_union, mem_union, mapmem, mapmem, mapmem, mapmem]
      exact ⟨fun h => h.elim (fun h => Or.inr ((nb p q hpq).1 h)) (fun h => Or.inl
          ((nb p q hpq).2 h)),
        fun h => h.elim (fun h => Or.inr ((nb q p hpq.symm).1 h)) (fun h => Or.inl
          ((nb q p hpq.symm).2 h))⟩
    · intro x y hxy
      by_contra hc
      rw [not_or, not_or, not_or] at hc
      obtain ⟨x1, x2, y1, y2⟩ := hc
      -- the only edges not touching `I₁ ∪ I₂` would be among leaves
      have cover : ∀ x, x ∉ I₁ → x ∉ I₂ → x = w' ∨ H.Adj v x := by
        intro x h1 h2
        by_cases hxv : x = v
        · exact absurd (mem_insert_self _ _) (hxv ▸ h2)
        by_cases hxD : x ∈ D
        · by_cases hxu : x = u
          · exact Or.inr (hxu ▸ huv.symm)
          exact absurd (mem_insert_of_mem (mem_erase.mpr ⟨hxu, hxD⟩)) h1
        by_cases hxW : x ∈ W
        · by_cases e1 : x = z0
          · exact absurd (mem_insert_self _ _) (e1 ▸ h1)
          by_cases e2 : x = w'
          · exact Or.inl e2
          refine absurd ?_ h2
          rw [hI2]
          refine mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mpr
            ⟨hxW, ?_⟩)))
          rw [mem_insert, mem_singleton, not_or]
          exact ⟨e1, e2⟩
        refine Or.inr ?_
        by_contra hN
        exact hxW ((memW x).mpr ⟨hxD, hxv, fun t ht => by
          rw [hR1, mem_singleton] at ht
          exact ht ▸ hN⟩)
      rcases cover x x1 x2 with rfl | hx
      · have : y = z0 := uniq _ (Wmate x hw').1 _ _ hxy hzw'.symm
        exact y1 (this ▸ mem_insert_self _ _)
      rcases cover y y1 y2 with rfl | hy
      · have : x = z0 := uniq _ (Wmate y hw').1 _ _ hxy.symm hzw'.symm
        exact x1 (this ▸ mem_insert_self _ _)
      exact hf1.not_triangle hx hxy hy
  -- hence `D ∪ {v} = T ∪ {u}` is a clique
  have hB : ∀ z ∈ D', z ≠ u → z ∈ T := by
    rcases dich with hA | hB
    · rcases le_or_gt b R.card with hRb | hRb
      · exact (manyA hRb hA).elim
      · exact (fewA hRb hA).elim
    · exact hB
  have hDT : insert v D = insert u T := by
    have hsub : insert u T ⊆ insert v D := by
      refine insert_subset (mem_insert_of_mem huD) fun t ht => ?_
      rcases le_or_gt b R.card with hRb | hRb
      · have hD'D : D' = D := by
          rw [hD', filter_true_of_mem]
          exact fun _ _ => Or.inl hRb
        have h1 : D.erase u ⊆ T.erase v := fun z hz => by
          obtain ⟨hzu, hzD⟩ := mem_erase.mp hz
          exact mem_erase.mpr ⟨fun e => hvD (e ▸ hzD), hB z (hD'D ▸ hzD) hzu⟩
        have h2 : D.erase u = T.erase v := by
          refine eq_of_subset_of_card_le h1 ?_
          rw [card_erase_of_mem hvT, card_erase_of_mem huD, hDc, hTc]
        by_cases htv : t = v
        · exact htv ▸ mem_insert_self _ _
        have : t ∈ D.erase u := h2 ▸ mem_erase.mpr ⟨htv, ht⟩
        exact mem_insert_of_mem (mem_of_mem_erase this)
      · have F := few hRb f hsole
        have hRT := fewT hRb f hsole
        have h1 : (D.filter (fun y => y ∉ R)).erase u ⊆ T \ R := fun z hz => by
          obtain ⟨hzu, hz⟩ := mem_erase.mp hz
          obtain ⟨hzD, hzR⟩ := mem_filter.mp hz
          exact mem_sdiff.mpr ⟨hB z (mem_filter.mpr ⟨hzD, Or.inr hzR⟩) hzu, hzR⟩
        have h2 : (D.filter (fun y => y ∉ R)).erase u = T \ R := by
          refine eq_of_subset_of_card_le h1 ?_
          have h3 : D.filter (fun y => y ∈ R) = R.erase v := by
            ext y
            rw [mem_filter, mem_erase]
            exact ⟨fun h => ⟨fun e => hvD (e ▸ h.1), h.2⟩,
              fun h => ⟨F.sub y h.2 h.1, h.2⟩⟩
          have h4 := card_filter_add_card_filter_not (s := D) (fun y => y ∈ R)
          rw [h3, card_erase_of_mem hvR, hDc] at h4
          have h5 : 1 ≤ R.card := card_pos.mpr ⟨v, hvR⟩
          rw [card_erase_of_mem (mem_filter.mpr ⟨huD, huR⟩), card_sdiff_of_subset hRT, hTc]
          omega
        by_cases htR : t ∈ R
        · by_cases htv : t = v
          · exact htv ▸ mem_insert_self _ _
          exact mem_insert_of_mem (F.sub t htR htv)
        have : t ∈ (D.filter (fun y => y ∉ R)).erase u := h2 ▸ mem_sdiff.mpr ⟨ht, htR⟩
        exact mem_insert_of_mem (mem_filter.mp (mem_of_mem_erase this)).1
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [card_insert_of_notMem huT, card_insert_of_notMem hvD, hDc, hTc]
  -- the clique
  have hU : ∀ a ∈ insert v D, ∀ a' ∈ insert v D, a ≠ a' → G.Adj (f a) (f a') := by
    have mapsU : ∀ y ∈ D, ∀ z ∈ insert v D, z ≠ y → Equiv.swap u y z ∈ T := by
      intro y hy z hz hzy
      have hyv : y ≠ v := fun e => hvD (e ▸ hy)
      have h1 : Equiv.swap u y z ∈ insert u T := by
        rw [← hDT]
        exact (swap_mem_iff (s := insert v D) (iff_of_true (mem_insert_of_mem huD)
          (mem_insert_of_mem hy)) z).mpr hz
      refine (mem_insert.mp h1).resolve_left fun e => hzy ?_
      have := congrArg (Equiv.swap u y) e
      rwa [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
    have main : ∀ y ∈ D', ∀ z ∈ insert v D, z ≠ y → G.Adj (f y) (f z) := by
      intro y hy z hz hzy
      exact mem_covT.mp ((hNy y hy z).mpr (mapsU y (mem_filter.mp hy).1 z hz hzy))
    have other : ∀ y ∈ insert v D, y ∉ D' → ∀ z ∈ insert v D, z ≠ y → G.Adj (f y) (f z) := by
      intro y hy hyD' z hz hzy
      rcases le_or_gt b R.card with hRb | hRb
      · have hyv : y = v := by
          refine (mem_insert.mp hy).resolve_right fun h => hyD' ?_
          exact mem_filter.mpr ⟨h, Or.inl hRb⟩
        have hzD : z ∈ D := (mem_insert.mp hz).resolve_left (fun e => hzy (e.trans hyv.symm))
        rw [hyv]
        exact mem_covT.mp hzD
      · have F := few hRb f hsole
        have hyR : y ∈ R := by
          rcases mem_insert.mp hy with h | h
          · exact h ▸ hvR
          by_contra hc
          exact hyD' (mem_filter.mpr ⟨h, Or.inr hc⟩)
        exact F.adj y hyR z (mem_insert.mp hz).symm hzy
    intro a ha a' ha' haa
    by_cases h : a ∈ D'
    · exact main a h a' ha' haa.symm
    · exact other a ha h a' ha' haa.symm
  -- common facts about the clique
  set U := (insert v D).map f.toEmbedding with hUdef
  have hUc : U.card = b + 1 := by rw [hUdef, card_map, card_insert_of_notMem hvD, hDc]
  have hUclique : ∀ p ∈ U, ∀ q ∈ U, p ≠ q → G.Adj p q := by
    intro p hp q hq hpq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hp
    obtain ⟨a', ha', rfl⟩ := Finset.mem_map.mp hq
    exact hU a ha a' ha' fun e => hpq (by rw [e])
  have hUcl := clique_closed hGb hUclique hUc
  have hTC : ∀ t ∈ T, t ∉ covC G H f u := by
    intro t ht hC
    have htu : t ≠ u := fun e => huT (e ▸ ht)
    rcases (hCmem t).mp hC with ⟨h1, h2⟩ | h
    · have : t ∈ insert v D := hDT ▸ mem_insert_of_mem ht
      exact (mem_insert.mp this).elim h2 h1
    · exact htu h
  have hTind : ∀ t ∈ T, ∀ t' ∈ T, ¬ H.Adj t t' := fun t ht t' ht' h =>
    hTC t' ht' ((memN t').mpr ⟨t, ht, h⟩)
  have hcover : ∀ x, x ∉ T → ∃ t ∈ T, H.Adj t x := by
    intro x hx
    refine (memN x).mp ((hCmem x).mpr ?_)
    by_cases hxu : x = u
    · exact Or.inr hxu
    refine Or.inl ⟨fun h => ?_, fun e => hx (e ▸ hvT)⟩
    have : x ∈ insert u T := hDT ▸ mem_insert_of_mem h
    exact (mem_insert.mp this).elim hxu hx
  have hsum : ∑ t ∈ T, H.degree t + b = n := S.sum
  -- a centre `c` of minimum degree among the non-leaves of `T`
  obtain ⟨c, hcT, hc2, hcmin⟩ : ∃ c ∈ T, 2 ≤ H.degree c ∧
      (b ≤ R.card → ∀ t ∈ T, H.degree c ≤ H.degree t) := by
    obtain ⟨c, hc, hmin⟩ := (T.filter (fun t => t ∈ R)).exists_min_image (fun t => H.degree t)
      ⟨v, mem_filter.mpr ⟨hvT, hvR⟩⟩
    obtain ⟨hcT, hcR⟩ := mem_filter.mp hc
    exact ⟨c, hcT, (memR c).mp hcR, fun hRb t ht =>
      hmin t (mem_filter.mpr ⟨ht, manyT hRb f hsole t ht⟩)⟩
  have hNcT : ∀ w, H.Adj c w → w ∉ T := fun w h hw => hTind c hcT w hw h
  -- two neighbours of `c`, together with the other members of `T`, fill the clique
  have pick : ∀ w1 w2, H.Adj c w1 → H.Adj c w2 → w1 ≠ w2 →
      (insert w1 (insert w2 (T.erase c))).card = U.card ∧
      (∀ x ∈ insert w1 (insert w2 (T.erase c)), ∀ y ∈ insert w1 (insert w2 (T.erase c)),
        ¬ H.Adj x y) := by
    intro w1 w2 h1 h2 h12
    have m2 : w2 ∉ T.erase c := fun h => hNcT w2 h2 (mem_of_mem_erase h)
    have m1 : w1 ∉ insert w2 (T.erase c) := by
      rw [mem_insert, not_or]
      exact ⟨h12, fun h => hNcT w1 h1 (mem_of_mem_erase h)⟩
    constructor
    · rw [card_insert_of_notMem m1, card_insert_of_notMem m2, card_erase_of_mem hcT, hUc, hTc]
      omega
    have noT : ∀ w, H.Adj c w → ∀ t ∈ T.erase c, ¬ H.Adj w t := by
      intro w hcw t ht hwt
      obtain ⟨htc, htT⟩ := mem_erase.mp ht
      exact htc (S.disj t htT c hcT w hwt.symm hcw)
    have noW : ¬ H.Adj w1 w2 := fun h => hf1.not_triangle h1 h h2
    intro x hx y hy hxy
    rw [mem_insert, mem_insert] at hx hy
    rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
    · exact H.irrefl hxy
    · exact noW hxy
    · exact noT _ h1 y hy hxy
    · exact noW hxy.symm
    · exact H.irrefl hxy
    · exact noT _ h2 y hy hxy
    · exact noT _ h1 x hx hxy.symm
    · exact noT _ h2 x hx hxy.symm
    · exact hTind x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy
  have hUcompl : Uᶜ.card + (b + 1) = n := by
    rw [hcard, ← hUc, add_comm, card_add_card_compl]
  rcases le_or_gt b R.card with hRb | hRb
  · -- many non-leaves: there is a packing
    exfalso
    have hdeg2 : ∀ t ∈ T, 2 ≤ H.degree t := fun t ht => (memR t).mp (manyT hRb f hsole t ht)
    by_cases hs2 : H.degree c = 2
    · obtain ⟨w1, w2, h12, hN⟩ := card_eq_two.mp
        (show (H.neighborFinset c).card = 2 by rw [card_neighborFinset_eq_degree, hs2])
      have h1 : H.Adj c w1 := (mem_neighborFinset _ _ _).mp (hN ▸ mem_insert_self _ _)
      have h2 : H.Adj c w2 := (mem_neighborFinset _ _ _).mp
        (hN ▸ mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨hIc, hIi⟩ := pick w1 w2 h1 h2 h12
      set I := insert w1 (insert w2 (T.erase c)) with hI
      have hTI : ∀ t ∈ T, t ≠ c → t ∈ I := fun t ht htc =>
        mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨htc, ht⟩))
      have hNI : ∀ w, H.Adj c w → w ∈ I := by
        intro w hw
        have : w ∈ H.neighborFinset c := (mem_neighborFinset _ _ _).mpr hw
        rw [hN, mem_insert, mem_singleton] at this
        rcases this with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)
      set M := Iᶜ.filter (fun x => x ∉ insert v D) with hM
      have hpartial : PartialPack G H M f := by
        refine ⟨f.injective.injOn, fun x hx y hy hxy hG => ?_⟩
        have := hsole.uniq x y hxy hG
        rw [Sym2.eq_iff] at this
        rcases this with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (mem_filter.mp hx).2 (mem_insert_of_mem huD)
        · exact (mem_filter.mp hx).2 (mem_insert_self _ _)
      refine hno (packs_of_rest hcard I U hIc hIi hUcl M ?_ ?_ f hpartial ?_)
      · exact Finset.disjoint_left.mpr fun x hx h => mem_compl.mp (mem_filter.mp h).1 hx
      · intro x hx y hy hxy
        refine mem_filter.mpr ⟨mem_compl.mpr hx, fun hxU => ?_⟩
        have hxT : x ∈ insert u T := hDT ▸ hxU
        rcases mem_insert.mp hxT with e | hxT
        · have : y = v := leaf y (e ▸ hxy)
          by_cases hvc : v = c
          · exact hx (hNI x (e ▸ hvc ▸ huv.symm))
          · exact hy (this ▸ hTI v hvT hvc)
        by_cases hxc : x = c
        · exact hy (hNI y (hxc ▸ hxy))
        · exact hx (hTI x hxT hxc)
      · intro x hx h
        rw [hUdef, mem_map_equiv, Equiv.symm_apply_apply] at h
        exact (mem_filter.mp hx).2 h
    have hs3 : 3 ≤ H.degree c := by omega
    -- the edges outside `T`
    set F : Finset α → ℕ := fun s => ∑ x ∈ s, (s.filter (H.Adj x)).card with hF
    have htotal : ∑ x, H.degree x = 2 * (∑ t ∈ T, H.degree t) + F Tᶜ := by
      have h1 := sum_add_sum_compl T (fun x => H.degree x)
      have h2 : ∀ x, H.degree x = (T.filter (H.Adj x)).card + (Tᶜ.filter (H.Adj x)).card := by
        intro x
        rw [← card_neighborFinset_eq_degree, ← card_union_of_disjoint
          (disjoint_filter_filter disjoint_compl_right), ← filter_union, union_compl,
          neighborFinset_eq_filter]
      have h3 : ∑ x ∈ Tᶜ, (T.filter (H.Adj x)).card = ∑ t ∈ T, H.degree t := by
        have h4 : ∑ x ∈ Tᶜ, (T.filter (H.Adj x)).card
            = ∑ t ∈ T, (Tᶜ.filter (H.Adj t)).card := by
          simp only [card_filter]
          rw [sum_comm]
          exact sum_congr rfl fun t _ => sum_congr rfl fun x _ => by
            simp only [H.adj_comm]
        rw [h4]
        refine sum_congr rfl fun t ht => ?_
        rw [h2 t, filter_false_of_mem (hTind t ht), card_empty, zero_add]
      have h5 : ∑ x ∈ Tᶜ, H.degree x = ∑ t ∈ T, H.degree t + F Tᶜ := by
        rw [sum_congr rfl (fun x (_ : x ∈ Tᶜ) => h2 x), sum_add_distrib, h3]
      omega
    have hne : (univ : Finset α).Nonempty := ⟨v, mem_univ _⟩
    have hFle : F univ = ∑ x, H.degree x := sum_congr rfl fun x _ => by
      rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    have hforest := hf1.forest_sum_le univ hne
    change F univ + 2 ≤ 2 * (univ : Finset α).card at hforest
    rw [hFle, htotal, card_univ, ← hn] at hforest
    -- choose the two neighbours so that few edges remain
    obtain ⟨w1, w2, h1, h2, h12, hJ⟩ : ∃ w1 w2, H.Adj c w1 ∧ H.Adj c w2 ∧ w1 ≠ w2 ∧
        F (Tᶜ \ {w1, w2}) + 4 ≤ 2 * b := by
      have mono : ∀ s : Finset α, s ⊆ Tᶜ → F s ≤ F Tᶜ := fun s hs =>
        (sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hs)).trans
          (sum_le_sum_of_subset hs)
      have hNc : 1 < (H.neighborFinset c).card := by
        rw [card_neighborFinset_eq_degree]; omega
      by_cases hfur : ∃ w z, H.Adj c w ∧ H.Adj w z ∧ z ∉ T
      · obtain ⟨w, z, hcw, hwz, hzT⟩ := hfur
        obtain ⟨w2, hw2, hw2w⟩ := exists_mem_ne hNc w
        rw [mem_neighborFinset] at hw2
        refine ⟨w, w2, hcw, hw2, hw2w.symm, ?_⟩
        have hwT : w ∈ Tᶜ := mem_compl.mpr (hNcT w hcw)
        have h3 : F (Tᶜ \ {w, w2}) ≤ F (Tᶜ.erase w) := by
          have hs : Tᶜ \ {w, w2} ⊆ Tᶜ.erase w := fun x hx => by
            rw [mem_sdiff, mem_insert, not_or] at hx
            exact mem_erase.mpr ⟨hx.2.1, hx.1⟩
          exact (sum_le_sum fun x _ => card_le_card (filter_subset_filter _ hs)).trans
            (sum_le_sum_of_subset hs)
        have h4 : F (Tᶜ.erase w) + 2 ≤ F Tᶜ := by
          have hzc : z ∈ Tᶜ.erase w := mem_erase.mpr ⟨hwz.ne', mem_compl.mpr hzT⟩
          have h5 := sum_erase_add Tᶜ (fun x => (Tᶜ.filter (H.Adj x)).card) hwT
          have h6 : 1 ≤ (Tᶜ.filter (H.Adj w)).card :=
            card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_compl.mpr hzT, hwz⟩⟩
          have h7 : F (Tᶜ.erase w) + 1 ≤ ∑ x ∈ Tᶜ.erase w, (Tᶜ.filter (H.Adj x)).card := by
            refine sum_lt_sum (fun x _ => card_le_card
              (filter_subset_filter _ (erase_subset _ _))) ⟨z, hzc, card_lt_card ?_⟩
            refine (ssubset_iff_of_subset (filter_subset_filter _ (erase_subset _ _))).mpr
              ⟨w, mem_filter.mpr ⟨hwT, hwz.symm⟩, fun h => ?_⟩
            exact (mem_erase.mp (mem_filter.mp h).1).1 rfl
          change ∑ x ∈ Tᶜ.erase w, (Tᶜ.filter (H.Adj x)).card
            + (Tᶜ.filter (H.Adj w)).card = F Tᶜ at h5
          omega
        omega
      · obtain ⟨w1, hw1, w2, hw2, hww⟩ := one_lt_card.mp hNc
        rw [mem_neighborFinset] at hw1 hw2
        refine ⟨w1, w2, hw1, hw2, hww, ?_⟩
        set Q := insert c (H.neighborFinset c) with hQ
        have hclosed : ∀ x ∈ Q, ∀ y, H.Adj x y → y ∈ Q := by
          intro x hx y hxy
          rcases mem_insert.mp hx with e | hx
          · exact mem_insert_of_mem ((mem_neighborFinset _ _ _).mpr (e ▸ hxy))
          rw [mem_neighborFinset] at hx
          by_cases hyT : y ∈ T
          · have : y = c := S.disj y hyT c hcT x hxy.symm hx
            exact this ▸ mem_insert_self _ _
          · exact absurd ⟨x, y, hx, hxy, hyT⟩ hfur
        have hQc : Qᶜ.Nonempty := by
          obtain ⟨t, ht, htc⟩ := exists_mem_ne (show 1 < T.card by omega) c
          refine ⟨t, mem_compl.mpr fun h => ?_⟩
          rcases mem_insert.mp h with h | h
          · exact htc h
          · exact hNcT t ((mem_neighborFinset _ _ _).mp h) ht
        have h3 := hf1.forest_sum_le Q ⟨c, mem_insert_self _ _⟩
        have h4 := hf1.forest_sum_le Qᶜ hQc
        have h5 : ∑ x, H.degree x = F Q + F Qᶜ := by
          rw [← sum_add_sum_compl Q]
          congr 1
          · refine sum_congr rfl fun x hx => ?_
            rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
            refine congrArg card (Finset.ext fun y => ?_)
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => ⟨hclosed x hx y h, h⟩, And.right⟩
          · refine sum_congr rfl fun x hx => ?_
            rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
            refine congrArg card (Finset.ext fun y => ?_)
            simp only [mem_filter, mem_univ, true_and]
            exact ⟨fun h => ⟨mem_compl.mpr fun hy => mem_compl.mp hx (hclosed y hy x h.symm), h⟩,
              And.right⟩
        have h6 := card_add_card_compl Q
        have h7 := mono (Tᶜ \ {w1, w2}) sdiff_subset
        change F Q + 2 ≤ 2 * Q.card at h3
        change F Qᶜ + 2 ≤ 2 * Qᶜ.card at h4
        rw [htotal] at h5
        omega
    obtain ⟨hIc, hIi⟩ := pick w1 w2 h1 h2 h12
    set I := insert w1 (insert w2 (T.erase c)) with hI
    set J := Tᶜ \ {w1, w2} with hJdef
    set E := J.filter (fun x => ∃ y ∈ J, H.Adj x y) with hE
    set L := H.neighborFinset c \ {w1, w2} with hL
    set M := (insert c (L ∪ E)) with hM
    have hEc : E.card ≤ F J := by
      rw [card_eq_sum_ones]
      refine (sum_le_sum fun x hx => ?_).trans (sum_le_sum_of_subset (filter_subset _ J))
      obtain ⟨_, y, hy, hxy⟩ := mem_filter.mp hx
      exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hy, hxy⟩⟩
    have hLc : L.card + 2 = H.degree c := by
      have hs : {w1, w2} ⊆ H.neighborFinset c := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        exacts [h1, h2]
      have := card_sdiff_add_card_eq_card hs
      rwa [card_pair h12, card_neighborFinset_eq_degree] at this
    have hwI : ∀ x ∉ I, x ≠ w1 ∧ x ≠ w2 := fun x hx =>
      ⟨fun e => hx (e ▸ mem_insert_self _ _),
        fun e => hx (e ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
    have hsumT : H.degree c + 3 * (b - 1) ≤ ∑ t ∈ T, H.degree t := by
      rw [← add_sum_erase T _ hcT]
      refine Nat.add_le_add_left ?_ _
      have : (T.erase c).card • 3 ≤ ∑ t ∈ T.erase c, H.degree t :=
        card_nsmul_le_sum _ _ _ fun t ht => hs3.trans (hcmin hRb t (mem_of_mem_erase ht))
      rw [card_erase_of_mem hcT, hTc, smul_eq_mul] at this
      omega
    refine hno (packs_outside (d := 1) (b := b) hcard hf1 hGb I U hIc hIi hUcl M ?_ ?_ ?_)
    · rw [Finset.disjoint_left]
      intro x hx hxM
      rcases mem_insert.mp hxM with rfl | hxM
      · rcases mem_insert.mp hx with h | hx
        · exact h1.ne h
        rcases mem_insert.mp hx with h | hx
        · exact h2.ne h
        exact (mem_erase.mp hx).1 rfl
      rcases mem_union.mp hxM with hxL | hxE
      · obtain ⟨hxN, hxw⟩ := mem_sdiff.mp hxL
        rw [mem_insert, mem_singleton, not_or] at hxw
        rcases mem_insert.mp hx with h | hx
        · exact hxw.1 h
        rcases mem_insert.mp hx with h | hx
        · exact hxw.2 h
        exact hNcT x ((mem_neighborFinset _ _ _).mp hxN) (mem_of_mem_erase hx)
      · obtain ⟨hxT, hxw⟩ := mem_sdiff.mp (mem_filter.mp hxE).1
        rw [mem_insert, mem_singleton, not_or] at hxw
        rcases mem_insert.mp hx with h | hx
        · exact hxw.1 h
        rcases mem_insert.mp hx with h | hx
        · exact hxw.2 h
        exact mem_compl.mp hxT (mem_of_mem_erase hx)
    · intro x hx y hy hxy
      by_cases hxc : x = c
      · exact hxc ▸ mem_insert_self _ _
      refine mem_insert_of_mem (mem_union.mpr ?_)
      have hTI : ∀ z, z ∉ I → z ≠ c → z ∉ T := fun z hz hzc hzT =>
        hz (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzc, hzT⟩)))
      have hxT := hTI x hx hxc
      have hxw : x ∉ ({w1, w2} : Finset α) := by
        rw [mem_insert, mem_singleton, not_or]; exact hwI x hx
      by_cases hyc : y = c
      · exact Or.inl (mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr (hyc ▸ hxy.symm), hxw⟩)
      have hyw : y ∉ ({w1, w2} : Finset α) := by
        rw [mem_insert, mem_singleton, not_or]; exact hwI y hy
      have hxJ : x ∈ J := mem_sdiff.mpr ⟨mem_compl.mpr hxT, hxw⟩
      have hyJ : y ∈ J := mem_sdiff.mpr ⟨mem_compl.mpr (hTI y hy hyc), hyw⟩
      exact Or.inr (mem_filter.mpr ⟨hxJ, y, hyJ, hxy⟩)
    · have h3 := (card_insert_le c (L ∪ E)).trans (Nat.add_le_add_right (card_union_le L E) 1)
      rw [← hM] at h3
      omega
  -- few non-leaves
  have hRT := fewT hRb f hsole
  have hleafT : ∀ t ∈ T, t ∉ R → H.degree t = 1 := fun t ht htR => by
    have := S.posT t ht
    have := (memR t).not.mp htR
    omega
  have hnonT : ∀ x ∉ T, H.degree x = 1 := by
    intro x hx
    obtain ⟨t, ht, htx⟩ := hcover x hx
    have h1 : 1 ≤ H.degree x := (H.degree_pos_iff_exists_adj x).mpr ⟨t, htx.symm⟩
    have h2 : x ∉ R := fun h => hx (hRT h)
    have := (memR x).not.mp h2
    omega
  -- two neighbours of the centre `c`
  obtain ⟨w1, hw1, w2, hw2, h12⟩ : ∃ w1 ∈ H.neighborFinset c, ∃ w2 ∈ H.neighborFinset c,
      w1 ≠ w2 := one_lt_card.mp (by rw [card_neighborFinset_eq_degree]; omega)
  rw [mem_neighborFinset] at hw1 hw2
  obtain ⟨hIc, hIi⟩ := pick w1 w2 hw1 hw2 h12
  set I := insert w1 (insert w2 (T.erase c)) with hI
  have hcI : c ∉ I := by
    rw [hI, mem_insert, mem_insert, not_or, not_or]
    exact ⟨hw1.ne, hw2.ne, fun h => (mem_erase.mp h).1 rfl⟩
  have hTI : ∀ z, z ∉ I → z ≠ c → z ∉ T := fun z hz hzc hzT =>
    hz (mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzc, hzT⟩)))
  have hstar : ∀ x ∉ I, ∀ y ∉ I, H.Adj x y → x = c ∨ y = c := by
    intro x hx y hy hxy
    by_contra hc
    rw [not_or] at hc
    have hxT := hTI x hx hc.1
    have hyT := hTI y hy hc.2
    obtain ⟨t, ht, htx⟩ := hcover x hxT
    have h1 := hnonT x hxT
    rw [← card_neighborFinset_eq_degree] at h1
    have : y = t := card_le_one.mp h1.le y ((mem_neighborFinset _ _ _).mpr hxy) t
      ((mem_neighborFinset _ _ _).mpr htx.symm)
    exact hyT (this ▸ ht)
  have hL : (Iᶜ.filter (H.Adj c)).card + 2 ≤ H.degree c := by
    have h1 : Iᶜ.filter (H.Adj c) ⊆ H.neighborFinset c \ {w1, w2} := by
      intro x hx
      obtain ⟨hxI, hcx⟩ := mem_filter.mp hx
      rw [mem_sdiff, mem_neighborFinset, mem_insert, mem_singleton, not_or]
      rw [mem_compl] at hxI
      exact ⟨hcx, fun e => hxI (e ▸ mem_insert_self _ _),
        fun e => hxI (e ▸ mem_insert_of_mem (mem_insert_self _ _))⟩
    have hs : {w1, w2} ⊆ H.neighborFinset c := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      exacts [hw1, hw2]
    have h2 := card_sdiff_add_card_eq_card hs
    rw [card_pair h12, card_neighborFinset_eq_degree] at h2
    have := card_le_card h1
    omega
  have finish : ∀ p ∉ U, G.degree p + (Iᶜ.filter (H.Adj c)).card + 1 ≤ Uᶜ.card → False :=
    fun p hp h => hno (packs_outside_star hcard I U hIc hIi hUcl c hcI hstar p hp h)
  set Z := T \ R with hZ
  have hZc : Z.card + R.card = b := by
    rw [hZ, card_sdiff_of_subset hRT, hTc]
    have := card_le_card hRT
    omega
  have hsumR : ∑ t ∈ T, H.degree t = ∑ t ∈ R, H.degree t + Z.card := by
    rw [← sum_sdiff hRT, add_comm, ← hZ, card_eq_sum_ones]
    congr 1
    refine sum_congr rfl fun t ht => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.mp ht
    exact hleafT t h1 h2
  have hcR : c ∈ R := (memR c).mpr hc2
  have hsumR' : H.degree c + 2 * (R.card - 1) ≤ ∑ t ∈ R, H.degree t := by
    rw [← add_sum_erase R _ hcR]
    refine Nat.add_le_add_left ?_ _
    have : (R.erase c).card • 2 ≤ ∑ t ∈ R.erase c, H.degree t :=
      card_nsmul_le_sum _ _ _ fun t ht => (memR t).mp (mem_of_mem_erase ht)
    rw [card_erase_of_mem hcR, smul_eq_mul] at this
    omega
  -- hence there is only one non-leaf
  have hR1 : R = {c} := by
    have h1 : R.card = 1 := by
      by_contra hne
      have h2 : 1 ≤ R.card := card_pos.mpr ⟨c, hcR⟩
      obtain ⟨p, hp⟩ : Uᶜ.Nonempty := card_pos.mp (by omega)
      have := hGb p
      exact finish p (mem_compl.mp hp) (by omega)
    obtain ⟨x, hx⟩ := card_eq_one.mp h1
    rw [hx] at hcR ⊢
    rw [mem_singleton.mp hcR]
  rw [hR1, sum_singleton] at hsumR
  rw [hR1, card_singleton] at hZc
  have hdc : H.degree c = n - 2 * b + 1 := by omega
  have hothers : ∀ x, x ≠ c → H.degree x = 1 := by
    intro x hx
    by_cases hxT : x ∈ T
    · exact hleafT x hxT (by rw [hR1, mem_singleton]; exact hx)
    · exact hnonT x hxT
  have hUc' : Uᶜ.card + 2 = b + H.degree c := by omega
  -- every position outside the clique has full degree and a clique as its neighbourhood
  have hfull : ∀ p ∉ U, G.degree p = b := by
    intro p hp
    by_contra hne
    have := hGb p
    exact finish p hp (by omega)
  have hnbU : ∀ p ∉ U, ∀ q, G.Adj p q → q ∉ U := fun p hp q h hq => hp ((hUcl p q h).mpr hq)
  have hnbc : ∀ x ∉ U, ∀ y z, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z := by
    intro x hx y z hxy hxz hyz
    by_contra hGyz
    have hyU := hnbU x hx y hxy
    have hzU := hnbU x hx z hxz
    -- the labels
    have hcZ : ∀ t ∈ T.erase c, H.degree t = 1 := fun t ht =>
      hothers t (ne_of_mem_erase ht)
    have ex : ∀ t : T.erase c, ∃ w, H.Adj t.1 w := fun t =>
      (H.degree_pos_iff_exists_adj _).mp (by have := hcZ _ t.2; omega)
    choose m hm using ex
    have uniq : ∀ x', x' ≠ c → ∀ a a', H.Adj x' a → H.Adj x' a' → a = a' := by
      intro x' hx' a a' h1 h2
      have := hothers x' hx'
      rw [← card_neighborFinset_eq_degree] at this
      exact card_le_one.mp this.le a ((mem_neighborFinset _ _ _).mpr h1) a'
        ((mem_neighborFinset _ _ _).mpr h2)
    have hmT : ∀ t, m t ∉ T := fun t h => hTind t.1 (mem_of_mem_erase t.2) _ h (hm t)
    have hmc : ∀ t, m t ≠ c := fun t e => hmT t (e ▸ hcT)
    have hmN : ∀ t, ¬ H.Adj c (m t) := fun t h => by
      have := S.disj t.1 (mem_of_mem_erase t.2) c hcT (m t) (hm t) h
      exact (mem_erase.mp t.2).1 this
    have hminj : Function.Injective m := fun a a' e =>
      Subtype.ext (uniq (m a) (hmc a) _ _ (hm a).symm (e ▸ (hm a').symm))
    set Mt := univ.image m with hMt
    have hMtc : Mt.card + 1 = b := by
      rw [hMt, card_image_of_injective _ hminj, card_univ, Fintype.card_coe,
        card_erase_add_one hcT, hTc]
    obtain ⟨p0, hp0⟩ : (T.erase c).Nonempty := card_pos.mp (by
      rw [card_erase_of_mem hcT]; omega)
    set w0 := m ⟨p0, hp0⟩ with hw0
    have hw0m : w0 ∈ Mt := mem_image_of_mem _ (mem_univ _)
    have hp0T : p0 ∈ T := mem_of_mem_erase hp0
    have hp0c : p0 ≠ c := ne_of_mem_erase hp0
    have hp0w : H.Adj p0 w0 := hm ⟨p0, hp0⟩
    have hw0c : w0 ≠ c := hmc _
    have hw0T : w0 ∉ T := hmT _
    have hw0N : ¬ H.Adj c w0 := hmN _
    obtain ⟨L3, hL3, hL3c⟩ : ∃ L3 ⊆ H.neighborFinset c, L3.card = 3 := by
      obtain ⟨L3, h1, h2⟩ := exists_subset_card_eq (s := H.neighborFinset c) (n := 3) (by
        rw [card_neighborFinset_eq_degree]
        by_contra h
        have h1 : (G.neighborFinset x) ⊆ Uᶜ.erase x := fun q hq => by
          rw [mem_neighborFinset] at hq
          exact mem_erase.mpr ⟨hq.ne', mem_compl.mpr (hnbU x hx q hq)⟩
        have h2 := card_le_card h1
        rw [card_neighborFinset_eq_degree, hfull x hx,
          card_erase_of_mem (mem_compl.mpr hx)] at h2
        omega)
      exact ⟨L3, h1, h2⟩
    have hdc3 : 3 ≤ H.degree c := by
      rw [← card_neighborFinset_eq_degree, ← hL3c]; exact card_le_card hL3
    set L' := H.neighborFinset c \ L3 with hL'
    have hL'c : L'.card + 3 = H.degree c := by
      rw [hL', ← hL3c, card_sdiff_add_card_eq_card hL3, card_neighborFinset_eq_degree]
    set K0 := L3 ∪ (T.erase c).erase p0 with hK0
    have hL3T : ∀ l ∈ L3, l ∉ T := fun l hl => hNcT l ((mem_neighborFinset _ _ _).mp (hL3 hl))
    have hK0c : K0.card = U.card := by
      rw [hK0, card_union_of_disjoint, hL3c, card_erase_of_mem hp0, card_erase_of_mem hcT, hUc,
        hTc]
      · omega
      · exact Finset.disjoint_left.mpr fun l hl h =>
          hL3T l hl (mem_of_mem_erase (mem_of_mem_erase h))
    set Mr := Mt.erase w0 with hMr
    have hMrc : Mr.card + 2 = b := by
      rw [hMr]
      have := card_erase_add_one hw0m
      omega
    -- the positions
    set Nx := G.neighborFinset x with hNx
    set N2 := (Uᶜ.erase x) \ Nx with hN2
    have hNxsub : Nx ⊆ Uᶜ.erase x := fun q hq => by
      rw [hNx, mem_neighborFinset] at hq
      exact mem_erase.mpr ⟨hq.ne', mem_compl.mpr (hnbU x hx q hq)⟩
    have hNxc : Nx.card = b := by rw [hNx, card_neighborFinset_eq_degree, hfull x hx]
    have hN2c : N2.card = L'.card := by
      have h1 := card_sdiff_add_card_eq_card hNxsub
      rw [← hN2, hNxc, card_erase_of_mem (mem_compl.mpr hx)] at h1
      omega
    have hyzsub : {y, z} ⊆ Nx := by
      intro q hq
      rw [mem_insert, mem_singleton] at hq
      rw [hNx, mem_neighborFinset]
      rcases hq with rfl | rfl
      exacts [hxy, hxz]
    set N3 := Nx \ {y, z} with hN3
    have hN3c : N3.card = Mr.card := by
      have h1 := card_sdiff_add_card_eq_card hyzsub
      rw [card_pair hyz, ← hN3, hNxc] at h1
      omega
    set k : α → Fin 5 := fun a => if a ∈ K0 then 0 else if a = c then 1 else if a ∈ L' then 2
      else if a ∈ ({p0, w0} : Finset α) then 3 else 4 with hk
    set k' : β → Fin 5 := fun q => if q ∈ U then 0 else if q = x then 1 else if q ∈ N2 then 2
      else if q ∈ ({y, z} : Finset β) then 3 else 4 with hk'
    have hcK0 : c ∉ K0 := fun h => by
      rcases mem_union.mp h with h | h
      · exact H.irrefl ((mem_neighborFinset _ _ _).mp (hL3 h))
      · exact (mem_erase.mp (mem_of_mem_erase h)).1 rfl
    have hcL' : c ∉ L' := fun h =>
      H.irrefl ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1)
    have hL'K0 : ∀ a ∈ L', a ∉ K0 := fun a ha h => by
      obtain ⟨h1, h2⟩ := mem_sdiff.mp ha
      rcases mem_union.mp h with h | h
      · exact h2 h
      · exact hNcT a ((mem_neighborFinset _ _ _).mp h1) (mem_of_mem_erase (mem_of_mem_erase h))
    have hw0K0 : w0 ∉ K0 := fun h => by
      rcases mem_union.mp h with h | h
      · exact hw0N ((mem_neighborFinset _ _ _).mp (hL3 h))
      · exact hw0T (mem_of_mem_erase (mem_of_mem_erase h))
    have hp0K0 : p0 ∉ K0 := fun h => by
      rcases mem_union.mp h with h | h
      · exact hL3T p0 h hp0T
      · exact (mem_erase.mp h).1 rfl
    have hp0L' : p0 ∉ L' := fun h => hNcT p0 ((mem_neighborFinset _ _ _).mp
      (mem_sdiff.mp h).1) hp0T
    have hw0L' : w0 ∉ L' := fun h => hw0N ((mem_neighborFinset _ _ _).mp (mem_sdiff.mp h).1)
    have hyU' : y ≠ x := hxy.ne'
    have hzU' : z ≠ x := hxz.ne'
    have hyN2 : y ∉ N2 := fun h => (mem_sdiff.mp h).2 (hyzsub (mem_insert_self _ _))
    have hzN2 : z ∉ N2 := fun h => (mem_sdiff.mp h).2
      (hyzsub (mem_insert_of_mem (mem_singleton_self _)))
    have hN2U : ∀ q ∈ N2, q ∉ U ∧ q ≠ x := fun q hq => by
      obtain ⟨h1, _⟩ := mem_sdiff.mp hq
      exact ⟨mem_compl.mp (mem_of_mem_erase h1), ne_of_mem_erase h1⟩
    have f0 : univ.filter (fun a => k a = 0) = K0 := by
      ext a
      simp only [hk, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => by simp [h]⟩
      split_ifs at h with h1
      all_goals first | exact h1 | exact absurd h (by decide)
    have f1 : univ.filter (fun a => k a = 1) = {c} := by
      ext a
      simp only [hk, mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => ?_, fun h => by subst h; simp [hcK0]⟩
      split_ifs at h with h1 h2
      all_goals first | exact h2 | exact absurd h (by decide)
    have f2 : univ.filter (fun a => k a = 2) = L' := by
      ext a
      simp only [hk, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · split_ifs at h with h1 h2 h3
        all_goals first | exact h3 | exact absurd h (by decide)
      · have e1 := hL'K0 a h
        have e2 : a ≠ c := fun e => hcL' (e ▸ h)
        simp [e1, e2, h]
    have f3 : univ.filter (fun a => k a = 3) = {p0, w0} := by
      ext a
      simp only [hk, mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · split_ifs at h with h1 h2 h3 h4
        all_goals first | exact h4 | exact absurd h (by decide)
      · rcases mem_insert.mp h with rfl | h'
        · simp [hp0K0, hp0c, hp0L']
        · rw [mem_singleton] at h'
          subst h'
          simp [hw0K0, hw0c, hw0L']
    have g0 : univ.filter (fun q => k' q = 0) = U := by
      ext q
      simp only [hk', mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => by simp [h]⟩
      split_ifs at h with h1
      all_goals first | exact h1 | exact absurd h (by decide)
    have g1 : univ.filter (fun q => k' q = 1) = {x} := by
      ext q
      simp only [hk', mem_filter, mem_univ, true_and, mem_singleton]
      refine ⟨fun h => ?_, fun h => by subst h; simp [hx]⟩
      split_ifs at h with h1 h2
      all_goals first | exact h2 | exact absurd h (by decide)
    have g2 : univ.filter (fun q => k' q = 2) = N2 := by
      ext q
      simp only [hk', mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · split_ifs at h with h1 h2 h3
        all_goals first | exact h3 | exact absurd h (by decide)
      · obtain ⟨e1, e2⟩ := hN2U q h
        simp [e1, e2, h]
    have g3 : univ.filter (fun q => k' q = 3) = {y, z} := by
      ext q
      simp only [hk', mem_filter, mem_univ, true_and]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · split_ifs at h with h1 h2 h3 h4
        all_goals first | exact h4 | exact absurd h (by decide)
      · rcases mem_insert.mp h with rfl | h'
        · simp [hyU, hyU', hyN2]
        · rw [mem_singleton] at h'
          subst h'
          simp [hzU, hzU', hzN2]
    have h0123 : ∀ i : Fin 5, i ≠ 4 → (univ.filter (fun a => k a = i)).card
        = (univ.filter (fun q => k' q = i)).card := by
      intro i hi
      have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      · rw [f0, g0, hK0c]
      · rw [f1, g1, card_singleton, card_singleton]
      · rw [f2, g2, hN2c]
      · rw [f3, g3, card_pair hp0w.ne, card_pair hyz]
    refine hno (packs_of_coloring k k' (fun i => ?_) fun a a' haa q q' hq hq' hG => ?_)
    · by_cases hi : i = 4
      swap
      · exact h0123 i hi
      subst hi
      have s1 : ∑ i : Fin 5, (univ.filter (fun a => k a = i)).card = Fintype.card α := by
        rw [← card_univ]
        exact (card_eq_sum_card_fiberwise (fun a _ => mem_univ (k a))).symm
      have s2 : ∑ i : Fin 5, (univ.filter (fun q => k' q = i)).card = Fintype.card β := by
        rw [← card_univ]
        exact (card_eq_sum_card_fiberwise (fun q _ => mem_univ (k' q))).symm
      rw [Fin.sum_univ_five] at s1 s2
      have := h0123 0 (by decide)
      have := h0123 1 (by decide)
      have := h0123 2 (by decide)
      have := h0123 3 (by decide)
      omega
    -- no edge of `H` lands on an edge of `G`
    have inU : ∀ q, q ∈ U ↔ k' q = 0 := fun q => by rw [← g0]; simp
    have inK : ∀ a, a ∈ K0 ↔ k a = 0 := fun a => by rw [← f0]; simp
    have hsame : a ∈ K0 ↔ a' ∈ K0 := by
      rw [inK, inK, ← hq, ← hq', ← inU, ← inU]
      exact hUcl q q' hG
    have hK0ind : ∀ a ∈ K0, ∀ a' ∈ K0, ¬ H.Adj a a' := by
      intro a ha a' ha' h
      have hp : ∀ t ∈ (T.erase c).erase p0, t ∈ T := fun t ht =>
        mem_of_mem_erase (mem_of_mem_erase ht)
      have hlt : ∀ l ∈ L3, ∀ t ∈ (T.erase c).erase p0, ¬ H.Adj l t := by
        intro l hl t ht hlt'
        have := S.disj t (hp t ht) c hcT l hlt'.symm ((mem_neighborFinset _ _ _).mp (hL3 hl))
        exact (mem_erase.mp (mem_of_mem_erase ht)).1 this
      rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp ha' with ha' | ha'
      · exact hf1.not_triangle ((mem_neighborFinset _ _ _).mp (hL3 ha)) h
          ((mem_neighborFinset _ _ _).mp (hL3 ha'))
      · exact hlt a ha a' ha' h
      · exact hlt a' ha' a ha h.symm
      · exact hTind a (hp a ha) a' (hp a' ha') h
    by_cases haK : a ∈ K0
    · exact hK0ind a haK a' (hsame.mp haK) haa
    have haK' : a' ∉ K0 := fun h => haK (hsame.mpr h)
    have key : ∀ e e' : α, e ∉ K0 → e' ∉ K0 → H.Adj e e' → ∀ q q', k' q = k e → k' q' = k e' →
        G.Adj q q' → (e = c ∨ e = p0) → False := by
      intro e e' he he' hee q q' hq hq' hG hcase
      rcases hcase with rfl | rfl
      · have hke : k e = 1 := by simp [hk, hcK0]
        have he'L : e' ∈ L' := by
          refine mem_sdiff.mpr ⟨(mem_neighborFinset _ _ _).mpr hee, fun h => he' ?_⟩
          exact mem_union_left _ h
        have hke' : k e' = 2 := by
          have : e' ∈ univ.filter (fun a => k a = 2) := f2.symm ▸ he'L
          exact (mem_filter.mp this).2
        have m1 : q ∈ univ.filter (fun q => k' q = 1) := by simp [hq, hke]
        have m2 : q' ∈ univ.filter (fun q => k' q = 2) := by simp [hq', hke']
        rw [g1, mem_singleton] at m1
        rw [g2] at m2
        rw [m1] at hG
        exact (mem_sdiff.mp m2).2 ((mem_neighborFinset _ _ _).mpr hG)
      · have e' : e' = w0 := uniq e hp0c _ _ hee hp0w
        have k1 : k e = 3 := by
          have : e ∈ univ.filter (fun a => k a = 3) := f3.symm ▸ mem_insert_self _ _
          exact (mem_filter.mp this).2
        have k2 : k w0 = 3 := by
          have : w0 ∈ univ.filter (fun a => k a = 3) :=
            f3.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          exact (mem_filter.mp this).2
        rw [e', k2] at hq'
        have m1 : q ∈ univ.filter (fun q => k' q = 3) := by simp [hq, k1]
        have m2 : q' ∈ univ.filter (fun q => k' q = 3) := by simp [hq']
        rw [g3, mem_insert, mem_singleton] at m1 m2
        rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl
        · exact G.irrefl hG
        · exact hGyz hG
        · exact hGyz hG.symm
        · exact G.irrefl hG
    -- every edge of `H` outside `K0` meets `c` or `p0`
    have cover : a = c ∨ a = p0 ∨ a' = c ∨ a' = p0 := by
      by_contra hc
      rw [not_or, not_or, not_or] at hc
      obtain ⟨c1, c2, c3, c4⟩ := hc
      have notT : ∀ e, e ∉ K0 → e ≠ c → e ≠ p0 → e ∉ T := fun e he h1 h2 h =>
        he (mem_union_right _ (mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, h⟩⟩))
      have h1 := notT a haK c1 c2
      have h2 := notT a' haK' c3 c4
      obtain ⟨t, ht, hta⟩ := hcover a h1
      have : a' = t := uniq a c1 _ _ haa hta.symm
      exact h2 (this ▸ ht)
    rcases cover with h | h | h | h
    · exact key a a' haK haK' haa q q' hq hq' hG (Or.inl h)
    · exact key a a' haK haK' haa q q' hq hq' hG (Or.inr h)
    · exact key a' a haK' haK haa.symm q' q hq' hq hG.symm (Or.inl h)
    · exact key a' a haK' haK haa.symm q' q hq' hq hG.symm (Or.inr h)
  refine ⟨⟨fun p => ?_, fun p q s hpq hqs hps => ?_⟩, ?_, c, hdc, hothers⟩
  · by_cases hp : p ∈ U
    swap
    · exact hfull p hp
    refine le_antisymm (hGb p) ?_
    have h1 : U.erase p ⊆ G.neighborFinset p := fun q hq => by
      rw [mem_neighborFinset]
      exact hUclique p hp q (mem_of_mem_erase hq) (ne_of_mem_erase hq).symm
    have h2 := card_le_card h1
    rwa [card_erase_of_mem hp, hUc, card_neighborFinset_eq_degree] at h2
  · by_cases hq : q ∈ U
    · exact hUclique p ((hUcl p q hpq).mpr hq) s ((hUcl q s hqs).mp hq) hps
    · exact hnbc q hq p s hpq.symm hqs hps
  · obtain ⟨p, hp⟩ : Uᶜ.Nonempty := card_pos.mp (by
      have : 2 ≤ H.degree c := hc2
      omega)
    rw [mem_compl] at hp
    have h1 : G.neighborFinset p ⊆ Uᶜ.erase p := fun q hq => by
      rw [mem_neighborFinset] at hq
      exact mem_erase.mpr ⟨hq.ne', mem_compl.mpr (hnbU p hp q hq)⟩
    have h2 := card_le_card h1
    rw [card_neighborFinset_eq_degree, hfull p hp,
      card_erase_of_mem (mem_compl.mpr hp)] at h2
    have h3 := card_pos.mpr ⟨p, mem_compl.mpr hp⟩
    omega

end

end KaulReinigerGraphPacking
