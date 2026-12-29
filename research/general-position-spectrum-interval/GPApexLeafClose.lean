import GPApexLeafPath
import GPApexIn
import GPApexOut
import GPApexCycle
import GPApexGeo

/-! # The two cuts close the cycle when the omitted vertex is a leaf -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {t : ℕ} {z c e x p a b : V} {X P : Finset V} {r : V → ℕ}

/-- The distinguished clique vertex touches the first vertex of P or a
vertex strictly between the first and last contacts of z with P.
The last contact can be replaced by any upper bound in P. -/
theorem apex_chord (ctx : LeafCtx U t z X P r e x p)
    (ha : a ∈ P) (za : U z a)
    (first : ∀ v ∈ P, U z v → r a ≤ r v)
    (hb : b ∈ P) (last : ∀ v ∈ P, U z v → r v ≤ r b) :
    U x p ∨ ∃ j ∈ P, U x j ∧ r a < r j ∧ r j < r b := by
  obtain ⟨j, hj, xj, lt⟩ := apex_in ctx last
  by_cases pos : 1 ≤ r j
  · have := ctx.ord.lt _ hb
    have := ctx.last
    exact .inr ⟨j,hj,xj,lt_of_not_ge fun le =>
      apex_out ctx (apex_contact ctx) ha za first j hj pos le (by omega) xj,lt⟩
  have eq := ctx.ord.inj j hj p ctx.hp (by have := ctx.first; omega)
  exact .inl (eq ▸ xj)

/-- With a single contact the middle alternative is empty. -/
theorem apex_close (ctx : LeafCtx U t z X P r e x p)
    (leaf : ∀ v, U z v → v = c) : U x p := by
  obtain ⟨u,hu,zu⟩ := ctx.hit
  obtain rfl := leaf u zu
  rcases apex_chord ctx hu zu (fun v _ h => (congrArg r (leaf v h)).symm.le)
      hu (fun v _ h => (congrArg r (leaf v h)).le) with h | ⟨_,_,_,lt,gt⟩
  · exact h
  omega

/-- Open the cycle at the leaf contact, then use a final geodesic
with the omitted clique and its non-neighbour on the receiving side. -/
theorem apex_leaf_contradiction (ctx : LeafCtx U t z X P r e x p)
    (leaf : ∀ v, U z v → v = c) : False := by
  let C := insert x P
  let Y := X.erase x
  have xp : x ∉ P := by simp [ctx.cover,ctx.hx]
  have cs : C.card = P.card + 1 := card_insert_of_notMem xp
  have ys : Y.card + 3 = t := by
    have : Y.card + 1 = X.card := card_erase_add_one ctx.hx
    have := ctx.size
    omega
  have cl : Clique U Y := fun _ hu _ hv => ctx.cl _ (mem_of_mem_erase hu) _ (mem_of_mem_erase hv)
  have cover : C ∪ Y = univ \ {z} := by
    ext v
    simp only [C, Y, ctx.cover, mem_insert, mem_union, mem_sdiff, mem_univ,
      true_and, mem_erase, mem_singleton]
    by_cases eq : v = x
    · subst v
      have ne : x ≠ z := fun heq => ctx.out (heq ▸ ctx.hx)
      simp [ne]
    have : v ∈ X → v ≠ z := fun h eq => ctx.out (eq ▸ h)
    tauto
  have dis : Disjoint C Y := by
    refine disjoint_left.mpr fun u hu hy => ?_
    obtain ⟨hne,hX⟩ := mem_erase.mp hy
    have hP := (mem_insert.mp hu).resolve_left hne
    rw [ctx.cover] at hP
    exact (mem_sdiff.mp hP).2 (mem_insert_of_mem hX)
  obtain ⟨u,hu,zu⟩ := ctx.hit
  obtain rfl := leaf u zu
  have pc : p ≠ u := fun eq => ctx.start (eq.symm ▸ zu)
  have size : 3 ≤ C.card := by
    have := ctx.ord.lt p ctx.hp
    have := ctx.ord.lt u hu
    have : r p ≠ r u := fun eq => pc (ctx.ord.inj _ ctx.hp _ hu eq)
    omega
  have close : ∀ a ∈ C, ∀ b ∈ C, r a + 1 = C.card → r b = 0 → U a b := by
    intro a ha b hb last first
    have ax := ctx.ext.inj _ ha x (mem_insert_self ..) (by have := ctx.next; omega)
    have bp := ctx.ext.inj _ hb p (mem_insert_of_mem ctx.hp) (first.trans ctx.first.symm)
    rw [ax,bp]
    exact apex_close ctx leaf
  have two : ∀ y ∈ Y, ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ U a y ∧ U b y := by
    intro y hy
    obtain ⟨v,hv,vy⟩ := apex_contact ctx _ hy
    obtain ⟨ne,hyX⟩ := mem_erase.mp hy
    exact ⟨x,mem_insert_self ..,v,mem_insert_of_mem hv,fun eq => xp (eq.symm ▸ hv),
      ctx.cl x ctx.hx y hyX ne.symm,vy⟩
  -- A leaf would have to be first or last in a spanning order.
  -- Dropping it would put a contact first in an order of the remainder.
  have no : ¬ HasPath U univ := by
    rintro ⟨s,path⟩
    have n := ctx.high
    have low := ctx.low
    have endp (f) (ord : PathOrder U univ f) (first : f z = 0) : False := by
      obtain ⟨v,hv,fv⟩ := ord.onto 1 (by rw [card_univ]; omega)
      have vz : v ≠ z := by rintro rfl; omega
      have rest := drop_start ord (mem_univ z) first
      rw [← sdiff_singleton_eq_erase] at rest
      apply (ctx.miss.ends _ rest).2 v
      · exact mem_filter.mpr ⟨by simp [vz],by change f v - 1 < t - 2; omega⟩
      exact ord.next z (mem_univ _) v hv (by omega)
    have pos : 0 < s z := Nat.pos_of_ne_zero (endp _ path)
    have rev := turn_segment ctx.sym path
    have mid : s z + 1 < (univ : Finset V).card := by
      have back : (univ : Finset V).card - 1 - s z ≠ 0 := endp _ rev
      have := path.lt z (mem_univ _)
      omega
    obtain ⟨a,ha,sa⟩ := path.onto (s z - 1) (by omega)
    obtain ⟨b,hb,sb⟩ := path.onto (s z + 1) mid
    have az := leaf a ((ctx.sym _ _).mp (path.next _ ha _ (mem_univ z) (by omega)))
    have bz := leaf b (path.next _ (mem_univ z) _ hb (by omega))
    rw [az] at sa
    rw [bz] at sb
    omega
  have cfg := apex_cycle ctx.sym ctx.loopless ctx.ext close size cover dis cl
    (mem_insert_of_mem hu) zu two no (by
      intro s ord
      rw [show Y.card + 1 = t - 2 by omega]
      exact ctx.miss.ends s ord)
  obtain ⟨D,S,o,src,g,sel,sz,eq⟩ := apex_geo_selected ctx.sym ctx.loopless leaf cl cfg
  apply ctx.miss.avoid (Bip.rev D) (Bip.orients_rev ctx.sym o) src S
    (Bip.general_rev g) sel (sz.trans ys)
  obtain ⟨T,genT,num⟩ := score_max (Bip.rev D)
  have bound := score_bound D T (Bip.general_rev genT)
  have lower := score_bound (Bip.rev D) S (Bip.general_rev g)
  omega

end GPInterval.Rank.Pair.Top
