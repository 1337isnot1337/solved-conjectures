import StarFourTailBlocks

/-! # Covered triples force two nontrivial components

We rule out an empty graph of F-pairs using linearity of the G-triples.
For a single nontrivial component, the five-point selection property
forces too many F-triples on the isolated points.
-/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V] {F G : Finset V → Prop}
  {X T : Finset V}

/-- A triple containing a nonempty member, but no singleton or pair,
must itself be a member. -/
private theorem take_triple (ct : T.card = 3)
    (hit : ∃ S ⊆ T, S.Nonempty ∧ F S)
    (ns : ∀ x ∈ T, ¬ F {x}) (np : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ F {x,y}) : F T := by
  obtain ⟨S, st, ne, fs⟩ := hit
  have := card_le_card st
  have := ne.card_pos
  by_cases full : T.card ≤ S.card
  · rwa [← eq_of_subset_of_card_le st full]
  by_cases one : S.card = 1
  · obtain ⟨x,rfl⟩ := card_eq_one.mp one
    exact (ns x (st (mem_singleton_self ..)) fs).elim
  obtain ⟨x,y,xy,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
  exact (np x (st (mem_insert_self ..)) y (st (by simp)) xy fs).elim

/-- On five points some four contain no F-triple. If two different
triples occur, delete their common point. -/
private theorem five_hole (h : System F G) (cx : X.card = 5)
    (every : ∀ x ∈ X, ∃ T ⊆ X.erase x, T.card = 3 ∧ F T) : False := by
  obtain ⟨a, ax⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨T, ta, ct, ft⟩ := every a ax
  have tx := ta.trans (erase_subset ..)
  obtain ⟨b, bt⟩ := card_pos.mp (show 0 < T.card by omega)
  obtain ⟨U, ub, cu, fu⟩ := every b (tx bt)
  have ux := ub.trans (erase_subset ..)
  have tu := h.linear ft ct fu cu (fun e => notMem_erase _ _ (ub (e ▸ bt)))
  have := card_union_add_card_inter T U
  have sub := union_subset tx ux
  have := card_le_card sub
  have union := eq_of_subset_of_card_le sub (by omega)
  obtain ⟨z, zi⟩ := card_pos.mp (show 0 < (T ∩ U).card by omega)
  obtain ⟨zt, zu⟩ := mem_inter.mp zi
  obtain ⟨W, wz, cw, fw⟩ := every z (tx zt)
  have tw := h.linear ft ct fw cw (fun e => notMem_erase _ _ (wz (e ▸ zt)))
  have uw := h.linear fu cu fw cw (fun e => notMem_erase _ _ (wz (e ▸ zu)))
  have wx := wz.trans (erase_subset ..)
  have small : W ⊆ (T ∩ W) ∪ (U ∩ W) := by
    intro x xw
    have xu : x ∈ T ∪ U := by rw [union]; exact wx xw
    rcases mem_union.mp xu with xt | xu
    · exact mem_union_left _ (mem_inter.mpr ⟨xt,xw⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨xu,xw⟩)
  have := (card_le_card small).trans (card_union_le ..)
  omega

/-- At most three points can have all their triples in F. -/
private theorem clique_bound (h : System F G)
    (all : ∀ T ⊆ X, T.card = 3 → F T) : X.card ≤ 3 := by
  by_contra lt
  obtain ⟨Y, yx, cy⟩ := exists_subset_card_eq (show 4 ≤ X.card by omega)
  obtain ⟨a, ay, b, by', ab⟩ := one_lt_card.mp (show 1 < Y.card by omega)
  have ca : (Y.erase a).card = 3 := by rw [card_erase_of_mem ay, cy]
  have cb : (Y.erase b).card = 3 := by rw [card_erase_of_mem by', cy]
  have ne : Y.erase a ≠ Y.erase b := by
    intro eq
    exact notMem_erase a Y (eq.symm ▸ (mem_erase.mpr ⟨ab,ay⟩ : a ∈ Y.erase b))
  have := h.linear (all _ ((erase_subset ..).trans yx) ca) ca
    (all _ ((erase_subset ..).trans yx) cb) cb ne
  have := card_le_card (union_subset (erase_subset a Y) (erase_subset b Y))
  have := card_union_add_card_inter (Y.erase a) (Y.erase b)
  omega

private theorem clique_pairs (h : System F G) (lift : ∀ T : Finset V, T.card = 3 → G T → F T)
    (pairs : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G {x,y}) : X.card ≤ 3 := by
  apply clique_bound h
  intro T tx ct
  apply lift T ct
  obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := card_eq_three.mp ct
  obtain ⟨hx,hy,hz⟩ := (show x ∈ X ∧ y ∈ X ∧ z ∈ X by
    simpa only [insert_subset_iff, singleton_subset_iff] using tx)
  have g := h.gc (pairs x hx y hy xy) (pairs y hy z hz yz)
  rwa [insert_union, singleton_union, insert_eq_of_mem (mem_insert_self ..)] at g

private theorem unique_completion (h : System F G)
    (lift : ∀ T : Finset V, T.card = 3 → G T → F T)
    (cx : X.card = 2) {x y : V} (nx : x ∉ X) (ny : y ∉ X)
    (gx : G (insert x X)) (gy : G (insert y X)) : x = y := by
  have ca : (insert x X).card = 3 := by rw [card_insert_of_notMem nx, cx]
  have cb : (insert y X).card = 3 := by rw [card_insert_of_notMem ny, cx]
  by_contra ne
  have diff : insert x X ≠ insert y X := by
    intro eq
    exact nx ((mem_insert.mp (eq ▸ (mem_insert_self x X) : x ∈ insert y X)).resolve_left ne)
  have := h.linear (lift _ ca gx) ca (lift _ cb gy) cb diff
  have := card_le_card (subset_inter (subset_insert x X) (subset_insert y X))
  omega

/-- If all G-triples are F-triples, take a G-pair among the points
without G-singletons. Outside that pair and its at most one completion,
every pair must itself be a G-pair. -/
private theorem all_linear [Fintype V] (h : System F G) (large : 8 ≤ Fintype.card V)
    (lift : ∀ T : Finset V, T.card = 3 → G T → F T) : False := by
  classical
  let N := univ.filter (fun x : V => ¬ G {x})
  have cn : 5 ≤ N.card := by
    have few : (univ.filter (fun x : V => G {x})).card ≤ 3 := by
      apply clique_pairs h lift
      intro x hx y hy _
      rw [← singleton_union]
      exact h.gc (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have := card_filter_add_card_filter_not (s := univ) (fun x : V => G {x})
    rw [card_univ] at this
    dsimp [N]
    omega
  have edge : ∃ x ∈ N, ∃ y ∈ N, x ≠ y ∧ G {x,y} := by
    by_contra no
    have small : N.card ≤ 3 := by
      apply clique_bound h
      intro T tn ct
      apply lift T ct
      exact take_triple ct (h.hitG T ct) (fun x hx => (mem_filter.mp (tn hx)).2)
        (fun x hx y hy ne g => no ⟨x,tn hx,y,tn hy,ne,g⟩)
    omega
  obtain ⟨x,hx,y,hy,xy,g⟩ := edge
  let E : Finset V := {x,y}
  have ce : E.card = 2 := card_pair xy
  have en : E ⊆ N := insert_subset hx (singleton_subset_iff.mpr hy)
  let B := univ.filter (fun p => p ∉ E ∧ G (insert p E))
  have cb : B.card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨np,gp⟩ := (mem_filter.mp hp).2
    obtain ⟨nq,gq⟩ := (mem_filter.mp hq).2
    exact unique_completion h lift ce np nq gp gq
  let W := univ \ (E ∪ B)
  have cw : 5 ≤ W.card := by
    have := card_union_le E B
    dsimp [W]
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  have outside : ∀ p ∈ W, p ∉ E ∧ ¬ G (insert p E) := by
    intro p hp
    have notin := (mem_sdiff.mp hp).2
    have pe : p ∉ E := fun he => notin (mem_union_left _ he)
    exact ⟨pe, fun gp => notin (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,pe,gp⟩))⟩
  have single (p) (hp : p ∈ W) : ¬ G {p} := by
    intro gp
    apply (outside p hp).2
    rw [← singleton_union]
    exact h.gc gp g
  have cross (p) (hp : p ∈ W) (u) (hu : u ∈ E) : ¬ G {p,u} := by
    intro gp
    have both := h.gc gp (show G E from g)
    rw [insert_union, singleton_union, insert_eq_of_mem hu] at both
    exact (outside p hp).2 both
  have small : W.card ≤ 3 := by
    apply clique_pairs h lift
    intro p hp q hq pq
    by_contra missing
    have force (u) (hu : u ∈ E) : G {u,p,q} := by
      have ns : ¬ G {u} := (mem_filter.mp (en hu)).2
      have np := (outside p hp).1
      have nq := (outside q hq).1
      have ct : ({u,p,q} : Finset V).card = 3 :=
        card_eq_three.mpr ⟨u,p,q,fun e => np (e ▸ hu), fun e => nq (e ▸ hu),pq,rfl⟩
      apply take_triple ct (h.hitG _ ct)
      · intro a ha
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        · exact ns
        · exact single _ hp
        · exact single _ hq
      intro a ha b hb ne
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        try exact (ne rfl).elim
      · rw [pair_comm]
        exact cross _ hp _ hu
      · rw [pair_comm]
        exact cross _ hq _ hu
      · exact cross _ hp _ hu
      · exact missing
      · exact cross _ hq _ hu
      · rw [pair_comm]
        exact missing
    have out (u) (hu : u ∈ E) : u ∉ ({p,q} : Finset V) := by
      simp only [mem_insert, mem_singleton]
      exact fun hu' => hu'.elim (fun e => (outside p hp).1 (e ▸ hu))
        (fun e => (outside q hq).1 (e ▸ hu))
    have xe : x ∈ E := mem_insert_self ..
    have ye : y ∈ E := by simp [E]
    exact xy (unique_completion h lift (card_pair pq) (out x xe) (out y ye)
      (force x xe) (force y ye))
  omega

/-- In the covered case there must be two disjoint nontrivial components
of the graph of F-pairs. -/
theorem two_blocks [Fintype V] (h : System F G) (large : 8 ≤ Fintype.card V)
    (ns : ∀ x, ¬ F {x}) (cover : Covered F G) :
    ∃ P Q, Block F P ∧ Block F Q ∧ Disjoint P Q := by
  by_cases edge : ∃ u v : V, u ≠ v ∧ F {u,v}
  case neg =>
    refine (all_linear h large ?_).elim
    intro T ct gt
    exact take_triple ct (cover T ct gt) (fun x _ => ns x)
      (fun x _ y _ xy f => edge ⟨x,y,xy,f⟩)
  obtain ⟨u,v,uv,fu⟩ := edge
  obtain ⟨P,bp,up,vp⟩ := h.block uv fu
  by_contra no
  have only (x y : V) (xy : x ≠ y) (f : F {x,y}) : x ∈ P ∧ y ∈ P := by
    obtain ⟨Q,bq,xq,yq⟩ := h.block xy f
    have eq : P = Q := by
      by_contra diff
      exact no ⟨P,Q,bp,bq,bp.apart bq diff⟩
    exact eq.symm ▸ And.intro xq yq
  have spare : 5 ≤ (univ \ P).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    have := bp.hi
    omega
  obtain ⟨X,xp,cx⟩ := exists_subset_card_eq spare
  apply five_hole h cx
  intro a ax
  let Y := X.erase a
  have apart (x) (px : x ∈ P) : x ∉ Y :=
    fun hx => (mem_sdiff.mp (xp (mem_of_mem_erase hx))).2 px
  have size : (insert u Y).card = 5 := by
    rw [card_insert_of_notMem (apart u up), show Y.card = 4 by
      rw [show Y = X.erase a from rfl, card_erase_of_mem ax, cx]]
  obtain ⟨T,ty,ct,gt⟩ := h.five _ size
  have here (x) (xt : x ∈ T) (px : x ∈ P) : x = u :=
    (mem_insert.mp (ty xt)).resolve_right (apart x px)
  have ft : F T := by
    apply take_triple ct (cover T ct gt) (fun x _ => ns x)
    intro x xt y yt xy f
    obtain ⟨px,py⟩ := only x y xy f
    exact xy ((here x xt px).trans (here y yt py).symm)
  have absent : u ∉ T := fun ut => uv (here v (h.triple_closed ft ct ut fu) vp).symm
  exact ⟨T, fun x xt => (mem_insert.mp (ty xt)).resolve_left
    (fun e => absent (e ▸ xt)), ct, ft⟩

end Stars.FourTail
