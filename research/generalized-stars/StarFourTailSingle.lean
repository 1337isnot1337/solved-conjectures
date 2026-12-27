import StarFourTailDefs

/-! # Elimination of F-singletons in a four-position tail

Outside an F-singleton the F-pairs form a matching. Every G-triple there
must contain a matched pair, but cannot have all three points matched.
-/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V] {F G : Finset V → Prop}
  {U S T P Q : Finset V}

/-- Choose a G-triple in a set of size at least five. -/
private theorem triple_in (h : System F G) (size : 5 ≤ S.card) :
    ∃ T ⊆ S, T.card = 3 ∧ G T := by
  obtain ⟨W, ws, cw⟩ := exists_subset_card_eq size
  obtain ⟨T, tw, ct, gt⟩ := h.five W cw
  exact ⟨T, tw.trans ws, ct, gt⟩

/-- Extend a G-triple by one point. Since the four-set cannot be an F-set,
in the absence of F-triples it must contain an F-singleton or F-pair. -/
private theorem small_in_extension (h : System F G)
    (nt : ∀ T ⊆ U, T.card = 3 → ¬ F T)
    (tu : T ⊆ U) (ct : T.card = 3) (gt : G T) {x : V} (xu : x ∈ U) (xt : x ∉ T) :
    ∃ P ⊆ insert x T, P.Nonempty ∧ P.card ≤ 2 ∧ F P := by
  have c : (insert x T).card = 4 := by rw [card_insert_of_notMem xt, ct]
  obtain ⟨P, ps, ne, fp⟩ := h.hitF _ c
  refine ⟨P, ps, ne, ?_, fp⟩
  have n3 : P.card ≠ 3 := fun e => nt P (ps.trans (insert_subset xu tu)) e fp
  by_contra! bad
  have eq := eq_of_subset_of_card_le ps (by omega)
  exact h.avoid (eq ▸ fp) c gt ct (subset_insert x T)

/-- Two F-singletons leave at least six points with no F-pairs. Every
five of those points would then contain a further singleton. -/
private theorem no_more_singletons (h : System F G) (size : 7 ≤ U.card)
    (nt : ∀ T ⊆ U, T.card = 3 → ¬ F T) : ∀ y ∈ U, ¬ F {y} := by
  intro y yu fy
  have no_pair : ∀ P ⊆ U.erase y, P.card = 2 → ¬ F P := by
    intro P ps cp fp
    obtain ⟨pu, yp⟩ := subset_erase.mp ps
    apply nt (insert y P) (insert_subset yu pu) (by rw [card_insert_of_notMem yp, cp])
    simpa only [singleton_union] using h.fc fy fp
  have further : ∀ S ⊆ U.erase y, 5 ≤ S.card → ∃ z ∈ S, F {z} := by
    intro S ss cs
    obtain ⟨T, ts, ct, gt⟩ := triple_in h cs
    obtain ⟨x, xs, xt⟩ := exists_mem_notMem_of_card_lt_card (show T.card < S.card by omega)
    have su := ss.trans (erase_subset y U)
    obtain ⟨P, pi, ne, hi, fp⟩ := small_in_extension h nt (ts.trans su) ct gt (su xs) xt
    have ps := pi.trans (insert_subset xs ts)
    have n2 : P.card ≠ 2 := fun e => no_pair P (ps.trans ss) e fp
    have pos := card_pos.mpr ne
    obtain ⟨z, rfl⟩ := card_eq_one.mp (show P.card = 1 by omega)
    exact ⟨z, singleton_subset_iff.mp ps, fp⟩
  have cy : 6 ≤ (U.erase y).card := by rw [card_erase_of_mem yu]; omega
  obtain ⟨z, zs, fz⟩ := further _ (Subset.refl _) (by omega)
  obtain ⟨w, ws, fw⟩ := further _ (erase_subset z _) (by rw [card_erase_of_mem zs]; omega)
  obtain ⟨wz, wy⟩ := mem_erase.mp ws
  apply no_pair {w,z} (insert_subset wy (singleton_subset_iff.mpr zs)) (card_pair wz)
  simpa only [singleton_union] using h.fc fw fz

/-- A matched pair in the set of points outside the singleton. -/
private structure Edge (F : Finset V → Prop) (U P : Finset V) : Prop where
  sub : P ⊆ U
  two : P.card = 2
  full : F P

private theorem apart (h : System F G) (nt : ∀ T ⊆ U, T.card = 3 → ¬ F T)
    (p : Edge F U P) (q : Edge F U Q) (ne : P ≠ Q) : Disjoint P Q := by
  by_contra bad
  obtain ⟨x, xp, xq⟩ := not_disjoint_iff.mp bad
  have lower := card_pos.mpr (show (P ∩ Q).Nonempty from ⟨x, mem_inter.mpr ⟨xp, xq⟩⟩)
  have upper : (P ∩ Q).card < 2 := by
    by_contra! b
    have e1 : P ∩ Q = P := eq_of_subset_of_card_le inter_subset_left (p.two ▸ b)
    have e2 : P ∩ Q = Q := eq_of_subset_of_card_le inter_subset_right (q.two ▸ b)
    exact ne (e1.symm.trans e2)
  apply nt _ (union_subset p.sub q.sub) _ (h.fc p.full q.full)
  have count := card_union_add_card_inter P Q
  rw [p.two, q.two] at count
  omega

/-- If the triple contained no edge, each of at least four outside points
would have a mate in the triple. The matching makes this map injective. -/
private theorem edge_in_triple (h : System F G) (size : 7 ≤ U.card)
    (nt : ∀ T ⊆ U, T.card = 3 → ¬ F T) (ns : ∀ y ∈ U, ¬ F {y})
    (tu : T ⊆ U) (ct : T.card = 3) (gt : G T) :
    ∃ P ⊆ T, Edge F U P := by
  by_contra bad
  have mates : ∀ x : ↥(U \ T), ∃ y : ↥T, ∃ P, Edge F U P ∧
      x.val ∈ P ∧ y.val ∈ P ∧ P ⊆ insert x.val T := by
    intro x
    obtain ⟨xu, xt⟩ := mem_sdiff.mp x.prop
    obtain ⟨P, pi, ne, hi, fp⟩ := small_in_extension h nt tu ct gt xu xt
    have pu := pi.trans (insert_subset xu tu)
    have c : P.card = 2 := by
      have pos := card_pos.mpr ne
      by_contra n2
      obtain ⟨z, eq⟩ := card_eq_one.mp (show P.card = 1 by omega)
      subst P
      exact ns z (singleton_subset_iff.mp pu) fp
    have edge : Edge F U P := ⟨pu, c, fp⟩
    have xp : x.val ∈ P := by
      by_contra no
      apply bad
      refine ⟨P, ?_, edge⟩
      intro y yp
      exact (mem_insert.mp (pi yp)).resolve_left (fun e => no (e ▸ yp))
    obtain ⟨y, ys⟩ := card_pos.mp (show 0 < (P.erase x.val).card by
      rw [card_erase_of_mem xp, c]; decide)
    exact ⟨⟨y, subset_insert_iff.mp pi ys⟩, P, edge, xp, (mem_erase.mp ys).2, pi⟩
  let f : ↥(U \ T) → ↥T := fun x => (mates x).choose
  have inj : Function.Injective f := by
    intro x z eq
    obtain ⟨P, p, xp, yp, _⟩ := (mates x).choose_spec
    obtain ⟨Q, q, _, yq, qi⟩ := (mates z).choose_spec
    change (f x).val ∈ P at yp
    rw [eq] at yp
    have same : P = Q := by
      by_contra ne
      exact not_disjoint_iff.mpr ⟨_, yp, yq⟩ (apart h nt p q ne)
    rw [same] at xp
    exact Subtype.ext ((mem_insert.mp (qi xp)).resolve_right (mem_sdiff.mp x.prop).2)
  have bound := card_le_card_of_injective inj
  rw [card_sdiff_of_subset tu, ct] at bound
  omega

/-- Three disjoint edges give a G-triple on matched points. The edge
contained in that triple and the edge of its third point give a forbidden
four-set. -/
private theorem no_three_edges (h : System F G) (size : 7 ≤ U.card)
    (nt : ∀ T ⊆ U, T.card = 3 → ¬ F T) (ns : ∀ y ∈ U, ¬ F {y})
    {R : Finset V} (p : Edge F U P) (q : Edge F U Q) (r : Edge F U R)
    (pq : P ≠ Q) (pr : P ≠ R) (qr : Q ≠ R) : False := by
  have c : 5 ≤ (P ∪ Q ∪ R).card := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨apart h nt p r pr, apart h nt q r qr⟩),
        card_union_of_disjoint (apart h nt p q pq), p.two, q.two, r.two]
    decide
  obtain ⟨T, ts, ct, gt⟩ := triple_in h c
  have tu := ts.trans (union_subset (union_subset p.sub q.sub) r.sub)
  obtain ⟨A, at', a⟩ := edge_in_triple h size nt ns tu ct gt
  obtain ⟨x, xt, xa⟩ := exists_mem_notMem_of_card_lt_card
    (show A.card < T.card by rw [a.two, ct]; decide)
  obtain ⟨B, b, xb⟩ : ∃ B, Edge F U B ∧ x ∈ B := by
    rcases mem_union.mp (ts xt) with xpq | xr
    · rcases mem_union.mp xpq with xp | xq
      · exact ⟨P, p, xp⟩
      · exact ⟨Q, q, xq⟩
    · exact ⟨R, r, xr⟩
  have ne : A ≠ B := fun eq => xa (eq.symm ▸ xb)
  refine h.avoid (h.fc a.full b.full) ?_ gt ct ?_
  · rw [card_union_of_disjoint (apart h nt a b ne), a.two, b.two]
  · have eq := eq_of_subset_of_card_le (insert_subset xt at')
      (by rw [card_insert_of_notMem xa, a.two, ct])
    rw [← eq]
    exact insert_subset (mem_union_right _ xb) subset_union_left

/-- On at least eight points there is no F-singleton. In its complement
an edge survives each deletion of up to two points. Deleting one endpoint
from each chosen edge therefore yields three distinct edges. -/
theorem no_singleton [Fintype V] (h : System F G) (large : 8 ≤ Fintype.card V) :
    ∀ x, ¬ F {x} := by
  intro x fx
  let U := (univ : Finset V).erase x
  have size : 7 ≤ U.card := by
    rw [show U = univ.erase x from rfl, card_erase_of_mem (mem_univ x), card_univ]
    omega
  have nt : ∀ T ⊆ U, T.card = 3 → ¬ F T := by
    intro T tu ct ft
    have xt := (subset_erase.mp tu).2
    apply h.avoid (h.fc fx ft) _ (h.inc ft) ct subset_union_right
    rw [singleton_union, card_insert_of_notMem xt, ct]
  have ns := no_more_singletons h size nt
  have find_edge : ∀ S ⊆ U, 5 ≤ S.card → ∃ P ⊆ S, Edge F U P := by
    intro S su cs
    obtain ⟨T, ts, ct, gt⟩ := triple_in h cs
    obtain ⟨P, pt, p⟩ := edge_in_triple h size nt ns (ts.trans su) ct gt
    exact ⟨P, pt.trans ts, p⟩
  obtain ⟨P, _, p⟩ := find_edge U (Subset.refl _) (by omega)
  obtain ⟨y, yp⟩ := card_pos.mp (show 0 < P.card by rw [p.two]; decide)
  have cy : 6 ≤ (U.erase y).card := by rw [card_erase_of_mem (p.sub yp)]; omega
  obtain ⟨Q, qs, q⟩ := find_edge _ (erase_subset y U) (by omega)
  obtain ⟨z, zq⟩ := card_pos.mp (show 0 < Q.card by rw [q.two]; decide)
  obtain ⟨R, rs, r⟩ := find_edge _ ((erase_subset z _).trans (erase_subset y U))
    (by rw [card_erase_of_mem (qs zq)]; omega)
  obtain ⟨ry, zr⟩ := subset_erase.mp rs
  exact no_three_edges h size nt ns p q r
    (fun eq => (subset_erase.mp qs).2 (eq ▸ yp))
    (fun eq => (subset_erase.mp ry).2 (eq ▸ yp))
    (fun eq => zr (eq ▸ zq))

end Stars.FourTail
