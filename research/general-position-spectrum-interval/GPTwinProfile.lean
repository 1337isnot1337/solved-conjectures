import GPTwinDetour
import GPTwinPath
import GPTwinGate
import GPDegreeProfile

/-!
# The two exterior lengths of a crossing

Keep an edge of the ear in the terminal set while following a path
from p. At the target capacity, a missing score forces the outside
remainder to be a union of cliques. If q remains, it must be isolated.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X P B : Finset V} {x y p q a b : V} {t : ℕ} {s r : V → ℕ}

/-- With q a sink, every directed two-step path on the terminal set
lies in B or in the clique consisting of x, y and q. -/
private theorem full_cap (m : MissingDegree U t) (ear : Ear U X p q)
    (hx : x ∈ X) (hy : y ∈ X) (out : Disjoint X B) (away : p ∉ B)
    (cl : ¬ ContainsP3 U B) :
    cap U (insert x (insert y B)) = (insert x (insert y B)).card := by
  let H := insert x (insert y B)
  have casesH (u) (hu : u ∈ H) : u ∈ X ∨ u ∈ B := by
    simp only [H, mem_insert] at hu
    rcases hu with rfl | rfl | hb
    · exact .inl hx
    · exact .inl hy
    exact .inr hb
  have attach (u) (hu : u ∈ X) (v) (hv : v ∈ B) (adj : U u v) : v = q :=
    ((ear.adj u hu v).mp adj).resolve_left (fun h => disjoint_left.mp out h.1 hv)
      |>.resolve_left (fun e => away (e ▸ hv))
  obtain ⟨D, o, dec, step⟩ := key_order m.sym m.loopless (fun y => if y = q then 0 else 1)
  refine le_antisymm (capacity_le_card _ _) (trans_bound o (Subset.refl _) ?_)
  intro i hi j hj k hk ij jk
  have jq : j ≠ q := by
    intro h
    subst j
    have kq : k ≠ q := fun e => m.loopless q ((o q q).1 (e ▸ jk))
    simpa [kq] using dec q k jk
  obtain ⟨ne, direct⟩ := step i j k ij jk
  apply direct
  have uij := (o _ _).1 ij
  have ukj := (m.sym _ _).mp ((o _ _).1 jk)
  rcases casesH j hj with jx | jb
  · have inside (v) (hv : v ∈ H) (adj : U v j) : v ∈ X ∨ v = q :=
      (casesH v hv).imp_right (fun vb => attach _ jx _ vb ((m.sym _ _).mp adj))
    rcases inside i hi uij with ix | e
    · exact (ear.adj _ ix _).mpr ((inside k hk ukj).imp
        (fun kx => ⟨kx,ne.symm⟩) (fun e => .inr e))
    subst i
    have kx := (inside k hk ukj).resolve_right ne.symm
    exact (m.sym _ _).mpr ((ear.adj _ kx _).mpr (.inr (.inr rfl)))
  have ib := (casesH i hi).resolve_left (fun ix => jq (attach _ ix _ jb uij))
  have kb := (casesH k hk).resolve_left (fun kx => jq (attach _ kx _ jb ukj))
  exact by_contra fun gap => cl ⟨i, ib, j, jb, k, kb, uij, (o _ _).1 jk, ne, gap⟩

/-- If q has a neighbour in B, making the terminal set one vertex
smaller gives an induced path y,q,w. Its complement is the ear except
y followed by the initial path. -/
private theorem isolated (m : MissingDegree U t) (ear : Ear U X p q)
    (hy : y ∈ X) (ord : PathOrder U P s) (dis : Disjoint X P)
    (hp : p ∈ P) (first : s p = 0) (eq : B = (univ \ X) \ P)
    (cl : ¬ ContainsP3 U B) (size : B.card + 2 = t)
    (hq : q ∈ B) (w : V) (hw : w ∈ B) : ¬ U q w := by
  intro qw
  let H := insert y B
  have outside {v : V} (hv : v ∈ B) : v ∉ X ∧ v ∉ P := by
    rw [eq] at hv
    exact ⟨(mem_sdiff.mp (mem_sdiff.mp hv).1).2, (mem_sdiff.mp hv).2⟩
  have yn : y ∉ B := fun h => (outside h).1 hy
  have py : p ≠ y := fun e => ear.px (e.symm ▸ hy)
  have ph : p ∉ H := fun h => (outside ((mem_insert.mp h).resolve_left py)).2 hp
  have only (v : V) (hv : v ∈ B) : U y v ↔ v = q := by
    have vp : v ≠ p := fun e => (outside hv).2 (e.symm ▸ hp)
    simp [ear.adj y hy v, (outside hv).1, vp]
  have comp : univ \ H = X.erase y ∪ P := by
    ext z
    by_cases h : z = y
    · subst z
      simp [H, disjoint_left.mp dis hy]
    simp only [H, eq, mem_sdiff, mem_univ, true_and, mem_insert, h, false_or,
      mem_union, mem_erase, ne_eq, not_false_eq_true]
    tauto
  obtain ⟨r, hr, _, _⟩ := ear_prefix ear ord dis hp first (X.erase y) (erase_subset _ _)
  have app : HasPath U (univ \ H) := by rw [comp]; exact ⟨r, hr⟩
  have p3 : ContainsP3 U H := by
    refine ⟨y, mem_insert_self .., q, mem_insert_of_mem hq, w, mem_insert_of_mem hw,
      (only _ hq).mpr rfl, qw, fun e => yn (e.symm ▸ hw), ?_⟩
    exact fun e => m.loopless q (((only _ hw).mp e) ▸ qw)
  have inside {i j : V} (hi : i ∈ H.erase q) (hj : j ∈ H.erase q) (ij : U i j) : i ∈ B := by
    apply (mem_insert.mp (mem_of_mem_erase hi)).resolve_left
    intro iy
    subst i
    have jy : j ≠ y := fun e => m.loopless y (e ▸ ij)
    have jb := (mem_insert.mp (mem_of_mem_erase hj)).resolve_left jy
    exact (mem_erase.mp hj).1 ((only _ jb).mp ij)
  have goal : H.card + 1 = t := by rw [show H = insert y B by rfl, card_insert_of_notMem yn]; omega
  apply m.miss
  rw [← goal]
  apply entry_clusters m.sym m.loopless app (fun e => ph (e.symm ▸ mem_univ _)) q
    (mem_insert_of_mem hq) p3
  · rintro ⟨i, hi, j, hj, k, hk, ij, jk, rest⟩
    exact cl ⟨i, inside hi hj ij, j, inside hj hk jk, k, inside hk hj ((m.sym _ _).mp jk),
      ij, jk, rest⟩
  intro i hi j hj ij qi
  exact by_contra fun gap => cl ⟨q, hq, i, inside hi hj ij, j, inside hj hi ((m.sym _ _).mp ij),
    qi, ij, (mem_erase.mp hj).1.symm, gap⟩

private theorem singleton_path (path : GapPath U t r X p q) (small : ¬ 2 ≤ X.card) :
    ∃ x, DegreePath U r p x q := by
  have count := path.card
  have gap := path.pq
  obtain ⟨x, eq⟩ := card_eq_one.mp (show X.card = 1 by omega)
  have hx : x ∈ X := by rw [eq]; simp
  have := (path.inside x).mp hx
  refine ⟨x, path.ord, by omega, by omega, ?_⟩
  intro z
  rw [path.ear.adj x hx z, eq, mem_singleton]
  tauto

/-- Stop when the outside vertices still unused, together with an edge
of the ear, have capacity t. A missing t then constrains the remainder. -/
private theorem stop_gate (m : MissingDegree U t) (ear : Ear U X p q)
    (large : 2 ≤ X.card) (high : t ≤ cap U (univ \ X))
    (ord : PathOrder U P s) (dis : Disjoint X P) (hp : p ∈ P) (first : s p = 0)
    (finish : cap U ((univ \ X) \ P) + 2 ≤ t) :
    ∃ k, k ≤ P.card ∧
      let B := (univ \ X) \ before P s k
      B.card + 2 = t ∧ ¬ ContainsP3 U B ∧ (q ∈ B → ∀ w ∈ B, ¬ U q w) := by
  obtain ⟨x, hx, y, hy, xy⟩ := one_lt_card.mp large
  have endcap : cap U (insert x (insert y ((univ \ X) \ P))) ≤ t := by
    obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
    let W := (univ \ X) \ P
    have sub : W ⊆ insert x (insert y W) :=
      fun _ h => mem_insert_of_mem (mem_insert_of_mem h)
    have dif : insert x (insert y W) \ W ⊆ {x,y} := by
      intro z hz
      obtain ⟨ins, out⟩ := mem_sdiff.mp hz
      simp only [mem_insert, mem_singleton] at ins ⊢
      exact ins.imp_right fun h => h.resolve_right out
    exact (cap_growth U D o _ _ sub).trans
      ((Nat.add_le_add_left ((card_le_card dif).trans card_le_two) _).trans finish)

  obtain ⟨k, pos, le, eq⟩ := ear_prefix_cap m ear hx hy xy high ord hp first endcap
  let A := before P s k
  let B := (univ \ X) \ A
  have into : A ⊆ P := filter_subset _ _
  have pa : p ∈ A := mem_filter.mpr ⟨hp, first.trans_lt pos⟩
  have pb : p ∉ B := fun h => (mem_sdiff.mp h).2 pa
  have oa := (path_parts ord le).2.2
  have da : Disjoint X A := disjoint_of_subset_right into dis
  have out : Disjoint X B :=
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h
  have cl : ¬ ContainsP3 U B := by
    intro p3
    have later (h : q ∈ A) : 0 < s q := by
      apply Nat.pos_of_ne_zero
      exact fun e => ear.pq (ord.inj p hp q (into h) (first.trans e.symm))
    apply m.miss
    rw [← eq]
    exact twin_gate m.sym m.loopless ear hx hy xy oa da pa first later p3
  have size : B.card + 2 = t := by
    have card := (full_cap m ear hx hy out pb cl).symm.trans eq
    have outx : x ∉ insert y B :=
      fun h => disjoint_left.mp out hx ((mem_insert.mp h).resolve_left xy)
    rwa [card_insert_of_notMem outx, card_insert_of_notMem (disjoint_left.mp out hy)] at card
  exact ⟨k, le, size, cl, isolated m ear hy oa da pa first rfl cl size⟩

/-- A complete first side would leave the attachment p with a neighbour
after taking any prefix starting at q, contradicting isolation. -/
theorem missing_side (m : MissingDegree U t) (path : GapPath U t r X p q) :
    ¬ Clique U (front r (r p + 1)) := by
  by_cases large : 2 ≤ X.card
  swap
  · obtain ⟨x, hx⟩ := singleton_path path large
    rw [hx.px]
    exact Pair.missing_side m hx
  intro cl
  let L := front r (r p + 1)
  let P := (univ \ X) \ L
  have gap := path.pq
  have lt := path.lt q
  have side := (path.sides large).1
  have sub : L ⊆ univ \ X := by
    intro u hu
    have le : r u < r p + 1 := mem_front.mp hu
    simp only [mem_sdiff, mem_univ, true_and, path.inside]
    omega
  have mem (u) : u ∈ P ↔ r q ≤ r u := by
    simp only [P, L, mem_sdiff, mem_univ, true_and, path.inside, mem_front]
    omega
  let s := fun u => r u - r q
  have ord : PathOrder U P s := by
    apply middle_order path.ord P (r q) (Fintype.card V) lt.le le_rfl
    intro u
    rw [mem]
    have := path.lt u
    omega
  have dis : Disjoint X P :=
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h
  have finish : cap U ((univ \ X) \ P) + 2 ≤ t := by
    have bound := path.left m cl
    rw [show (univ \ X) \ P = L from Finset.sdiff_sdiff_eq_self sub]
    have card : L.card = r p + 1 := card_front path.ord _ (path.lt p)
    have := capacity_le_card U L
    omega
  obtain ⟨k, _, _, _, isolated⟩ := stop_gate m path.ear.rev large path.high ord dis
    ((mem q).mpr le_rfl) (Nat.sub_self _) finish
  have keep (u) (hu : u ∈ L) : u ∈ (univ \ X) \ before P s k :=
    mem_sdiff.mpr ⟨sub hu, fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hu⟩
  obtain ⟨w, _, rw⟩ := path.ord.onto 0 (by rw [card_univ]; omega)
  have pl : p ∈ L := mem_front.mpr (Nat.lt_succ_self _)
  have wl : w ∈ L := mem_front.mpr (by omega)
  exact isolated (keep p pl) w (keep w wl)
    (cl _ pl _ wl (fun e => by have := congrArg r e; omega))

omit [Fintype V] [DecidableEq V] in
private theorem piece_clique (sym : ∀ u v, U u v ↔ U v u)
    (cl : ¬ ContainsP3 U B) (sub : P ⊆ B) (path : HasPath U P) : Clique U P := by
  apply (clique_or_path sym path).resolve_right
  rintro ⟨i, hi, j, hj, k, hk, rest⟩
  exact cl ⟨i, sub hi, j, sub hj, k, sub hk, rest⟩

/-- For every admissible crossing the strict outer parts are cliques
and their total size is t−2 or t−3. -/
theorem profile (m : MissingDegree U t) (path : GapPath U t r X p q)
    (e : Admissible U t r p q a b) : Clique U (front r (r a)) ∧
    Clique U (front (reverseRank r) (reverseRank r b)) ∧
    r a + reverseRank r b + 2 ≤ t ∧ t ≤ r a + reverseRank r b + 3 := by
  have ap := e.ax
  have qb := e.xb
  by_cases large : 2 ≤ X.card
  swap
  · obtain ⟨x, hx⟩ := singleton_path path large
    have := hx.px
    have := hx.xq
    exact Pair.profile m hx ⟨by omega, by omega, e.edge, e.close⟩
  have gap := path.pq
  have lb := path.lt b
  let L := front r (r a)
  let W := front (reverseRank r) (reverseRank r b)
  let P := (univ \ X) \ (L ∪ W)
  obtain ⟨s, ord, first, last⟩ := ear_detour m.sym path.ord (by omega : r p < r q)
    path.inside ap qb e.edge
  change PathOrder U P s at ord
  change s q + 1 = P.card at last
  have mem (u) : u ∈ L ∪ W ↔ r u < r a ∨ r b < r u := by
    simp only [L, W, mem_union, mem_front, reverseRank]
    have := path.lt u
    omega
  have outside : L ∪ W ⊆ univ \ X := by
    intro u hu
    have := (mem u).mp hu
    simp only [mem_sdiff, mem_univ, true_and, path.inside]
    omega
  have hp : p ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, path.ear.px⟩,
    fun h => by have := (mem p).mp h; omega⟩
  have hq : q ∈ P := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, path.ear.qx⟩,
    fun h => by have := (mem q).mp h; omega⟩
  have dis : Disjoint X P :=
    disjoint_left.mpr fun _ h hb => (mem_sdiff.mp (mem_sdiff.mp hb).1).2 h
  have close : cap U L + cap U W + 2 ≤ t := e.close
  have finish : cap U ((univ \ X) \ P) + 2 ≤ t := by
    obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
    rw [show (univ \ X) \ P = L ∪ W from Finset.sdiff_sdiff_eq_self outside]
    exact (Nat.add_le_add_right (capacity_sum o L W) 2).trans close

  obtain ⟨k, le, size, cl, blocked⟩ := stop_gate m path.ear large path.high ord dis hp first finish
  let A := before P s k
  let B := (univ \ X) \ A
  have sub : A ⊆ P := filter_subset _ _
  have keep : L ∪ W ⊆ B := fun _ h =>
    mem_sdiff.mpr ⟨outside h, fun ha => (mem_sdiff.mp (sub ha)).2 h⟩
  have rev := path.rev m.sym
  have left : Clique U L := piece_clique m.sym cl (subset_union_left.trans keep)
    ⟨_, front_order path.ord _ (path.lt a).le⟩
  have right : Clique U W := piece_clique m.sym cl (subset_union_right.trans keep)
    ⟨_, front_order rev.ord _ (rev.lt b).le⟩
  have lc : L.card = r a := card_front path.ord _ (path.lt a).le
  have wc : W.card = reverseRank r b := card_front rev.ord _ (rev.lt b).le
  rw [clique_cap m.sym m.loopless left, clique_cap m.sym m.loopless right, lc, wc] at close
  refine ⟨left, right, close, ?_⟩
  have remain (v) (hv : v ∈ P) (late : k ≤ s v) : v ∈ B :=
    mem_sdiff.mpr ⟨(mem_sdiff.mp hv).1, fun h => late.not_gt (mem_filter.mp h).2⟩
  have bound : P.card ≤ k + 1 := by
    by_contra! big
    obtain ⟨w, hw, sw⟩ := ord.onto (P.card - 2) (by omega)
    exact blocked (remain q hq (by omega)) w (remain w hw (by omega))
      ((m.sym _ _).mpr (ord.next w hw q hq (by omega)))
  have cover : B ⊆ (L ∪ W) ∪ (P \ A) := by
    intro v hv
    obtain ⟨out, late⟩ := mem_sdiff.mp hv
    by_cases h : v ∈ L ∪ W
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨out,h⟩,late⟩)
  change B.card + 2 = t at size
  have := (card_le_card cover).trans (card_union_le _ _)
  have : (P \ A).card = P.card - k := (path_parts ord le).1
  have := card_union_le L W
  omega

end GPInterval.Rank.Pair.Gap
