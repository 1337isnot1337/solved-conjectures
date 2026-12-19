import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra

/-!
# Cameron–Clow, Conjecture 7.3, co-diamond case

A longest path in a minimal non-colorable induced subgraph is spanning.
If an edge enters that path, neither endpoint can close it to a cycle.
Rotate the path at the neighbors of its first vertex. The other endpoint
and an outside vertex witness that all the resulting first vertices are
independent. These vertices require too many different colors after deletion
of the first vertex.

The definitions agree with the repository's Prove2MeCoDiamondPathPerfect mission.
-/

namespace Prove2MeCoDiamondPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def coDiamond (i j : Fin 4) : Prop :=
  (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0)

end Prove2MeCoDiamondPathPerfect

namespace CoDiamondProof
open SimpleGraph Prove2MeCoDiamondPathPerfect
open scoped List

variable {V : Type} {G : SimpleGraph V} {a b u v x y z : V}

private def Free (G : SimpleGraph V) : Prop :=
  ∀ {a b x y : V}, G.Adj a b → x ≠ a → x ≠ b → y ≠ a → y ≠ b → x ≠ y →
    ¬G.Adj a x → ¬G.Adj a y → ¬G.Adj b x → ¬G.Adj b y → ¬G.Adj x y → False

private theorem free_of_not_induces (h : ¬ Induces G coDiamond) : Free G := by
  intro a b x y hab hxa hxb hya hyb hxy ax ay bx by' xy
  apply h
  let f : Fin 4 → V := ![a,b,x,y]
  have hf : Function.Injective f := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [f, hab.ne, hab.ne.symm, hxa, hxa.symm, hxb, hxb.symm, hya, hya.symm,
        hyb, hyb.symm, hxy, hxy.symm]
  refine ⟨⟨f, hf⟩, ?_⟩
  have xa : ¬G.Adj x a := fun e => ax e.symm
  have ya : ¬G.Adj y a := fun e => ay e.symm
  have xb : ¬G.Adj x b := fun e => bx e.symm
  have yb : ¬G.Adj y b := fun e => by' e.symm
  have yx : ¬G.Adj y x := fun e => xy e.symm
  intro i j
  change G.Adj (f i) (f j) ↔ _
  fin_cases i <;> fin_cases j <;>
    simp [f, coDiamond, hab, hab.symm, ax, ay, bx, by', xy, xa, ya, xb, yb, yx]

variable {n : ℕ} {U A : Finset V}

private def Paint (G : SimpleGraph V) (n : ℕ) (U : Finset V) : Prop :=
  ∃ c : V → ℕ, (∀ v ∈ U, c v < n) ∧
    ∀ u ∈ U, ∀ v ∈ U, G.Adj u v → c u ≠ c v

private def Critical (G : SimpleGraph V) (n : ℕ) (U : Finset V) : Prop :=
  ¬ Paint G n U ∧ ∀ S : Finset V, S ⊂ U → Paint G n S

private lemma nonempty (h : Critical G n U) : U.Nonempty := by
  by_contra! h0
  apply h.1
  exact ⟨fun _ => 0, by simp [h0], by simp [h0]⟩

private lemma crossing (h : Critical G n U) (hA : A.Nonempty) (hs : A ⊂ U) :
    ∃ x ∈ U, x ∉ A ∧ ∃ z ∈ A, G.Adj x z := by
  classical
  by_contra! hno
  obtain ⟨c, hc, pc⟩ := h.2 A hs
  obtain ⟨d, hd, pd⟩ := h.2 (U \ A) (by
    refine ⟨Finset.sdiff_subset, fun ht => ?_⟩
    obtain ⟨a, ha⟩ := hA
    exact (Finset.mem_sdiff.mp (ht (hs.1 ha))).2 ha)
  apply h.1
  refine ⟨fun v => if v ∈ A then c v else d v, ?_, ?_⟩
  · intro v hv
    by_cases ht : v ∈ A
    · simpa [ht] using hc v ht
    · simpa [ht] using hd v (Finset.mem_sdiff.mpr ⟨hv,ht⟩)
  · intro u hu v hv e
    by_cases h₁ : u ∈ A <;> by_cases h₂ : v ∈ A
    · simpa [h₁,h₂] using pc u h₁ v h₂ e
    · exact (hno v hv h₂ u h₁ e.symm).elim
    · exact (hno u hu h₁ v h₂ e).elim
    · simpa [h₁,h₂] using pd u (Finset.mem_sdiff.mpr ⟨hu,h₁⟩)
        v (Finset.mem_sdiff.mpr ⟨hv,h₂⟩) e

variable [DecidableEq V]

/-- In a critical graph every color occurs on a neighbor of the deleted vertex. -/
private lemma all_colors (h : Critical G n U) {c : V → ℕ}
    (hc : ∀ v ∈ U.erase a, c v < n)
    (pc : ∀ u ∈ U.erase a, ∀ v ∈ U.erase a, G.Adj u v → c u ≠ c v)
    (i : ℕ) (hi : i < n) : ∃ y ∈ U, G.Adj a y ∧ c y = i := by
  by_contra! hno
  apply h.1
  refine ⟨fun v => if v = a then i else c v, ?_, ?_⟩
  · intro v hv
    dsimp only
    split
    · exact hi
    · exact hc v (Finset.mem_erase.mpr ⟨by assumption,hv⟩)
  · intro u hu v hv e
    by_cases h₁ : u = a
    · subst u
      simpa [e.ne.symm] using (hno v hv e).symm
    by_cases h₂ : v = a
    · subst v
      simpa [h₁] using hno u hu e.symm
    simpa [h₁,h₂] using pc u (Finset.mem_erase.mpr ⟨h₁,hu⟩)
      v (Finset.mem_erase.mpr ⟨h₂,hv⟩) e

/-- Two members of an independent set other than a cannot get the same
color in any coloring of U minus a. Otherwise the edge from a carrying
their color would form a co-diamond with the pair. -/
private lemma size_bound (hG : Free G) (h : Critical G n U)
    {I N : Finset V} (aI : a ∈ I) (hs : I ⊆ U)
    (hind : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v)
    (hN : ∀ y ∈ U, G.Adj a y → y ∈ N) : I.card ≤ N.card + 1 := by
  obtain ⟨c, hc, pc⟩ := h.2 _ (Finset.erase_ssubset (hs aI))
  have cov := all_colors h hc pc
  have hle : (I.erase a).card ≤ (N.image c).card := by
    apply Finset.card_le_card_of_injOn c
    · intro u hu
      obtain ⟨hne, huI⟩ := Finset.mem_erase.mp hu
      obtain ⟨y, hy, e, eq⟩ := cov _ (hc u (Finset.mem_erase.mpr ⟨hne, hs huI⟩))
      exact Finset.mem_image.mpr ⟨y, hN y hy e, eq⟩
    · intro u hu v hv eq
      obtain ⟨ua, ui⟩ := Finset.mem_erase.mp hu
      obtain ⟨va, vi⟩ := Finset.mem_erase.mp hv
      have cu := Finset.mem_erase.mpr ⟨ua, hs ui⟩
      have cv := Finset.mem_erase.mpr ⟨va, hs vi⟩
      obtain ⟨y, hy, e, cy⟩ := cov _ (hc u cu)
      have yy := Finset.mem_erase.mpr ⟨e.ne.symm, hy⟩
      have yn : y ∉ I := fun yi => hind a aI y yi e
      by_contra ne
      exact hG e ua (fun eu => yn (eu ▸ ui)) va (fun ev => yn (ev ▸ vi)) ne
        (hind a aI u ui) (hind a aI v vi)
        (fun f => pc y yy u cu f cy) (fun f => pc y yy v cv f (cy.trans eq)) (hind u ui v vi)
  rw [← Finset.card_erase_add_one aI]
  exact Nat.succ_le_succ (hle.trans Finset.card_image_le)

private def Visits (G : SimpleGraph V) (A : Finset V) (p : List V) : Prop :=
  p.Nodup ∧ p.IsChain G.Adj ∧ p.toFinset = A

private def Ends (G : SimpleGraph V) (A : Finset V) (a b : V) : Prop :=
  ∃ p, Visits G A p ∧ p.head? = some a ∧ p.getLast? = some b

private def Long (G : SimpleGraph V) (U A : Finset V) : Prop :=
  A ⊆ U ∧ ∀ B ⊆ U, (∃ p, Visits G B p) → B.card ≤ A.card

private lemma not_head (hl : Long G U A) (xu : x ∈ U) (xa : x ∉ A)
    {p : List V} (hp : Visits G A p) (ha : p.head? = some a) : ¬ G.Adj x a := by
  intro e
  have hch : (x :: p).IsChain G.Adj := by
    apply hp.2.1.cons
    simpa [ha] using e
  have hnd : (x :: p).Nodup :=
    List.nodup_cons.mpr ⟨by simpa [← hp.2.2] using xa, hp.1⟩
  have hc := hl.2 (insert x A) (Finset.insert_subset xu hl.1)
    ⟨_, hnd, hch, by simp [hp.2.2]⟩
  rw [Finset.card_insert_of_notMem xa] at hc
  omega

omit [DecidableEq V] in
private lemma rev_chain {p : List V} (h : p.IsChain G.Adj) :
    p.reverse.IsChain G.Adj := by
  apply List.isChain_reverse.mpr
  exact h.imp (fun _ _ e => e.symm)

private lemma not_last (hl : Long G U A) (xu : x ∈ U) (xa : x ∉ A)
    {p : List V} (hp : Visits G A p) (hb : p.getLast? = some b) : ¬ G.Adj x b := by
  apply not_head hl xu xa (p := p.reverse)
  · exact ⟨(List.reverse_perm p).nodup_iff.mpr hp.1, rev_chain hp.2.1, by simpa using hp.2.2⟩
  · simpa using hb

omit [DecidableEq V] in
private lemma last_cons (L R : List V) (z : V) :
    (L ++ z :: R).getLast? = (z :: R).getLast? := by
  rw [List.getLast?_append, List.getLast?_eq_some_getLast (List.cons_ne_nil z R)]
  rfl

/-- If the endpoints were joined, cycle the list to put the vertex of entry
first. The extra edge would extend a longest path. -/
private lemma no_closing_edge (hl : Long G U A) (xu : x ∈ U) (xa : x ∉ A)
    (za : z ∈ A) (xz : G.Adj x z) (ends : Ends G A a b) : ¬G.Adj a b := by
  rintro ab
  obtain ⟨p, hp, ha, hb⟩ := ends
  have zm : z ∈ p := by simpa [← hp.2.2] using za
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp zm
  rw [last_cons] at hb
  have pm : (z :: R) ++ L ~ L ++ z :: R := List.perm_append_comm
  have chain : ((z :: R) ++ L).IsChain G.Adj := by
    apply hp.2.1.right_of_append.append hp.2.1.left_of_append
    cases L with
    | nil => simp
    | cons v vs =>
      have va : v = a := by simpa using ha
      simpa [hb, va] using ab.symm
  exact not_head hl xu xa (p := z :: R ++ L)
    ⟨pm.nodup_iff.mpr hp.1, chain, by rw [← hp.2.2]; ext v; exact List.mem_toFinset.trans (pm.mem_iff.trans List.mem_toFinset.symm)⟩ rfl xz

private def Next (p : List V) (u y : V) : Prop :=
  ∃ L R, p = L ++ u :: y :: R

omit [DecidableEq V] in
private lemma next_unique {p : List V} (hn : p.Nodup)
    (h : Next p u y) (k : Next p u z) : y = z := by
  obtain ⟨L,R,rfl⟩ := h
  obtain ⟨M,N,eq⟩ := k
  induction L generalizing M with
  | nil =>
    cases M with
    | nil => simp at eq; exact eq.1
    | cons t M =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      have ht := hn.notMem
      rw [eq.2] at ht
      simp at ht
  | cons t L ih =>
    cases M with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at eq
      exact (hn.notMem (by simp [eq.1])).elim
    | cons w M =>
      simp only [List.cons_append, List.cons.injEq] at eq
      exact ih hn.of_cons M eq.2

/-- Rotate at a neighbor y of a. Its predecessor u becomes the first
vertex, while the last vertex b stays fixed. -/
private lemma turn {p : List V} (hp : Visits G A p) (ha : p.head? = some a)
    (hb : p.getLast? = some b) (ay : G.Adj a y) (yA : y ∈ A) :
    ∃ u ∈ A, u ≠ b ∧ Ends G A u b ∧ Next p u y := by
  have ym : y ∈ p := by simpa [← hp.2.2] using yA
  obtain ⟨L,R,rfl⟩ := List.mem_iff_append.mp ym
  have ne : L ≠ [] := by
    rintro rfl
    exact ay.ne.symm (by simpa using ha)
  have ha' : L.head? = some a := by
    cases L with
    | nil => contradiction
    | cons t l => simpa using ha
  rw [last_cons] at hb
  let u := L.getLast ne
  have hu : L.getLast? = some u := List.getLast?_eq_some_getLast ne
  have um : u ∈ L := List.mem_of_mem_getLast? hu
  have bm : b ∈ y :: R := List.mem_of_mem_getLast? hb
  have ub : u ≠ b := by
    exact (List.nodup_append.mp hp.1).2.2 u um b bm
  have pm : L.reverse ++ y :: R ~ L ++ y :: R :=
    List.Perm.append_right _ (List.reverse_perm L)
  have chain : (L.reverse ++ y :: R).IsChain G.Adj := by
    apply (rev_chain hp.2.1.left_of_append).append hp.2.1.right_of_append
    simpa [ha'] using ay
  refine ⟨u, by rw [← hp.2.2]; simp [um], ub, ?_, ?_⟩
  · exact ⟨_, ⟨pm.nodup_iff.mpr hp.1, chain, by rw [← hp.2.2]; ext v; exact List.mem_toFinset.trans (pm.mem_iff.trans List.mem_toFinset.symm)⟩,
      by simp [hu], by rw [last_cons, hb]⟩
  · obtain ⟨M, eq⟩ := List.getLast?_eq_some_iff.mp hu
    exact ⟨M,R,by rw [eq, List.append_assoc]; rfl⟩

/-- All neighbors of a yield distinct predecessors, in addition to b
and the vertex x off the path. -/
private lemma spans (hG : Free G) (h : Critical G n U) (hl : Long G U A)
    {p : List V} (hp : Visits G A p) (ha : p.head? = some a) (hb : p.getLast? = some b) :
    A = U := by
  classical
  have aa : a ∈ A := by
    rw [← hp.2.2, List.mem_toFinset]
    exact List.mem_of_mem_head? ha
  have ba : b ∈ A := by
    rw [← hp.2.2, List.mem_toFinset]
    exact List.mem_of_mem_getLast? hb
  by_contra neq
  obtain ⟨x, xu, xa, z, za, xz⟩ := crossing h ⟨a, aa⟩ (lt_of_le_of_ne hl.1 neq)
  have xb : x ≠ b := fun e => xa (e.symm ▸ ba)
  have xnb := not_last hl xu xa hp hb
  let N := U.filter (fun y => G.Adj a y)
  let T := A.filter (fun u => u ≠ b ∧ Ends G A u b)
  have le : N.card ≤ T.card := by
    have cover : ∀ y ∈ N, ∃ u ∈ T, Next p u y := by
      intro y hy
      obtain ⟨yu, ay⟩ := Finset.mem_filter.mp hy
      have ya : y ∈ A := by
        by_contra yna
        exact not_head hl yu yna hp ha ay.symm
      obtain ⟨u, ua, ne, e, next⟩ := turn hp ha hb ay ya
      exact ⟨u, Finset.mem_filter.mpr ⟨ua, ne, e⟩, next⟩
    exact Finset.card_le_card_of_injOn (fun y => if hy : y ∈ N then (cover y hy).choose else a)
      (by
        intro y hy
        change y ∈ N at hy
        dsimp only
        rw [dite_eq_left hy]
        exact (cover y hy).choose_spec.1)
      (by
        intro y hy z hz eq
        change y ∈ N at hy
        change z ∈ N at hz
        dsimp only at eq
        rw [dite_eq_left hy, dite_eq_left hz] at eq
        exact next_unique hp.1 (cover y hy).choose_spec.2 (eq.symm ▸ (cover z hz).choose_spec.2))
  let I := insert a (insert x (insert b T))
  have aI : a ∈ I := Finset.mem_insert_self _ _
  have ts : T ⊆ A := Finset.filter_subset _ _
  have hs : I ⊆ U :=
    Finset.insert_subset (hl.1 aa) (Finset.insert_subset xu
      (Finset.insert_subset (hl.1 ba) (ts.trans hl.1)))
  have avoid : ∀ v ∈ I, ¬G.Adj x v ∧ ¬G.Adj b v := by
    intro v hv
    have aux : Ends G A v b → ¬G.Adj x v ∧ ¬G.Adj b v := by
      intro e
      refine ⟨?_, fun f => no_closing_edge hl xu xa za xz e f.symm⟩
      obtain ⟨q, hq, hv', -⟩ := e
      exact not_head hl xu xa hq hv'
    simp only [I, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | rfl | ht
    · exact aux ⟨p, hp, ha, hb⟩
    · exact ⟨G.irrefl, fun f => xnb f.symm⟩
    · exact ⟨xnb, G.irrefl⟩
    · exact aux (Finset.mem_filter.mp ht).2.2
  have ind : ∀ u ∈ I, ∀ v ∈ I, ¬G.Adj u v := by
    intro u hu v hv e
    obtain ⟨xu',bu⟩ := avoid u hu
    obtain ⟨xv,bv⟩ := avoid v hv
    exact hG (x := x) (y := b) e (fun h' => xv (h'.symm ▸ e)) (fun h' => xu' (h'.symm ▸ e.symm))
      (fun h' => bv (h'.symm ▸ e)) (fun h' => bu (h'.symm ▸ e.symm)) xb
      (fun f => xu' f.symm) (fun f => bu f.symm) (fun f => xv f.symm)
      (fun f => bv f.symm) xnb
  have up := size_bound hG h aI hs ind (N := N)
    (fun y hy ay => Finset.mem_filter.mpr ⟨hy,ay⟩)
  have lo : (insert x (insert b T)).card ≤ I.card :=
    Finset.card_le_card (Finset.subset_insert _ _)
  have bt : b ∉ T := fun ht => (Finset.mem_filter.mp ht).2.1 rfl
  have xt : x ∉ insert b T := fun ht => xa (Finset.insert_subset ba ts ht)
  rw [Finset.card_insert_of_notMem xt, Finset.card_insert_of_notMem bt] at lo
  omega

private lemma exists_spanning (hG : Free G) (h : Critical G n U) :
    ∃ p : List V, Visits G U p ∧ p ≠ [] := by
  classical
  obtain ⟨a,ha⟩ := nonempty h
  let paths := U.powerset.filter (fun B => ∃ p, Visits G B p)
  have one : {a} ∈ paths := by
    refine Finset.mem_filter.mpr ⟨by simpa using ha, [a], ?_⟩
    simp [Visits]
  obtain ⟨A, hp, hm⟩ := Finset.exists_max_image paths Finset.card ⟨_, one⟩
  obtain ⟨hu, p, hv⟩ := Finset.mem_filter.mp hp
  have hl : Long G U A := by
    refine ⟨Finset.mem_powerset.mp hu, ?_⟩
    intro B bs pb
    exact hm _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr bs, pb⟩)
  have pne : p ≠ [] := by
    intro e
    have hle := hm _ one
    simp [← hv.2.2, e] at hle
  have eq := spans hG h hl hv (List.head?_eq_some_head pne)
    (List.getLast?_eq_some_getLast pne)
  exact ⟨p, eq ▸ hv, pne⟩

omit [DecidableEq V] in
private lemma to_walk {q : List V} (c : (a :: q).IsChain G.Adj) :
    ∃ b, ∃ p : G.Walk a b, p.support = a :: q := by
  induction q generalizing a with
  | nil => exact ⟨a, .nil, rfl⟩
  | cons v q ih =>
    obtain ⟨e, rest⟩ := List.isChain_cons_cons.mp c
    obtain ⟨b, p, eq⟩ := ih rest
    exact ⟨b, .cons e p, by rw [Walk.support_cons, eq]⟩

private lemma bounded_paint (S : Finset V) (h : (G.induce (S : Set V)).Colorable n) :
    Paint G n S := by
  obtain ⟨c, hc⟩ := (colorable_iff_exists_bdd_nat_coloring _).mp h
  refine ⟨fun v => if hv : v ∈ S then c ⟨v,hv⟩ else 0, ?_, ?_⟩
  · intro v hv
    simpa [hv] using hc ⟨v,hv⟩
  · intro u hu v hv e
    simpa [hu,hv] using c.valid (show (G.induce (S : Set V)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from e)

omit [DecidableEq V] in
theorem span_eq [Fintype V] (hG : Free G) : pathSpan G = G.chromaticNumber := by
  classical
  have up : pathSpan G ≤ G.chromaticNumber := by
    apply sSup_le
    rintro q ⟨u, v, p, -, rfl⟩
    exact chromaticNumber_mono_of_hom ⟨Subtype.val, fun e => e⟩
  refine le_antisymm up ?_
  have ht : pathSpan G ≠ ⊤ := ne_top_of_le_ne_top
    (ENat.natCast_lt_top _).ne (up.trans G.colorable_chromaticNumber_of_fintype.chromaticNumber_le)
  let k := (pathSpan G).toNat
  have hk : pathSpan G = (k : ℕ∞) := (ENat.natCast_toNat ht).symm
  rw [hk, chromaticNumber_le_iff_colorable]
  suffices Paint G k Finset.univ by
    obtain ⟨c, hc, pc⟩ := this
    exact (colorable_iff_exists_bdd_nat_coloring _).mpr
      ⟨Coloring.mk c (fun {u v} e => pc u (Finset.mem_univ _) v (Finset.mem_univ _) e),
       fun v => hc v (Finset.mem_univ _)⟩
  by_contra no
  let bad := (Finset.univ : Finset (Finset V)).filter (fun S => ¬ Paint G k S)
  obtain ⟨U,hb,hm⟩ := Finset.exists_min_image bad Finset.card
    ⟨Finset.univ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, no⟩⟩
  have crit : Critical G k U := by
    refine ⟨(Finset.mem_filter.mp hb).2, ?_⟩
    intro S hs
    by_contra ns
    exact (Finset.card_lt_card hs).not_ge (hm S (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ns⟩))
  obtain ⟨p,hp,hne⟩ := exists_spanning hG crit
  cases p with
  | nil => contradiction
  | cons a q =>
    obtain ⟨b,w,eq⟩ := to_walk hp.2.1
    apply crit.1
    apply bounded_paint
    rw [← chromaticNumber_le_iff_colorable, ← hk]
    unfold pathSpan
    apply le_sSup
    exact ⟨a, b, w, w.isPath_def.mpr (eq.symm ▸ hp.1), by rw [eq, hp.2.2]⟩

end CoDiamondProof

open Prove2MeCoDiamondPathPerfect

theorem Prove2MeCoDiamondPathPerfect.co_diamond_path_perfect {V : Type} [Fintype V]
    (G : SimpleGraph V) (h : ¬ Induces G coDiamond) :
    ∀ S : Set V, pathSpan (G.induce S) = (G.induce S).chromaticNumber := by
  classical
  intro S
  apply CoDiamondProof.span_eq
  apply CoDiamondProof.free_of_not_induces
  rintro ⟨f, hf⟩
  exact h ⟨f.trans ⟨Subtype.val, Subtype.val_injective⟩, hf⟩
