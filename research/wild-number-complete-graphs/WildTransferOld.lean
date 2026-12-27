import WildTransferAction
import WildTransferOrbit

/-!
# The two edges of each old double and the representative rows

Identify the six old vertices with six distinct singleton masks,
keeping the root at mask one. The two edges of a double give disjoint
edge masks. Different colours cannot reuse a mask. This puts the
resulting data in the domain of the row covering theorem.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)
    {T : Finset V} {c : C}

private theorem old_edges (hc : c ∈ F.doubles T) :
    ∃ a ∈ T, ∃ b ∈ T, ∃ d ∈ T, ∃ e ∈ T,
      a ≠ b ∧ d ≠ e ∧ Disjoint ({a,b} : Finset V) {d,e} ∧
      F.colour a b = c ∧ F.colour d e = c ∧ F.ends T c = {a,b} ∪ {d,e} := by
  have four := (mem_filter.mp hc).2
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (F.ends T c).card by omega)
  let b := F.mate c a
  have ab : a ≠ b := (F.ne c a).symm
  obtain ⟨d, hd, fresh⟩ := exists_mem_notMem_of_card_lt_card
    (show ({a,b} : Finset V).card < (F.ends T c).card by rw [card_pair ab, four]; decide)
  let e := F.mate c d
  obtain ⟨da, db⟩ := not_or.mp (show ¬ (d = a ∨ d = b) by simpa using fresh)
  have ea : e ≠ a := fun eq => db (F.mate_inj c (eq.trans (F.invol c a).symm))
  have eb : e ≠ b := fun eq => da (F.mate_inj c eq)
  obtain ⟨at', bt⟩ := mem_filter.mp ha
  obtain ⟨dt, et⟩ := mem_filter.mp hd
  have de : d ≠ e := (F.ne _ _).symm
  have dis : Disjoint ({a,b} : Finset V) {d,e} := by
    refine disjoint_left.mpr ?_
    intro u l r
    simp only [mem_insert, mem_singleton] at l r
    rcases r with rfl | rfl
    · exact l.elim da db
    exact l.elim ea eb
  refine ⟨a, at', b, bt, d, dt, e, et, ab, de, dis,
    F.mate_colour _ _, F.mate_colour _ _, ?_⟩
  have hb : b ∈ F.ends T c := mem_filter.mpr ⟨bt, by unfold b; rw [F.invol]; exact at'⟩
  have he : e ∈ F.ends T c := mem_filter.mpr ⟨et, by unfold e; rw [F.invol]; exact dt⟩
  symm
  apply eq_of_subset_of_card_le
  · exact union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
      (insert_subset hd (singleton_subset_iff.mpr he))
  rw [card_union_of_disjoint dis, card_pair ab, card_pair de, four]

variable {z : V} {f : ℕ → V} {p q : Pairing}

private theorem label_six (size : T.card = 6) (root : z ∈ T) :
    ∃ f : ℕ → V, f 1 = z ∧ vertices.toFinset.image f = T := by
  let A := vertices.toFinset.erase 1
  have n : A.card = (T.erase z).card := by rw [card_erase_of_mem root, size]; decide
  let e := Finset.equivOfCardEq n
  let f (i : ℕ) := if h : i ∈ A then (e ⟨i,h⟩).val else z
  have rt : f 1 = z := by simp [f, A]
  refine ⟨f, rt, ?_⟩
  symm
  apply eq_of_subset_of_card_le
  · intro x hx
    by_cases xz : x = z
    · exact mem_image.mpr ⟨1, by decide, rt.trans xz.symm⟩
    obtain ⟨i, hi⟩ := e.surjective ⟨x, mem_erase.mpr ⟨xz, hx⟩⟩
    refine mem_image.mpr ⟨i.val, mem_of_mem_erase i.property, ?_⟩
    unfold f
    rw [dite_eq_left i.property]
    exact congrArg Subtype.val hi
  exact (card_image_le.trans_eq (show vertices.toFinset.card = 6 by decide)).trans_eq size.symm

private def Named (f : ℕ → V) (c : C) (m : ℕ) : Prop :=
  ∃ x y, x ≠ y ∧ F.colour x y = c ∧ decode f m = {x,y}

private def Paired (T : Finset V) (f : ℕ → V) (c : C) (p : Pairing) : Prop :=
  Named F f c p.1 ∧ Named F f c p.2 ∧
    F.ends T c = decode f p.1 ∪ decode f p.2

omit [Fintype C] in
private theorem named_unique {c d : C} {m : ℕ}
    (hc : Named F f c m) (hd : Named F f d m) : c = d := by
  obtain ⟨x, y, xy, xc, left⟩ := hc
  obtain ⟨u, v, _, ud, right⟩ := hd
  have hx : x ∈ ({u,v} : Finset V) := by rw [← right, left]; simp
  have hy : y ∈ ({u,v} : Finset V) := by rw [← right, left]; simp
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · contradiction
  · exact xc.symm.trans ud
  · exact xc.symm.trans ((F.symm _ _).trans ud)
  contradiction

omit [Fintype C] in
private theorem paired_swap (h : Paired F T f c p) : Paired F T f c p.swap :=
  ⟨h.2.1, h.1, h.2.2.trans (union_comm ..)⟩

/-- An edge of a double cannot be the entire support of another colour. -/
private theorem named_avoid {d : C} {e m : ℕ} (hc : c ∈ F.doubles T)
    (h : Named F f c m) (one : F.ends T d = decode f e) : e ≠ m := by
  rintro rfl
  obtain ⟨x, y, xy, xc, eq⟩ := h
  rw [eq] at one
  have hx : x ∈ F.ends T d := by rw [one]; simp
  have mate : F.mate d x ∈ F.ends T d :=
    mem_filter.mpr ⟨(mem_filter.mp hx).2, by rw [F.invol]; exact (mem_filter.mp hx).1⟩
  rw [one, mem_insert, mem_singleton] at mate
  have cd := xc.symm.trans ((F.edge d x y xy).mpr (mate.resolve_left (F.ne d x)))
  have count := (mem_filter.mp hc).2
  rw [cd, one, card_pair xy] at count
  contradiction

private theorem edge_mask {a b : V} (im : vertices.toFinset.image f = T)
    (ha : a ∈ T) (hb : b ∈ T) (ne : a ≠ b) :
    ∃ m ∈ edges, decode f m = {a,b} := by
  rw [← im] at ha hb
  obtain ⟨i, hi, ia⟩ := mem_image.mp ha
  obtain ⟨j, hj, jb⟩ := mem_image.mp hb
  have ij : i ≠ j := fun eq => ne (ia.symm.trans ((congrArg f eq).trans jb))
  rw [List.mem_toFinset] at hi hj
  refine ⟨i ||| j, or_mem_edges hi hj ij, ?_⟩
  simp [decode, bits_edge_or hi hj, ia, jb]

private theorem pair_mask (im : vertices.toFinset.image f = T) (hc : c ∈ F.doubles T) :
    ∃ p ∈ WildExtensions.pairs, Paired F T f c p := by
  obtain ⟨a, ha, b, hb, d, hd, e, he, ab, de, dis, col₁, col₂, cov⟩ := old_edges F hc
  obtain ⟨m, hm, first⟩ := edge_mask im ha hb ab
  obtain ⟨n, hn, second⟩ := edge_mask im hd he de
  have data : Paired F T f c (m,n) :=
    ⟨⟨a, b, ab, col₁, first⟩, ⟨d, e, de, col₂, second⟩, by simpa only [first, second] using cov⟩
  rw [← first, ← second] at dis
  have bitsApart : Disjoint (bits m) (bits n) := by
    refine disjoint_left.mpr ?_
    intro i h k
    exact disjoint_left.mp dis (mem_image_of_mem f h) (mem_image_of_mem f k)
  have ne : m ≠ n := by
    rintro rfl
    have inside : a ∈ decode f m := by rw [first]; simp
    exact disjoint_left.mp dis inside inside
  rcases lt_or_gt_of_ne ne with lt | gt
  · exact ⟨(m,n), mem_pairs.mpr ⟨hm, hn, lt,
      (bits_disjoint (edge_lt hm) (edge_lt hn)).mp bitsApart⟩, data⟩
  exact ⟨(n,m), mem_pairs.mpr ⟨hn, hm, gt,
    (bits_disjoint (edge_lt hn) (edge_lt hm)).mp bitsApart.symm⟩, paired_swap F data⟩

omit [Fintype C] in
private theorem transport {σ : List ℕ} (hs : σ ∈ orders)
    (es : p.1 ∈ edges ∧ p.2 ∈ edges)
    (eq : Same (relabelPair σ p) q) (h : Paired F T f c q) :
    Paired F T (f ∘ relabel σ) c p := by
  have atRow : Paired F T f c (relabelPair σ p) := by
    rcases eq with a | a
    · rw [a]
      exact h
    rw [a]
    exact paired_swap F h
  have step (e : ℕ) (he : e ∈ edges) :
      decode (f ∘ relabel σ) e = decode f (relabel σ e) := by
    rw [decode, ← image_image, (order_action hs).2.2 e he]
    rfl
  simpa only [Paired, Named, relabelPair, step _ es.1, step _ es.2] using atRow

omit [Fintype C] in
private theorem paired_ends (h : Paired F T f c p) :
    F.ends T c = decode f (p.1 ||| p.2) := by
  rw [decode, bits_or, image_union]
  exact h.2.2

private theorem assemble {r : Row} {d : ℕ} {a b : C}
    (size : T.card = 6) (rt : f 1 = z) (im : vertices.toFinset.image f = T)
    (st : Standard d r) (len : (F.doubles T).card = d)
    (old : ∀ k, k ∈ F.doubles T ↔ (1 ≤ d ∧ k = a) ∨ (2 ≤ d ∧ k = b))
    (diff : 2 ≤ d → a ≠ b)
    (left : 1 ≤ d → Paired F T f a r.first)
    (right : 2 ≤ d → Paired F T f b r.second) :
    Model F z T d r f a b := by
  have inj : Set.InjOn f ↑vertices.toFinset := card_image_iff.mp (by rw [im, size]; decide)
  refine ⟨st, len, rt, inj, im, old, diff, fun k => paired_ends F (left k),
    fun k => paired_ends F (right k), ?_⟩
  intro k e edge one
  have off {p : Pairing} {c : C} (hc : c ∈ F.doubles T) (h : Paired F T f c p) :
      e ≠ p.1 ∧ e ≠ p.2 :=
    ⟨named_avoid F hc h.1 one, named_avoid F hc h.2.1 one⟩
  have blank : e ≠ 0 := fun h => (show 0 ∉ edges by decide) (h ▸ edge)
  have l : e ≠ r.first.1 ∧ e ≠ r.first.2 := by
    by_cases yes : 1 ≤ d
    · exact off ((old a).mpr (.inl ⟨yes,rfl⟩)) (left yes)
    rcases st with ⟨_, zero⟩ | ⟨_, _⟩ | ⟨_, _⟩
    · rw [zero]
      exact ⟨blank, blank⟩
    all_goals omega
  refine ⟨l.1, l.2, ?_⟩
  by_cases yes : 2 ≤ d
  · exact off ((old b).mpr (.inr ⟨yes,rfl⟩)) (right yes)
  rcases st with ⟨_, zero⟩ | ⟨_, fst | snd⟩ | ⟨_, _⟩
  · rw [zero]
    exact ⟨blank, blank⟩
  · rw [fst]
    exact ⟨blank, blank⟩
  · rw [snd]
    exact ⟨blank, blank⟩
  omega

private theorem relabel_six {σ : List ℕ} (hs : σ ∈ orders)
    (rt : f 1 = z) (im : vertices.toFinset.image f = T) :
    (f ∘ relabel σ) 1 = z ∧ vertices.toFinset.image (f ∘ relabel σ) = T := by
  obtain ⟨one, all, _⟩ := order_action hs
  exact ⟨by rw [Function.comp_apply, one, rt], by rw [← image_image, all, im]⟩

private theorem model_single (size : T.card = 6) (rt : f 1 = z)
    (im : vertices.toFinset.image f = T) (len : (F.doubles T).card = 1) :
    ∃ r f a b, Model F z T 1 r f a b := by
  obtain ⟨a, ha⟩ := card_eq_one.mp len
  obtain ⟨p, hp, data⟩ := pair_mask F im (show a ∈ F.doubles T by rw [ha]; simp)
  obtain ⟨σ, hs, first⟩ := orbit_single hp
  obtain ⟨root, all⟩ := relabel_six hs rt im
  have old : ∀ c, c ∈ F.doubles T ↔ (1 ≤ 1 ∧ c = a) ∨ (2 ≤ 1 ∧ c = a) := by simp [ha]
  rcases first with first | first
  · refine ⟨thin (3,12), _, a, a, assemble F size root all (.inr (.inl ⟨rfl,.inl rfl⟩))
      len old (by omega) ?_ (by omega)⟩
    exact fun _ => transport F hs (by decide) first data
  refine ⟨thin (6,24), _, a, a, assemble F size root all (.inr (.inl ⟨rfl,.inr rfl⟩))
    len old (by omega) ?_ (by omega)⟩
  exact fun _ => transport F hs (by decide) first data

private theorem model_double (size : T.card = 6) (rt : f 1 = z)
    (im : vertices.toFinset.image f = T) (len : (F.doubles T).card = 2) :
    ∃ r f a b, Model F z T 2 r f a b := by
  classical
  obtain ⟨a,b,ne,list⟩ := card_eq_two.mp len
  obtain ⟨p,hp,first⟩ := pair_mask F im (show a ∈ F.doubles T by rw [list]; simp)
  obtain ⟨q,hq,second⟩ := pair_mask F im (show b ∈ F.doubles T by rw [list]; simp)
  have dis {m n : ℕ} (u : Named F f a m) (v : Named F f b n) : m ≠ n := by
    rintro rfl
    exact ne (named_unique F u v)
  obtain ⟨r,hr,σ,hs,choice⟩ := orbit_covers hp hq
    ⟨dis first.1 second.1, dis first.1 second.2.1,
      dis first.2.1 second.1, dis first.2.1 second.2.1⟩
  obtain ⟨root, all⟩ := relabel_six hs rt im
  have masks : ∀ s ∈ rows, (s.first.1 ∈ edges ∧ s.first.2 ∈ edges) ∧
      (s.second.1 ∈ edges ∧ s.second.2 ∈ edges) := by decide +kernel
  obtain ⟨L, R⟩ := masks r hr
  rcases choice with ⟨l,h⟩ | ⟨l,h⟩
  · exact ⟨r, _, a, b, assemble F size root all (.inr (.inr ⟨rfl,hr⟩))
      len (by simp [list]) (fun _ => ne)
      (fun _ => transport F hs L l first) (fun _ => transport F hs R h second)⟩
  rw [pair_comm a b] at list
  exact ⟨r, _, b, a, assemble F size root all (.inr (.inr ⟨rfl,hr⟩))
    len (by simp [list]) (fun _ => ne.symm)
    (fun _ => transport F hs L l second) (fun _ => transport F hs R h first)⟩

/-- Label the old six-set by a representative row. The conclusion
records the two edge masks for each double, including the restriction
on which masks may name a single old edge. -/
theorem old_model {z : V} {U : Finset V} (size : U.card = 6) (root : z ∈ U)
    (_nt : F.NoTriple U) (few : (F.doubles U).card ≤ 2) :
    ∃ (r : Row) (f : ℕ → V) (a b : C), Model F z U (F.doubles U).card r f a b := by
  obtain ⟨f,rt,im⟩ := label_six size root
  by_cases zero : (F.doubles U).card = 0
  · rw [zero]
    let a := F.colour z z
    exact ⟨thin (0,0), f, a, a, assemble F size rt im (.inl ⟨rfl,rfl⟩)
      zero (by simp [card_eq_zero.mp zero]) (by omega) (by omega) (by omega)⟩
  by_cases one : (F.doubles U).card = 1
  · rw [one]
    exact model_single F size rt im one
  have two : (F.doubles U).card = 2 := by omega
  rw [two]
  exact model_double F size rt im two

end WildFour.Factorization.Rooted.Transfer
