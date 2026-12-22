import Conjectures.ConwayNinetyNineTransport.Levels

/-!
# Edge transport in a Conway 99-graph: the exceptional pattern

One vertex has red degree zero, its fourteen neighbours have red degree one and the other
eighty-four vertices have red degree two. The outer vertices then form twenty-one red squares,
indexed by pairs of the seven axes at the root, and adjacency acts on their alternating sign
vectors by a signed matrix which cannot exist.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G H : SimpleGraph V}
  [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The exceptional degree pattern. -/
structure Exc (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V) : Prop where
  h : G.IsSRGWith 99 14 1 2
  T : Transp G H
  root : deg H x = 0
  nb : ∀ p, G.Adj x p → deg H p = 1
  out : ∀ v, v ≠ x → ¬ G.Adj x v → deg H v = 2

variable {x : V}

omit [Fintype V] [DecidableEq V] in
theorem ind_nonneg (a b : V) : 0 ≤ ind H a b := by
  rcases ind_cases (H := H) a b with e | e <;> omega

omit [DecidableEq V] in
theorem ind_le_deg (a b : V) : ind H a b ≤ deg H a :=
  Finset.single_le_sum (f := fun t => ind H a t) (fun t _ => ind_nonneg a t) (Finset.mem_univ b)

omit [DecidableEq V] in
theorem Exc.root_ind (E : Exc G H x) (t : V) : ind H x t = 0 := by
  have := ind_le_deg (H := H) x t
  have := ind_nonneg (H := H) x t
  have := E.root
  omega

theorem Exc.nb_red (E : Exc G H x) {p : V} (hp : G.Adj x p) : ind H p (mate G x p) = 1 := by
  obtain ⟨h1, h2⟩ := mate_spec E.h hp
  have := (tri_all E.h E.T hp h1 h2).1
  rw [E.root_ind, E.root_ind, E.root, E.nb p hp] at this
  omega

theorem Exc.nb_ind (E : Exc G H x) {p : V} (hp : G.Adj x p) (t : V) :
    ind H p t = if t = mate G x p then 1 else 0 := by
  split_ifs with e
  · rw [e, E.nb_red hp]
  · have h1 := E.nb p hp
    have h2 : ind H p t + ind H p (mate G x p) ≤ deg H p := by
      rw [deg, ← Finset.sum_pair (f := fun t => ind H p t) e]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => ind_nonneg p t)
    have := E.nb_red hp
    have := ind_nonneg (H := H) p t
    omega

/-- The common neighbour of `p` and `q` other than `x`. -/
noncomputable def outer (G : SimpleGraph V) (x p q : V) : V :=
  open Classical in if h : ∃ w, w ≠ x ∧ G.Adj p w ∧ G.Adj q w then h.choose else x

/-- `p` and `q` are neighbours of `x` on different axes. -/
structure Sep (G : SimpleGraph V) (x p q : V) : Prop where
  hp : G.Adj x p
  hq : G.Adj x q
  ne : p ≠ q
  na : ¬ G.Adj p q

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Sep.symm {p q : V} (s : Sep G x p q) : Sep G x q p :=
  ⟨s.hq, s.hp, s.ne.symm, fun e => s.na e.symm⟩

omit [DecidableEq V] in
theorem Sep.mate (h : G.IsSRGWith 99 14 1 2) {p q : V} (s : Sep G x p q) :
    Sep G x (mate G x p) q := by
  obtain ⟨h1, h2⟩ := mate_spec h s.hp
  refine ⟨h1, s.hq, ?_, ?_⟩
  · intro e; exact s.na (e ▸ h2)
  · intro e
    exact s.ne (third_unique h h1 s.hp h2.symm s.hq e)

theorem outer_spec (h : G.IsSRGWith 99 14 1 2) {p q : V} (s : Sep G x p q) :
    outer G x p q ≠ x ∧ G.Adj p (outer G x p q) ∧ G.Adj q (outer G x p q) := by
  classical
  obtain ⟨w, sq, -⟩ := other_exists h s.ne s.na s.hp.symm s.hq.symm
  have : ∃ w, w ≠ x ∧ G.Adj p w ∧ G.Adj q w := ⟨w, sq.yw.symm, sq.wx.symm, sq.zw⟩
  rw [outer, dite_eq_left this]
  exact this.choose_spec

theorem outer_unique (h : G.IsSRGWith 99 14 1 2) {p q t : V} (s : Sep G x p q) (ht : t ≠ x)
    (h1 : G.Adj p t) (h2 : G.Adj q t) : t = outer G x p q := by
  obtain ⟨a, b, c⟩ := outer_spec h s
  rcases common_le_two h s.ne s.hp.symm s.hq.symm h1 h2 b c with e | e | e
  · exact absurd e.symm ht
  · exact absurd e.symm a
  · exact e

theorem outer_comm (h : G.IsSRGWith 99 14 1 2) {p q : V} (s : Sep G x p q) :
    outer G x p q = outer G x q p := by
  obtain ⟨a, b, c⟩ := outer_spec h s
  exact outer_unique h s.symm a c b

theorem outer_not_adj (h : G.IsSRGWith 99 14 1 2) {p q : V} (s : Sep G x p q) :
    ¬ G.Adj x (outer G x p q) := by
  obtain ⟨a, b, c⟩ := outer_spec h s
  intro e
  exact s.ne (third_unique h e s.hp b.symm s.hq c.symm)

theorem outer_label (h : G.IsSRGWith 99 14 1 2) {p q t : V} (s : Sep G x p q)
    (ht : G.Adj x t) (ht' : G.Adj t (outer G x p q)) : t = p ∨ t = q := by
  obtain ⟨a, b, c⟩ := outer_spec h s
  rcases common_le_two h a b.symm s.hp c.symm s.hq ht'.symm ht with e | e | e
  · exact absurd e s.ne
  · exact Or.inl e.symm
  · exact Or.inr e.symm

theorem outer_adj_iff (h : G.IsSRGWith 99 14 1 2) {p q t : V} (s : Sep G x p q)
    (ht : G.Adj x t) : G.Adj t (outer G x p q) ↔ t = p ∨ t = q := by
  obtain ⟨a, b, c⟩ := outer_spec h s
  refine ⟨outer_label h s ht, ?_⟩
  rintro (rfl | rfl)
  · exact b
  · exact c

theorem Exc.red_label (E : Exc G H x) {p q : V} (s : Sep G x p q) :
    ∃ m, H.Adj (outer G x p q) m ∧ G.Adj p m ∧ m ≠ x := by
  obtain ⟨a, b, c⟩ := outer_spec E.h s
  have hna := outer_not_adj E.h s
  obtain ⟨h1, h2⟩ := mate_spec E.h b.symm
  set v := outer G x p q
  set m := mate G v p
  obtain ⟨p1, p2⟩ := mate_spec E.h s.hp
  have t := (tri_all E.h E.T b.symm h1 h2).1
  have e1 : ind H v p = 0 := by
    rw [ind_comm, E.nb_ind s.hp]
    rw [ite_eq_right_iff]; intro e
    exact absurd (e ▸ p1) hna
  have e2 : ind H p m = 0 := by
    rw [E.nb_ind s.hp]
    rw [ite_eq_right_iff]; intro e
    exfalso
    rcases outer_label E.h s (e ▸ p1 : G.Adj x m) h1.symm with e' | e'
    · exact h2.ne e'.symm
    · exact s.na (e' ▸ h2)
  rw [E.out v a hna, E.nb p s.hp, e1, e2] at t
  refine ⟨m, ?_, h2, ?_⟩
  · by_contra hc
    rw [ind_neg hc] at t; omega
  · intro e; exact hna (e ▸ h1).symm

/-- The two red neighbours of an outer vertex. -/
theorem Exc.outer_ind (E : Exc G H x) {p q : V} (s : Sep G x p q) (t : V) :
    ind H (outer G x p q) t = (if t = outer G x (mate G x p) q then 1 else 0) +
      (if t = outer G x p (mate G x q) then 1 else 0) := by
  -- a red neighbour of `outer p q` which keeps `q` and has label `mate p`
  have key : ∀ {p q : V} (s : Sep G x p q),
      ∃ m n, H.Adj (outer G x p q) m ∧ H.Adj (outer G x p q) n ∧ m ≠ n ∧
        ∀ t, H.Adj (outer G x p q) t → t = m ∨ t = n := by
    intro p q s
    obtain ⟨a, b, c⟩ := outer_spec E.h s
    obtain ⟨m, m1, m2, m3⟩ := E.red_label s
    obtain ⟨n, n1, n2, n3⟩ := E.red_label s.symm
    rw [← outer_comm E.h s] at n1
    have hmn : m ≠ n := by
      rintro rfl
      exact m1.ne (outer_unique E.h s m3 m2 n2).symm
    refine ⟨m, n, m1, n1, hmn, fun t ht => ?_⟩
    by_contra hc
    push Not at hc
    have h3 : ind H (outer G x p q) t + (ind H (outer G x p q) m + ind H (outer G x p q) n) ≤
        deg H (outer G x p q) := by
      rw [deg, ← Finset.sum_pair (f := fun t => ind H (outer G x p q) t) hmn,
        ← Finset.sum_insert (f := fun t => ind H (outer G x p q) t) (by simpa using hc)]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => ind_nonneg _ t)
    rw [ind_pos ht, ind_pos m1, ind_pos n1, E.out _ a (outer_not_adj E.h s)] at h3
    omega
  have key2 : ∀ {p q : V} (s : Sep G x p q),
      H.Adj (outer G x p q) (outer G x (mate G x p) q) := by
    intro p q s
    obtain ⟨a, b, c⟩ := outer_spec E.h s
    obtain ⟨p1, p2⟩ := mate_spec E.h s.hp
    obtain ⟨m, m1, m2, m3⟩ := E.red_label s
    obtain ⟨n, n1, n2, n3⟩ := E.red_label s.symm
    rw [← outer_comm E.h s] at n1
    have hmn : m ≠ n := by
      rintro rfl
      exact m1.ne (outer_unique E.h s m3 m2 n2).symm
    have hne : outer G x p q ≠ mate G x p := by
      intro e; exact outer_not_adj E.h s (e ▸ p1)
    have hna : ¬ G.Adj (outer G x p q) (mate G x p) := by
      intro e
      rcases outer_label E.h s p1 e.symm with e' | e'
      · exact p2.ne e'.symm
      · exact s.na (e' ▸ p2)
    obtain ⟨w, sq, -⟩ := other_exists E.h hne hna b.symm p2.symm
    have hpr : H.Adj p (mate G x p) := by
      by_contra hc
      have := E.nb_red s.hp
      rw [ind_neg hc] at this; omega
    have hw := E.T.move sq.rot hpr
    have hwx : w ≠ x := by
      intro e; exact outer_not_adj E.h s (e ▸ sq.wx)
    have hwn : w = n := by
      obtain ⟨m', n', -, -, -, h5⟩ := key s
      have hwm : w ≠ m := by
        rintro rfl
        exact hwx (third_unique E.h p2 m2 sq.zw s.hp.symm p1.symm)
      have a1 := h5 w hw
      have a2 := h5 m m1
      have a3 := h5 n n1
      rcases a1 with rfl | rfl <;> rcases a2 with rfl | rfl <;> rcases a3 with rfl | rfl <;>
        first | rfl | exact absurd rfl hwm | exact absurd rfl hmn
    rw [← outer_unique E.h (s.mate E.h) hwx sq.zw (hwn ▸ n2)]
    exact hw
  have r1 := key2 s
  have r2 := key2 s.symm
  rw [← outer_comm E.h s, ← outer_comm E.h (s.symm.mate E.h).symm] at r2
  obtain ⟨m, n, m1, n1, hmn, h5⟩ := key s
  obtain ⟨p1, p2⟩ := mate_spec E.h s.hp
  have hne : outer G x (mate G x p) q ≠ outer G x p (mate G x q) := by
    intro e
    have o1 := outer_spec E.h (s.mate E.h)
    have o2 := outer_spec E.h (s.symm.mate E.h).symm
    exact o1.1 (third_unique E.h p2 (e ▸ o2.2.1) o1.2.1 s.hp.symm p1.symm)
  by_cases e1 : t = outer G x (mate G x p) q
  · subst e1; rw [ind_pos r1]; simp [hne]
  · by_cases e2 : t = outer G x p (mate G x q)
    · subst e2; rw [ind_pos r2]; simp [hne.symm]
    · rw [ite_eq_right e1, ite_eq_right e2]
      apply ind_neg
      intro e
      rcases h5 _ r1 with a1 | a1 <;> rcases h5 _ r2 with a2 | a2 <;>
        rcases h5 _ e with a3 | a3
      all_goals first
        | exact hne (a1.trans a2.symm)
        | exact e1 (a3.trans a1.symm)
        | exact e2 (a3.trans a2.symm)

/-! ### Seven axes -/

/-- Representatives of the seven axes at `x`. -/
structure Axes (G : SimpleGraph V) (x : V) (p : Fin 7 → V) : Prop where
  nb : ∀ i, G.Adj x (p i)
  ne : ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ mate G x (p j)

theorem axes_exist (h : G.IsSRGWith 99 14 1 2) (x : V) : ∃ p : Fin 7 → V, Axes G x p := by
  have : ∀ k : ℕ, k ≤ 7 → ∃ p : Fin k → V, (∀ i, G.Adj x (p i)) ∧
      ∀ i j, i ≠ j → p i ≠ p j ∧ p i ≠ mate G x (p j) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ k ih =>
      intro hk
      obtain ⟨p, h1, h2⟩ := ih (by omega)
      set B := univ.image p ∪ univ.image (fun i => mate G x (p i))
      have hB : B.card ≤ k + k := by
        refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_) <;>
          exact Finset.card_image_le.trans (by simp)
      have hN : (G.neighborFinset x).card = 14 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h.regular x
      obtain ⟨q, q1, q2⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show B.card < (G.neighborFinset x).card by omega)
      have q1' : G.Adj x q := by simpa using q1
      simp only [B, mem_union, mem_image, mem_univ, true_and, not_or, not_exists] at q2
      refine ⟨Fin.cons q p, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · simpa using q1'
        · simpa using h1 i
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · intro e; exact absurd rfl e
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact ⟨fun e => q2.1 j e.symm, fun e => q2.2 j e.symm⟩
        · intro _
          simp only [Fin.cons_zero, Fin.cons_succ]
          refine ⟨fun e => q2.1 i e, fun e => q2.2 i ?_⟩
          rw [e, mate_mate h q1']
        · intro e
          simp only [Fin.cons_succ]
          exact h2 i j (fun e' => e (by rw [e']))
  obtain ⟨p, h1, h2⟩ := this 7 le_rfl
  exact ⟨p, h1, h2⟩

/-- The two labels on an axis. -/
noncomputable def lab (G : SimpleGraph V) (x : V) (p : Fin 7 → V) (i : Fin 7) (a : Bool) : V :=
  if a then mate G x (p i) else p i

variable {p : Fin 7 → V}

omit [DecidableEq V] in
theorem lab_nb (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) (i : Fin 7) (a : Bool) :
    G.Adj x (lab G x p i a) := by
  cases a
  · simpa [lab] using A.nb i
  · simpa [lab] using (mate_spec h (A.nb i)).1

omit [DecidableEq V] in
theorem mate_lab (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) (i : Fin 7) (a : Bool) :
    mate G x (lab G x p i a) = lab G x p i (!a) := by
  cases a
  · simp [lab]
  · simp [lab, mate_mate h (A.nb i)]

omit [DecidableEq V] in
theorem lab_inj (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} {a b : Bool}
    (e : lab G x p i a = lab G x p j b) : i = j ∧ a = b := by
  by_cases hij : i = j
  · subst hij
    refine ⟨rfl, ?_⟩
    have := (mate_spec h (A.nb i)).2.ne
    cases a <;> cases b <;> simp_all [lab, eq_comm]
  · exfalso
    have h1 := A.ne i j hij
    have h2 := A.ne j i (Ne.symm hij)
    have h3 := mate_mate h (A.nb i)
    cases a <;> cases b <;> simp only [lab, ite_true, ite_false, Bool.false_eq_true] at e
    · exact h1.1 e
    · exact h1.2 e
    · exact h2.2 e.symm
    · rw [e, mate_mate h (A.nb j)] at h3
      exact h2.1 h3

omit [DecidableEq V] in
theorem lab_sep (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) : Sep G x (lab G x p i a) (lab G x p j b) := by
  refine ⟨lab_nb h A i a, lab_nb h A j b, fun e => hij (lab_inj h A e).1, fun e => ?_⟩
  have := mate_eq h (lab_nb h A i a) (lab_nb h A j b) e
  rw [mate_lab h A] at this
  exact hij (lab_inj h A this).1

theorem lab_surj (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {q : V} (hq : G.Adj x q) :
    ∃ i a, q = lab G x p i a := by
  have hN : (G.neighborFinset x).card = 14 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]; exact h.regular x
  have hI : (univ.image fun ia : Fin 7 × Bool => lab G x p ia.1 ia.2).card = 14 := by
    rw [Finset.card_image_of_injective]
    · simp
    · rintro ⟨i, a⟩ ⟨j, b⟩ e
      obtain ⟨e1, e2⟩ := lab_inj h A e
      simp_all
  have := Finset.eq_of_subset_of_card_le
    (s := univ.image fun ia : Fin 7 × Bool => lab G x p ia.1 ia.2) (t := G.neighborFinset x) (by
      intro t ht
      simp only [mem_image, mem_univ, true_and] at ht
      obtain ⟨⟨i, a⟩, rfl⟩ := ht
      simpa using lab_nb h A i a) (by omega)
  have hq' : q ∈ G.neighborFinset x := by simpa using hq
  rw [← this] at hq'
  simp only [mem_image, mem_univ, true_and] at hq'
  obtain ⟨⟨i, a⟩, e⟩ := hq'
  exact ⟨i, a, e.symm⟩

/-- The outer vertex with two given labels. -/
noncomputable def cel (G : SimpleGraph V) (x : V) (p : Fin 7 → V) (i : Fin 7) (a : Bool)
    (j : Fin 7) (b : Bool) : V := outer G x (lab G x p i a) (lab G x p j b)

theorem cel_comm (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) : cel G x p i a j b = cel G x p j b i a :=
  outer_comm h (lab_sep h A hij a b)

theorem cel_adj_lab (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) (k : Fin 7) (c : Bool) :
    G.Adj (lab G x p k c) (cel G x p i a j b) ↔ (k = i ∧ c = a) ∨ (k = j ∧ c = b) := by
  rw [cel, outer_adj_iff h (lab_sep h A hij a b) (lab_nb h A k c)]
  constructor
  · rintro (e | e)
    · exact Or.inl (lab_inj h A e)
    · exact Or.inr (lab_inj h A e)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp

theorem cel_ne_lab (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) (k : Fin 7) (c : Bool) : lab G x p k c ≠ cel G x p i a j b := by
  intro e
  exact outer_not_adj h (lab_sep h A hij a b) ((e ▸ lab_nb h A k c :
    G.Adj x (cel G x p i a j b)))

theorem cel_ne_root (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) : x ≠ cel G x p i a j b :=
  (outer_spec h (lab_sep h A hij a b)).1.symm

theorem cel_eq (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j k l : Fin 7} (hij : i ≠ j)
    (hkl : k ≠ l) {a b c d : Bool} (e : cel G x p i a j b = cel G x p k c l d) :
    ((i = k ∧ a = c) ∧ (j = l ∧ b = d)) ∨ ((i = l ∧ a = d) ∧ (j = k ∧ b = c)) := by
  have h1 := (cel_adj_lab h A hij a b i a).2 (Or.inl ⟨rfl, rfl⟩)
  have h2 := (cel_adj_lab h A hij a b j b).2 (Or.inr ⟨rfl, rfl⟩)
  rw [e, cel_adj_lab h A hkl] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact absurd (h1.1.trans h2.1.symm) hij
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr ⟨h1, h2⟩
  · exact absurd (h1.1.trans h2.1.symm) hij

theorem cel_surj (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {v : V} (hv : x ≠ v)
    (hna : ¬ G.Adj x v) : ∃ i j a b, i < j ∧ v = cel G x p i a j b := by
  obtain ⟨q, r, hqr, hh⟩ := pair_exists h hv hna
  have h1 := (hh q).2 (Or.inl rfl)
  have h2 := (hh r).2 (Or.inr rfl)
  obtain ⟨i, a, rfl⟩ := lab_surj h A h1.1
  obtain ⟨j, b, rfl⟩ := lab_surj h A h2.1
  have hij : i ≠ j := by
    rintro rfl
    have hab : b = !a := by
      cases a <;> cases b <;> simp_all
    subst hab
    have := (mate_spec h h1.1).2
    rw [mate_lab h A] at this
    exact hv (third_unique h this h1.1.symm h2.1.symm h1.2.symm h2.2.symm)
  have e := outer_unique h (lab_sep h A hij a b) hv.symm h1.2.symm h2.2.symm
  rcases lt_or_gt_of_ne hij with hl | hl
  · exact ⟨i, j, a, b, hl, e⟩
  · exact ⟨j, i, b, a, hl, e.trans (cel_comm h A hij a b)⟩

theorem Exc.cel_ind (E : Exc G H x) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) (t : V) : ind H (cel G x p i a j b) t =
      (if t = cel G x p i (!a) j b then 1 else 0) +
        (if t = cel G x p i a j (!b) then 1 else 0) := by
  rw [cel, E.outer_ind (lab_sep E.h A hij a b), mate_lab E.h A, mate_lab E.h A]; rfl

theorem Exc.cel_red (E : Exc G H x) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) : G.Adj (cel G x p i a j b) (cel G x p i (!a) j b) ∧
      G.Adj (cel G x p i a j b) (cel G x p i a j (!b)) := by
  have e1 := E.cel_ind A hij a b (cel G x p i (!a) j b)
  have e2 := E.cel_ind A hij a b (cel G x p i a j (!b))
  constructor <;> refine E.T.le (?_ : H.Adj _ _) <;> by_contra hc
  · rw [ind_neg hc] at e1
    simp only [ite_true] at e1
    split_ifs at e1 <;> omega
  · rw [ind_neg hc] at e2
    simp only [ite_true] at e2
    split_ifs at e2 <;> omega

theorem Exc.cel_diag (E : Exc G H x) (A : Axes G x p) {i j : Fin 7} (hij : i ≠ j)
    (a b : Bool) : ¬ G.Adj (cel G x p i a j b) (cel G x p i (!a) j (!b)) := by
  intro e
  have h1 := E.cel_red A hij a b
  have h2 := E.cel_red A hij (!a) (!b)
  rw [Bool.not_not, Bool.not_not] at h2
  have := third_unique E.h e h1.1 h2.2 h1.2 h2.1
  rcases cel_eq E.h A hij hij this with q | q
  · have := q.1.2; cases a <;> simp at this
  · exact hij q.1.1

/-- Cells sharing exactly one axis have no edges between them. -/
theorem Exc.cel_share (E : Exc G H x) (A : Axes G x p) {i j l : Fin 7} (hij : i ≠ j)
    (hil : i ≠ l) (hjl : j ≠ l) (a b c d : Bool) :
    ¬ G.Adj (cel G x p i a j b) (cel G x p i c l d) := by
  intro e
  have r := E.cel_red A hij a b
  have la := (cel_adj_lab E.h A hij a b i a).2 (Or.inl ⟨rfl, rfl⟩)
  have lc := (cel_adj_lab E.h A hil c d i c).2 (Or.inl ⟨rfl, rfl⟩)
  by_cases hac : c = a
  · subst hac
    have l2 := (cel_adj_lab E.h A hij c (!b) i c).2 (Or.inl ⟨rfl, rfl⟩)
    have := third_unique E.h la lc e l2 r.2
    rcases cel_eq E.h A hil hij this with q | q
    · exact hjl q.2.1.symm
    · exact hij q.1.1
  · have hc : c = !a := by cases a <;> cases c <;> simp_all
    subst hc
    have l2 := (cel_adj_lab E.h A hij (!a) b i (!a)).2 (Or.inl ⟨rfl, rfl⟩)
    have m := (mate_spec E.h (lab_nb E.h A i a)).2
    rw [mate_lab E.h A] at m
    rcases common_le_two E.h (cel_ne_lab E.h A hij a b i (!a)).symm la.symm m.symm r.1 l2 e lc
      with q | q | q
    · exact cel_ne_lab E.h A hij _ _ _ _ q
    · exact cel_ne_lab E.h A hil _ _ _ _ q
    · rcases cel_eq E.h A hij hil q with q | q
      · exact hjl q.2.1
      · exact hil q.1.1

/-- A vertex outside a cell has at most one neighbour in it. -/
theorem Exc.cel_one (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) {u : V}
    (hux : ¬ G.Adj x u) (hu : ∀ c d, u ≠ cel G x p k c l d) {c d c' d' : Bool}
    (h1 : G.Adj u (cel G x p k c l d)) (h2 : G.Adj u (cel G x p k c' l d')) :
    c = c' ∧ d = d' := by
  have r := E.cel_red A hkl c d
  have k1 : ∀ c d, G.Adj (lab G x p k c) (cel G x p k c l d) := fun c d =>
    (cel_adj_lab E.h A hkl c d k c).2 (Or.inl ⟨rfl, rfl⟩)
  have k2 : ∀ c d, G.Adj (lab G x p l d) (cel G x p k c l d) := fun c d =>
    (cel_adj_lab E.h A hkl c d l d).2 (Or.inr ⟨rfl, rfl⟩)
  by_cases hc : c' = c <;> by_cases hd : d' = d
  · exact ⟨hc.symm, hd.symm⟩
  · exfalso
    have hd' : d' = !d := by cases d <;> cases d' <;> simp_all
    subst hc hd'
    exact hux (third_unique E.h r.2 h1.symm h2.symm (k1 _ _).symm (k1 _ _).symm ▸
      lab_nb E.h A _ _)
  · exfalso
    have hc' : c' = !c := by cases c <;> cases c' <;> simp_all
    subst hd hc'
    exact hux (third_unique E.h r.1 h1.symm h2.symm (k2 _ _).symm (k2 _ _).symm ▸
      lab_nb E.h A _ _)
  · exfalso
    have hc' : c' = !c := by cases c <;> cases c' <;> simp_all
    have hd' : d' = !d := by cases d <;> cases d' <;> simp_all
    subst hc' hd'
    have r' := E.cel_red A hkl (!c) (!d)
    rw [Bool.not_not, Bool.not_not] at r'
    have hne : cel G x p k c l d ≠ cel G x p k (!c) l (!d) := by
      intro e
      rcases cel_eq E.h A hkl hkl e with q | q
      · have := q.1.2; cases c <;> simp at this
      · exact hkl q.1.1
    rcases common_le_two E.h hne h1.symm h2.symm r.1 r'.2 r.2 r'.1 with q | q | q
    · exact hu _ _ q
    · exact hu _ _ q
    · rcases cel_eq E.h A hkl hkl q with q | q
      · have := q.1.2; cases c <;> simp at this
      · exact hkl q.1.1

/-! ### Alternating vectors -/

/-- Sign of a label. -/
def sg (a : Bool) : ℤ := if a then -1 else 1

/-- The alternating vector of a cell. -/
noncomputable def alt (G : SimpleGraph V) (x : V) (p : Fin 7 → V) (k l : Fin 7) (t : V) : ℤ :=
  ∑ c, ∑ d, sg c * sg d * if t = cel G x p k c l d then 1 else 0

/-- Adjacency applied to the alternating vector of a cell. -/
noncomputable def aalt (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p : Fin 7 → V)
    (k l : Fin 7) (t : V) : ℤ := ∑ c, ∑ d, sg c * sg d * ind G t (cel G x p k c l d)

omit [DecidableRel G.Adj] in
theorem sum_ind_alt (K : V → ℤ) (k l : Fin 7) : ∑ s, K s * alt G x p k l s =
    ∑ c, ∑ d, sg c * sg d * K (cel G x p k c l d) := by
  simp_rw [alt, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single (cel G x p k c l d)]
  · simp; ring
  · intro b _ hb; simp [hb]
  · simp

theorem aalt_eq (k l : Fin 7) : adj ℤ G *ᵥ alt G x p k l = aalt G x p k l := by
  ext t
  simp only [Matrix.mulVec, dotProduct, adj, Int.cast_id]
  rw [sum_ind_alt]; rfl

theorem Exc.lap_alt (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) :
    lap ℤ H *ᵥ alt G x p k l = (4 : ℤ) • alt G x p k l := by
  ext t
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_ind_alt]
  have e : ∀ c d, lap ℤ H t (cel G x p k c l d) =
      2 * (if t = cel G x p k c l d then 1 else 0) -
        ((if t = cel G x p k (!c) l d then 1 else 0) +
          (if t = cel G x p k c l (!d) then 1 else 0)) := by
    intro c d
    rw [← E.cel_ind A hkl c d t, ind_comm]
    by_cases e : t = cel G x p k c l d
    · rw [lap, ite_eq_left e, ite_eq_left e, e, ind_self, E.out _ (cel_ne_root E.h A hkl c d).symm
        (outer_not_adj E.h (lab_sep E.h A hkl c d))]
      rfl
    · rw [lap, ite_eq_right e, ite_eq_right e]; simp
  simp_rw [e]
  simp only [Pi.smul_apply, alt, Fintype.sum_bool, sg, Bool.not_true, Bool.not_false, ite_true,
    Bool.false_eq_true, ite_false, smul_eq_mul]
  ring

theorem Exc.lap_aalt (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) (t : V) :
    deg H t * aalt G x p k l t - ∑ s, ind H t s * aalt G x p k l s = 4 * aalt G x p k l t := by
  have h1 : lap ℤ H *ᵥ aalt G x p k l = (4 : ℤ) • aalt G x p k l := by
    rw [← aalt_eq, Matrix.mulVec_mulVec, ← lap_comm E.h E.T, ← Matrix.mulVec_mulVec,
      E.lap_alt A hkl, Matrix.mulVec_smul]
  have h2 := congrFun h1 t
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  rw [← h2]
  simp only [Matrix.mulVec, dotProduct]
  have : ∀ s, lap ℤ H t s * aalt G x p k l s =
      (if s = t then deg H t * aalt G x p k l t else 0) - ind H t s * aalt G x p k l s := by
    intro s
    by_cases e : s = t
    · subst e; simp [lap]
    · simp [lap, e, Ne.symm e]
  simp_rw [this]
  rw [Finset.sum_sub_distrib]; simp

theorem Exc.aalt_root (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) :
    aalt G x p k l x = 0 := by
  have := E.lap_aalt A hkl x
  simp only [E.root_ind, E.root, zero_mul, Finset.sum_const_zero] at this
  omega

theorem Exc.aalt_nb (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) {q : V}
    (hq : G.Adj x q) : aalt G x p k l q = 0 := by
  have h1 := E.lap_aalt A hkl q
  have hm := (mate_spec E.h hq).1
  have h2 := E.lap_aalt A hkl (mate G x q)
  simp only [E.nb_ind hq, E.nb_ind hm, E.nb _ hq, E.nb _ hm, mate_mate E.h hq, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
  omega

theorem Exc.aalt_cel (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) {i j : Fin 7}
    (hij : i ≠ j) (a b : Bool) : aalt G x p k l (cel G x p i a j b) =
      sg a * sg b * aalt G x p k l (cel G x p i false j false) := by
  have e : ∀ a b, 2 * aalt G x p k l (cel G x p i a j b) -
      (aalt G x p k l (cel G x p i (!a) j b) + aalt G x p k l (cel G x p i a j (!b))) =
      4 * aalt G x p k l (cel G x p i a j b) := by
    intro a b
    have := E.lap_aalt A hkl (cel G x p i a j b)
    rw [E.out _ (cel_ne_root E.h A hij a b).symm
        (outer_not_adj E.h (lab_sep E.h A hij a b))] at this
    simpa only [E.cel_ind A hij, add_mul, ite_mul, one_mul, zero_mul, Finset.sum_add_distrib,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] using this
  have e1 := e false false
  have e2 := e false true
  have e3 := e true false
  have e4 := e true true
  simp only [Bool.not_true, Bool.not_false] at e1 e2 e3 e4
  cases a <;> cases b <;> simp only [sg, ite_true, ite_false, Bool.false_eq_true] <;> omega

/-- The signed cell matrix. -/
noncomputable def cm (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) (p : Fin 7 → V)
    (i j k l : Fin 7) : ℤ := aalt G x p k l (cel G x p i false j false)

theorem alt_cel (h : G.IsSRGWith 99 14 1 2) (A : Axes G x p) {i j k l : Fin 7} (hij : i < j)
    (hkl : k < l) (a b : Bool) : alt G x p k l (cel G x p i a j b) =
      if k = i ∧ l = j then sg a * sg b else 0 := by
  have e : ∀ c d, (cel G x p i a j b = cel G x p k c l d) ↔ ((k = i ∧ l = j) ∧ a = c ∧ b = d) := by
    intro c d
    constructor
    · intro e
      rcases cel_eq h A hij.ne hkl.ne e with q | q
      · exact ⟨⟨q.1.1.symm, q.2.1.symm⟩, q.1.2, q.2.2⟩
      · exact absurd (q.1.1 ▸ q.2.1 ▸ hij) (not_lt.2 hkl.le)
    · rintro ⟨⟨rfl, rfl⟩, rfl, rfl⟩; rfl
  simp only [alt, e]
  by_cases hh : k = i ∧ l = j
  · simp only [hh, true_and, and_self, ite_true]
    cases a <;> cases b <;> simp [sg]
  · simp [hh]

theorem Exc.expand (E : Exc G H x) (A : Axes G x p) {k l : Fin 7} (hkl : k ≠ l) (t : V) :
    aalt G x p k l t =
      ∑ a, ∑ b, if a < b then cm G x p a b k l * alt G x p a b t else 0 := by
  have hz : (∀ i a j b, i ≠ j → t ≠ cel G x p i a j b) →
      ∑ a, ∑ b, (if a < b then cm G x p a b k l * alt G x p a b t else 0) = 0 := by
    intro ht
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    split_ifs with hab
    · have : alt G x p a b t = 0 :=
        Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => by simp [ht a c b d hab.ne]
      rw [this, mul_zero]
    · rfl
  by_cases h1 : t = x
  · subst h1
    rw [hz (fun i a j b hij => cel_ne_root E.h A hij a b), E.aalt_root A hkl]
  by_cases h2 : G.Adj x t
  · rw [E.aalt_nb A hkl h2, hz]
    intro i a j b hij e
    exact outer_not_adj E.h (lab_sep E.h A hij a b) (e ▸ h2 : G.Adj x (cel G x p i a j b))
  obtain ⟨i, j, a, b, hij, rfl⟩ := cel_surj E.h A (Ne.symm h1) h2
  rw [E.aalt_cel A hkl hij.ne, Finset.sum_eq_single i, Finset.sum_eq_single j]
  · simp only [hij, ite_true, alt_cel E.h A hij hij, and_self, cm]; ring
  · intro b' _ hb'
    split_ifs with q
    · rw [alt_cel E.h A hij q]; simp [hb']
    · rfl
  · simp
  · intro a' _ ha'
    refine Finset.sum_eq_zero fun b' _ => ?_
    split_ifs with q
    · rw [alt_cel E.h A hij q]; simp [ha']
    · rfl
  · simp

/-- The quadratic relation for the signed cell matrix. -/
theorem Exc.cm_rel (E : Exc G H x) (A : Axes G x p) {i j k l : Fin 7} (hij : i < j)
    (hkl : k < l) : ∑ a, ∑ b, (if a < b then cm G x p i j a b * cm G x p a b k l else 0) =
      (if k = i ∧ l = j then 12 else 0) - cm G x p i j k l := by
  set u := cel G x p i false j false with hu
  have h1 : ∑ s, ind G u s * aalt G x p k l s = 12 * alt G x p k l u - aalt G x p k l u := by
    have := congrFun (congrArg (fun M => M *ᵥ alt G x p k l) (adj_sq (R := ℤ) E.h)) u
    rw [← Matrix.mulVec_mulVec, aalt_eq, Matrix.sub_mulVec, aalt_eq, Matrix.add_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at this
    have hs : (allOne ℤ V *ᵥ alt G x p k l) u = 0 := by
      simp only [Matrix.mulVec, dotProduct, allOne]
      rw [sum_ind_alt (fun _ => 1)]
      simp [sg]
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, hs, smul_eq_mul, mul_zero,
      add_zero] at this
    rw [← this]
    simp [Matrix.mulVec, dotProduct, adj]
  have h2 : ∑ s, ind G u s * aalt G x p k l s =
      ∑ a, ∑ b, (if a < b then cm G x p i j a b * cm G x p a b k l else 0) := by
    simp_rw [E.expand A hkl.ne, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with hab
    · have : cm G x p i j a b = ∑ s, ind G u s * alt G x p a b s := by
        rw [sum_ind_alt]; rfl
      rw [this, Finset.sum_mul]
      exact Finset.sum_congr rfl fun s _ => by ring
    · simp
  rw [← h2, h1, alt_cel E.h A hij hkl]
  simp only [sg, cm]
  split_ifs <;> simp_all

theorem Exc.cm_self (E : Exc G H x) (A : Axes G x p) {i j : Fin 7} (hij : i < j) :
    cm G x p i j i j = -2 := by
  have r := E.cel_red A hij.ne false false
  have d := E.cel_diag A hij.ne false false
  simp only [Bool.not_false] at r d
  simp only [cm, aalt, Fintype.sum_bool, ind_self, ind_pos r.1, ind_pos r.2, ind_neg d, sg]
  simp

theorem Exc.cm_share (E : Exc G H x) (A : Axes G x p) {i j k l : Fin 7} (hij : i < j)
    (hkl : k < l) (hs : (i = k ∧ j ≠ l) ∨ i = l ∨ j = k ∨ (j = l ∧ i ≠ k)) :
    cm G x p i j k l = 0 := by
  rw [cm, aalt]
  refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun d _ => ?_
  rw [ind_neg, mul_zero]
  rcases hs with ⟨rfl, q⟩ | rfl | rfl | ⟨rfl, q⟩
  · exact E.cel_share A hij.ne hkl.ne q _ _ _ _
  · rw [cel_comm E.h A hkl.ne]
    exact E.cel_share A hij.ne hkl.ne' (by omega) _ _ _ _
  · rw [cel_comm E.h A hij.ne]
    exact E.cel_share A hij.ne' hkl.ne (by omega) _ _ _ _
  · rw [cel_comm E.h A hij.ne, cel_comm E.h A hkl.ne]
    exact E.cel_share A hij.ne' hkl.ne' q _ _ _ _

theorem Exc.cm_bound (E : Exc G H x) (A : Axes G x p) {i j k l : Fin 7} (hij : i < j)
    (hkl : k < l) (h1 : i ≠ k) (h2 : i ≠ l) :
    -1 ≤ cm G x p i j k l ∧ cm G x p i j k l ≤ 1 := by
  set u := cel G x p i false j false with hu
  have key := fun c d c' d' => E.cel_one A hkl.ne (u := u) (c := c) (d := d) (c' := c') (d' := d')
    (outer_not_adj E.h (lab_sep E.h A hij.ne false false)) (fun c d e => by
      rcases cel_eq E.h A hij.ne hkl.ne e with q | q
      · exact h1 q.1.1
      · exact h2 q.1.1)
  have : cm G x p i j k l = ∑ c, ∑ d, sg c * sg d * ind G u (cel G x p k c l d) := rfl
  rw [this]
  simp only [Fintype.sum_bool, sg]
  by_cases a1 : G.Adj u (cel G x p k true l true) <;>
  by_cases a2 : G.Adj u (cel G x p k true l false) <;>
  by_cases a3 : G.Adj u (cel G x p k false l true) <;>
  by_cases a4 : G.Adj u (cel G x p k false l false) <;>
  first
    | (exfalso; have := key _ _ _ _ a1 a2; simp at this)
    | (exfalso; have := key _ _ _ _ a1 a3; simp at this)
    | (exfalso; have := key _ _ _ _ a1 a4; simp at this)
    | (exfalso; have := key _ _ _ _ a2 a3; simp at this)
    | (exfalso; have := key _ _ _ _ a2 a4; simp at this)
    | (exfalso; have := key _ _ _ _ a3 a4; simp at this)
    | simp [ind, a1, a2, a3, a4]

theorem Exc.cm_symm (E : Exc G H x) (A : Axes G x p) {i j k l : Fin 7} (hij : i < j)
    (hkl : k < l) : cm G x p i j k l = cm G x p k l i j := by
  have key : ∀ {i j k l : Fin 7}, i < j → k < l → 4 * cm G x p i j k l =
      ∑ a, ∑ b, ∑ c, ∑ d, sg a * sg b * sg c * sg d *
        ind G (cel G x p i a j b) (cel G x p k c l d) := by
    intro i j k l hij hkl
    have : ∀ a b, ∑ c, ∑ d, sg a * sg b * sg c * sg d *
        ind G (cel G x p i a j b) (cel G x p k c l d) = cm G x p i j k l := by
      intro a b
      have e := E.aalt_cel A hkl.ne hij.ne a b
      have e2 : sg a * sg a = 1 := by cases a <;> rfl
      have e3 : sg b * sg b = 1 := by cases b <;> rfl
      calc _ = sg a * sg b * aalt G x p k l (cel G x p i a j b) := by
            rw [aalt, Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun d _ => by ring
        _ = (sg a * sg a) * (sg b * sg b) * cm G x p i j k l := by rw [e, cm]; ring
        _ = _ := by rw [e2, e3]; ring
    simp_rw [this]
    simp; ring
  have h1 := key hij hkl
  have h2 := key hkl hij
  have : 4 * cm G x p i j k l = 4 * cm G x p k l i j := by
    rw [h1, h2]
    simp only [Fintype.sum_bool, ind_comm (cel G x p k _ l _) (cel G x p i _ j _)]
    ring
  omega

theorem pair_sign {P P' Q X X' : ℤ} (h1 : P = 1 ∨ P = -1) (h2 : P' = 1 ∨ P' = -1)
    (hX : X = 1 ∨ X = -1) (h3 : P * Q = X) (h4 : P' * Q = X') : P * P' = X * X' := by
  have hQ : Q = 1 ∨ Q = -1 := by rcases h1 with rfl | rfl <;> omega
  subst h3 h4
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rcases hQ with rfl | rfl <;> rfl

/-- No signed matrix on the pairs from seven points has these properties. -/
theorem no_signs (S : Fin 7 → Fin 7 → Fin 7 → Fin 7 → ℤ)
    (hd : ∀ i j, i < j → S i j i j = -2)
    (hz : ∀ i j k l, i < j → k < l →
      ((i = k ∧ j ≠ l) ∨ i = l ∨ j = k ∨ (j = l ∧ i ≠ k)) → S i j k l = 0)
    (hb : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → -1 ≤ S i j k l ∧ S i j k l ≤ 1)
    (hs : ∀ i j k l, i < j → k < l → S i j k l = S k l i j)
    (hr : ∀ i j k l, i < j → k < l →
      ∑ a, ∑ b, (if a < b then S i j a b * S a b k l else 0) =
        (if k = i ∧ l = j then 12 else 0) - S i j k l) : False := by
  have sq : ∀ i j k l, i < j → k < l → i ≠ k → i ≠ l → S i j k l * S k l i j ≤ 1 := by
    intro i j k l h1 h2 h3 h4
    rw [← hs i j k l h1 h2]
    have := hb i j k l h1 h2 h3 h4
    nlinarith
  have pr : ∀ i j a b k l, i < j → a < b → k < l → i ≠ a → i ≠ b → k ≠ a → k ≠ b →
      -1 ≤ S i j a b * S a b k l ∧ S i j a b * S a b k l ≤ 1 := by
    intro i j a b k l h1 h2 h3 h4 h5 h6 h7
    rw [hs a b k l h2 h3]
    have p1 := hb i j a b h1 h2 h4 h5
    have p2 := hb k l a b h3 h2 h6 h7
    constructor <;> nlinarith
  have unit : ∀ a : ℤ, -1 ≤ a ∧ a ≤ 1 → a * a = 1 → a = 1 ∨ a = -1 := by
    intro a h1 h2
    obtain rfl | rfl | rfl : a = -1 ∨ a = 0 ∨ a = 1 := by omega
    · right; rfl
    · simp at h2
    · left; rfl
  -- the squares of the entries in the rows of two cells
  have r1 := hr 0 1 0 1 (by decide) (by decide)
  have r2 := hr 0 2 0 2 (by decide) (by decide)
  have r3 := hr 0 1 0 2 (by decide) (by decide)
  have r4 := hr 0 1 5 6 (by decide) (by decide)
  have r5 := hr 0 2 5 6 (by decide) (by decide)
  have r6 := hr 0 1 4 6 (by decide) (by decide)
  have r7 := hr 0 2 4 6 (by decide) (by decide)
  have r8 := hr 0 1 4 5 (by decide) (by decide)
  have r9 := hr 0 2 4 5 (by decide) (by decide)
  simp [Fin.sum_univ_seven, hz, hd] at r1 r2 r3 r4 r5 r6 r7 r8 r9
  have r1s0 := sq 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
  have r1s1 := sq 0 1 2 4 (by decide) (by decide) (by decide) (by decide)
  have r1s2 := sq 0 1 2 5 (by decide) (by decide) (by decide) (by decide)
  have r1s3 := sq 0 1 2 6 (by decide) (by decide) (by decide) (by decide)
  have r1s4 := sq 0 1 3 4 (by decide) (by decide) (by decide) (by decide)
  have r1s5 := sq 0 1 3 5 (by decide) (by decide) (by decide) (by decide)
  have r1s6 := sq 0 1 3 6 (by decide) (by decide) (by decide) (by decide)
  have r1s7 := sq 0 1 4 5 (by decide) (by decide) (by decide) (by decide)
  have r1s8 := sq 0 1 4 6 (by decide) (by decide) (by decide) (by decide)
  have r1s9 := sq 0 1 5 6 (by decide) (by decide) (by decide) (by decide)
  have u134 := unit _ (hb 0 1 3 4 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 3 4 (by decide) (by decide)]; omega)
  have u135 := unit _ (hb 0 1 3 5 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 3 5 (by decide) (by decide)]; omega)
  have u136 := unit _ (hb 0 1 3 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 3 6 (by decide) (by decide)]; omega)
  have u145 := unit _ (hb 0 1 4 5 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 4 5 (by decide) (by decide)]; omega)
  have u146 := unit _ (hb 0 1 4 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 4 6 (by decide) (by decide)]; omega)
  have u156 := unit _ (hb 0 1 5 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 1 5 6 (by decide) (by decide)]; omega)
  clear r1s0 r1s1 r1s2 r1s3 r1s4 r1s5 r1s6 r1s7 r1s8 r1s9
  have r2s0 := sq 0 2 1 3 (by decide) (by decide) (by decide) (by decide)
  have r2s1 := sq 0 2 1 4 (by decide) (by decide) (by decide) (by decide)
  have r2s2 := sq 0 2 1 5 (by decide) (by decide) (by decide) (by decide)
  have r2s3 := sq 0 2 1 6 (by decide) (by decide) (by decide) (by decide)
  have r2s4 := sq 0 2 3 4 (by decide) (by decide) (by decide) (by decide)
  have r2s5 := sq 0 2 3 5 (by decide) (by decide) (by decide) (by decide)
  have r2s6 := sq 0 2 3 6 (by decide) (by decide) (by decide) (by decide)
  have r2s7 := sq 0 2 4 5 (by decide) (by decide) (by decide) (by decide)
  have r2s8 := sq 0 2 4 6 (by decide) (by decide) (by decide) (by decide)
  have r2s9 := sq 0 2 5 6 (by decide) (by decide) (by decide) (by decide)
  have u234 := unit _ (hb 0 2 3 4 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 3 4 (by decide) (by decide)]; omega)
  have u235 := unit _ (hb 0 2 3 5 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 3 5 (by decide) (by decide)]; omega)
  have u236 := unit _ (hb 0 2 3 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 3 6 (by decide) (by decide)]; omega)
  have u245 := unit _ (hb 0 2 4 5 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 4 5 (by decide) (by decide)]; omega)
  have u246 := unit _ (hb 0 2 4 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 4 6 (by decide) (by decide)]; omega)
  have u256 := unit _ (hb 0 2 5 6 (by decide) (by decide) (by decide) (by decide)) (by
    nth_rw 2 [hs 0 2 5 6 (by decide) (by decide)]; omega)
  clear r2s0 r2s1 r2s2 r2s3 r2s4 r2s5 r2s6 r2s7 r2s8 r2s9
  have r4p0 := pr 0 1 2 3 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r4p1 := pr 0 1 2 4 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r4p2 := pr 0 1 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r4t : S 0 1 3 4 * S 3 4 5 6 = S 0 1 5 6 := by
    rcases u156 with q | q <;> rw [q] at r4 ⊢ <;> omega
  have r5p0 := pr 0 2 1 3 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r5p1 := pr 0 2 1 4 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r5p2 := pr 0 2 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r5t : S 0 2 3 4 * S 3 4 5 6 = S 0 2 5 6 := by
    rcases u256 with q | q <;> rw [q] at r5 ⊢ <;> omega
  have r4m := pair_sign u134 u234 u156 r4t r5t
  have r6p0 := pr 0 1 2 3 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r6p1 := pr 0 1 2 5 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r6p2 := pr 0 1 3 5 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r6t : S 0 1 3 5 * S 3 5 4 6 = S 0 1 4 6 := by
    rcases u146 with q | q <;> rw [q] at r6 ⊢ <;> omega
  have r7p0 := pr 0 2 1 3 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r7p1 := pr 0 2 1 5 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r7p2 := pr 0 2 3 5 4 6 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r7t : S 0 2 3 5 * S 3 5 4 6 = S 0 2 4 6 := by
    rcases u246 with q | q <;> rw [q] at r7 ⊢ <;> omega
  have r6m := pair_sign u135 u235 u146 r6t r7t
  have r8p0 := pr 0 1 2 3 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r8p1 := pr 0 1 2 6 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r8p2 := pr 0 1 3 6 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r8t : S 0 1 3 6 * S 3 6 4 5 = S 0 1 4 5 := by
    rcases u145 with q | q <;> rw [q] at r8 ⊢ <;> omega
  have r9p0 := pr 0 2 1 3 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r9p1 := pr 0 2 1 6 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r9p2 := pr 0 2 3 6 4 5 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  have r9t : S 0 2 3 6 * S 3 6 4 5 = S 0 2 4 5 := by
    rcases u245 with q | q <;> rw [q] at r9 ⊢ <;> omega
  have r8m := pair_sign u136 u236 u145 r8t r9t
  rw [hs 3 4 0 2 (by decide) (by decide), hs 3 5 0 2 (by decide) (by decide), hs 3 6 0 2 (by decide) (by decide), hs 4 5 0 2 (by decide) (by decide), hs 4 6 0 2 (by decide) (by decide), hs 5 6 0 2 (by decide) (by decide),
    r4m, r6m, r8m] at r3
  have v56 : S 0 1 5 6 * S 0 2 5 6 = 1 ∨ S 0 1 5 6 * S 0 2 5 6 = -1 := by
    rcases u156 with q | q <;> rcases u256 with q' | q' <;> rw [q, q'] <;> simp
  have v46 : S 0 1 4 6 * S 0 2 4 6 = 1 ∨ S 0 1 4 6 * S 0 2 4 6 = -1 := by
    rcases u146 with q | q <;> rcases u246 with q' | q' <;> rw [q, q'] <;> simp
  have v45 : S 0 1 4 5 * S 0 2 4 5 = 1 ∨ S 0 1 4 5 * S 0 2 4 5 = -1 := by
    rcases u145 with q | q <;> rcases u245 with q' | q' <;> rw [q, q'] <;> simp
  omega

theorem Exc.false (E : Exc G H x) : False := by
  obtain ⟨p, A⟩ := axes_exist E.h x
  exact no_signs (cm G x p) (fun i j h1 => E.cm_self A h1)
    (fun i j k l h1 h2 h3 => E.cm_share A h1 h2 h3)
    (fun i j k l h1 h2 h3 h4 => E.cm_bound A h1 h2 h3 h4)
    (fun i j k l h1 h2 => E.cm_symm A h1 h2)
    (fun i j k l h1 h2 => E.cm_rel A h1 h2)

end ConwayNinetyNineTransport
