import Conjectures.KrillMinorClass.Basic
import Conjectures.PlanarFanBlowups.Planar
import Mathlib.Algebra.CharP.Two
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Planar graphs have no `K₅` minor and no `K₃,₃` minor

`Planar` is the notion of planarity for finite and infinite graphs: every finite subgraph has a
straight-line drawing without crossings. `MinorFree` says that there is no `K₅` minor and no `K₃,₃`
minor. The main result of this file is `Planar.minorFree`.

The proof counts crossings modulo two. For two disjoint segments with ends of different abscissas,
`cross_eq` expresses whether the abscissas of the ends interleave by the relation "above" between ends
and segments. Summed over the disjoint pairs of edges of a model of `K₅` or `K₃,₃` this gives `0 = 1`.
-/

namespace LeastPlanarUniversal

open SimpleGraph KrillMinorClass PlanarFanBlowups

variable {V : Type*}

/-- A finite or infinite graph is planar if every finite subgraph has a straight-line drawing without
crossings. It is enough to ask for the induced ones. -/
def Planar (G : SimpleGraph V) : Prop :=
  ∀ s : Finset V, IsPlanar (G.induce (s : Set V))

/-- The graph has no `K₅` minor and no `K₃,₃` minor. -/
def MinorFree (G : SimpleGraph V) : Prop :=
  ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G ∧ ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- For finite graphs, `Planar` says that the graph itself has a straight-line drawing. -/
theorem planar_iff_of_finite [Finite V] (G : SimpleGraph V) : Planar G ↔ IsPlanar G := by
  constructor
  · intro h
    have := Fintype.ofFinite V
    refine (h Finset.univ).of_isContained ⟨⟨⟨fun v => ⟨v, by simp⟩, fun h => h⟩, ?_⟩⟩
    exact fun u v h => congrArg Subtype.val h
  · exact fun h s => h.of_isContained (Embedding.induce _).isContained

lemma MinorFree.mono {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} (h : MinorFree H)
    (hc : G ⊑ H) : MinorFree G := ⟨fun h' => h.1 (h'.mono hc), fun h' => h.2 (h'.mono hc)⟩

/-! ## Two disjoint segments -/

/-- The height at abscissa `x` of the line through the points `(a, a')` and `(c, c')`. -/
noncomputable def height (a a' c c' x : ℝ) : ℝ := a' + (c' - a') * ((x - a) / (c - a))

lemma height_left (a a' c c' : ℝ) : height a a' c c' a = a' := by simp [height]

lemma height_right {a c : ℝ} (a' c' : ℝ) (h : a ≠ c) : height a a' c c' c = c' := by
  have : c - a ≠ 0 := sub_ne_zero.2 h.symm
  simp [height, div_self this]

lemma height_comm {a c : ℝ} (a' c' x : ℝ) (h : a ≠ c) : height a a' c c' x = height c c' a a' x := by
  have h1 : c - a ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : a - c ≠ 0 := sub_ne_zero.2 h
  unfold height
  field_simp
  ring

/-- The two segments have a common point. -/
def Meet (X Y : V → ℝ) (a b c d : V) : Prop :=
  ∃ t s : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ 0 ≤ s ∧ s ≤ 1 ∧
    X a + t * (X b - X a) = X c + s * (X d - X c) ∧ Y a + t * (Y b - Y a) = Y c + s * (Y d - Y c)

lemma Meet.swap {X Y : V → ℝ} {a b c d : V} (h : Meet X Y a b c d) : Meet X Y c d a b := by
  obtain ⟨t, s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨s, t, h3, h4, h1, h2, h5.symm, h6.symm⟩

lemma Meet.left {X Y : V → ℝ} {a b c d : V} (h : Meet X Y a b c d) : Meet X Y b a c d := by
  obtain ⟨t, s, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨1 - t, s, by linarith, by linarith, h3, h4, by linarith, by linarith⟩

lemma Meet.right {X Y : V → ℝ} {a b c d : V} (h : Meet X Y a b c d) : Meet X Y a b d c :=
  h.swap.left.swap

lemma meet_of_height {X Y : V → ℝ} {a b c d : V} (hab : X a < X b) (hcd : X c < X d) {x : ℝ}
    (h1 : X a ≤ x) (h2 : x ≤ X b) (h3 : X c ≤ x) (h4 : x ≤ X d)
    (h : height (X a) (Y a) (X b) (Y b) x = height (X c) (Y c) (X d) (Y d) x) :
    Meet X Y a b c d := by
  have h5 : 0 < X b - X a := by linarith
  have h6 : 0 < X d - X c := by linarith
  refine ⟨(x - X a) / (X b - X a), (x - X c) / (X d - X c), by apply div_nonneg <;> linarith,
    (div_le_one h5).2 (by linarith), by apply div_nonneg <;> linarith,
    (div_le_one h6).2 (by linarith), ?_, ?_⟩
  · field_simp
    ring
  · unfold height at h
    linarith

/-- If the lines change their order between `x₁` and `x₂`, the segments meet. -/
lemma meet_of_change {X Y : V → ℝ} {a b c d : V} (hab : X a < X b) (hcd : X c < X d) {x₁ x₂ : ℝ}
    (h1 : X a ≤ x₁) (h2 : x₁ ≤ X b) (h3 : X c ≤ x₁) (h4 : x₁ ≤ X d)
    (h1' : X a ≤ x₂) (h2' : x₂ ≤ X b) (h3' : X c ≤ x₂) (h4' : x₂ ≤ X d)
    (h : height (X a) (Y a) (X b) (Y b) x₁ ≤ height (X c) (Y c) (X d) (Y d) x₁)
    (h' : height (X c) (Y c) (X d) (Y d) x₂ ≤ height (X a) (Y a) (X b) (Y b) x₂) :
    Meet X Y a b c d := by
  have hf : Continuous fun x => height (X a) (Y a) (X b) (Y b) x := by unfold height; fun_prop
  have hg : Continuous fun x => height (X c) (Y c) (X d) (Y d) x := by unfold height; fun_prop
  obtain ⟨x, hx, he⟩ := isPreconnected_Icc.intermediate_value₂
    (Set.left_mem_Icc.2 min_le_max) (Set.right_mem_Icc.2 min_le_max)
    (s := Set.Icc (min x₁ x₂) (max x₁ x₂))
    (f := fun x => if x₁ ≤ x₂ then height (X a) (Y a) (X b) (Y b) x else height (X c) (Y c) (X d) (Y d) x)
    (g := fun x => if x₁ ≤ x₂ then height (X c) (Y c) (X d) (Y d) x else height (X a) (Y a) (X b) (Y b) x)
    (by split_ifs <;> fun_prop) (by split_ifs <;> fun_prop)
    (by
      split_ifs with hx
      · rwa [min_eq_left hx]
      · rwa [min_eq_right (not_le.1 hx).le])
    (by
      split_ifs with hx
      · rwa [max_eq_right hx]
      · rwa [max_eq_left (not_le.1 hx).le])
  have hx1 := le_trans (le_min h1 h1') hx.1
  have hx2 := le_trans hx.2 (max_le h2 h2')
  have hx3 := le_trans (le_min h3 h3') hx.1
  have hx4 := le_trans hx.2 (max_le h4 h4')
  refine meet_of_height hab hcd hx1 hx2 hx3 hx4 ?_
  split_ifs at he
  exacts [he, he.symm]

open Classical in
/-- Whether `v` lies above the segment `cd`, as a number modulo two. -/
noncomputable def above (X Y : V → ℝ) (v c d : V) : ZMod 2 :=
  if ((X c < X v ∧ X v < X d) ∨ (X d < X v ∧ X v < X c)) ∧
    height (X c) (Y c) (X d) (Y d) (X v) < Y v then 1 else 0

open Classical in
/-- Whether `a` is to the left of `c`, as a number modulo two. -/
noncomputable def leftOf (X : V → ℝ) (a c : V) : ZMod 2 := if X a < X c then 1 else 0

lemma above_comm {X Y : V → ℝ} {v c d : V} (h : X c ≠ X d) : above X Y v c d = above X Y v d c := by
  unfold above
  rw [height_comm _ _ _ h]
  exact if_congr (and_congr_left fun _ => or_comm) rfl rfl

lemma leftOf_add {X : V → ℝ} {a c : V} (h : X a ≠ X c) : leftOf X a c + leftOf X c a = 1 := by
  unfold leftOf
  rcases h.lt_or_gt with h | h
  · rw [ite_eq_left h, ite_eq_right h.not_gt, add_zero]
  · rw [ite_eq_right h.not_gt, ite_eq_left h, zero_add]

/-- The equation for a pair of segments. -/
def CrossEq (X Y : V → ℝ) (a b c d : V) : Prop :=
  above X Y a c d + above X Y b c d + above X Y c a b + above X Y d a b =
    leftOf X a c + leftOf X a d + leftOf X b c + leftOf X b d

/-- Two disjoint segments with different abscissas satisfy `CrossEq`. -/
lemma cross_eq {X Y : V → ℝ} {a b c d : V} (hab : X a ≠ X b) (hac : X a ≠ X c) (had : X a ≠ X d)
    (hbc : X b ≠ X c) (hbd : X b ≠ X d) (hcd : X c ≠ X d) (h : ¬ Meet X Y a b c d) :
    CrossEq X Y a b c d := by
  wlog h1 : X a < X b generalizing a b
  · have := this hab.symm hbc hbd hac had (fun h' => h h'.left) (lt_of_le_of_ne (not_lt.1 h1) hab.symm)
    unfold CrossEq at this ⊢
    rw [above_comm hab, above_comm (v := d) hab]
    linear_combination this
  wlog h2 : X c < X d generalizing c d
  · have := this hcd.symm had hac hbd hbc (fun h' => h h'.right)
      (lt_of_le_of_ne (not_lt.1 h2) hcd.symm)
    unfold CrossEq at this ⊢
    rw [above_comm hcd, above_comm (v := b) hcd]
    linear_combination this
  wlog h3 : X a < X c generalizing a b c d
  · have := this hcd h2 hab hac.symm hbc.symm had.symm hbd.symm (fun h' => h h'.swap) h1
      (lt_of_le_of_ne (not_lt.1 h3) hac.symm)
    unfold CrossEq at this ⊢
    have e1 := leftOf_add hac
    have e2 := leftOf_add had
    have e3 := leftOf_add hbc
    have e4 := leftOf_add hbd
    have e : (2 : ZMod 2) = 0 := rfl
    linear_combination this + e1 + e2 + e3 + e4 - (leftOf X a c + leftOf X a d + leftOf X b c +
      leftOf X b d - 2) * e
  have h4 := h3.trans h2
  unfold CrossEq above leftOf
  rcases hbc.lt_or_gt with h5 | h5
  · have h6 := h5.trans h2
    simp only [h3, h4, h5, h6, h3.not_gt, h4.not_gt, h5.not_gt,
      h6.not_gt, ite_true, ite_false, false_and, and_false, or_false, and_true]
    decide
  rcases hbd.lt_or_gt with h6 | h6
  · simp only [h3, h4, h5, h6, h3.not_gt, h4.not_gt, h5.not_gt,
      h6.not_gt, ite_true, ite_false, false_and, and_false, or_false, true_and, and_true]
    split_ifs with h7 h8 h8
    · refine absurd (meet_of_change h1 h2 (x₁ := X c) (x₂ := X b) h3.le h5.le le_rfl h2.le h1.le
        le_rfl h5.le h6.le ?_ ?_) h
      · rw [height_left]; exact h8.le
      · rw [height_right _ _ hab]; exact h7.le
    · decide
    · decide
    · refine absurd (meet_of_change h1 h2 (x₁ := X b) (x₂ := X c) h1.le le_rfl h5.le h6.le h3.le h5.le
        le_rfl h2.le ?_ ?_) h
      · rw [height_right _ _ hab]; exact not_lt.1 h7
      · rw [height_left]; exact not_lt.1 h8
  · simp only [h3, h4, h5, h6, h3.not_gt, h4.not_gt, h5.not_gt,
      h6.not_gt, ite_true, ite_false, false_and, and_false, or_false, true_and, and_true]
    split_ifs with h7 h8 h8
    · decide
    · refine absurd (meet_of_change h1 h2 (x₁ := X c) (x₂ := X d) h3.le h5.le le_rfl h2.le h4.le h6.le
        h2.le le_rfl ?_ ?_) h
      · rw [height_left]; exact h7.le
      · rw [height_right _ _ hcd]; exact not_lt.1 h8
    · refine absurd (meet_of_change h1 h2 (x₁ := X d) (x₂ := X c) h4.le h6.le h2.le le_rfl h3.le h5.le
        le_rfl h2.le ?_ ?_) h
      · rw [height_right _ _ hcd]; exact h8.le
      · rw [height_left]; exact not_lt.1 h7
    · decide

/-! ## Walks -/

/-- The sum of `above` over the edges of a walk. -/
noncomputable def aboveWalk (X Y : V → ℝ) {G : SimpleGraph V} (v : V) {c d : V} (q : G.Walk c d) :
    ZMod 2 := (q.darts.map fun e => above X Y v e.fst e.snd).sum

variable {G : SimpleGraph V} {X Y : V → ℝ}

lemma aboveWalk_cons (v : V) {c d e : V} (h : G.Adj c d) (q : G.Walk d e) :
    aboveWalk X Y v (.cons h q) = above X Y v c d + aboveWalk X Y v q := by
  simp [aboveWalk]

lemma cross_edge_walk {a b : V} (c d : V) (q : G.Walk c d)
    (h : ∀ e ∈ q.darts, CrossEq X Y a b e.fst e.snd) :
    aboveWalk X Y a q + aboveWalk X Y b q + above X Y c a b + above X Y d a b =
      leftOf X a c + leftOf X a d + leftOf X b c + leftOf X b d := by
  have e2 : (2 : ZMod 2) = 0 := rfl
  induction q with
  | nil =>
    rename_i u
    simp only [aboveWalk, Walk.darts_nil, List.map_nil, List.sum_nil]
    linear_combination (above X Y u a b - leftOf X a u - leftOf X b u) * e2
  | @cons u v w hu q ih =>
    have h1 := ih fun e he => h e (by simp [he])
    have h2 := h ⟨(u, v), hu⟩ (by simp)
    unfold CrossEq at h2
    simp only at h2
    rw [aboveWalk_cons, aboveWalk_cons]
    linear_combination h1 + h2 - (above X Y v a b - leftOf X a v - leftOf X b v) * e2

/-- The equation for two walks such that all pairs of edges satisfy `CrossEq`. -/
lemma cross_walks {c d : V} (q : G.Walk c d) {a b : V} (p : G.Walk a b)
    (h : ∀ e ∈ p.darts, ∀ e' ∈ q.darts, CrossEq X Y e.fst e.snd e'.fst e'.snd) :
    aboveWalk X Y a q + aboveWalk X Y b q + aboveWalk X Y c p + aboveWalk X Y d p =
      leftOf X a c + leftOf X a d + leftOf X b c + leftOf X b d := by
  have e2 : (2 : ZMod 2) = 0 := rfl
  induction p with
  | nil =>
    rename_i u
    simp only [aboveWalk, Walk.darts_nil, List.map_nil, List.sum_nil]
    linear_combination ((q.darts.map fun e => above X Y u e.fst e.snd).sum -
      leftOf X u c - leftOf X u d) * e2
  | @cons u v w hu p ih =>
    have h1 := ih fun e he => h e (by simp [he])
    have h2 := cross_edge_walk c d q (h ⟨(u, v), hu⟩ (by simp))
    simp only at h2
    rw [aboveWalk_cons, aboveWalk_cons]
    linear_combination h1 + h2 - (aboveWalk X Y v q - leftOf X v c - leftOf X v d) * e2

/-! ## Models -/

/-- A model gives a root in every branch set, and walks between roots for the edges. -/
lemma exists_walks {W : Type*} {H : SimpleGraph W} {B : W → Set V} (h : IsModel H G B) :
    ∃ r : W → V, (∀ i, r i ∈ B i) ∧
      ∀ i j, H.Adj i j → ∃ p : G.Walk (r i) (r j), ∀ x ∈ p.support, x ∈ B i ∨ x ∈ B j := by
  have key : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i, ∃ p : G.Walk x y, ∀ z ∈ p.support, z ∈ B i := by
    intro i x hx y hy
    obtain ⟨p⟩ := (h.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    refine ⟨p.map (Embedding.induce (B i)).toHom, fun z hz => ?_⟩
    erw [Walk.support_map] at hz
    obtain ⟨w, -, rfl⟩ := List.mem_map.1 hz
    exact w.2
  have hr : ∀ i, ∃ x, x ∈ B i := fun i => (h.connected i).nonempty.elim fun x => ⟨x.1, x.2⟩
  choose r hr using hr
  refine ⟨r, hr, fun i j hij => ?_⟩
  obtain ⟨a, ha, b, hb, hab⟩ := h.edge i j hij
  obtain ⟨p, hp⟩ := key i _ (hr i) a ha
  obtain ⟨q, hq⟩ := key j b hb _ (hr j)
  refine ⟨p.append (.cons hab q), fun x hx => ?_⟩
  rw [Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons] at hx
  rcases hx with hx | rfl | hx
  exacts [.inl (hp x hx), .inl ha, .inr (hq x hx)]

/-- After a shear a finite set of points has different abscissas. -/
lemma exists_shear {T : Set (ℝ × ℝ)} (hT : T.Finite) :
    ∃ ε : ℝ, Set.InjOn (fun q : ℝ × ℝ => q.1 + ε * q.2) T := by
  obtain ⟨ε, hε⟩ := ((hT.prod hT).image
    fun q : (ℝ × ℝ) × (ℝ × ℝ) => (q.1.1 - q.2.1) / (q.2.2 - q.1.2)).exists_notMem
  refine ⟨ε, fun a ha b hb hab => ?_⟩
  simp only at hab
  by_cases h : a.2 = b.2
  · refine Prod.ext ?_ h
    rw [h] at hab
    linarith
  · refine absurd ⟨(a, b), ⟨ha, hb⟩, ?_⟩ hε
    have : b.2 - a.2 ≠ 0 := sub_ne_zero.2 (Ne.symm h)
    simp only
    rw [div_eq_iff this]
    linarith

/-- Coordinates for a finite part of a planar graph: the abscissas are different, and edges without
common ends do not meet. -/
lemma Planar.exists_coordinates (hG : Planar G) {S : Set V} (hS : S.Finite) :
    ∃ X Y : V → ℝ, Set.InjOn X S ∧ ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, G.Adj a b → G.Adj c d →
      a ≠ c → a ≠ d → b ≠ c → b ≠ d → ¬ Meet X Y a b c d := by
  classical
  obtain ⟨p, hp, -, he⟩ := hG hS.toFinset
  have : Finite ((hS.toFinset : Finset V) : Set V) := inferInstance
  obtain ⟨ε, hε⟩ := exists_shear (Set.finite_range p)
  have hm : ∀ {v}, v ∈ S → v ∈ ((hS.toFinset : Finset V) : Set V) := fun h => by simpa using h
  let X : V → ℝ := fun v => if h : v ∈ S then (p ⟨v, hm h⟩).1 + ε * (p ⟨v, hm h⟩).2 else 0
  let Y : V → ℝ := fun v => if h : v ∈ S then (p ⟨v, hm h⟩).2 else 0
  have hX : ∀ {v} (h : v ∈ S), X v = (p ⟨v, hm h⟩).1 + ε * (p ⟨v, hm h⟩).2 := fun h => dite_eq_left h
  have hY : ∀ {v} (h : v ∈ S), Y v = (p ⟨v, hm h⟩).2 := fun h => dite_eq_left h
  refine ⟨X, Y, fun a ha b hb hab => ?_, fun a ha b hb c hc d hd hab hcd h1 h2 h3 h4 => ?_⟩
  · rw [hX ha, hX hb] at hab
    exact congrArg Subtype.val (hp (hε ⟨_, rfl⟩ ⟨_, rfl⟩ hab))
  · rintro ⟨t, s, ht, ht', hs, hs', e1, e2⟩
    rw [hX ha, hX hb, hX hc, hX hd] at e1
    rw [hY ha, hY hb, hY hc, hY hd] at e2
    have key := he ⟨a, hm ha⟩ ⟨b, hm hb⟩ ⟨c, hm hc⟩ ⟨d, hm hd⟩ hab hcd (by
      intro h
      rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h, -⟩
      · exact h1 (congrArg Subtype.val h)
      · exact h2 (congrArg Subtype.val h))
      (p ⟨a, hm ha⟩ + t • (p ⟨b, hm hb⟩ - p ⟨a, hm ha⟩))
      (by rw [segment_eq_image']; exact ⟨t, ⟨ht, ht'⟩, rfl⟩)
      (by
        rw [segment_eq_image']
        refine ⟨s, ⟨hs, hs'⟩, Prod.ext ?_ ?_⟩
        · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
          linear_combination ε * e2 - e1
        · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
          exact e2.symm)
    obtain ⟨w, hw, hw', -⟩ := key
    rcases hw with rfl | rfl <;> rcases hw' with h | h
    exacts [h1 (congrArg Subtype.val h), h2 (congrArg Subtype.val h), h3 (congrArg Subtype.val h),
      h4 (congrArg Subtype.val h)]

/-- A minor of a planar graph inherits the equations for its disjoint edges. -/
lemma Planar.exists_parity (hG : Planar G) {W : Type*} [Finite W] {H : SimpleGraph W}
    (hN : ∀ i, ∃ j, H.Adj i j) (hH : IsMinor H G) :
    ∃ (s : W → W → ZMod 2) (φ : W → W → W → ZMod 2), (∀ i j, i ≠ j → s i j + s j i = 1) ∧
      ∀ i j k l, H.Adj i j → H.Adj k l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
        φ i k l + φ j k l + φ k i j + φ l i j = s i k + s i l + s j k + s j l := by
  classical
  obtain ⟨B, hB⟩ := hH
  obtain ⟨r, hr, hP⟩ := exists_walks hB
  choose P hP using hP
  let S : Set V := ⋃ q : {q : W × W // H.Adj q.1 q.2}, {x | x ∈ (P q.1.1 q.1.2 q.2).support}
  have hS : S.Finite := Set.finite_iUnion fun q => List.finite_toSet _
  have hPS : ∀ i j h, ∀ x ∈ (P i j h).support, x ∈ S := fun i j h x hx =>
    Set.mem_iUnion.2 ⟨⟨(i, j), h⟩, hx⟩
  have hrS : ∀ i, r i ∈ S := fun i => by
    obtain ⟨j, hj⟩ := hN i
    exact hPS i j hj _ (Walk.start_mem_support _)
  have hrr : ∀ i j, i ≠ j → r i ≠ r j := fun i j hij h =>
    Set.disjoint_left.1 (hB.disjoint i j hij) (hr i) (h ▸ hr j)
  obtain ⟨X, Y, hX, hXY⟩ := hG.exists_coordinates hS
  refine ⟨fun i j => leftOf X (r i) (r j),
    fun i k l => if h : H.Adj k l then aboveWalk X Y (r i) (P k l h) else 0, fun i j hij => ?_, ?_⟩
  · exact leftOf_add fun h => hrr i j hij (hX (hrS i) (hrS j) h)
  · intro i j k l hij hkl h1 h2 h3 h4
    simp only [dite_eq_left hij, dite_eq_left hkl]
    refine cross_walks (P k l hkl) (P i j hij) fun e he e' he' => ?_
    have a1 := Walk.dart_fst_mem_support_of_mem_darts _ he
    have a2 := Walk.dart_snd_mem_support_of_mem_darts _ he
    have a3 := Walk.dart_fst_mem_support_of_mem_darts _ he'
    have a4 := Walk.dart_snd_mem_support_of_mem_darts _ he'
    have hd : ∀ x ∈ (P i j hij).support, ∀ y ∈ (P k l hkl).support, x ≠ y := by
      rintro x hx _ hy rfl
      rcases hP _ _ _ _ hx with hx | hx <;> rcases hP _ _ _ _ hy with hy | hy
      exacts [Set.disjoint_left.1 (hB.disjoint _ _ h1) hx hy,
        Set.disjoint_left.1 (hB.disjoint _ _ h2) hx hy,
        Set.disjoint_left.1 (hB.disjoint _ _ h3) hx hy,
        Set.disjoint_left.1 (hB.disjoint _ _ h4) hx hy]
    have b1 := hPS _ _ _ _ a1
    have b2 := hPS _ _ _ _ a2
    have b3 := hPS _ _ _ _ a3
    have b4 := hPS _ _ _ _ a4
    have hne : ∀ {x y}, x ∈ S → y ∈ S → x ≠ y → X x ≠ X y := fun hx hy h h' => h (hX hx hy h')
    exact cross_eq (hne b1 b2 e.adj.ne) (hne b1 b3 (hd _ a1 _ a3)) (hne b1 b4 (hd _ a1 _ a4))
      (hne b2 b3 (hd _ a2 _ a3)) (hne b2 b4 (hd _ a2 _ a4)) (hne b3 b4 e'.adj.ne)
      (hXY _ b1 _ b2 _ b3 _ b4 e.adj e'.adj (hd _ a1 _ a3) (hd _ a1 _ a4) (hd _ a2 _ a3)
        (hd _ a2 _ a4))

theorem Planar.not_isMinor_K5 (hG : Planar G) : ¬ IsMinor (⊤ : SimpleGraph (Fin 5)) G := by
  intro h
  obtain ⟨s, φ, hs, hφ⟩ := hG.exists_parity (by simp only [top_adj]; decide) h
  have e2 : (2 : ZMod 2) = 0 := rfl
  have e : ∀ i j k l, i ≠ j → k ≠ l → i ≠ k → i ≠ l → j ≠ k → j ≠ l →
      φ i k l + φ j k l + φ k i j + φ l i j = s i k + s i l + s j k + s j l := hφ
  have h1 : (1 : ZMod 2) = 0 := by
    linear_combination e 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 1 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 1 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 2 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 3 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 4 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 4 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 0 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 1 3 2 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + e 1 4 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      + 2 * hs 1 2 (by decide)
      + 2 * hs 1 3 (by decide)
      + 3 * hs 2 3 (by decide)
      + 2 * hs 1 4 (by decide)
      + 3 * hs 2 4 (by decide)
      + 3 * hs 3 4 (by decide)
      + (8 + 3 * s 0 1 + 3 * s 0 2 + 3 * s 0 3 + 3 * s 0 4 + s 1 2 + s 1 3 + s 1 4 - φ 0 1 2 -
        φ 0 1 3 - φ 0 1 4 - φ 0 2 3 - φ 0 2 4 - φ 0 3 4 - φ 1 0 2 - φ 1 0 3 - φ 1 0 4 - φ 1 2
        3 - φ 1 2 4 - φ 1 3 4 - φ 2 0 1 - φ 2 0 3 - φ 2 0 4 - φ 2 1 3 - φ 2 1 4 - φ 2 3 4 - φ
        3 0 1 - φ 3 0 2 - φ 3 0 4 - φ 3 1 2 - φ 3 1 4 - φ 3 2 4 - φ 4 0 1 - φ 4 0 2 - φ 4 0 3
        - φ 4 1 2 - φ 4 1 3 - φ 4 2 3) * e2
  exact absurd h1 (by decide)

theorem Planar.not_isMinor_K33 (hG : Planar G) :
    ¬ IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) G := by
  intro h
  obtain ⟨s, φ, hs, hφ⟩ := hG.exists_parity (by
    rintro (i | i)
    · exact ⟨.inr 0, by simp⟩
    · exact ⟨.inl 0, by simp⟩) h
  have e2 : (2 : ZMod 2) = 0 := rfl
  have e : ∀ a b c d, a ≠ c → b ≠ d → φ (.inl a) (.inl c) (.inr d) + φ (.inr b) (.inl c) (.inr d) +
      φ (.inl c) (.inl a) (.inr b) + φ (.inr d) (.inl a) (.inr b) =
      s (.inl a) (.inl c) + s (.inl a) (.inr d) + s (.inr b) (.inl c) + s (.inr b) (.inr d) :=
    fun a b c d h1 h2 => hφ _ _ _ _ (by simp) (by simp) (by simpa using h1) (by simp) (by simp)
      (by simpa using h2)
  have h1 : (1 : ZMod 2) = 0 := by
    linear_combination e 0 0 1 1 (by decide) (by decide)
      + e 0 0 1 2 (by decide) (by decide)
      + e 0 0 2 1 (by decide) (by decide)
      + e 0 0 2 2 (by decide) (by decide)
      + e 0 1 1 0 (by decide) (by decide)
      + e 0 1 1 2 (by decide) (by decide)
      + e 0 1 2 0 (by decide) (by decide)
      + e 0 1 2 2 (by decide) (by decide)
      + e 0 2 1 0 (by decide) (by decide)
      + e 0 2 1 1 (by decide) (by decide)
      + e 0 2 2 0 (by decide) (by decide)
      + e 0 2 2 1 (by decide) (by decide)
      + e 1 0 2 1 (by decide) (by decide)
      + e 1 0 2 2 (by decide) (by decide)
      + e 1 1 2 0 (by decide) (by decide)
      + e 1 1 2 2 (by decide) (by decide)
      + e 1 2 2 0 (by decide) (by decide)
      + e 1 2 2 1 (by decide) (by decide)
      + 2 * hs (.inl 1) (.inr 0) (by decide)
      + 4 * hs (.inl 2) (.inr 0) (by decide)
      + 2 * hs (.inl 1) (.inr 1) (by decide)
      + 3 * hs (.inr 0) (.inr 1) (by decide)
      + 4 * hs (.inl 2) (.inr 1) (by decide)
      + 2 * hs (.inl 1) (.inr 2) (by decide)
      + 3 * hs (.inr 0) (.inr 2) (by decide)
      + 3 * hs (.inr 1) (.inr 2) (by decide)
      + 4 * hs (.inl 2) (.inr 2) (by decide)
      + (14 + 3 * s (.inl 0) (.inl 1) + 3 * s (.inl 0) (.inl 2) + 2 * s (.inl 0) (.inr 0) + 2
        * s (.inl 0) (.inr 1) + 2 * s (.inl 0) (.inr 2) + 3 * s (.inl 1) (.inl 2) - 2 * s
        (.inl 2) (.inr 0) - 2 * s (.inl 2) (.inr 1) - 2 * s (.inl 2) (.inr 2) - φ (.inl 0)
        (.inl 1) (.inr 0) - φ (.inl 0) (.inl 1) (.inr 1) - φ (.inl 0) (.inl 1) (.inr 2) - φ
        (.inl 0) (.inl 2) (.inr 0) - φ (.inl 0) (.inl 2) (.inr 1) - φ (.inl 0) (.inl 2) (.inr
        2) - φ (.inl 1) (.inl 0) (.inr 0) - φ (.inl 1) (.inl 0) (.inr 1) - φ (.inl 1) (.inl
        0) (.inr 2) - φ (.inl 1) (.inl 2) (.inr 0) - φ (.inl 1) (.inl 2) (.inr 1) - φ (.inl
        1) (.inl 2) (.inr 2) - φ (.inl 2) (.inl 0) (.inr 0) - φ (.inl 2) (.inl 0) (.inr 1) -
        φ (.inl 2) (.inl 0) (.inr 2) - φ (.inl 2) (.inl 1) (.inr 0) - φ (.inl 2) (.inl 1)
        (.inr 1) - φ (.inl 2) (.inl 1) (.inr 2) - φ (.inr 0) (.inl 0) (.inr 1) - φ (.inr 0)
        (.inl 0) (.inr 2) - φ (.inr 0) (.inl 1) (.inr 1) - φ (.inr 0) (.inl 1) (.inr 2) - φ
        (.inr 0) (.inl 2) (.inr 1) - φ (.inr 0) (.inl 2) (.inr 2) - φ (.inr 1) (.inl 0) (.inr
        0) - φ (.inr 1) (.inl 0) (.inr 2) - φ (.inr 1) (.inl 1) (.inr 0) - φ (.inr 1) (.inl
        1) (.inr 2) - φ (.inr 1) (.inl 2) (.inr 0) - φ (.inr 1) (.inl 2) (.inr 2) - φ (.inr
        2) (.inl 0) (.inr 0) - φ (.inr 2) (.inl 0) (.inr 1) - φ (.inr 2) (.inl 1) (.inr 0) -
        φ (.inr 2) (.inl 1) (.inr 1) - φ (.inr 2) (.inl 2) (.inr 0) - φ (.inr 2) (.inl 2)
        (.inr 1)) * e2
  exact absurd h1 (by decide)

/-- **Planar graphs have no `K₅` minor and no `K₃,₃` minor.** -/
theorem Planar.minorFree (hG : Planar G) : MinorFree G := ⟨hG.not_isMinor_K5, hG.not_isMinor_K33⟩

end LeastPlanarUniversal
