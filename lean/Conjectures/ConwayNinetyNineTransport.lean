import Conjectures.ConwayNinetyNineTransport.Ordered
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Basic.Real.Basic

/-!
# Edge transport in Conway's 99-graph problem

Let `G` be any strongly regular graph with parameters `(99, 14, 1, 2)`; the existence of such a
graph is an open problem. The main results are

* `edge_transport`: all 693 edges communicate under passage to the opposite side of a four-cycle;
* `dart_transport`: all 1386 ordered edges communicate under parallel transport across
  four-cycles;
* `commuting_iff_mem_span`: a real matrix supported on the edges and the diagonal commutes with
  the adjacency matrix exactly when it lies in the span of the identity and the adjacency matrix.
-/

namespace ConwayNinetyNineTransport

open Finset Matrix

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

theorem mul_AA_real (h : G.IsSRGWith 99 14 1 2) (P : Matrix V V ℝ) (x y : V) :
    (P * (adj ℝ G * adj ℝ G)) x y =
      12 * P x y + 2 * ∑ t, P x t - (P * adj ℝ G) x y := by
  rw [adj_sq h, mul_sub, mul_add, mul_smul_comm, mul_smul_comm, mul_one]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  congr 2
  simp [Matrix.mul_apply, allOne]

omit [Fintype V] [DecidableEq V] in
theorem adj_pos {x y : V} (e : G.Adj x y) : adj ℝ G x y = 1 := by simp [adj, ind_pos e]
omit [Fintype V] [DecidableEq V] in
theorem adj_neg {x y : V} (e : ¬ G.Adj x y) : adj ℝ G x y = 0 := by simp [adj, ind_neg e]

/-- Weight of a dart `(w, z)` in the average of the darts parallel to `(x, y)`. -/
noncomputable def wt (G : SimpleGraph V) [DecidableRel G.Adj] (x y w z : V) : ℝ :=
  adj ℝ G x w * adj ℝ G z y * (if w = y then 0 else 1) * (if z = x then 0 else 1)

omit [Fintype V] in
theorem wt_nonneg (x y w z : V) : 0 ≤ wt G x y w z := by
  unfold wt
  by_cases e1 : G.Adj x w <;> by_cases e2 : G.Adj z y <;>
    simp only [adj_pos, adj_neg, e1, e2, not_false_eq_true] <;> split_ifs <;> norm_num

/-- Sum over the darts parallel to `(x, y)`. -/
theorem wt_sum {x y : V} (hxy : G.Adj x y) (F : Matrix V V ℝ) :
    ∑ w, ∑ z, wt G x y w z * F w z =
      (adj ℝ G * F * adj ℝ G) x y - (F * adj ℝ G) y y - (adj ℝ G * F) x x + F y x := by
  have e : ∀ w z, wt G x y w z * F w z = adj ℝ G x w * F w z * adj ℝ G z y -
      (if w = y then F y z * adj ℝ G z y else 0) - (if z = x then adj ℝ G x w * F w x else 0) +
      (if w = y then (if z = x then F y x else 0) else 0) := by
    intro w z
    unfold wt
    by_cases e1 : w = y <;> by_cases e2 : z = x
    · subst e1 e2; simp [adj_pos hxy]
    · subst e1; simp [e2, adj_pos hxy]
    · subst e2; simp [e1, adj_pos hxy]
    · simp [e1, e2]; ring
  simp_rw [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 : (adj ℝ G * F * adj ℝ G) x y = ∑ w, ∑ z, adj ℝ G x w * F w z * adj ℝ G z y := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
  have h2 : ∑ w, ∑ z, (if w = y then F y z * adj ℝ G z y else 0) = (F * adj ℝ G) y y := by
    rw [Finset.sum_comm]; simp [Matrix.mul_apply]
  have h3 : ∑ w, ∑ z, (if z = x then adj ℝ G x w * F w x else 0) = (adj ℝ G * F) x x := by
    simp [Matrix.mul_apply]
  have h4 : ∑ w, ∑ z, (if w = y then (if z = x then F y x else 0) else 0) = F y x := by
    simp
  rw [h1, h2, h3, h4]

omit [DecidableEq V] in
theorem adj_row (h : G.IsSRGWith 99 14 1 2) (x : V) : ∑ t, adj ℝ G x t = 14 := by
  have := deg_G h x
  simp only [adj]
  rw [← Int.cast_sum, ← deg, this]; norm_num

/-- There are twelve parallel darts. -/
theorem wt_adj (h : G.IsSRGWith 99 14 1 2) {x y : V} (hxy : G.Adj x y) :
    ∑ w, ∑ z, wt G x y w z * adj ℝ G w z = 12 := by
  have hd : ∀ x, (adj ℝ G * adj ℝ G) x x = 14 := by
    intro x
    rw [adj_sq h]
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, allOne, adj_neg (G.irrefl (v := x))]
    norm_num
  rw [wt_sum hxy, Matrix.mul_assoc, mul_AA_real h, adj_row h, hd, hd, adj_sq h]
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.one_apply_ne hxy.ne, allOne, adj_pos hxy, adj_pos hxy.symm]
  norm_num

/-- A skew-symmetric matrix supported on edges and commuting with adjacency vanishes. -/
theorem skew_eq_zero (h : G.IsSRGWith 99 14 1 2) {X : Matrix V V ℝ} (hX : Loc G X)
    (hs : ∀ x y, X x y = - X y x) (hc : X * adj ℝ G = adj ℝ G * X) : X = 0 := by
  have hd : ∀ x, X x x = 0 := fun x => by have := hs x x; linarith
  -- cyclic on triangles
  have hcyc : ∀ {x y z}, G.Adj x y → G.Adj x z → G.Adj y z → X x z = X z y := by
    intro x y z hxy hxz hyz
    have hz : ∀ t, (G.Adj x t ∧ G.Adj y t) ↔ t = z := fun t =>
      ⟨fun ht => third_unique h hxy ht.1 ht.2 hxz hyz, by rintro rfl; exact ⟨hxz, hyz⟩⟩
    have e := congrFun (congrFun hc x) y
    rw [mul_edge hX adj_loc hxy hz, mul_edge adj_loc hX hxy hz] at e
    simpa [hd, adj_neg (G.irrefl (v := x)), adj_neg (G.irrefl (v := y)), adj_pos hxz,
      adj_pos hyz.symm] using e
  have hmate : ∀ {x y z}, G.Adj x y → G.Adj x z → G.Adj y z → X x z = - X x y := by
    intro x y z hxy hxz hyz
    rw [hcyc hxy hxz hyz, hcyc hxz hxy hyz.symm, hs z y]
  have hXA : ∀ {x y}, G.Adj x y → (X * adj ℝ G) x y = - X x y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := third_exists h hxy
    have z0 := (hz z).2 rfl
    rw [mul_edge hX adj_loc hxy hz, ← hmate hxy z0.1 z0.2]
    simp [hd, adj_neg (G.irrefl (v := y)), adj_pos z0.2.symm]
  have hrow : ∀ x, ∑ t, X x t = 0 := by
    intro x
    have e : ∑ t, X x t = ∑ t ∈ univ.filter (G.Adj x), X x t := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun t _ => ?_
      split_ifs with e
      · rfl
      · by_cases e' : x = t
        · rw [← e', hd]
        · exact hX x t e' e
    have e2 : ∑ t ∈ univ.filter (G.Adj x), X x t = ∑ t ∈ univ.filter (G.Adj x), - X x t := by
      refine Finset.sum_bij' (fun y _ => mate G x y) (fun y _ => mate G x y) ?_ ?_ ?_ ?_ ?_
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact (mate_spec h hy).1
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢; exact (mate_spec h hy).1
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; exact mate_mate h hy
      · intro y hy; simp only [mem_filter, mem_univ, true_and] at hy; exact mate_mate h hy
      · intro y hy
        simp only [mem_filter, mem_univ, true_and] at hy
        have := hmate hy (mate_spec h hy).1 (mate_spec h hy).2
        linarith
    rw [Finset.sum_neg_distrib] at e2
    linarith
  have hXd : ∀ x, (X * adj ℝ G) x x = 0 := by
    intro x
    rw [Matrix.mul_apply, ← hrow x]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases e : G.Adj x t
    · rw [adj_pos e.symm, mul_one]
    · by_cases e' : x = t
      · rw [← e', hd, zero_mul]
      · rw [hX x t e' e, zero_mul]
  -- the average of the parallel darts
  have hav : ∀ {x y}, G.Adj x y → ∑ w, ∑ z, wt G x y w z * X w z = 12 * X x y := by
    intro x y hxy
    rw [wt_sum hxy, ← hc, Matrix.mul_assoc, mul_AA_real h, hrow, hXA hxy, hXd, hXd, hs y x]
    ring
  obtain ⟨a⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, card_V h]; norm_num
  obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
    have : 0 < G.degree a := by rw [h.regular a]; norm_num
    exact (G.degree_pos_iff_exists_adj a).1 this
  obtain ⟨d, -, hdmax⟩ := Finset.exists_max_image (univ : Finset G.Dart)
    (fun d => X d.fst d.snd) ⟨⟨(a, b), hab⟩, Finset.mem_univ _⟩
  set m := X d.fst d.snd with hm
  have hmax : ∀ {x y}, G.Adj x y → X x y ≤ m := fun {x y} e =>
    hdmax ⟨(x, y), e⟩ (Finset.mem_univ _)
  have hall : ∀ {x y}, G.Adj x y → X x y = m := by
    refine fun {x y} hxy => dart_closed h (P := fun x y => X x y = m) ?_ d.adj rfl hxy
    intro x y z w s hP
    have hsum : ∑ w, ∑ z, wt G x y w z * (m * adj ℝ G w z - X w z) = 0 := by
      have e : ∀ w z, wt G x y w z * (m * adj ℝ G w z - X w z) =
          m * (wt G x y w z * adj ℝ G w z) - wt G x y w z * X w z := fun w z => by ring
      simp_rw [e, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [wt_adj h s.xy, hav s.xy, hP]; ring
    have hnn : ∀ w z, 0 ≤ wt G x y w z * (m * adj ℝ G w z - X w z) := by
      intro w z
      refine mul_nonneg (wt_nonneg _ _ _ _) ?_
      by_cases e : G.Adj w z
      · rw [adj_pos e]; linarith [hmax e]
      · rw [adj_neg e]
        by_cases e' : w = z
        · rw [← e', hd]; simp
        · rw [hX w z e' e]; simp
    rw [Finset.sum_eq_zero_iff_of_nonneg fun w _ => Finset.sum_nonneg fun z _ => hnn w z] at hsum
    have h1 := hsum w (Finset.mem_univ w)
    rw [Finset.sum_eq_zero_iff_of_nonneg fun z _ => hnn w z] at h1
    have h2 := h1 z (Finset.mem_univ z)
    simp only [wt, adj_pos s.wx.symm, adj_pos s.yz.symm, adj_pos s.zw.symm, s.yw.symm, s.xz.symm,
      ite_false, mul_one, one_mul] at h2
    linarith
  have hm0 : m = 0 := by
    have e1 := hall hab
    have e2 := hall hab.symm
    have := hs a b
    linarith
  ext x y
  by_cases e : x = y
  · rw [e, hd]; rfl
  · by_cases e' : G.Adj x y
    · rw [hall e', hm0]; rfl
    · rw [hX x y e e']; rfl

/-- A symmetric matrix supported on edges and the diagonal and commuting with adjacency is a
combination of the identity and adjacency. -/
theorem symm_eq (h : G.IsSRGWith 99 14 1 2) {S : Matrix V V ℝ} (hS : Loc G S)
    (hs : ∀ x y, S x y = S y x) (hc : S * adj ℝ G = adj ℝ G * S) :
    ∃ a b : ℝ, S = a • (1 : Matrix V V ℝ) + b • adj ℝ G := by
  have hdiag : ∀ {x y z w}, IsSquare G x y z w → S x y + S x w = S y z + S w z := by
    intro x y z w s
    have hh : ∀ t, (G.Adj x t ∧ G.Adj z t) ↔ t = y ∨ t = w := by
      obtain ⟨w', s', hw'⟩ := other_exists h s.xz (s.not_adj h) s.xy s.yz.symm
      rcases (hw' w).1 ⟨s.wx.symm, s.zw⟩ with e | e
      · exact absurd e.symm s.yw
      · rw [e]; exact hw'
    have e := congrFun (congrFun hc x) z
    rw [mul_nonedge hS adj_loc s.xz (s.not_adj h) s.yw hh,
      mul_nonedge adj_loc hS s.xz (s.not_adj h) s.yw hh, adj_pos s.yz, adj_pos s.zw.symm,
      adj_pos s.xy, adj_pos s.wx.symm] at e
    linarith
  obtain ⟨a⟩ : Nonempty V := by rw [← Fintype.card_pos_iff, card_V h]; norm_num
  obtain ⟨b, hab⟩ : ∃ b, G.Adj a b := by
    have : 0 < G.degree a := by rw [h.regular a]; norm_num
    exact (G.degree_pos_iff_exists_adj a).1 this
  have hall : ∀ {x y}, G.Adj x y → S x y = S a b := by
    refine fun {x y} hxy => dart_closed h (P := fun x y => S x y = S a b) ?_ hab rfl hxy
    intro x y z w s hP
    have e1 := hdiag s
    have e2 := hdiag s.rot
    rw [← hP]
    linarith [hs x y, hs y z, hs z w, hs w x]
  have hadj : ∀ {x y}, G.Adj x y → S x x = S y y := by
    intro x y hxy
    obtain ⟨z, hz⟩ := third_exists h hxy
    have z0 := (hz z).2 rfl
    have e := congrFun (congrFun hc x) y
    rw [mul_edge hS adj_loc hxy hz, mul_edge adj_loc hS hxy hz, adj_pos hxy, adj_pos z0.1,
      adj_pos z0.2.symm, adj_neg (G.irrefl (v := x)), adj_neg (G.irrefl (v := y)), hall z0.1,
      hall z0.2.symm] at e
    linarith
  have hdd : ∀ x, S x x = S a a := by
    intro x
    by_cases e : x = a
    · rw [e]
    by_cases e' : G.Adj x a
    · exact hadj e'
    obtain ⟨z, w, -, hz⟩ := pair_exists h e e'
    have z0 := (hz z).2 (Or.inl rfl)
    exact (hadj z0.1).trans (hadj z0.2.symm)
  refine ⟨S a a, S a b, ?_⟩
  ext x y
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply]
  by_cases e : x = y
  · subst e; rw [hdd x, adj_neg (G.irrefl (v := x))]; simp
  · by_cases e' : G.Adj x y
    · rw [hall e', adj_pos e', Matrix.one_apply_ne e]; simp
    · rw [hS x y e e', adj_neg e', Matrix.one_apply_ne e]; simp

/-! ### Main theorems -/

/-- **Unordered edge transport.** A strongly regular graph with parameters `(99, 14, 1, 2)` has
693 edges, and they form a single class when each edge is joined to the opposite edge of every
four-cycle through it. -/
theorem edge_transport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    G.edgeFinset.card = 693 ∧ (edgeTransport G).Connected :=
  ⟨card_edges h, edgeTransport_connected h⟩

/-- **Ordered edge transport.** A strongly regular graph with parameters `(99, 14, 1, 2)` has
1386 ordered edges, and they form a single class under `(x, y) ↔ (w, z)` across four-cycles
`x y z w`. In particular each edge is joined to its reversal. -/
theorem dart_transport {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) :
    Fintype.card G.Dart = 1386 ∧ (dartTransport G).Connected :=
  ⟨card_darts h, dartTransport_connected h⟩

/-- **Sparse commuting matrices.** For a strongly regular graph with parameters
`(99, 14, 1, 2)`, a real matrix is supported on the edges and the diagonal and commutes with the
adjacency matrix exactly when it is a linear combination of the identity and the adjacency
matrix. No symmetry of the matrix is assumed. -/
theorem commuting_iff_mem_span {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.IsSRGWith 99 14 1 2) (M : Matrix V V ℝ) :
    ((∀ x y, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧ M * G.adjMatrix ℝ = G.adjMatrix ℝ * M) ↔
      M ∈ Submodule.span ℝ {(1 : Matrix V V ℝ), G.adjMatrix ℝ} := by
  rw [← adj_eq_adjMatrix, Submodule.mem_span_pair]
  constructor
  · rintro ⟨hM, hc⟩
    have hct : Mᵀ * adj ℝ G = adj ℝ G * Mᵀ := by
      have := congrArg Matrix.transpose hc
      rw [Matrix.transpose_mul, Matrix.transpose_mul, adj_transpose] at this
      exact this.symm
    have hMt : Loc G Mᵀ := fun x y e e' => hM y x e.symm fun q => e' q.symm
    have hX : M - Mᵀ = 0 := by
      apply skew_eq_zero h
      · intro x y e e'
        rw [Matrix.sub_apply, hM x y e e', hMt x y e e', sub_zero]
      · intro x y; simp
      · rw [sub_mul, mul_sub, hc, hct]
    have hsym : ∀ x y, M x y = M y x := fun x y => by
      have := congrFun (congrFun hX x) y
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.zero_apply] at this
      linarith
    obtain ⟨a, b, e⟩ := symm_eq h hM hsym hc
    exact ⟨a, b, e.symm⟩
  · rintro ⟨a, b, rfl⟩
    refine ⟨fun x y e e' => ?_, ?_⟩
    · rw [Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, adj_neg e',
        Matrix.one_apply_ne e]
      simp
    · rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm,
        one_mul, mul_one]

end ConwayNinetyNineTransport
