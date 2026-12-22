import Conjectures.WeetmanLocalFinite.Diameter

/-!
# The curvature of a locally strongly regular graph

`LocalSRG G v k l m` says, inside `G`, that every link is strongly regular with parameters
`(v, k, l, m)`. For such a graph there are two lower bounds for the form `curv` at `x`, in terms of
a function on the link of `x`:

* `LocalSRG.curv_ge` uses its square sum, its adjacency form and the sum `tripleForm`, and has a
  free real parameter `σ`;
* `LocalSRG.curv_ge_interlace` uses its square sum, its adjacency form and a lower bound `-q` for
  the adjacency forms of the sets of link vertices.

The computation follows Section 6.1 of K. Chen, *Diameter Bounds and Finiteness of Graphs from Local
Intersection Data* (arXiv:2610.36620v2), Lemmas 6.2, 6.3, 6.5 and 6.6, written with finite sums in
place of matrices. The parameter `σ` replaces the matrix inverse in Lemma 6.6.
-/

open Finset

noncomputable section

namespace WeetmanLocalFinite

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [G.LocallyFinite]

/-- All links are strongly regular with parameters `(v, k, l, m)`, in terms of `G`. -/
structure LocalSRG (G : SimpleGraph V) [G.LocallyFinite] (v k l m : ℕ) : Prop where
  deg : ∀ x, #(G.neighborFinset x) = v
  edge : ∀ x y, G.Adj x y → #(G.neighborFinset x ∩ G.neighborFinset y) = k
  tri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
    #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) = l
  non : ∀ x y z, G.Adj x y → G.Adj x z → y ≠ z → ¬ G.Adj y z →
    #(G.neighborFinset x ∩ G.neighborFinset y ∩ G.neighborFinset z) = m

/-! ### Sums over a link -/

/-- The adjacency form of the subgraph induced on `P`. -/
def linkForm (G : SimpleGraph V) [G.LocallyFinite] (P : Finset V) (u : V → ℝ) : ℝ :=
  ∑ y ∈ P, ∑ z ∈ P ∩ G.neighborFinset y, u y * u z

/-- The sum over adjacent pairs `w, z` of `P` of the squared sum of `u` over their common
neighbours in `P`. -/
def tripleForm (G : SimpleGraph V) [G.LocallyFinite] (P : Finset V) (u : V → ℝ) : ℝ :=
  ∑ w ∈ P, ∑ z ∈ P ∩ G.neighborFinset w,
    (∑ j ∈ P ∩ G.neighborFinset w ∩ G.neighborFinset z, u j) ^ 2

theorem sum_inter_swap (P : Finset V) (F : V → V → ℝ) :
    ∑ y ∈ P, ∑ z ∈ P ∩ G.neighborFinset y, F y z = ∑ y ∈ P, ∑ z ∈ P ∩ G.neighborFinset y, F z y :=
  sum_comm' fun x y => by
    simp only [mem_inter, SimpleGraph.mem_neighborFinset]
    exact ⟨fun h => ⟨⟨h.1, h.2.2.symm⟩, h.2.1⟩, fun h => ⟨h.1.1, h.2, h.1.2.symm⟩⟩

/-- `|A h|² = (k - m) |h|² + (l - m) ⟨A h, h⟩ + m (∑ h)²` for the adjacency operator `A` of the link
at `w`. -/
theorem LocalSRG.sum_sq {v k l m : ℕ} (h : LocalSRG G v k l m) (w : V) (g : V → ℝ) :
    ∑ z ∈ G.neighborFinset w, (∑ j ∈ G.neighborFinset w ∩ G.neighborFinset z, g j) ^ 2
      = (k - m) * ∑ j ∈ G.neighborFinset w, g j ^ 2 + (l - m) * linkForm G (G.neighborFinset w) g
        + m * (∑ j ∈ G.neighborFinset w, g j) ^ 2 := by
  classical
  set N := G.neighborFinset w with hN
  have e1 : ∀ z, ∑ j ∈ N ∩ G.neighborFinset z, g j = ∑ j ∈ N, if G.Adj z j then g j else 0 := by
    intro z; rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
    ext j; simp
  have e2 : ∀ j ∈ N, ∀ j' ∈ N, ∑ z ∈ N, (if G.Adj z j then g j else 0) *
      (if G.Adj z j' then g j' else 0)
      = (k - m) * (if j = j' then g j * g j' else 0)
        + (l - m) * (if G.Adj j j' then g j * g j' else 0)
        + m * (g j * g j') := by
    intro j hj j' hj'
    rw [hN, SimpleGraph.mem_neighborFinset] at hj hj'
    have e3 : ∑ z ∈ N, (if G.Adj z j then g j else 0) * (if G.Adj z j' then g j' else 0)
        = #(N ∩ G.neighborFinset j ∩ G.neighborFinset j') * (g j * g j') := by
      rw [← nsmul_eq_mul, ← sum_const]
      have : N ∩ G.neighborFinset j ∩ G.neighborFinset j' = {z ∈ N | G.Adj z j ∧ G.Adj z j'} := by
        ext z; simp [G.adj_comm]
      rw [this, sum_filter]
      refine sum_congr rfl fun z _ => ?_
      by_cases a : G.Adj z j <;> by_cases b : G.Adj z j' <;> simp [a, b]
    rw [e3]
    by_cases hjj : j = j'
    · subst hjj
      rw [inter_assoc, inter_self, h.edge w j hj]
      simp only [SimpleGraph.irrefl, ite_true, ite_false]; ring
    by_cases ha : G.Adj j j'
    · rw [h.tri w j j' hj hj' ha]; simp only [hjj, ha, ite_true, ite_false]; ring
    · rw [h.non w j j' hj hj' hjj ha]; simp only [hjj, ha, ite_false]; ring
  calc ∑ z ∈ N, (∑ j ∈ N ∩ G.neighborFinset z, g j) ^ 2
      = ∑ j ∈ N, ∑ j' ∈ N, ∑ z ∈ N, (if G.Adj z j then g j else 0) *
          (if G.Adj z j' then g j' else 0) := by
        simp_rw [e1, sq, sum_mul_sum]
        rw [sum_comm]; exact sum_congr rfl fun j _ => sum_comm
    _ = ∑ j ∈ N, ∑ j' ∈ N, ((k - m) * (if j = j' then g j * g j' else 0)
          + (l - m) * (if G.Adj j j' then g j * g j' else 0) + m * (g j * g j')) :=
        sum_congr rfl fun j hj => sum_congr rfl fun j' hj' => e2 j hj j' hj'
    _ = _ := by
        simp_rw [sum_add_distrib, ← mul_sum]
        congr 1
        · congr 2
          · refine sum_congr rfl fun j hj => ?_
            rw [sum_ite_eq, ite_eq_left hj, sq]
          · refine sum_congr rfl fun j _ => ?_
            rw [← sum_filter]; refine sum_congr ?_ fun _ _ => rfl
            ext j'; simp
        · rw [sq, sum_mul_sum]; simp_rw [mul_sum]

/-! ### One vertex at distance two -/

/-- On a nonempty set `C` that induces a regular graph of degree `m`, the squared sum of `u` over
`C`, divided by the size, is at most `|u|² - 2 σ ⟨ℓ, u⟩ + σ² |ℓ|²`, with `ℓ = m u - A u`. -/
theorem sq_sum_div_le {C : Finset V} (hC : C.Nonempty) {m : ℕ}
    (hm : ∀ y ∈ C, #(C ∩ G.neighborFinset y) = m) (u : V → ℝ) (σ : ℝ) :
    (∑ y ∈ C, u y) ^ 2 / #C ≤ ∑ y ∈ C, u y ^ 2
      - 2 * σ * ∑ y ∈ C, u y * (m * u y - ∑ j ∈ C ∩ G.neighborFinset y, u j)
      + σ ^ 2 * ∑ y ∈ C, (m * u y - ∑ j ∈ C ∩ G.neighborFinset y, u j) ^ 2 := by
  have hc : (0 : ℝ) < #C := by exact_mod_cast card_pos.2 hC
  set ℓ : V → ℝ := fun y => m * u y - ∑ j ∈ C ∩ G.neighborFinset y, u j
  have h1 : ∑ y ∈ C, ℓ y = 0 := by
    simp only [ℓ]
    rw [sum_sub_distrib, ← mul_sum, sum_inter_swap C fun _ j => u j, sub_eq_zero, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_const, hm y hy, nsmul_eq_mul]
  set μ := (∑ y ∈ C, u y) / #C with hμ
  have h2 : 0 ≤ ∑ y ∈ C, (u y - μ - σ * ℓ y) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h3 : ∑ y ∈ C, (u y - μ - σ * ℓ y) ^ 2
      = ∑ y ∈ C, u y ^ 2 - 2 * μ * ∑ y ∈ C, u y + #C * μ ^ 2 - 2 * σ * ∑ y ∈ C, u y * ℓ y
        + 2 * σ * μ * ∑ y ∈ C, ℓ y + σ ^ 2 * ∑ y ∈ C, ℓ y ^ 2 := by
    have e : (#C : ℝ) * μ ^ 2 = ∑ _y ∈ C, μ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    rw [e, mul_sum, mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  have h4 : (∑ y ∈ C, u y) ^ 2 / #C = 2 * μ * ∑ y ∈ C, u y - #C * μ ^ 2 := by
    rw [hμ]; field_simp; ring
  rw [h3, h1] at h2
  rw [h4]
  linarith

/-! ### The local inequality -/

/-- The neighbours of `y` at distance two from `x`. -/
def far (G : SimpleGraph V) [G.LocallyFinite] (x y : V) : Finset V :=
  (G.neighborFinset y \ G.neighborFinset x).erase x

theorem mem_far {x y z : V} : z ∈ far G x y ↔ z ≠ x ∧ G.Adj y z ∧ ¬ G.Adj x z := by
  simp [far]

/-- A sum over the neighbours of `y ∼ x`, split by distance from `x`. -/
theorem sum_split {x y : V} (hxy : G.Adj x y) (F : V → ℝ) :
    ∑ z ∈ G.neighborFinset y, F z
      = F x + ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset y, F z + ∑ z ∈ far G x y, F z := by
  have h1 : x ∈ G.neighborFinset y \ G.neighborFinset x := by simp [hxy.symm]
  rw [far, add_right_comm, add_sum_erase _ F h1, inter_comm, add_comm, sum_inter_add_sum_sdiff]

/-- Extension by zero from `P` to a larger set does not change the adjacency form. -/
theorem linkForm_extend {P Q : Finset V} (hPQ : P ⊆ Q) (u : V → ℝ) :
    linkForm G Q (fun j => if j ∈ P then u j else 0) = linkForm G P u := by
  simp only [linkForm]
  rw [← sum_subset hPQ fun j _ hj => by simp [hj]]
  refine sum_congr rfl fun y hy => ?_
  rw [← sum_subset (inter_subset_inter_right hPQ) fun j hj hj' => ?_]
  · exact sum_congr rfl fun j hj => by simp [hy, (mem_inter.1 hj).1]
  · have : j ∉ P := fun hP => hj' (mem_inter.2 ⟨hP, (mem_inter.1 hj).2⟩)
    simp [this]

/-- The square sum of the local sums over the far vertices, for one middle vertex `w`. -/
theorem LocalSRG.far_sum_sq {v k l m : ℕ} (h : LocalSRG G v k l m) {x w : V} (hxw : G.Adj x w)
    (u : V → ℝ) :
    ∑ z ∈ far G x w, (∑ j ∈ G.neighborFinset x ∩ G.neighborFinset w ∩ G.neighborFinset z, u j) ^ 2
      = (k - m) * ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset w, u j ^ 2
        + (l - m) * linkForm G (G.neighborFinset x ∩ G.neighborFinset w) u
        + (m - 1) * (∑ j ∈ G.neighborFinset x ∩ G.neighborFinset w, u j) ^ 2
        - ∑ z ∈ G.neighborFinset x ∩ G.neighborFinset w,
          (∑ j ∈ G.neighborFinset x ∩ G.neighborFinset w ∩ G.neighborFinset z, u j) ^ 2 := by
  classical
  set P := G.neighborFinset x ∩ G.neighborFinset w with hP
  set g : V → ℝ := fun j => if j ∈ P then u j else 0 with hg
  have hPw : P ⊆ G.neighborFinset w := inter_subset_right
  have e1 : ∀ Q : Finset V, ∑ j ∈ G.neighborFinset w ∩ Q, g j = ∑ j ∈ P ∩ Q, u j := by
    intro Q
    simp only [hg]
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [mem_filter, mem_inter]
    exact ⟨fun a => ⟨a.2, a.1.2⟩, fun a => ⟨⟨hPw a.1, a.2⟩, a.1⟩⟩
  have e2 : ∑ j ∈ G.neighborFinset w, g j ^ 2 = ∑ j ∈ P, u j ^ 2 := by
    rw [← sum_subset hPw fun j _ hj => by simp [hg, hj]]
    exact sum_congr rfl fun j hj => by simp [hg, hj]
  have e3 : linkForm G (G.neighborFinset w) g = linkForm G P u := linkForm_extend hPw u
  have e4 : ∑ j ∈ G.neighborFinset w, g j = ∑ j ∈ P, u j := by
    have := e1 (G.neighborFinset w)
    rwa [inter_self, inter_eq_left.2 hPw] at this
  have h1 := h.sum_sq w g
  rw [e2, e3, e4, sum_split hxw] at h1
  simp_rw [e1] at h1
  have e5 : P ∩ G.neighborFinset x = P := inter_eq_left.2 inter_subset_left
  rw [e5] at h1
  linarith

/-- The far vertices: those at distance two from `x`. -/
def farSet (G : SimpleGraph V) [G.LocallyFinite] (x : V) : Finset V :=
  (G.neighborFinset x).biUnion (far G x)

/-- Reordering of a sum over edges between the link and the far vertices. -/
theorem far_sum_comm (x : V) (F : V → V → ℝ) :
    ∑ z ∈ farSet G x, ∑ y ∈ G.neighborFinset x ∩ G.neighborFinset z,
      F y z = ∑ y ∈ G.neighborFinset x, ∑ z ∈ far G x y, F y z :=
  sum_comm' fun z y => by
    simp only [farSet, mem_biUnion, mem_inter, SimpleGraph.mem_neighborFinset, mem_far]
    constructor
    · rintro ⟨⟨a, _, h1, _, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h4.symm, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩
      exact ⟨⟨y, h4, h1, h2, h3⟩, h4, h2.symm⟩

variable {v k l m : ℕ}

theorem LocalSRG.card_far (h : LocalSRG G v k l m) {x y : V} (hxy : G.Adj x y) :
    (#(far G x y) : ℝ) = v - 1 - k := by
  have h1 := sum_split hxy fun _ => 1
  simp only [sum_const, nsmul_eq_mul, mul_one, h.deg, h.edge x y hxy] at h1
  linarith

/-- A sum over the far vertices and the common neighbours, for a function of the common
neighbour. -/
theorem LocalSRG.far_sum_fst (h : LocalSRG G v k l m) (x : V) (w : V → ℝ) :
    ∑ z ∈ farSet G x, ∑ y ∈ G.neighborFinset x ∩ G.neighborFinset z, w y
      = (v - 1 - k) * ∑ y ∈ G.neighborFinset x, w y := by
  rw [far_sum_comm x fun y _ => w y, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [sum_const, nsmul_eq_mul, h.card_far (by simpa using hy)]

/-- An edge of the link of `x` has `k - 1 - l` common neighbours at distance two from `x`. -/
theorem LocalSRG.card_far_inter (h : LocalSRG G v k l m) {x y j : V} (hxy : G.Adj x y)
    (hxj : G.Adj x j) (hyj : G.Adj y j) :
    (#(far G x y ∩ G.neighborFinset j) : ℝ) = k - 1 - l := by
  have h1 := sum_split hxy fun z => if z ∈ G.neighborFinset j then (1 : ℝ) else 0
  simp only [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one,
    h.tri x y j hxy hxj hyj, h.edge y j hyj, SimpleGraph.mem_neighborFinset, hxj.symm,
    ite_true] at h1
  linarith

/-- The common neighbours of `x` and a far vertex `z` induce a regular graph of degree `m`. -/
theorem LocalSRG.regular_common (h : LocalSRG G v k l m) {x y z : V} (hy : G.Adj x y)
    (hyz : G.Adj y z) (hxz : ¬ G.Adj x z) (hne : z ≠ x) :
    #(G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y) = m := by
  rw [← h.non y x z hy.symm hyz hne.symm hxz]
  congr 1; ext w; simp only [mem_inter]; tauto

/-- The sum of the adjacency forms over the far vertices, as a sum over edges to far vertices. -/
theorem LocalSRG.far_form (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ far G x y,
        ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y, u y * u j
      = (k - 1 - l) * linkForm G (G.neighborFinset x) u := by
  classical
  rw [linkForm, mul_sum]
  refine sum_congr rfl fun y hy => ?_
  rw [SimpleGraph.mem_neighborFinset] at hy
  rw [mul_sum]
  have h1 : ∑ z ∈ far G x y, ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y,
      u y * u j = ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset y,
        ∑ _z ∈ far G x y ∩ G.neighborFinset j, u y * u j :=
    sum_comm' fun z j => by
      simp only [mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm z j]; tauto
  rw [h1]
  refine sum_congr rfl fun j hj => ?_
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hj
  rw [sum_const, nsmul_eq_mul, h.card_far_inter hy hj.1 hj.2]

/-- The second moment `∑ |A_z u|²` over the far vertices `z`. -/
theorem LocalSRG.far_square (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) :
    ∑ y ∈ G.neighborFinset x, ∑ z ∈ far G x y,
        (∑ j ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) ^ 2
      = k * (k - m) * ∑ y ∈ G.neighborFinset x, u y ^ 2
        + (l - m) * l * linkForm G (G.neighborFinset x) u
        + (m - 1) * ((k - m) * ∑ y ∈ G.neighborFinset x, u y ^ 2
          + (l - m) * linkForm G (G.neighborFinset x) u + m * (∑ y ∈ G.neighborFinset x, u y) ^ 2)
        - tripleForm G (G.neighborFinset x) u := by
  classical
  set X := G.neighborFinset x with hX
  have h0 : ∀ y ∈ X, ∑ z ∈ far G x y, (∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) ^ 2
      = (k - m) * ∑ j ∈ X ∩ G.neighborFinset y, u j ^ 2
        + (l - m) * linkForm G (X ∩ G.neighborFinset y) u
        + (m - 1) * (∑ j ∈ X ∩ G.neighborFinset y, u j) ^ 2
        - ∑ z ∈ X ∩ G.neighborFinset y,
          (∑ j ∈ X ∩ G.neighborFinset y ∩ G.neighborFinset z, u j) ^ 2 := by
    intro y hy
    rw [← h.far_sum_sq (by simpa [hX] using hy) u]
    exact sum_congr rfl fun z _ => by rw [inter_right_comm]
  rw [sum_congr rfl h0, sum_sub_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, h.sum_sq x u]
  have h1 : ∑ y ∈ X, ∑ j ∈ X ∩ G.neighborFinset y, u j ^ 2 = k * ∑ y ∈ X, u y ^ 2 := by
    rw [sum_inter_swap X fun _ j => u j ^ 2, mul_sum]
    refine sum_congr rfl fun y hy => ?_
    rw [sum_const, nsmul_eq_mul, h.edge x y (by simpa [hX] using hy)]
  have h2 : ∑ y ∈ X, linkForm G (X ∩ G.neighborFinset y) u = l * linkForm G X u := by
    simp only [linkForm]
    have e1 : ∑ y ∈ X, ∑ i ∈ X ∩ G.neighborFinset y,
        ∑ j ∈ X ∩ G.neighborFinset y ∩ G.neighborFinset i, u i * u j
        = ∑ i ∈ X, ∑ y ∈ X ∩ G.neighborFinset i,
          ∑ j ∈ X ∩ G.neighborFinset y ∩ G.neighborFinset i, u i * u j :=
      sum_comm' fun a b => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm a b]; tauto
    rw [e1, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have e2 : ∑ y ∈ X ∩ G.neighborFinset i, ∑ j ∈ X ∩ G.neighborFinset y ∩ G.neighborFinset i,
        u i * u j = ∑ j ∈ X ∩ G.neighborFinset i,
          ∑ _y ∈ X ∩ G.neighborFinset i ∩ G.neighborFinset j, u i * u j :=
      sum_comm' fun a b => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm a b]; tauto
    rw [e2, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    simp only [hX, mem_inter, SimpleGraph.mem_neighborFinset] at hi hj
    rw [sum_const, nsmul_eq_mul, h.tri x i j hi hj.1 hj.2]
  rw [h1, h2, tripleForm]
  ring

/-- The square sum over a link with a constant added to a function of sum zero. -/
theorem LocalSRG.sum_sq_add (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) (μ : ℝ)
    (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) :
    ∑ y ∈ G.neighborFinset x, (u y + μ) ^ 2
      = ∑ y ∈ G.neighborFinset x, u y ^ 2 + v * μ ^ 2 := by
  set X := G.neighborFinset x
  have hXv : (#X : ℝ) = v := by rw [h.deg]
  have : ∀ y ∈ X, (u y + μ) ^ 2 = u y ^ 2 + 2 * μ * u y + μ ^ 2 := fun y _ => by ring
  rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, hsum, sum_const,
    nsmul_eq_mul, hXv]; ring

/-- The adjacency form of a link with a constant added to a function of sum zero. -/
theorem LocalSRG.linkForm_add (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) (μ : ℝ)
    (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) :
    linkForm G (G.neighborFinset x) (fun y => u y + μ)
      = linkForm G (G.neighborFinset x) u + v * k * μ ^ 2 := by
  set X := G.neighborFinset x with hX
  have hXv : (#X : ℝ) = v := by rw [h.deg]
  have hadj : ∀ y ∈ X, G.Adj x y := fun y hy => by simpa [hX] using hy
  simp only [linkForm]
  have e1 : ∀ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u y + μ) * (u z + μ)
      = ∑ z ∈ X ∩ G.neighborFinset y, u y * u z + μ * (k * u y)
        + μ * ∑ z ∈ X ∩ G.neighborFinset y, u z + k * μ ^ 2 := by
    intro y hy
    have hk : (#(X ∩ G.neighborFinset y) : ℝ) = k := by rw [h.edge x y (hadj y hy)]
    have : ∀ z ∈ X ∩ G.neighborFinset y, (u y + μ) * (u z + μ)
        = u y * u z + μ * u y + μ * u z + μ ^ 2 := fun z _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, sum_add_distrib, sum_const,
      sum_const, nsmul_eq_mul, nsmul_eq_mul, hk, ← mul_sum, ← mul_sum]; ring
  have e2 : ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, u z = 0 := by
    rw [sum_inter_swap X fun _ z => u z]
    have : ∀ y ∈ X, ∑ _z ∈ X ∩ G.neighborFinset y, u y = k * u y := fun y hy => by
      rw [sum_const, nsmul_eq_mul, h.edge x y (hadj y hy)]
    rw [sum_congr rfl this, ← mul_sum, hsum, mul_zero]
  rw [sum_congr rfl e1, sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum,
    ← mul_sum, hsum, e2, sum_const, nsmul_eq_mul, hXv]
  ring

/-- **Lower bound for the curvature form**, given for each far vertex `z` a bound `φ` for the
squared sum of `u` over the common neighbours of `x` and `z`, divided by their number. Here `u` is
`f - f x` minus its mean `μ` on the link. -/
theorem LocalSRG.curv_ge_aux (h : LocalSRG G v k l m) (f : V → ℝ) (x : V) (μ : ℝ) (u : V → ℝ)
    (hu : ∀ y, f y - f x = u y + μ) (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) (φ : V → ℝ)
    (hφ : ∀ z ∈ farSet G x, (∑ y ∈ G.neighborFinset x ∩ G.neighborFinset z, u y) ^ 2
      / #(G.neighborFinset x ∩ G.neighborFinset z) ≤ φ z) :
    (4 + k) * v * μ ^ 2 + (2 + 3 * k + 2 * (v - 1 - k)) * ∑ y ∈ G.neighborFinset x, u y ^ 2
        - 4 * linkForm G (G.neighborFinset x) u - 4 * ∑ z ∈ farSet G x, φ z
      ≤ curv G f x := by
  classical
  set N := ∑ y ∈ G.neighborFinset x, u y ^ 2
  set a := linkForm G (G.neighborFinset x) u
  set b : ℝ := v - 1 - k with hb
  set X := G.neighborFinset x with hX
  have hXv : (#X : ℝ) = v := by rw [h.deg]
  have hadj : ∀ y ∈ X, G.Adj x y := fun y hy => by simpa [hX] using hy
  have q1 : ∑ y ∈ X, (u y + μ) ^ 2 = N + v * μ ^ 2 := h.sum_sq_add x u μ hsum
  have q2 : ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u y + μ) * (u z + μ)
      = a + v * k * μ ^ 2 := h.linkForm_add x u μ hsum
  -- the curvature form in terms of `D z = f z - f x`
  have c1 : curv G f x = ∑ y ∈ X, ∑ z ∈ G.neighborFinset y,
        ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)
      - v * (N + v * μ ^ 2) + 2 * (v * μ) ^ 2 := by
    have d1 : energy G f x = N + v * μ ^ 2 := by
      rw [← q1]; exact sum_congr rfl fun y _ => by rw [hu]
    have d2 : lap G f x = v * μ := by
      rw [lap, sum_congr rfl fun y _ => hu y, sum_add_distrib, hsum, sum_const, nsmul_eq_mul, hXv]
      ring
    have d3 : ∑ y ∈ X, (f y - f x) * (lap G f y - lap G f x)
        = ∑ y ∈ X, (u y + μ) * lap G f y - (v * μ) ^ 2 := by
      have : ∀ y ∈ X, (f y - f x) * (lap G f y - lap G f x)
          = (u y + μ) * lap G f y - (v * μ) * (u y + μ) := fun y _ => by rw [d2, hu]; ring
      rw [sum_congr rfl this, sum_sub_distrib, ← mul_sum, sum_add_distrib, hsum, sum_const,
        nsmul_eq_mul, hXv]; ring
    rw [curv, d3, sum_sub_distrib, sum_const, nsmul_eq_mul, hXv, d1]
    have d4 : ∀ y ∈ X, ∑ z ∈ G.neighborFinset y,
        ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)
          = energy G f y - 2 * ((u y + μ) * lap G f y) := by
      intro y _
      rw [energy, lap, mul_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun z _ => ?_
      have := hu y
      rw [← this]; ring
    rw [sum_congr rfl d4, sum_sub_distrib, ← mul_sum]; ring
  -- split according to the distance of `z` from `x`
  have c2 : ∑ y ∈ X, ∑ z ∈ G.neighborFinset y,
        ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)
      = (3 + 4 * k) * (N + v * μ ^ 2) - 4 * (a + v * k * μ ^ 2)
        + ∑ y ∈ X, ∑ z ∈ far G x y,
          ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2) := by
    rw [sum_congr rfl fun y hy => sum_split (hadj y hy) _, sum_add_distrib, sum_add_distrib]
    congr 1
    have d1 : ∑ y ∈ X, ((f x - f x) ^ 2 - 4 * ((u y + μ) * (f x - f x)) + 3 * (u y + μ) ^ 2)
        = 3 * (N + v * μ ^ 2) := by
      rw [← q1, mul_sum]; exact sum_congr rfl fun y _ => by ring
    have d2 : ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u y + μ) ^ 2 = k * (N + v * μ ^ 2) := by
      rw [← q1, mul_sum]
      refine sum_congr rfl fun y hy => ?_
      rw [sum_const, nsmul_eq_mul, h.edge x y (hadj y hy)]
    have d3 : ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u z + μ) ^ 2 = k * (N + v * μ ^ 2) := by
      rw [sum_inter_swap X fun _ z => (u z + μ) ^ 2, d2]
    have d4 : ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y,
        ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)
        = ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u z + μ) ^ 2
          - 4 * ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u y + μ) * (u z + μ)
          + 3 * ∑ y ∈ X, ∑ z ∈ X ∩ G.neighborFinset y, (u y + μ) ^ 2 := by
      simp_rw [mul_sum]
      rw [← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun z _ => by rw [hu]
    rw [d1, d4, d2, d3, q2]; ring
  -- each far vertex
  set S := farSet G x
  have c3 : ∀ z ∈ S, 3 * ∑ y ∈ X ∩ G.neighborFinset z, u y ^ 2
        - 2 * μ * ∑ y ∈ X ∩ G.neighborFinset z, u y - ∑ y ∈ X ∩ G.neighborFinset z, μ ^ 2
        - 4 * φ z
      ≤ ∑ y ∈ X ∩ G.neighborFinset z,
          ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2) := by
    intro z hz
    obtain ⟨y₀, hy₀, hz₀⟩ := mem_biUnion.1 hz
    rw [mem_far] at hz₀
    have hne : (X ∩ G.neighborFinset z).Nonempty :=
      ⟨y₀, mem_inter.2 ⟨hy₀, by simpa using hz₀.2.1.symm⟩⟩
    have e1 := hφ z hz
    set C := X ∩ G.neighborFinset z
    have hc : (0 : ℝ) < #C := by exact_mod_cast card_pos.2 hne
    have e2 : ∑ y ∈ C, ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)
        = #C * (f z - f x) ^ 2 - 4 * (f z - f x) * (∑ y ∈ C, u y + #C * μ)
          + 3 * ∑ y ∈ C, u y ^ 2 + 6 * μ * ∑ y ∈ C, u y + 3 * (#C * μ ^ 2) := by
      have : ∀ y ∈ C, (f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2
          = 3 * u y ^ 2 + (6 * μ - 4 * (f z - f x)) * u y
            + ((f z - f x) ^ 2 - 4 * (f z - f x) * μ + 3 * μ ^ 2) := fun y _ => by ring
      rw [sum_congr rfl this, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const,
        nsmul_eq_mul]; ring
    have e3 : 4 * (∑ y ∈ C, u y + #C * μ) ^ 2 / #C
        = 4 * ((∑ y ∈ C, u y) ^ 2 / #C) + 8 * μ * ∑ y ∈ C, u y + 4 * (#C * μ ^ 2) := by
      field_simp; ring
    have e4 : 0 ≤ (#C * (f z - f x) - 2 * (∑ y ∈ C, u y + #C * μ)) ^ 2 / #C := by positivity
    have e5 : (#C * (f z - f x) - 2 * (∑ y ∈ C, u y + #C * μ)) ^ 2 / #C
        = #C * (f z - f x) ^ 2 - 4 * (f z - f x) * (∑ y ∈ C, u y + #C * μ)
          + 4 * (∑ y ∈ C, u y + #C * μ) ^ 2 / #C := by field_simp; ring
    rw [e5, e3] at e4
    rw [e2, sum_const, nsmul_eq_mul]
    linarith
  have c4 := sum_le_sum c3
  rw [far_sum_comm x fun y z =>
    ((f z - f x) ^ 2 - 4 * ((u y + μ) * (f z - f x)) + 3 * (u y + μ) ^ 2)] at c4
  -- the sums over the far vertices
  have r1 : ∀ w : V → ℝ, ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z, w y = b * ∑ y ∈ X, w y := by
    intro w
    exact h.far_sum_fst x w
  have hbv : (v : ℝ) = 1 + k + b := by rw [hb]; ring
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    r1 fun y => u y ^ 2, r1 u, r1 fun _ => μ ^ 2, hsum, sum_const, nsmul_eq_mul, hXv] at c4
  rw [c1, c2]
  have fin : (4 + k) * v * μ ^ 2 + (2 + 3 * k + 2 * b) * N - 4 * a - 4 * ∑ z ∈ S, φ z
      = (3 + 4 * k) * (N + v * μ ^ 2) - 4 * (a + v * k * μ ^ 2)
        + (3 * (b * N) - 2 * μ * (b * 0) - b * (v * μ ^ 2) - 4 * ∑ z ∈ S, φ z)
        - v * (N + v * μ ^ 2) + 2 * (v * μ) ^ 2 := by
    linear_combination (N - v * μ ^ 2) * hbv
  rw [fin]
  linarith

theorem LocalSRG.far_sum_form (h : LocalSRG G v k l m) (x : V) (u : V → ℝ) :
    ∑ z ∈ farSet G x, linkForm G (G.neighborFinset x ∩ G.neighborFinset z) u
      = (k - 1 - l) * linkForm G (G.neighborFinset x) u := by
  simp only [linkForm]
  rw [far_sum_comm x fun y z =>
    ∑ j ∈ G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y, u y * u j]
  exact h.far_form x u

/-- A far vertex and `x` have common neighbours, and these induce a regular graph of degree
`m`. -/
theorem LocalSRG.far_regular (h : LocalSRG G v k l m) {x z : V} (hz : z ∈ farSet G x) :
    (G.neighborFinset x ∩ G.neighborFinset z).Nonempty ∧
      ∀ y ∈ G.neighborFinset x ∩ G.neighborFinset z,
        #(G.neighborFinset x ∩ G.neighborFinset z ∩ G.neighborFinset y) = m := by
  obtain ⟨y₀, hy₀, hz₀⟩ := mem_biUnion.1 hz
  rw [mem_far] at hz₀
  refine ⟨⟨y₀, mem_inter.2 ⟨hy₀, by simpa using hz₀.2.1.symm⟩⟩, fun y hy => ?_⟩
  simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hy
  exact h.regular_common hy.1 hy.2.symm hz₀.2.2 hz₀.1

/-- The second-moment bound, with a free parameter `σ`. Here `b = v - 1 - k` and
`τ = k - 1 - l`. -/
theorem LocalSRG.curv_ge (h : LocalSRG G v k l m) (f : V → ℝ) (x : V) (μ : ℝ) (u : V → ℝ)
    (hu : ∀ y, f y - f x = u y + μ) (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) (σ : ℝ) :
    let N := ∑ y ∈ G.neighborFinset x, u y ^ 2
    let a := linkForm G (G.neighborFinset x) u
    let b : ℝ := v - 1 - k
    let τ : ℝ := k - 1 - l
    (4 + k) * v * μ ^ 2 + (2 + 3 * k - 2 * b) * N - 4 * a
        + 8 * σ * (m * b * N - τ * a)
        - 4 * σ ^ 2 * (m ^ 2 * b * N - 2 * m * τ * a + k * (k - m) * N + (l - m) * l * a
          + (m - 1) * ((k - m) * N + (l - m) * a) - tripleForm G (G.neighborFinset x) u)
      ≤ curv G f x := by
  intro N a b τ
  have h1 := h.curv_ge_aux f x μ u hu hsum _
    fun z hz => sq_sum_div_le (h.far_regular hz).1 (h.far_regular hz).2 u σ
  set X := G.neighborFinset x with hX
  set S := farSet G x
  have r1 : ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z, u y ^ 2 = b * N :=
    h.far_sum_fst x fun y => u y ^ 2
  have r2 : ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z,
      u y * ∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j = τ * a := by
    rw [far_sum_comm x fun y z => u y * ∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j,
      ← h.far_form x u]
    simp_rw [mul_sum]; rfl
  have r3 : ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z,
      (∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) ^ 2
      = k * (k - m) * N + (l - m) * l * a + (m - 1) * ((k - m) * N + (l - m) * a)
        - tripleForm G X u := by
    rw [far_sum_comm x fun y z =>
      (∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) ^ 2, h.far_square x u, hsum]
    ring
  have r4 : ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z, u y * (m * u y
      - ∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) = m * (b * N) - τ * a := by
    rw [← r2, ← r1, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun y _ => by ring
  have r5 : ∑ z ∈ S, ∑ y ∈ X ∩ G.neighborFinset z, (m * u y
      - ∑ j ∈ X ∩ G.neighborFinset z ∩ G.neighborFinset y, u j) ^ 2
      = m ^ 2 * (b * N) - 2 * m * (τ * a) + (k * (k - m) * N + (l - m) * l * a
        + (m - 1) * ((k - m) * N + (l - m) * a) - tripleForm G X u) := by
    rw [← r2, ← r3, ← r1, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun z _ => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun y _ => by ring
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, r1, r4, r5] at h1
  refine le_trans (le_of_eq ?_) h1
  simp only [N, b]; ring

/-- The bound from the least eigenvalue `-q` of the link: the adjacency form on the common
neighbours of `x` and a far vertex is at least `-q` times the square sum. -/
theorem LocalSRG.curv_ge_interlace (h : LocalSRG G v k l m) {q : ℝ} (hq : 0 < q)
    (hint : ∀ x, ∀ P ⊆ G.neighborFinset x, ∀ g : V → ℝ, -(q * ∑ y ∈ P, g y ^ 2) ≤ linkForm G P g)
    (f : V → ℝ) (x : V) (μ : ℝ) (u : V → ℝ)
    (hu : ∀ y, f y - f x = u y + μ) (hsum : ∑ y ∈ G.neighborFinset x, u y = 0) :
    let N := ∑ y ∈ G.neighborFinset x, u y ^ 2
    let a := linkForm G (G.neighborFinset x) u
    let b : ℝ := v - 1 - k
    let τ : ℝ := k - 1 - l
    (4 + k) * v * μ ^ 2 + (2 + 3 * k + 2 * b) * N - 4 * a - 4 * ((q * (b * N) + τ * a) / (m + q))
      ≤ curv G f x := by
  intro N a b τ
  have h1 := h.curv_ge_aux f x μ u hu hsum
    (fun z => (q * ∑ y ∈ G.neighborFinset x ∩ G.neighborFinset z, u y ^ 2
      + linkForm G (G.neighborFinset x ∩ G.neighborFinset z) u) / (m + q)) ?_
  · rw [← sum_div, sum_add_distrib, ← mul_sum, h.far_sum_fst x fun y => u y ^ 2,
      h.far_sum_form] at h1
    exact h1
  intro z hz
  obtain ⟨hne, hreg⟩ := h.far_regular hz
  set C := G.neighborFinset x ∩ G.neighborFinset z
  have hc : (0 : ℝ) < #C := by exact_mod_cast card_pos.2 hne
  set s := ∑ y ∈ C, u y with hs
  have hmq : (0 : ℝ) < m + q := by positivity
  have h2 := hint x C inter_subset_left fun y => u y - s / #C
  have e1 : ∑ y ∈ C, (u y - s / #C) ^ 2 = ∑ y ∈ C, u y ^ 2 - s ^ 2 / #C := by
    have : ∀ y ∈ C, (u y - s / #C) ^ 2 = u y ^ 2 - 2 * (s / #C) * u y + (s / #C) ^ 2 :=
      fun y _ => by ring
    rw [sum_congr rfl this, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← hs, sum_const,
      nsmul_eq_mul]
    field_simp; ring
  have e2 : linkForm G C (fun y => u y - s / #C) = linkForm G C u - m * (s ^ 2 / #C) := by
    have e3 : ∑ y ∈ C, ∑ j ∈ C ∩ G.neighborFinset y, u y = m * s := by
      rw [hs, mul_sum]
      exact sum_congr rfl fun y hy => by rw [sum_const, nsmul_eq_mul, hreg y hy]
    have e4 : ∑ y ∈ C, ∑ j ∈ C ∩ G.neighborFinset y, u j = m * s := by
      rw [sum_inter_swap C fun _ j => u j, e3]
    have e5 : ∑ y ∈ C, ∑ _j ∈ C ∩ G.neighborFinset y, (s / #C) ^ 2 = #C * m * (s / #C) ^ 2 := by
      rw [sum_congr rfl fun y hy => by rw [sum_const, nsmul_eq_mul, hreg y hy], sum_const,
        nsmul_eq_mul]; ring
    have e6 : linkForm G C (fun y => u y - s / #C) = linkForm G C u
        - s / #C * ∑ y ∈ C, ∑ j ∈ C ∩ G.neighborFinset y, u y
        - s / #C * ∑ y ∈ C, ∑ j ∈ C ∩ G.neighborFinset y, u j
        + ∑ y ∈ C, ∑ _j ∈ C ∩ G.neighborFinset y, (s / #C) ^ 2 := by
      simp only [linkForm, mul_sum]
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [e6, e3, e4, e5]; field_simp; ring
  rw [e1, e2] at h2
  rw [le_div_iff₀ hmq]
  linarith

end WeetmanLocalFinite
