import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic

/-!
# Edge polytopes of disjoint cliques and of hub-clique graphs

The edge polytope is the genuine real convex hull of the vectors `e_u + e_v` over edges.
This file describes every nonnegative real dilate by linear inequalities.
-/

namespace EdgePolytopeEhrhart

open scoped Pointwise

section Basic

variable {V : Type*} [DecidableEq V]

/-- The vectors `e_u + e_v`, one for each edge `uv` of `G`. -/
def edgeVectors (G : SimpleGraph V) : Set (V → ℝ) :=
  {x | ∃ u v, G.Adj u v ∧ x = Pi.single u 1 + Pi.single v 1}

/-- The edge polytope: the real convex hull of the edge vectors. -/
def edgePolytope (G : SimpleGraph V) : Set (V → ℝ) := convexHull ℝ (edgeVectors G)

/-- Integer points of the `t`-th dilate of `P`. -/
def latticePoints (P : Set (V → ℝ)) (t : ℕ) : Set (V → ℤ) :=
  {x | (fun v => (x v : ℝ)) ∈ (t : ℝ) • P}

theorem convex_edgePolytope (G : SimpleGraph V) : Convex ℝ (edgePolytope G) :=
  convex_convexHull _ _

theorem edgeVector_mem {G : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    (Pi.single u 1 + Pi.single v 1 : V → ℝ) ∈ edgePolytope G :=
  subset_convexHull _ _ ⟨u, v, h, rfl⟩

omit [DecidableEq V] in
theorem sum_mem_smul {ι : Type*} {P : Set (V → ℝ)} (hP : Convex ℝ P) (hne : P.Nonempty)
    (s : Finset ι) (c : ι → ℝ) (z : ι → V → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i)
    (hz : ∀ i ∈ s, z i ∈ c i • P) : ∑ i ∈ s, z i ∈ (∑ i ∈ s, c i) • P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [Set.zero_smul_set hne]; rfl
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hP.add_smul (hc i (by simp)) (Finset.sum_nonneg fun j hj => hc j (by simp [hj]))]
    exact Set.add_mem_add (hz i (by simp))
      (ih (fun j hj => hc j (by simp [hj])) (fun j hj => hz j (by simp [hj])))

variable [Fintype V]

theorem finite_edgeVectors (G : SimpleGraph V) : (edgeVectors G).Finite := by
  apply (Set.finite_range fun p : V × V => (Pi.single p.1 1 + Pi.single p.2 1 : V → ℝ)).subset
  rintro x ⟨u, v, -, rfl⟩
  exact ⟨(u, v), rfl⟩

/-- Every point of a dilate is nonnegative with coordinate sum twice the dilation factor. -/
theorem nonneg_and_sum_of_mem {G : SimpleGraph V} {t : ℝ} (ht : 0 ≤ t) {x : V → ℝ}
    (hx : x ∈ t • edgePolytope G) : (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 2 * t := by
  obtain ⟨y, hy, rfl⟩ := hx
  have h : y ∈ {y : V → ℝ | (∀ v, 0 ≤ y v) ∧ ∑ v, y v = 2} := by
    refine convexHull_min ?_ ?_ hy
    · rintro _ ⟨u, v, -, rfl⟩
      refine ⟨fun w => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> norm_num
      · simp [Finset.sum_add_distrib]; norm_num
    · rintro a ⟨ha, ha'⟩ b ⟨hb, hb'⟩ p q hp hq hpq
      refine ⟨fun w => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have := ha w; have := hb w; positivity
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, ha', hb']
        linarith
  refine ⟨fun v => mul_nonneg ht (h.1 v), ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, h.2]
  ring

/-- Each dilate contains only finitely many integer points. -/
theorem finite_latticePoints (G : SimpleGraph V) (t : ℕ) :
    (latticePoints (edgePolytope G) t).Finite := by
  apply (Set.Finite.pi' (t := fun _ : V => Set.Icc (0 : ℤ) (2 * t))
    (fun _ => Set.finite_Icc _ _)).subset
  intro x hx v
  obtain ⟨h0, hs⟩ := nonneg_and_sum_of_mem (Nat.cast_nonneg t) hx
  refine ⟨by exact_mod_cast h0 v, ?_⟩
  have := Finset.single_le_sum (fun i _ => h0 i) (Finset.mem_univ v)
  rw [hs] at this
  exact_mod_cast this

end Basic

section Clique

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- The second hypersimplex is the edge polytope of the complete graph. -/
theorem mem_edgePolytope_top {y : C → ℝ} (h0 : ∀ i, 0 ≤ y i) (hs : ∑ i, y i = 2)
    (h1 : ∀ i, y i ≤ 1) : y ∈ edgePolytope (⊤ : SimpleGraph C) := by
  by_contra hy
  obtain ⟨f, c, hfc, hcy⟩ := geometric_hahn_banach_closed_point
    (convex_edgePolytope (⊤ : SimpleGraph C))
    ((finite_edgeVectors (⊤ : SimpleGraph C)).isClosed_convexHull ℝ) hy
  have hf : f y = ∑ i, y i * f (Pi.single i 1) := by
    conv_lhs => rw [pi_eq_sum_univ' y]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul]
  set g : C → ℝ := fun i => f (Pi.single i 1) with hg
  have hne : (Finset.univ : Finset C).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hs; simp at hs
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ g hne
  have hsp := Finset.add_sum_erase Finset.univ y (Finset.mem_univ p)
  have hne' : (Finset.univ.erase p).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h, hs] at hsp
    have := h1 p
    simp at hsp; linarith
  obtain ⟨q, hq, hqm⟩ := Finset.exists_max_image (Finset.univ.erase p) g hne'
  have hqp : q ≠ p := (Finset.mem_erase.1 hq).1
  have hv := hfc _ (edgeVector_mem (G := (⊤ : SimpleGraph C)) (u := p) (v := q) hqp.symm)
  rw [map_add] at hv
  have hle : ∑ i ∈ Finset.univ.erase p, y i * g i ≤ ∑ i ∈ Finset.univ.erase p, y i * g q :=
    Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hqm i hi) (h0 i)
  rw [← Finset.sum_mul] at hle
  have hft := Finset.add_sum_erase Finset.univ (fun i => y i * g i) (Finset.mem_univ p)
  have hpq := hp q (Finset.mem_univ q)
  have h2 : ∑ i ∈ Finset.univ.erase p, y i = 2 - y p := by linarith
  rw [h2] at hle
  have h3 := mul_le_mul_of_nonneg_right (h1 p) (sub_nonneg.2 hpq)
  simp only [hg] at *
  rw [hf] at hcy
  nlinarith

/-- Pushing a balanced nonnegative vector on a clique into the cone of a graph. -/
theorem clique_embed {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hne : (edgePolytope G).Nonempty) (f : C → V) (hadj : ∀ i j, i ≠ j → G.Adj (f i) (f j))
    {y : C → ℝ} (h0 : ∀ i, 0 ≤ y i) (h2 : ∀ i, 2 * y i ≤ ∑ j, y j) :
    ∑ i, y i • (Pi.single (f i) 1 : V → ℝ) ∈ ((∑ i, y i) / 2) • edgePolytope G := by
  rcases (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => h0 i).eq_or_lt with hs | hs
  · have : ∀ i, y i = 0 := fun i => by have := h0 i; have := h2 i; linarith
    simp only [this, Finset.sum_const_zero, zero_smul, zero_div]
    rw [Set.zero_smul_set hne]; rfl
  · set S := ∑ i, y i
    let L : (C → ℝ) →ₗ[ℝ] (V → ℝ) :=
      ∑ i, (LinearMap.proj i : (C → ℝ) →ₗ[ℝ] ℝ).smulRight (Pi.single (f i) 1)
    have hL : ∀ z, L z = ∑ i, z i • (Pi.single (f i) 1 : V → ℝ) := fun z => by
      simp [L, LinearMap.sum_apply]
    have hm : (2 / S) • y ∈ edgePolytope (⊤ : SimpleGraph C) := by
      apply mem_edgePolytope_top
      · intro i; have := h0 i; simp only [Pi.smul_apply, smul_eq_mul]; positivity
      · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
        exact div_mul_cancel₀ _ hs.ne'
      · intro i
        simp only [Pi.smul_apply, smul_eq_mul]
        rw [div_mul_eq_mul_div, div_le_one hs]
        exact h2 i
    have himg : L '' edgePolytope (⊤ : SimpleGraph C) ⊆ edgePolytope G := by
      unfold edgePolytope
      rw [LinearMap.image_convexHull]
      apply convexHull_mono
      rintro _ ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      refine ⟨f u, f v, hadj u v huv, ?_⟩
      rw [hL]
      simp [Pi.single_apply, add_smul, Finset.sum_add_distrib]
    refine ⟨L ((2 / S) • y), himg ⟨_, hm, rfl⟩, ?_⟩
    change (S / 2) • L ((2 / S) • y) = _
    rw [map_smul, smul_smul, div_mul_div_comm, mul_comm S 2, div_self (by positivity), one_smul, hL]

end Clique

/-- Interpolation between two pointwise ordered families. -/
theorem exists_between_sum {ι : Type*} [Fintype ι] {l u : ι → ℝ} (h : ∀ i, l i ≤ u i) {c : ℝ}
    (hl : ∑ i, l i ≤ c) (hu : c ≤ ∑ i, u i) :
    ∃ w : ι → ℝ, (∀ i, l i ≤ w i ∧ w i ≤ u i) ∧ ∑ i, w i = c := by
  rcases (hl.trans hu).eq_or_lt with he | hlt
  · exact ⟨l, fun i => ⟨le_rfl, h i⟩, le_antisymm hl (he ▸ hu)⟩
  · have hd : 0 < ∑ i, u i - ∑ i, l i := sub_pos.2 hlt
    set k := (c - ∑ i, l i) / (∑ i, u i - ∑ i, l i) with hk
    have h0 : 0 ≤ k := div_nonneg (by linarith) hd.le
    have h1 : k ≤ 1 := (div_le_one hd).2 (by linarith)
    refine ⟨fun i => l i + k * (u i - l i), fun i => ⟨?_, ?_⟩, ?_⟩
    · have := mul_nonneg h0 (sub_nonneg.2 (h i)); linarith
    · have := mul_le_mul_of_nonneg_right h1 (sub_nonneg.2 (h i)); linarith
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hk,
        div_mul_cancel₀ _ hd.ne']
      ring

section Disjoint

variable {ι : Type*} {C : ι → Type*}

/-- The disjoint union of the complete graphs on the types `C r`. -/
def disjointCliques (C : ι → Type*) : SimpleGraph (Σ r, C r) where
  Adj x y := x.1 = y.1 ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

variable [Fintype ι] [DecidableEq ι] [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)]

theorem sigma_eq_sum (x : (Σ r, C r) → ℝ) :
    x = ∑ r, ∑ i, x ⟨r, i⟩ • (Pi.single (⟨r, i⟩ : Σ r, C r) 1 : (Σ r, C r) → ℝ) := by
  conv_lhs => rw [pi_eq_sum_univ' x, Fintype.sum_sigma]

theorem mem_smul_disjointCliques (hne : (edgePolytope (disjointCliques C)).Nonempty) {t : ℝ}
    (ht : 0 ≤ t) (x : (Σ r, C r) → ℝ) :
    x ∈ t • edgePolytope (disjointCliques C) ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 2 * t ∧
      ∀ r i, 2 * x ⟨r, i⟩ ≤ ∑ j, x ⟨r, j⟩ := by
  constructor
  · intro hx
    obtain ⟨h0, hs⟩ := nonneg_and_sum_of_mem ht hx
    refine ⟨h0, hs, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h : y ∈ {y : (Σ r, C r) → ℝ | ∀ r i, 2 * y ⟨r, i⟩ ≤ ∑ j, y ⟨r, j⟩} := by
      refine convexHull_min ?_ ?_ hy
      · rintro _ ⟨⟨u, a⟩, ⟨v, b⟩, ⟨huv, hab⟩, rfl⟩ r i
        obtain rfl : u = v := huv
        have hab : a ≠ b := fun h => hab (by rw [h])
        simp only [Pi.add_apply, Finset.sum_add_distrib]
        by_cases hr : r = u
        · subst hr
          have e : ∀ c j : C r, (Pi.single (⟨r, c⟩ : Σ r, C r) (1 : ℝ) : (Σ r, C r) → ℝ) ⟨r, j⟩ =
              if j = c then 1 else 0 := fun c j => by simp [Pi.single_apply]
          simp only [e, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
          by_cases h1 : i = a
          · simp [h1, hab]; norm_num
          · by_cases h2 : i = b <;> simp [h1, h2, hab.symm]; norm_num
        · have e : ∀ c j, (Pi.single (⟨u, c⟩ : Σ r, C r) (1 : ℝ) : (Σ r, C r) → ℝ) ⟨r, j⟩ = 0 :=
            fun c j => by
              rw [Pi.single_apply, ite_eq_right]
              intro h; exact hr (congrArg Sigma.fst h)
          simp [e]
      · intro a ha b hb p q hp hq _ r i
        have h1 := mul_le_mul_of_nonneg_left (ha r i) hp
        have h2 := mul_le_mul_of_nonneg_left (hb r i) hq
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum]
        linarith
    intro r i
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (h r i) ht
    linarith
  · rintro ⟨h0, hs, h2⟩
    have hsum : ∑ r, (∑ i, x ⟨r, i⟩) / 2 = t := by
      rw [← Finset.sum_div, ← Fintype.sum_sigma, hs]; ring
    rw [sigma_eq_sum x, ← hsum]
    apply sum_mem_smul (convex_edgePolytope _) hne
    · intro r _; exact div_nonneg (Finset.sum_nonneg fun i _ => h0 _) (by norm_num)
    · intro r _
      exact clique_embed hne (fun i => (⟨r, i⟩ : Σ r, C r))
        (fun i j hij => ⟨rfl, fun h => hij (by simpa using h)⟩) (fun i => h0 _) (h2 r)

end Disjoint

section Hub

variable {ι : Type*} {C : ι → Type*}

/-- The hub-clique graph: disjoint complete graphs on the types `C r`, together with one new
vertex `none` joined to the chosen vertex `u r` of each clique. -/
def hubCliques (C : ι → Type*) (u : ∀ r, C r) : SimpleGraph (Option (Σ r, C r)) where
  Adj
    | none, none => False
    | none, some y => y.2 = u y.1
    | some x, none => x.2 = u x.1
    | some x, some y => x.1 = y.1 ∧ x ≠ y
  symm := ⟨by
    rintro (_ | x) (_ | y) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | x) h
    · exact h
    · exact h.2 rfl⟩

theorem hubCliques_connected (u : ∀ r, C r) : (hubCliques C u).Connected := by
  have key : ∀ x, (hubCliques C u).Reachable x none := by
    rintro (_ | ⟨r, i⟩)
    · exact .refl _
    · have h1 : (hubCliques C u).Adj (some ⟨r, u r⟩) none := rfl
      by_cases h : i = u r
      · subst h; exact h1.reachable
      · have h2 : (hubCliques C u).Adj (some ⟨r, i⟩) (some ⟨r, u r⟩) :=
          ⟨rfl, fun he => h (by simpa using he)⟩
        exact h2.reachable.trans h1.reachable
  have : Nonempty (Option (Σ r, C r)) := ⟨none⟩
  exact ⟨fun x y => (key x).trans (key y).symm⟩

variable [Fintype ι] [DecidableEq ι] [∀ r, Fintype (C r)] [∀ r, DecidableEq (C r)]

/-- The clique inequalities for a point after the weight `w` of the hub edge is removed. -/
def HubFeasible {C : Type*} [Fintype C] (u : C) (x : C → ℝ) (w : ℝ) : Prop :=
  0 ≤ w ∧ w ≤ x u ∧ 2 * x u - ∑ j, x j ≤ w ∧ ∀ i, i ≠ u → 2 * x i + w ≤ ∑ j, x j

omit [Fintype ι] [DecidableEq ι] [∀ r, DecidableEq (C r)] in
theorem HubFeasible.smul_add (u : ∀ r, C r) {r : ι} {a b : C r → ℝ} {v w p q : ℝ}
    (ha : HubFeasible (u r) a v) (hb : HubFeasible (u r) b w) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    HubFeasible (u r) (fun i => p * a i + q * b i) (p * v + q * w) := by
  obtain ⟨a1, a2, a3, a4⟩ := ha
  obtain ⟨b1, b2, b3, b4⟩ := hb
  refine ⟨by positivity, ?_, ?_, fun i hi => ?_⟩
  · have := mul_le_mul_of_nonneg_left a2 hp
    have := mul_le_mul_of_nonneg_left b2 hq
    linarith
  · have := mul_le_mul_of_nonneg_left a3 hp
    have := mul_le_mul_of_nonneg_left b3 hq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · have := mul_le_mul_of_nonneg_left (a4 i hi) hp
    have := mul_le_mul_of_nonneg_left (b4 i hi) hq
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith

theorem mem_smul_hubCliques (u : ∀ r, C r) (hne : (edgePolytope (hubCliques C u)).Nonempty)
    {t : ℝ} (ht : 0 ≤ t) (x : Option (Σ r, C r) → ℝ) :
    x ∈ t • edgePolytope (hubCliques C u) ↔ (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 2 * t ∧
      ∃ w : ι → ℝ, ∑ r, w r = x none ∧
        ∀ r, HubFeasible (u r) (fun i => x (some ⟨r, i⟩)) (w r) := by
  constructor
  · intro hx
    obtain ⟨h0, hs⟩ := nonneg_and_sum_of_mem ht hx
    refine ⟨h0, hs, ?_⟩
    obtain ⟨y, hy, rfl⟩ := hx
    have h : y ∈ {y : Option (Σ r, C r) → ℝ | ∃ w : ι → ℝ, ∑ r, w r = y none ∧
        ∀ r, HubFeasible (u r) (fun i => y (some ⟨r, i⟩)) (w r)} := by
      refine convexHull_min ?_ ?_ hy
      · have hub : ∀ s : ι, ∃ w : ι → ℝ,
            ∑ r, w r = (Pi.single none 1 + Pi.single (some ⟨s, u s⟩) 1 :
              Option (Σ r, C r) → ℝ) none ∧
            ∀ r, HubFeasible (u r) (fun i => (Pi.single none 1 + Pi.single (some ⟨s, u s⟩) 1 :
              Option (Σ r, C r) → ℝ) (some ⟨r, i⟩)) (w r) := by
          intro s
          refine ⟨Pi.single s 1, by simp, fun r => ?_⟩
          by_cases hr : r = s
          · subst hr
            have e : ∀ j : C r, (Pi.single none 1 + Pi.single (some ⟨r, u r⟩) 1 :
              Option (Σ r, C r) → ℝ) (some ⟨r, j⟩) = if j = u r then 1 else 0 := fun j => by
                simp [Pi.single_apply]
            simp only [e]
            refine ⟨by simp, by simp, by simp; norm_num, fun i hi => by simp [hi]⟩
          · have e : ∀ j : C r, (Pi.single none 1 + Pi.single (some ⟨s, u s⟩) 1 :
              Option (Σ r, C r) → ℝ) (some ⟨r, j⟩) = 0 := fun j => by
                have : (⟨r, j⟩ : Σ r, C r) ≠ ⟨s, u s⟩ := fun h => hr (congrArg Sigma.fst h)
                simp [this]
            simp only [e]
            simp [HubFeasible, hr]
        rintro _ ⟨(_ | ⟨a, i⟩), (_ | ⟨b, j⟩), hadj, rfl⟩
        · exact hadj.elim
        · obtain rfl : j = u b := hadj
          exact hub b
        · obtain rfl : i = u a := hadj
          rw [add_comm]; exact hub a
        · obtain ⟨hab, hne⟩ := hadj
          obtain rfl : a = b := hab
          have hij : i ≠ j := fun h => hne (by rw [h])
          refine ⟨0, by simp, fun r => ?_⟩
          by_cases hr : r = a
          · subst hr
            have e : ∀ k : C r, (Pi.single (some ⟨r, i⟩) 1 + Pi.single (some ⟨r, j⟩) 1 :
              Option (Σ r, C r) → ℝ) (some ⟨r, k⟩) =
                (if k = i then 1 else 0) + if k = j then 1 else 0 := fun k => by
                simp [Pi.single_apply]
            have key : ∀ k, 2 * ((if k = i then (1 : ℝ) else 0) + if k = j then 1 else 0) ≤
                1 + 1 := by
              intro k
              by_cases h1 : k = i
              · have h2 : k ≠ j := h1 ▸ hij
                simp [h1, hij]; norm_num
              · by_cases h2 : k = j <;> simp [h1, h2, hij.symm]; norm_num
            simp only [e]
            refine ⟨le_rfl, ?_, ?_, fun k _ => ?_⟩
            · simp only [Pi.zero_apply]; positivity
            · have := key (u r)
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                Pi.zero_apply]
              linarith
            · have := key k
              simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
                Pi.zero_apply]
              linarith
          · have e : ∀ k : C r, (Pi.single (some ⟨a, i⟩) 1 + Pi.single (some ⟨a, j⟩) 1 :
              Option (Σ r, C r) → ℝ) (some ⟨r, k⟩) = 0 := fun k => by
                have h1 : (⟨r, k⟩ : Σ r, C r) ≠ ⟨a, i⟩ := fun h => hr (congrArg Sigma.fst h)
                have h2 : (⟨r, k⟩ : Σ r, C r) ≠ ⟨a, j⟩ := fun h => hr (congrArg Sigma.fst h)
                simp [h1, h2]
            simp only [e]
            simp [HubFeasible]
      · rintro a ⟨v, hv, ha⟩ b ⟨w, hw, hb⟩ p q hp hq _
        refine ⟨fun r => p * v r + q * w r, ?_, fun r => (ha r).smul_add u (hb r) hp hq⟩
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hv, hw]
    obtain ⟨w, hw, hf⟩ := h
    refine ⟨fun r => t * w r, by simp [← Finset.mul_sum, hw], fun r => ?_⟩
    simpa using (hf r).smul_add u (hf r) ht le_rfl
  · rintro ⟨h0, hs, w, hw, hf⟩
    have hsplit : ∑ v, x v = x none + ∑ r, ∑ i, x (some ⟨r, i⟩) := by
      rw [Fintype.sum_option, Fintype.sum_sigma]
    let y : ∀ r, C r → ℝ := fun r i => x (some ⟨r, i⟩) - if i = u r then w r else 0
    have hyS : ∀ r, ∑ i, y r i = ∑ i, x (some ⟨r, i⟩) - w r := fun r => by
      simp [y, Finset.sum_sub_distrib]
    have hy0 : ∀ r i, 0 ≤ y r i := fun r i => by
      by_cases h : i = u r
      · subst h; have := (hf r).2.1; simp [y]; exact this
      · simp [y, h, h0]
    have hy2 : ∀ r i, 2 * y r i ≤ ∑ j, y r j := fun r i => by
      rw [hyS]
      by_cases h : i = u r
      · subst h; have := (hf r).2.2.1; simp [y]; linarith
      · have := (hf r).2.2.2 i h; simp [y, h]; linarith
    have hvec : x = (∑ r, ∑ i, y r i • (Pi.single (some (⟨r, i⟩ : Σ r, C r)) 1 :
          Option (Σ r, C r) → ℝ)) +
        ∑ r, w r • (Pi.single none 1 + Pi.single (some (⟨r, u r⟩ : Σ r, C r)) 1 :
          Option (Σ r, C r) → ℝ) := by
      have h1 : ∀ r, ∑ i, y r i • (Pi.single (some (⟨r, i⟩ : Σ r, C r)) 1 :
          Option (Σ r, C r) → ℝ) = ∑ i, x (some ⟨r, i⟩) • (Pi.single (some (⟨r, i⟩ : Σ r, C r)) 1 :
          Option (Σ r, C r) → ℝ) - w r • Pi.single (some (⟨r, u r⟩ : Σ r, C r)) 1 := fun r => by
        simp only [y, sub_smul, Finset.sum_sub_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
      simp only [h1, smul_add, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_smul,
        hw]
      conv_lhs => rw [pi_eq_sum_univ' x, Fintype.sum_option, Fintype.sum_sigma]
      abel
    have hsum : ∑ r, (∑ i, y r i) / 2 + ∑ r, w r = t := by
      rw [← Finset.sum_div]
      simp only [hyS, Finset.sum_sub_distrib]
      linarith
    rw [hvec, ← hsum, (convex_edgePolytope _).add_smul]
    · apply Set.add_mem_add
      · apply sum_mem_smul (convex_edgePolytope _) hne
        · intro r _; exact div_nonneg (Finset.sum_nonneg fun i _ => hy0 r i) (by norm_num)
        · intro r _
          exact clique_embed hne (fun i => some (⟨r, i⟩ : Σ r, C r))
            (fun i j hij => ⟨rfl, fun h => hij (by simpa using h)⟩) (hy0 r) (hy2 r)
      · apply sum_mem_smul (convex_edgePolytope _) hne
        · intro r _; exact (hf r).1
        · intro r _
          exact Set.smul_mem_smul_set (edgeVector_mem (G := hubCliques C u) rfl)
    · exact Finset.sum_nonneg fun r _ =>
        div_nonneg (Finset.sum_nonneg fun i _ => hy0 r i) (by norm_num)
    · exact Finset.sum_nonneg fun r _ => (hf r).1

end Hub

end EdgePolytopeEhrhart
