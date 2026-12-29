import Conjectures.KrillMinorClass.Basic
import Conjectures.PlanarFanBlowups.Planar
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Grids with pendant vertices have no `K₅` minor and no `K₃,₃` minor

The proof counts faces, in the manner of Euler's formula, but with chains modulo two.  A model of
`K₅` or `K₃,₃` in the grid gives closed walks for the cycles of the model.  Every closed walk in
the grid is the boundary modulo two of a set of unit squares.  Give every unit square the vector of
its coefficients for a basis of the cycles.  Every vector class then has a boundary that is an even
subgraph of the model.  Short cycles do not exist, so there are too few classes to span the cycle
space.
-/

namespace PlanarFanBlowups

open Relation

/-- The unit square `[x, x + 1] × [y, y + 1]` is named by `(x, y)`.  This is the square above a
horizontal grid edge, or to the right of a vertical one. -/
def faceA (u v : ℤ × ℤ) : ℤ × ℤ := (min u.1 v.1, min u.2 v.2)

/-- The unit square on the other side of a grid edge. -/
def faceB (u v : ℤ × ℤ) : ℤ × ℤ :=
  if u.1 = v.1 then (u.1 - 1, min u.2 v.2) else (min u.1 v.1, u.2 - 1)

lemma GridAdj.symm {u v : ℤ × ℤ} (h : GridAdj u v) : GridAdj v u := by
  rcases h with h | h
  · exact Or.inl ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩
  · exact Or.inr ⟨h.1.symm, by rw [abs_sub_comm]; exact h.2⟩

lemma faceA_comm (u v : ℤ × ℤ) : faceA u v = faceA v u := by
  simp [faceA, min_comm]

lemma faceB_comm {u v : ℤ × ℤ} (h : GridAdj u v) : faceB u v = faceB v u := by
  unfold faceB
  rcases h with h | h
  · have : u.1 ≠ v.1 := by intro e; rw [e] at h; simp at h
    rw [ite_eq_right this, ite_eq_right this.symm, min_comm, h.1]
  · rw [ite_eq_left h.1, ite_eq_left h.1.symm, min_comm, h.1]

/-- The squares to the left of a step of a walk: those in the row of a vertical step. -/
def sweep (p q f : ℤ × ℤ) : ZMod 2 :=
  if p.1 = q.1 ∧ p.2 ≠ q.2 ∧ f.1 < p.1 ∧ f.2 = min p.2 q.2 then 1 else 0

/-- Whether the step `p q` uses the grid edge `u v`. -/
def uses (p q u v : ℤ × ℤ) : ZMod 2 := if (p = u ∧ q = v) ∨ (p = v ∧ q = u) then 1 else 0

/-- Whether the point `p` lies on the ray that starts with the horizontal edge `u v`. -/
def onRay (p u v : ℤ × ℤ) : ZMod 2 := if u.2 = v.2 ∧ p.2 = u.2 ∧ min u.1 v.1 < p.1 then 1 else 0

lemma step_right (a b : ℤ) (u v : ℤ × ℤ) (h : GridAdj u v) :
    sweep (a, b) (a + 1, b) (faceA u v) + sweep (a, b) (a + 1, b) (faceB u v) =
      uses (a, b) (a + 1, b) u v + onRay (a, b) u v + onRay (a + 1, b) u v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  have hs : ∀ f, sweep (a, b) (a + 1, b) f = 0 := fun f => ite_eq_right (by simp)
  rw [hs, hs]
  simp only [GridAdj, abs_eq zero_le_one] at h
  simp only [uses, onRay, Prod.mk.injEq]
  split_ifs <;> first | decide | (exfalso; omega)

lemma step_up (a b : ℤ) (u v : ℤ × ℤ) (h : GridAdj u v) :
    sweep (a, b) (a, b + 1) (faceA u v) + sweep (a, b) (a, b + 1) (faceB u v) =
      uses (a, b) (a, b + 1) u v + onRay (a, b) u v + onRay (a, b + 1) u v := by
  obtain ⟨x, y⟩ := u
  obtain ⟨x', y'⟩ := v
  simp only [GridAdj, abs_eq zero_le_one] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hne : x ≠ x' := by omega
    simp only [faceA, faceB, ite_eq_right hne, sweep, uses, onRay, Prod.mk.injEq, true_and]
    split_ifs <;> first | decide | (exfalso; omega)
  · simp only [faceA, faceB, ite_eq_left h1, sweep, uses, onRay, Prod.mk.injEq, true_and]
    split_ifs <;> first | decide | (exfalso; omega)

lemma sweep_comm (p q f : ℤ × ℤ) : sweep p q f = sweep q p f := by
  unfold sweep
  refine if_congr ?_ rfl rfl
  rw [min_comm]
  constructor <;> rintro ⟨h1, h2, h3, h4⟩ <;> exact ⟨h1.symm, h2.symm, by omega, h4⟩

lemma uses_comm (p q u v : ℤ × ℤ) : uses p q u v = uses q p u v := by
  unfold uses
  refine if_congr ?_ rfl rfl
  tauto

/-- The boundary modulo two of the squares swept by one step. -/
lemma step_boundary {p q : ℤ × ℤ} (hpq : GridAdj p q) {u v : ℤ × ℤ} (h : GridAdj u v) :
    sweep p q (faceA u v) + sweep p q (faceB u v) = uses p q u v + onRay p u v + onRay q u v := by
  obtain ⟨a, b⟩ := p
  obtain ⟨a', b'⟩ := q
  have flip : ∀ {p q : ℤ × ℤ}, sweep q p (faceA u v) + sweep q p (faceB u v) =
      uses q p u v + onRay q u v + onRay p u v → sweep p q (faceA u v) + sweep p q (faceB u v) =
      uses p q u v + onRay p u v + onRay q u v := by
    intro p q h
    rw [sweep_comm p q, sweep_comm p q, uses_comm p q, h]
    ring
  simp only [GridAdj, abs_eq zero_le_one] at hpq
  rcases hpq with ⟨rfl, h' | h'⟩ | ⟨rfl, h' | h'⟩
  · obtain rfl : a = a' + 1 := by omega
    exact flip (step_right _ _ _ _ h)
  · obtain rfl : a' = a + 1 := by omega
    exact step_right _ _ _ _ h
  · obtain rfl : b = b' + 1 := by omega
    exact flip (step_up _ _ _ _ h)
  · obtain rfl : b' = b + 1 := by omega
    exact step_up _ _ _ _ h

/-- A chain of squares for a walk inside a set `P`. -/
lemma walk_chain {P : Finset (ℤ × ℤ)} {a b : ℤ × ℤ}
    (h : ReflTransGen (fun a b => a ∈ P ∧ b ∈ P ∧ GridAdj a b) a b) :
    ∃ c : ℤ × ℤ → ZMod 2, ∀ u v, GridAdj u v → ¬ (u ∈ P ∧ v ∈ P) →
      c (faceA u v) + c (faceB u v) = onRay a u v + onRay b u v := by
  induction h with
  | refl => exact ⟨fun _ => 0, fun u v _ _ => by
    rw [CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero]⟩
  | @tail b d _ hbd ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨fun f => c f + sweep b d f, fun u v huv hP => ?_⟩
    have h1 := hc u v huv hP
    have h2 := step_boundary hbd.2.2 huv
    have h3 : uses b d u v = 0 := by
      refine ite_eq_right ?_
      rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact hP ⟨hbd.1, hbd.2.1⟩
      · exact hP ⟨hbd.2.1, hbd.1⟩
    rw [h3] at h2
    have h4 := CharTwo.add_self_eq_zero (onRay b u v)
    linear_combination h1 + h2 + h4

/-- The four squares around a grid point: each lies on two of the four edges at this point. -/
lemma sum_around (δ : ℤ × ℤ → ZMod 2) (x y : ℤ) :
    ∑ v ∈ ({(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} : Finset (ℤ × ℤ)),
      (δ (faceA (x, y) v) + δ (faceB (x, y) v)) = 0 := by
  rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  rotate_left
  iterate 3
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have a1 : faceA (x, y) (x + 1, y) = (x, y) := by simp [faceA]
  have a2 : faceA (x, y) (x - 1, y) = (x - 1, y) := by simp [faceA]
  have a3 : faceA (x, y) (x, y + 1) = (x, y) := by simp [faceA]
  have a4 : faceA (x, y) (x, y - 1) = (x, y - 1) := by simp [faceA]
  have b1 : faceB (x, y) (x + 1, y) = (x, y - 1) := by simp [faceB]
  have b2 : faceB (x, y) (x - 1, y) = (x - 1, y - 1) := by
    rw [faceB, ite_eq_right (by simp only; omega)]; simp
  have b3 : faceB (x, y) (x, y + 1) = (x - 1, y) := by simp [faceB]
  have b4 : faceB (x, y) (x, y - 1) = (x - 1, y - 1) := by simp [faceB]
  rw [a1, a2, a3, a4, b1, b2, b3, b4]
  have h1 := CharTwo.add_self_eq_zero (δ (x, y))
  have h2 := CharTwo.add_self_eq_zero (δ (x - 1, y))
  have h3 := CharTwo.add_self_eq_zero (δ (x, y - 1))
  have h4 := CharTwo.add_self_eq_zero (δ (x - 1, y - 1))
  linear_combination h1 + h2 + h3 + h4

lemma mem_around {u v : ℤ × ℤ} : v ∈ ({(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1),
    (u.1, u.2 - 1)} : Finset (ℤ × ℤ)) ↔ GridAdj u v := by
  obtain ⟨a, b⟩ := u
  obtain ⟨c, d⟩ := v
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, GridAdj, abs_eq zero_le_one]
  omega

section
variable {W : Type*}

/-- A model of `H` in the integer grid: disjoint connected sets of grid points, and for every edge
`i j` of `H` a grid edge from `x i j` in the `i`-th set to `x j i` in the `j`-th set. -/
structure GridModel (H : SimpleGraph W) (P : W → Finset (ℤ × ℤ)) (x : W → W → ℤ × ℤ) : Prop where
  disj : ∀ i j p, p ∈ P i → p ∈ P j → i = j
  conn : ∀ i, ∀ a ∈ P i, ∀ b ∈ P i, ReflTransGen (fun a b => a ∈ P i ∧ b ∈ P i ∧ GridAdj a b) a b
  mem : ∀ i j, H.Adj i j → x i j ∈ P i
  adj : ∀ i j, H.Adj i j → GridAdj (x i j) (x j i)

variable {H : SimpleGraph W} {P : W → Finset (ℤ × ℤ)} {x : W → W → ℤ × ℤ}

/-- The edges of the model are different grid edges. -/
lemma GridModel.uses_eq (hM : GridModel H P x) [DecidableEq W] {i j k l : W} (h1 : H.Adj i j)
    (h2 : H.Adj k l) : uses (x i j) (x j i) (x k l) (x l k) =
      if (i, j) = (k, l) ∨ (j, i) = (k, l) then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  simp only [Prod.mk.injEq]
  constructor
  · rintro (⟨a, b⟩ | ⟨a, b⟩)
    · exact Or.inl ⟨hM.disj _ _ _ (hM.mem _ _ h1) (a ▸ hM.mem _ _ h2),
        hM.disj _ _ _ (hM.mem _ _ h1.symm) (b ▸ hM.mem _ _ h2.symm)⟩
    · exact Or.inr ⟨hM.disj _ _ _ (hM.mem _ _ h1.symm) (b ▸ hM.mem _ _ h2),
        hM.disj _ _ _ (hM.mem _ _ h1) (a ▸ hM.mem _ _ h2.symm)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩

/-- For a colouring of the squares that changes only across grid edges inside the sets of the model
and across the edges of the model, every colour class has an even number of model edges at every
vertex on its boundary. -/
lemma GridModel.even (hM : GridModel H P x) [Fintype W] [DecidableEq W] [DecidableRel H.Adj]
    {δ : ℤ × ℤ → ZMod 2}
    (hδ : ∀ u v, GridAdj u v → (∀ i, ¬ (u ∈ P i ∧ v ∈ P i)) →
      (∀ i j, H.Adj i j → ¬ (u = x i j ∧ v = x j i)) → δ (faceA u v) = δ (faceB u v)) (i : W) :
    ∑ j ∈ Finset.univ.filter (H.Adj i),
      (δ (faceA (x i j) (x j i)) + δ (faceB (x i j) (x j i))) = 0 := by
  let χ : (ℤ × ℤ) × (ℤ × ℤ) → ZMod 2 := fun e => δ (faceA e.1 e.2) + δ (faceB e.1 e.2)
  let N : ℤ × ℤ → Finset (ℤ × ℤ) := fun u =>
    {(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)}
  let Q : Finset ((ℤ × ℤ) × (ℤ × ℤ)) := (P i).biUnion fun u => (N u).image fun v => (u, v)
  have hQ : ∀ e, e ∈ Q ↔ e.1 ∈ P i ∧ GridAdj e.1 e.2 := by
    rintro ⟨u, v⟩
    simp only [Q, Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, v, hv, rfl, rfl⟩
      exact ⟨hu, mem_around.1 hv⟩
    · rintro ⟨hu, hv⟩
      exact ⟨u, hu, v, mem_around.2 hv, rfl, rfl⟩
  have h0 : ∑ e ∈ Q, χ e = 0 := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_eq_zero fun u _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
      exact sum_around δ u.1 u.2
    · intro u _ v _ huv
      rw [Function.onFun, Finset.disjoint_left]
      intro e he he'
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨_, _, h⟩ := Finset.mem_image.1 he'
      exact huv (Prod.mk.inj h).1.symm
  have hin : ∑ e ∈ Q.filter (fun e => e.2 ∈ P i), χ e = 0 := by
    refine Finset.sum_involution (fun e _ => (e.2, e.1)) ?_ ?_ ?_ ?_
    · intro e he
      have h := ((hQ e).1 (Finset.mem_filter.1 he).1).2
      simp only [χ]
      rw [faceA_comm e.2 e.1, faceB_comm h.symm]
      exact CharTwo.add_self_eq_zero _
    · intro e he _ h
      have h' := ((hQ e).1 (Finset.mem_filter.1 he).1).2
      have : e.2 = e.1 := congrArg Prod.fst h
      rw [this] at h'
      simp [GridAdj] at h'
    · intro e he
      obtain ⟨he, h2⟩ := Finset.mem_filter.1 he
      obtain ⟨h1, h3⟩ := (hQ e).1 he
      exact Finset.mem_filter.2 ⟨(hQ _).2 ⟨h2, h3.symm⟩, h1⟩
    · intro e _; rfl
  rw [← Finset.sum_filter_add_sum_filter_not Q (fun e => e.2 ∈ P i), hin, zero_add] at h0
  rw [← h0]
  have hinj : Set.InjOn (fun j => (x i j, x j i)) (Finset.univ.filter (H.Adj i) : Finset W) := by
    intro j hj k hk h
    have hj := (Finset.mem_filter.1 hj).2
    have hk := (Finset.mem_filter.1 hk).2
    have h2 : x j i = x k i := (Prod.mk.inj h).2
    exact hM.disj _ _ _ (hM.mem _ _ hj.symm) (h2 ▸ hM.mem _ _ hk.symm)
  rw [← Finset.sum_image (f := χ) hinj]
  refine Finset.sum_subset ?_ ?_
  · intro e he
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 he
    have hj := (Finset.mem_filter.1 hj).2
    refine Finset.mem_filter.2 ⟨(hQ _).2 ⟨hM.mem _ _ hj, hM.adj _ _ hj⟩, fun h => ?_⟩
    exact hj.ne (hM.disj _ _ _ h (hM.mem _ _ hj.symm))
  · intro e he hne
    obtain ⟨heQ, h2⟩ := Finset.mem_filter.1 he
    obtain ⟨h1, h3⟩ := (hQ e).1 heQ
    have := hδ e.1 e.2 h3 (fun k hk => h2 (hM.disj _ _ _ hk.1 h1 ▸ hk.2)) (by
      rintro k l hkl ⟨e1, e2⟩
      obtain rfl : k = i := hM.disj _ _ _ (hM.mem _ _ hkl) (e1 ▸ h1)
      exact hne (Finset.mem_image.2 ⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hkl⟩,
        (Prod.ext e1 e2).symm⟩))
    simp only [χ]
    rw [this]
    exact CharTwo.add_self_eq_zero _

/-- If differences of vectors from a set of at most `|T|` vectors contain the standard basis
vectors of `T → ZMod 2`, there is a contradiction. -/
lemma too_few_vectors {T : Type*} [Fintype T] [DecidableEq T] (A : Finset (T → ZMod 2))
    (hA : A.card ≤ Fintype.card T) (hT : Nonempty T)
    (h : ∀ t, ∃ a ∈ A, ∃ b ∈ A, a + b = Pi.single t 1) : False := by
  classical
  obtain ⟨t₀⟩ := hT
  obtain ⟨a₀, ha₀, -⟩ := h t₀
  let A' : Finset (T → ZMod 2) := (A.erase a₀).image (· + a₀)
  have hA' : A'.card < Fintype.card T := by
    refine lt_of_le_of_lt Finset.card_image_le ?_
    rw [Finset.card_erase_of_mem ha₀]
    have := Finset.card_pos.2 ⟨a₀, ha₀⟩
    omega
  have hmem : ∀ a ∈ A, a + a₀ ∈ Submodule.span (ZMod 2) (A' : Set (T → ZMod 2)) := by
    intro a ha
    by_cases hne : a = a₀
    · rw [hne, show a₀ + a₀ = 0 from funext fun i => CharTwo.add_self_eq_zero _]
      exact Submodule.zero_mem _
    · exact Submodule.subset_span (Finset.mem_coe.2
        (Finset.mem_image.2 ⟨a, Finset.mem_erase.2 ⟨hne, ha⟩, rfl⟩))
  have htop : Submodule.span (ZMod 2) (A' : Set (T → ZMod 2)) = ⊤ := by
    rw [eq_top_iff, ← (Pi.basisFun (ZMod 2) T).span_eq, Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    obtain ⟨a, ha, b, hb, hab⟩ := h t
    rw [Pi.basisFun_apply, ← hab]
    have h1 := Submodule.add_mem _ (hmem a ha) (hmem b hb)
    have h2 : a + a₀ + (b + a₀) = a + b := by
      funext i
      have := CharTwo.add_self_eq_zero (a₀ i)
      simp only [Pi.add_apply]
      linear_combination this
    rwa [h2] at h1
  have h1 := finrank_span_finset_le_card (R := ZMod 2) A'
  rw [Set.finrank, htop, finrank_top, Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- **No grid model** of a graph `H` whose even subgraphs have at least `g` edges, if the cycle
space is large.  `tp t` are edges outside a spanning tree and `cyc t` the corresponding cycles. -/
theorem no_gridModel [Fintype W] [DecidableEq W] [DecidableRel H.Adj] {T : Type*} [Fintype T]
    [DecidableEq T] [Nonempty T] (tp : T → W × W) (cyc : T → Finset (W × W))
    (htp : ∀ t, H.Adj (tp t).1 (tp t).2) (hcyc : ∀ t, ∀ e ∈ cyc t, H.Adj e.1 e.2)
    (h0 : ∀ t (f : W → ZMod 2), ∑ e ∈ cyc t, (f e.1 + f e.2) = 0)
    (h1 : ∀ t s, ∑ e ∈ cyc t, (if e = tp s ∨ e.swap = tp s then (1 : ZMod 2) else 0) =
      if t = s then 1 else 0) (g : ℕ)
    (girth : ∀ χ : W → W → ZMod 2, (∀ i j, χ i j = χ j i) → (∀ i j, χ i j ≠ 0 → H.Adj i j) →
      (∀ i, ∑ j, χ i j = 0) → (∃ i j, χ i j ≠ 0) →
        2 * g ≤ (Finset.univ.filter fun e : W × W => χ e.1 e.2 ≠ 0).card)
    (count : 2 * (Finset.univ.filter fun e : W × W => H.Adj e.1 e.2).card <
      2 * g * (Fintype.card T + 1)) : ¬ GridModel H P x := by
  intro hM
  have hbase : ∀ i, ∃ b, (∃ j, H.Adj i j) → b ∈ P i := by
    intro i
    by_cases h : ∃ j, H.Adj i j
    · obtain ⟨j, hj⟩ := h
      exact ⟨x i j, fun _ => hM.mem i j hj⟩
    · exact ⟨(0, 0), fun h' => absurd h' h⟩
  choose base hbase using hbase
  -- a chain for every edge of the model
  have hchain : ∀ i j, ∃ c : ℤ × ℤ → ZMod 2, H.Adj i j → ∀ u v, GridAdj u v →
      (∀ k, ¬ (u ∈ P k ∧ v ∈ P k)) → c (faceA u v) + c (faceB u v) =
        uses (x i j) (x j i) u v + (onRay (base i) u v + onRay (base j) u v) := by
    intro i j
    by_cases h : H.Adj i j
    · obtain ⟨c, hc⟩ := walk_chain (hM.conn i _ (hbase i ⟨j, h⟩) _ (hM.mem i j h))
      obtain ⟨d, hd⟩ := walk_chain (hM.conn j _ (hbase j ⟨i, h.symm⟩) _ (hM.mem j i h.symm))
      refine ⟨fun f => c f + d f + sweep (x i j) (x j i) f, fun _ u v huv hP => ?_⟩
      have e1 := hc u v huv (hP i)
      have e2 := hd u v huv (hP j)
      have e3 := step_boundary (hM.adj i j h) huv
      have e4 := CharTwo.add_self_eq_zero (onRay (x i j) u v)
      have e5 := CharTwo.add_self_eq_zero (onRay (x j i) u v)
      linear_combination e1 + e2 + e3 + e4 + e5
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose c hc using hchain
  -- the vector of a square
  let C : ℤ × ℤ → T → ZMod 2 := fun f t => ∑ e ∈ cyc t, c e.1 e.2 f
  have hC : ∀ u v, GridAdj u v → (∀ k, ¬ (u ∈ P k ∧ v ∈ P k)) → ∀ t,
      C (faceA u v) t + C (faceB u v) t = ∑ e ∈ cyc t, uses (x e.1 e.2) (x e.2 e.1) u v := by
    intro u v huv hP t
    simp only [C]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun e he =>
      hc e.1 e.2 (hcyc t e he) u v huv hP, Finset.sum_add_distrib,
      h0 t fun i => onRay (base i) u v, add_zero]
  have hcross : ∀ i j, H.Adj i j → ∀ k, ¬ (x i j ∈ P k ∧ x j i ∈ P k) := fun i j h k hk =>
    h.ne ((hM.disj _ _ _ (hM.mem _ _ h) hk.1).trans (hM.disj _ _ _ (hM.mem _ _ h.symm) hk.2).symm)
  have hbasis : ∀ t, C (faceA (x (tp t).1 (tp t).2) (x (tp t).2 (tp t).1)) +
      C (faceB (x (tp t).1 (tp t).2) (x (tp t).2 (tp t).1)) = Pi.single t 1 := by
    intro t
    funext s
    rw [Pi.add_apply, hC _ _ (hM.adj _ _ (htp t)) (hcross _ _ (htp t)) s,
      Finset.sum_congr rfl fun e he => hM.uses_eq (hcyc s e he) (htp t), Pi.single_apply,
      ← h1 s t]
    rfl
  -- the boundary of a class of squares
  let χ : (T → ZMod 2) → W → W → ZMod 2 := fun a i j => if H.Adj i j then
    (if C (faceA (x i j) (x j i)) = a then 1 else 0) +
      (if C (faceB (x i j) (x j i)) = a then 1 else 0) else 0
  have hχ_ne : ∀ a i j, χ a i j ≠ 0 → H.Adj i j ∧
      (a = C (faceA (x i j) (x j i)) ∨ a = C (faceB (x i j) (x j i))) := by
    intro a i j h
    simp only [χ] at h
    split_ifs at h with h2 h3 h4 h4
    · exact ⟨h2, Or.inl h3.symm⟩
    · exact ⟨h2, Or.inl h3.symm⟩
    · exact ⟨h2, Or.inr h4.symm⟩
    · simp at h
    · simp at h
  have hχ_even : ∀ a i, ∑ j, χ a i j = 0 := by
    intro a i
    simp only [χ]
    rw [← Finset.sum_filter]
    refine hM.even (δ := fun f => if C f = a then 1 else 0) (fun u v huv hP hx => ?_) i
    have : C (faceA u v) = C (faceB u v) := by
      funext t
      have h2 := hC u v huv hP t
      rw [Finset.sum_eq_zero] at h2
      · rw [CharTwo.add_eq_zero] at h2; exact h2
      · intro e he
        refine ite_eq_right ?_
        rintro (⟨e1, e2⟩ | ⟨e1, e2⟩)
        · exact hx _ _ (hcyc t e he) ⟨e1.symm, e2.symm⟩
        · exact hx _ _ (hcyc t e he).symm ⟨e2.symm, e1.symm⟩
    simp only [this]
  have hχ_symm : ∀ a i j, χ a i j = χ a j i := by
    intro a i j
    by_cases h : H.Adj i j
    · simp only [χ, ite_eq_left h, ite_eq_left h.symm]
      rw [faceA_comm (x j i), faceB_comm (hM.adj i j h)]
    · simp only [χ, ite_eq_right h, ite_eq_right fun h' : H.Adj j i => h h'.symm]
  -- the classes that occur at the model edges
  let D : Finset (W × W) := Finset.univ.filter fun e : W × W => H.Adj e.1 e.2
  let A : Finset (T → ZMod 2) := (D.biUnion fun e =>
    {C (faceA (x e.1 e.2) (x e.2 e.1)), C (faceB (x e.1 e.2) (x e.2 e.1))}).filter
      fun a => ∃ i j, χ a i j ≠ 0
  have hcount : A.card * (2 * g) ≤ 2 * D.card := by
    calc A.card * (2 * g)
        ≤ ∑ a ∈ A, (Finset.univ.filter fun e : W × W => χ a e.1 e.2 ≠ 0).card := by
          rw [← smul_eq_mul]
          refine Finset.card_nsmul_le_sum _ _ _ fun a ha => ?_
          exact girth (χ a) (hχ_symm a) (fun i j h => (hχ_ne a i j h).1) (hχ_even a)
            (Finset.mem_filter.1 ha).2
      _ ≤ ∑ a ∈ A, (D.filter fun e => a = C (faceA (x e.1 e.2) (x e.2 e.1)) ∨
            a = C (faceB (x e.1 e.2) (x e.2 e.1))).card := by
          refine Finset.sum_le_sum fun a _ => Finset.card_le_card fun e he => ?_
          have := hχ_ne a _ _ (Finset.mem_filter.1 he).2
          exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, this.1⟩, this.2⟩
      _ = ∑ e ∈ D, (A.filter fun a => a = C (faceA (x e.1 e.2) (x e.2 e.1)) ∨
            a = C (faceB (x e.1 e.2) (x e.2 e.1))).card :=
          Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow _
      _ ≤ ∑ e ∈ D, 2 := by
          refine Finset.sum_le_sum fun e _ => ?_
          refine (Finset.card_le_card (t := {C (faceA (x e.1 e.2) (x e.2 e.1)),
            C (faceB (x e.1 e.2) (x e.2 e.1))}) fun a ha => ?_).trans Finset.card_le_two
          simpa using (Finset.mem_filter.1 ha).2
      _ = 2 * D.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hA : A.card ≤ Fintype.card T := by
    by_contra hlt
    have h2 : Fintype.card T + 1 ≤ A.card := by omega
    have h3 := Nat.mul_le_mul_right (2 * g) h2
    have h4 : 2 * g * (Fintype.card T + 1) = (Fintype.card T + 1) * (2 * g) := mul_comm _ _
    exact absurd (h3.trans hcount) (by rw [← h4]; exact not_le.2 count)
  refine too_few_vectors A hA inferInstance fun t => ?_
  have hne : C (faceA (x (tp t).1 (tp t).2) (x (tp t).2 (tp t).1)) ≠
      C (faceB (x (tp t).1 (tp t).2) (x (tp t).2 (tp t).1)) := by
    intro h
    have h2 := congrFun (hbasis t) t
    rw [h, Pi.add_apply, CharTwo.add_self_eq_zero, Pi.single_eq_same] at h2
    exact zero_ne_one h2
  have htD : tp t ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, htp t⟩
  refine ⟨_, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨tp t, htD, Finset.mem_insert_self _ _⟩,
    (tp t).1, (tp t).2, ?_⟩, _, Finset.mem_filter.2 ⟨Finset.mem_biUnion.2 ⟨tp t, htD,
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩, (tp t).1, (tp t).2, ?_⟩, hbasis t⟩
  · simp only [χ, ite_eq_left (htp t), ite_eq_right hne.symm]; simp
  · simp only [χ, ite_eq_left (htp t), ite_eq_right hne]; simp

/-- In an even matrix a row with a nonzero entry has a second one. -/
lemma exists_second [Fintype W] [DecidableEq W] {f : W → ZMod 2} (h : ∑ j, f j = 0) {j : W}
    (hj : f j ≠ 0) : ∃ k ≠ j, f k ≠ 0 := by
  by_contra hne
  push Not at hne
  rw [Finset.sum_eq_single j (fun k _ hk => hne k hk) (fun h => absurd (Finset.mem_univ _) h)] at h
  exact hj h

/-- Even subgraphs of a complete graph have at least three edges. -/
lemma girth_complete [Fintype W] [DecidableEq W] (χ : W → W → ZMod 2)
    (hs : ∀ i j, χ i j = χ j i) (hH : ∀ i j, χ i j ≠ 0 → i ≠ j) (he : ∀ i, ∑ j, χ i j = 0)
    (hne : ∃ i j, χ i j ≠ 0) :
    2 * 3 ≤ (Finset.univ.filter fun e : W × W => χ e.1 e.2 ≠ 0).card := by
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨k, hk, hik⟩ := exists_second (he i) hij
  obtain ⟨l, hl, hjl⟩ := exists_second (he j) (hs i j ▸ hij)
  have n1 := hH _ _ hij
  have n2 := hH _ _ hik
  have n3 := hH _ _ hjl
  have hsub : ({(i, j), (j, i), (i, k), (k, i), (j, l), (l, j)} : Finset (W × W)) ⊆
      Finset.univ.filter fun e : W × W => χ e.1 e.2 ≠ 0 := by
    intro e h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hij
    · exact hs i j ▸ hij
    · exact hik
    · exact hs i k ▸ hik
    · exact hjl
    · exact hs j l ▸ hjl
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  symm
  repeat rw [Finset.card_insert_of_notMem]
  · simp
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    clear hsub hs hH he hij hik hjl
    grind

/-- Even subgraphs of a bipartite graph have at least four edges. -/
lemma girth_bipartite [Fintype W] [DecidableEq W] (s : W → Bool) (χ : W → W → ZMod 2)
    (hs : ∀ i j, χ i j = χ j i) (hH : ∀ i j, χ i j ≠ 0 → s i ≠ s j) (he : ∀ i, ∑ j, χ i j = 0)
    (hne : ∃ i j, χ i j ≠ 0) :
    2 * 4 ≤ (Finset.univ.filter fun e : W × W => χ e.1 e.2 ≠ 0).card := by
  obtain ⟨i, j, hij⟩ := hne
  obtain ⟨k, hk, hik⟩ := exists_second (he i) hij
  obtain ⟨l, hl, hjl⟩ := exists_second (he j) (hs i j ▸ hij)
  obtain ⟨m, hm, hkm⟩ := exists_second (he k) (hs i k ▸ hik)
  have n1 := hH _ _ hij
  have n2 := hH _ _ hik
  have n3 := hH _ _ hjl
  have n4 := hH _ _ hkm
  have hlk : l ≠ k := by
    rintro rfl
    revert n1 n2 n3
    cases s i <;> cases s j <;> cases s l <;> simp
  have hsub : ({(i, j), (j, i), (i, k), (k, i), (j, l), (l, j), (k, m), (m, k)} :
      Finset (W × W)) ⊆ Finset.univ.filter fun e : W × W => χ e.1 e.2 ≠ 0 := by
    intro e h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hij
    · exact hs i j ▸ hij
    · exact hik
    · exact hs i k ▸ hik
    · exact hjl
    · exact hs j l ▸ hjl
    · exact hkm
    · exact hs k m ▸ hkm
  refine le_trans (le_of_eq ?_) (Finset.card_le_card hsub)
  symm
  repeat rw [Finset.card_insert_of_notMem]
  · simp
  all_goals
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or, not_and]
    clear hsub hs hH he hij hik hjl hkm
    grind

/-- A minor model in a grid with pendant vertices gives a grid model, if every vertex of the minor
has at least two neighbours. -/
lemma exists_gridModel [Fintype W] {B : Finset (ℤ × ℤ)} {Λ : Type*} {par : Λ → ℤ × ℤ}
    (hdeg : ∀ i, ∃ j k, j ≠ k ∧ H.Adj i j ∧ H.Adj i k)
    (h : KrillMinorClass.IsMinor H (pendantGrid B par)) : ∃ P x, GridModel H P x := by
  classical
  obtain ⟨Bs, hBs⟩ := h
  have hdis : ∀ i j v, v ∈ Bs i → v ∈ Bs j → i = j := by
    intro i j v hi hj
    by_contra hne
    exact Set.disjoint_left.1 (hBs.disjoint i j hne) hi hj
  have hadj : ∀ (l : Λ) (v : B ⊕ Λ), (pendantGrid B par).Adj (.inr l) v →
      ∃ Q : B, Q.1 = par l ∧ v = .inl Q := by
    rintro l (Q | l') h
    · exact ⟨Q, h, rfl⟩
    · exact h.elim
  -- a branch set with a pendant vertex contains the neighbour of this vertex
  have hleaf : ∀ i l, .inr l ∈ Bs i → ∃ Q : B, Q.1 = par l ∧ .inl Q ∈ Bs i := by
    intro i l hl
    by_cases h : ∃ b ∈ Bs i, b ∉ ({.inr l} : Set (B ⊕ Λ))
    · obtain ⟨a, -, ha, b, hb, -, hab⟩ :=
        ((KrillMinorClass.connected_iff_cut _ _).1 (hBs.connected i)).2 {.inr l} ⟨_, hl, rfl⟩ h
      rw [Set.mem_singleton_iff] at ha
      subst ha
      obtain ⟨Q, hQ, rfl⟩ := hadj l b hab
      exact ⟨Q, hQ, hb⟩
    · push Not at h
      obtain ⟨j, k, hjk, hj, hk⟩ := hdeg i
      obtain ⟨a, ha, b, hb, hab⟩ := hBs.edge i j hj
      obtain ⟨a', ha', b', hb', hab'⟩ := hBs.edge i k hk
      rw [Set.mem_singleton_iff.1 (h a ha)] at hab
      rw [Set.mem_singleton_iff.1 (h a' ha')] at hab'
      obtain ⟨Q, hQ, rfl⟩ := hadj l b hab
      obtain ⟨Q', hQ', rfl⟩ := hadj l b' hab'
      obtain rfl : Q = Q' := Subtype.ext (hQ.trans hQ'.symm)
      exact absurd (hdis _ _ _ hb hb') hjk
  let P : W → Finset (ℤ × ℤ) := fun i => B.filter fun p => ∃ h : p ∈ B, .inl ⟨p, h⟩ ∈ Bs i
  have hP : ∀ i (Q : B), .inl Q ∈ Bs i → Q.1 ∈ P i := fun i Q h =>
    Finset.mem_filter.2 ⟨Q.2, Q.2, h⟩
  have hedge : ∀ i j, H.Adj i j → ∃ e : (ℤ × ℤ) × (ℤ × ℤ), e.1 ∈ P i ∧ e.2 ∈ P j ∧
      GridAdj e.1 e.2 := by
    intro i j hij
    obtain ⟨u, hu, v, hv, huv⟩ := hBs.edge i j hij
    rcases u with Q | l
    · rcases v with Q' | l'
      · exact ⟨(Q.1, Q'.1), hP _ _ hu, hP _ _ hv, huv⟩
      · obtain ⟨Q', hQ', h⟩ := hleaf j l' hv
        obtain rfl : Q = Q' := Subtype.ext (Eq.trans (show Q.1 = par l' from huv) hQ'.symm)
        exact absurd (hdis _ _ _ hu h) hij.ne
    · obtain ⟨Q, hQ, rfl⟩ := hadj l v huv
      obtain ⟨Q', hQ', h⟩ := hleaf i l hu
      obtain rfl : Q = Q' := Subtype.ext (hQ.trans hQ'.symm)
      exact absurd (hdis _ _ _ h hv) hij.ne
  have hedge' : ∀ i j, ∃ e : (ℤ × ℤ) × (ℤ × ℤ), H.Adj i j → e.1 ∈ P i ∧ e.2 ∈ P j ∧
      GridAdj e.1 e.2 := by
    intro i j
    by_cases h : H.Adj i j
    · obtain ⟨e, he⟩ := hedge i j h; exact ⟨e, fun _ => he⟩
    · exact ⟨((0, 0), (0, 0)), fun h' => absurd h' h⟩
  choose e he using hedge'
  let r := Fintype.equivFin W
  let x : W → W → ℤ × ℤ := fun i j => if r i < r j then (e i j).1 else (e j i).2
  have hx : ∀ i j, r i < r j → x i j = (e i j).1 ∧ x j i = (e i j).2 := fun i j h =>
    ⟨ite_eq_left h, ite_eq_right h.asymm⟩
  have hr : ∀ i j, H.Adj i j → r i < r j ∨ r j < r i := fun i j h =>
    lt_or_gt_of_ne fun h' => h.ne (r.injective h')
  refine ⟨P, x, ?_, ?_, ?_, ?_⟩
  · intro i j p hi hj
    obtain ⟨-, _, hi⟩ := Finset.mem_filter.1 hi
    obtain ⟨-, _, hj⟩ := Finset.mem_filter.1 hj
    exact hdis _ _ _ hi hj
  · intro i a ha b hb
    obtain ⟨-, haB, ha⟩ := Finset.mem_filter.1 ha
    obtain ⟨-, hbB, hb⟩ := Finset.mem_filter.1 hb
    let pos : B ⊕ Λ → ℤ × ℤ := Sum.elim Subtype.val par
    by_contra hne
    obtain ⟨u, hu, huA, v, hv, hvA, huv⟩ :=
      ((KrillMinorClass.connected_iff_cut _ _).1 (hBs.connected i)).2
        {v | ReflTransGen (fun a b => a ∈ P i ∧ b ∈ P i ∧ GridAdj a b) a (pos v)}
        ⟨.inl ⟨a, haB⟩, ha, ReflTransGen.refl⟩ ⟨.inl ⟨b, hbB⟩, hb, hne⟩
    apply hvA
    rcases u with Q | l
    · rcases v with Q' | l'
      · exact ReflTransGen.tail huA ⟨hP _ _ hu, hP _ _ hv, huv⟩
      · have h : Q.1 = par l' := huv
        change ReflTransGen _ a (par l')
        rw [← h]; exact huA
    · obtain ⟨Q, hQ, rfl⟩ := hadj l v huv
      change ReflTransGen _ a Q.1
      rw [hQ]; exact huA
  · intro i j hij
    rcases hr i j hij with h | h
    · rw [(hx i j h).1]; exact (he i j hij).1
    · rw [(hx j i h).2]; exact (he j i hij.symm).2.1
  · intro i j hij
    rcases hr i j hij with h | h
    · rw [(hx i j h).1, (hx i j h).2]; exact (he i j hij).2.2
    · rw [(hx j i h).1, (hx j i h).2]; exact (he j i hij.symm).2.2.symm

end

section
variable {B : Finset (ℤ × ℤ)} {Λ : Type*} {par : Λ → ℤ × ℤ}

/-- **Grids with pendant vertices have no `K₅` minor.** -/
theorem not_isMinor_completeGraph :
    ¬ KrillMinorClass.IsMinor (⊤ : SimpleGraph (Fin 5)) (pendantGrid B par) := by
  intro h
  obtain ⟨P, x, hM⟩ := exists_gridModel (by decide) h
  let T := {p : Fin 4 × Fin 4 // p.1 < p.2}
  have : Nonempty T := ⟨⟨(0, 1), by decide⟩⟩
  refine no_gridModel (T := T) (fun t => (t.1.1.succ, t.1.2.succ))
    (fun t => {(0, t.1.1.succ), (t.1.1.succ, t.1.2.succ), (0, t.1.2.succ)})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 3
    (fun χ hs hH he hne => girth_complete χ hs (fun i j h => (hH i j h).ne) he hne)
    (by decide +kernel) hM

local instance : DecidableRel (completeBipartiteGraph (Fin 3) (Fin 3)).Adj := fun v w =>
  inferInstanceAs (Decidable (v.isLeft ∧ w.isRight ∨ v.isRight ∧ w.isLeft))

/-- **Grids with pendant vertices have no `K₃,₃` minor.** -/
theorem not_isMinor_completeBipartiteGraph :
    ¬ KrillMinorClass.IsMinor (completeBipartiteGraph (Fin 3) (Fin 3)) (pendantGrid B par) := by
  intro h
  obtain ⟨P, x, hM⟩ := exists_gridModel (by decide) h
  refine no_gridModel (T := Fin 2 × Fin 2) (fun t => (.inl t.1.succ, .inr t.2.succ))
    (fun t => {(.inl 0, .inr t.2.succ), (.inl 0, .inr 0), (.inl t.1.succ, .inr 0),
      (.inl t.1.succ, .inr t.2.succ)})
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) 4
    (fun χ hs hH he hne => girth_bipartite Sum.isLeft χ hs (fun i j h => ?_) he hne)
    (by decide +kernel) hM
  have := hH i j h
  rcases i with i | i <;> rcases j with j | j
  · exact absurd this (by simp)
  · simp
  · simp
  · exact absurd this (by simp)

end

end PlanarFanBlowups
