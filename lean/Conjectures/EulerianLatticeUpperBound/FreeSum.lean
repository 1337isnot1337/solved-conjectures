import Conjectures.EulerianLatticeUpperBound.Surface
import Mathlib.Algebra.Polynomial.Basic

/-!
# Free sums (Lemma 6), polygons, and the lattices of Theorem 2
-/

namespace EulerianLatticeUpperBound

open Finset

universe u

namespace EulerianLattice

/-! ### The elements below the top -/

/-- The elements different from the top. -/
abbrev Proper (L : EulerianLattice.{u}) : Type u := {x : L.carrier // x ≠ ⊤}

variable (L : EulerianLattice.{u})

instance : SemilatticeInf L.Proper :=
  Subtype.semilatticeInf fun _ _ hx _ h => hx (top_le_iff.1 (h ▸ inf_le_left))

lemma bot_ne_top (h : 1 ≤ L.topRank) : (⊥ : L.carrier) ≠ ⊤ := by
  intro h'
  have := (L.eq_top_iff_rank ⊥).1 h'
  rw [L.rank_bot] at this; omega

/-- The bottom element, if the rank is positive. -/
@[reducible] def properBot (h : 1 ≤ L.topRank) : OrderBot L.Proper where
  bot := ⟨⊥, L.bot_ne_top h⟩
  bot_le := fun _ => (bot_le : (⊥ : L.carrier) ≤ _)

noncomputable instance : Fintype L.Proper := by classical exact Subtype.fintype _
noncomputable instance : DecidableLE L.Proper := Classical.decRel _

lemma proper_rank_lt (x : L.Proper) : L.rank x.1 < L.topRank :=
  L.rank_strictMono (lt_top_iff_ne_top.2 x.2)

lemma ne_top_of_rank {x : L.carrier} (h : L.rank x < L.topRank) : x ≠ ⊤ := fun h' =>
  absurd ((L.eq_top_iff_rank x).1 h') h.ne

lemma sum_proper {R : Type*} [AddCommMonoid R] [DecidableEq L.carrier] (g : L.carrier → R) :
    ∑ z : L.Proper, g z.1 = ∑ z with z ≠ ⊤, g z :=
  (sum_subtype (univ.filter fun z : L.carrier => z ≠ ⊤) (by simp) g).symm

lemma proper_lower {x y : L.Proper} (h : x < y) :
    ∑ z with x ≤ z ∧ z ≤ y, sg (L.rank z.1) = 0 := by
  classical
  rw [sum_filter]
  refine (L.sum_proper fun z => if x.1 ≤ z ∧ z ≤ y.1 then sg (L.rank z) else 0).trans ?_
  rw [← sum_filter, filter_filter]
  refine Eq.trans (sum_congr ?_ fun _ _ => rfl) (L.sum_interval (x := x.1) (y := y.1) h)
  ext z
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨fun h' => y.2 (top_le_iff.1 (h' ▸ h.2)), h⟩⟩

lemma proper_upper (x : L.Proper) :
    ∑ z with x ≤ z, sg (L.rank z.1) = -sg L.topRank := by
  classical
  have h := L.sum_interval (x := x.1) (y := ⊤) (lt_top_iff_ne_top.2 x.2)
  have e : (univ.filter fun z => x.1 ≤ z ∧ z ≤ ⊤) =
      insert ⊤ (univ.filter fun z => z ≠ ⊤ ∧ x.1 ≤ z) := by
    ext z
    by_cases hz : z = ⊤ <;> simp [hz]
  rw [e, sum_insert (by simp)] at h
  rw [sum_filter]
  refine (L.sum_proper fun z => if x.1 ≤ z then sg (L.rank z) else 0).trans ?_
  rw [← sum_filter, filter_filter]
  unfold topRank
  linarith

/-! ### The generating function -/

/-- The sum of `t ^ rank x` over all `x ≠ ⊤`. -/
noncomputable def gen {R : Type*} [CommSemiring R] (t : R) : R := ∑ x : L.Proper, t ^ L.rank x.1

lemma card_rank (j : ℕ) (hj : j < L.topRank) :
    #{x : L.Proper | L.rank x.1 = j} = Nat.card {x : L.carrier // L.rank x = j} := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine card_bij (fun x _ => x.1) (by simp) (fun _ _ _ _ h => Subtype.ext h) ?_
  intro x hx
  have hx' := (mem_filter.1 hx).2
  exact ⟨⟨x, L.ne_top_of_rank (by omega)⟩, by simp [hx'], rfl⟩

lemma gen_eq {R : Type*} [CommSemiring R] (t : R) (h : 1 ≤ L.topRank) :
    L.gen t = 1 + ∑ i ∈ range (L.topRank - 1), (L.f i : R) * t ^ (i + 1) := by
  classical
  have hm : ∀ x ∈ (univ : Finset L.Proper), L.rank x.1 ∈ range (L.topRank - 1 + 1) := fun x _ => by
    have := L.proper_rank_lt x; rw [mem_range]; omega
  have hc : ∀ j ∈ range (L.topRank - 1 + 1), ∑ x : L.Proper with L.rank x.1 = j, t ^ L.rank x.1 =
      (Nat.card {x : L.carrier // L.rank x = j} : R) * t ^ j := by
    intro j hj
    rw [← L.card_rank j (by rw [mem_range] at hj; omega), ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  rw [gen, ← sum_fiberwise_of_maps_to hm, sum_congr rfl hc, sum_range_succ', add_comm]
  congr 1
  have : Nat.card {x : L.carrier // L.rank x = 0} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨⊥, L.rank_bot⟩⟩⟩
    have hz : ∀ x : L.carrier, L.rank x = 0 → x = ⊥ := fun x hx =>
      (L.eq_of_le_of_rank bot_le (by omega)).symm
    rw [hz _ a.2, hz _ b.2]
  rw [this]; simp

/-- The polynomial `F_L(z) = 1 + ∑ f_i z^(i+1)`, the sum over `0 ≤ i ≤ d - 1` for a lattice of
rank `d + 1`. -/
noncomputable def facePoly : Polynomial ℕ :=
  1 + ∑ i ∈ range (L.topRank - 1), Polynomial.C (L.f i) * Polynomial.X ^ (i + 1)

lemma facePoly_eq (h : 1 ≤ L.topRank) : L.facePoly = L.gen Polynomial.X := by
  rw [L.gen_eq _ h, facePoly]; simp

/-! ### The free sum -/

section FreeSum

variable (L₁ L₂ : EulerianLattice.{u})

lemma prod_sum (p : L₁.Proper → Prop) (q : L₂.Proper → Prop) (r : L₁.Proper × L₂.Proper → Prop)
    [DecidablePred p] [DecidablePred q] [DecidablePred r] (hr : ∀ z, r z ↔ p z.1 ∧ q z.2) :
    ∑ z with r z, sg (L₁.rank z.1.1 + L₂.rank z.2.1) =
      (∑ x with p x, sg (L₁.rank x.1)) * ∑ y with q y, sg (L₂.rank y.1) := by
  rw [sum_mul_sum, ← sum_product']
  refine sum_congr ?_ fun z _ => sg_add _ _
  ext z; simp [hr]

/-- The free sum: pairs of elements different from the tops, with the product order, and a new
top. -/
noncomputable def freeSum (h₁ : 1 ≤ L₁.topRank) (h₂ : 1 ≤ L₂.topRank) : EulerianLattice.{u} :=
  letI := L₁.properBot h₁
  letI := L₂.properBot h₂
  letI : DecidableLE (L₁.Proper × L₂.Proper) := Classical.decRel _
  EulerianLattice.ofProper (L₁.Proper × L₂.Proper)
    (fun z => L₁.rank z.1.1 + L₂.rank z.2.1) (L₁.topRank + L₂.topRank - 1)
    (by
      change L₁.rank ⊥ + L₂.rank ⊥ = 0
      rw [L₁.rank_bot, L₂.rank_bot])
    (by
      intro x y h
      rcases Prod.lt_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · exact add_lt_add_of_lt_of_le (L₁.rank_strictMono a) (L₂.rank_le b)
      · exact add_lt_add_of_le_of_lt (L₁.rank_le a) (L₂.rank_strictMono b))
    (by
      intro x
      have := L₁.proper_rank_lt x.1
      have := L₂.proper_rank_lt x.2
      omega)
    (by
      intro x y h hr
      by_cases e1 : x.1 = y.1
      · have h2 : x.2 < y.2 := lt_of_le_of_ne h.le.2 fun e => h.ne (Prod.ext e1 e)
        obtain ⟨z, z1, z2⟩ := L₂.exists_covBy (show x.2.1 < y.2.1 from h2)
        have r1 := L₂.rank_covBy _ _ z1
        have hz : z < y.2.1 := lt_of_le_of_ne z2 (by rintro rfl; rw [e1] at hr; omega)
        refine ⟨(y.1, ⟨z, (hz.trans_le le_top).ne⟩), ?_, ?_⟩
        · exact Prod.lt_iff.2 (Or.inr ⟨e1.le, z1.lt⟩)
        · exact Prod.lt_iff.2 (Or.inr ⟨le_rfl, hz⟩)
      · have h1 : x.1 < y.1 := lt_of_le_of_ne h.le.1 e1
        by_cases e2 : x.2 = y.2
        · obtain ⟨z, z1, z2⟩ := L₁.exists_covBy (show x.1.1 < y.1.1 from h1)
          have r1 := L₁.rank_covBy _ _ z1
          have hz : z < y.1.1 := lt_of_le_of_ne z2 (by rintro rfl; rw [e2] at hr; omega)
          refine ⟨(⟨z, (hz.trans_le le_top).ne⟩, y.2), ?_, ?_⟩
          · exact Prod.lt_iff.2 (Or.inl ⟨z1.lt, e2.le⟩)
          · exact Prod.lt_iff.2 (Or.inl ⟨hz, le_rfl⟩)
        · refine ⟨(x.1, y.2), ?_, ?_⟩
          · exact Prod.lt_iff.2 (Or.inr ⟨le_rfl, lt_of_le_of_ne h.le.2 e2⟩)
          · exact Prod.lt_iff.2 (Or.inl ⟨h1, le_rfl⟩))
    (by
      intro x hr
      have t1 := L₁.proper_rank_lt x.1
      have t2 := L₂.proper_rank_lt x.2
      by_cases h : L₁.rank x.1.1 + 1 < L₁.topRank
      · obtain ⟨z, z1, -⟩ := L₁.exists_covBy (lt_top_iff_ne_top.2 x.1.2)
        have r1 := L₁.rank_covBy _ _ z1
        exact ⟨(⟨z, L₁.ne_top_of_rank (by omega)⟩, x.2), Prod.lt_iff.2 (Or.inl ⟨z1.lt, le_rfl⟩)⟩
      · obtain ⟨z, z1, -⟩ := L₂.exists_covBy (lt_top_iff_ne_top.2 x.2.2)
        have r1 := L₂.rank_covBy _ _ z1
        exact ⟨(x.1, ⟨z, L₂.ne_top_of_rank (by omega)⟩), Prod.lt_iff.2 (Or.inr ⟨le_rfl, z1.lt⟩)⟩)
    (by
      intro x y h
      rw [prod_sum L₁ L₂ (fun z => x.1 ≤ z ∧ z ≤ y.1) (fun z => x.2 ≤ z ∧ z ≤ y.2) _
        fun z => ⟨fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩, fun h => ⟨⟨h.1.1, h.2.1⟩, h.1.2, h.2.2⟩⟩]
      rcases Prod.lt_iff.1 h with ⟨a, b⟩ | ⟨a, b⟩
      · rw [L₁.proper_lower a, zero_mul]
      · rw [L₂.proper_lower b, mul_zero])
    (by
      intro x
      rw [prod_sum L₁ L₂ (fun z => x.1 ≤ z) (fun z => x.2 ≤ z) (fun z => x ≤ z) fun z => Iff.rfl,
        L₁.proper_upper, L₂.proper_upper, neg_mul_neg, ← sg_add]
      obtain ⟨n, hn⟩ : ∃ n, L₁.topRank + L₂.topRank = n + 1 := ⟨L₁.topRank + L₂.topRank - 1, by omega⟩
      rw [hn, sg_succ]; simp)

variable {L₁ L₂} (h₁ : 1 ≤ L₁.topRank) (h₂ : 1 ≤ L₂.topRank)

lemma freeSum_topRank : (freeSum L₁ L₂ h₁ h₂).topRank = L₁.topRank + L₂.topRank - 1 := rfl

lemma freeSum_f (i : ℕ) (hi : i + 1 < L₁.topRank + L₂.topRank - 1) : (freeSum L₁ L₂ h₁ h₂).f i =
    #{z : L₁.Proper × L₂.Proper | L₁.rank z.1.1 + L₂.rank z.2.1 = i + 1} := by
  let := L₁.properBot h₁
  let := L₂.properBot h₂
  let : DecidableLE (L₁.Proper × L₂.Proper) := Classical.decRel _
  exact ofProper_f _ _ _ _ _ _ _ _ _ _ i hi

/-- Generating functions multiply. -/
lemma freeSum_gen {R : Type*} [CommSemiring R] (t : R) :
    (freeSum L₁ L₂ h₁ h₂).gen t = L₁.gen t * L₂.gen t := by
  classical
  have h3 : (freeSum L₁ L₂ h₁ h₂).topRank = L₁.topRank + L₂.topRank - 1 := rfl
  have hprod : L₁.gen t * L₂.gen t =
      ∑ z : L₁.Proper × L₂.Proper, t ^ (L₁.rank z.1.1 + L₂.rank z.2.1) := by
    rw [gen, gen, sum_mul_sum, ← sum_product', univ_product_univ]
    exact sum_congr rfl fun z _ => (pow_add _ _ _).symm
  have hm : ∀ z ∈ (univ : Finset (L₁.Proper × L₂.Proper)), L₁.rank z.1.1 + L₂.rank z.2.1 ∈
      range (L₁.topRank + L₂.topRank - 1 - 1 + 1) := fun z _ => by
    have := L₁.proper_rank_lt z.1; have := L₂.proper_rank_lt z.2; rw [mem_range]; omega
  rw [gen_eq _ _ (by omega), hprod, ← sum_fiberwise_of_maps_to hm, sum_range_succ', add_comm, h3]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    rw [freeSum_f h₁ h₂ j (by rw [mem_range] at hj; omega), ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun x hx => by rw [(mem_filter.1 hx).2]
  · have : (univ.filter fun z : L₁.Proper × L₂.Proper => L₁.rank z.1.1 + L₂.rank z.2.1 = 0) =
        {(⟨⊥, L₁.bot_ne_top h₁⟩, ⟨⊥, L₂.bot_ne_top h₂⟩)} := by
      ext z
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · intro h
        refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
        · exact (L₁.eq_of_le_of_rank bot_le (by omega)).symm
        · exact (L₂.eq_of_le_of_rank bot_le (by omega)).symm
      · rintro rfl; simp [rank_bot]
    rw [this]; simp [rank_bot]

/-- **Lemma 6.** The free sum of Eulerian lattices of ranks `d₁ + 1` and `d₂ + 1` has rank
`d₁ + d₂ + 1`, and the polynomials `F` multiply.  That it is an Eulerian lattice is part of the
definition of `freeSum`. -/
theorem lemma_6 (d₁ d₂ : ℕ) (e₁ : L₁.topRank = d₁ + 1) (e₂ : L₂.topRank = d₂ + 1) :
    (freeSum L₁ L₂ h₁ h₂).topRank = d₁ + d₂ + 1 ∧
      (freeSum L₁ L₂ h₁ h₂).facePoly = L₁.facePoly * L₂.facePoly := by
  have h : (freeSum L₁ L₂ h₁ h₂).topRank = d₁ + d₂ + 1 := by rw [freeSum_topRank]; omega
  refine ⟨h, ?_⟩
  rw [facePoly_eq _ (by omega), facePoly_eq _ h₁, facePoly_eq _ h₂, freeSum_gen]

/-- The number of facets of a free sum. -/
lemma freeSum_facets (d₁ d₂ : ℕ) (e₁ : L₁.topRank = d₁ + 2) (e₂ : L₂.topRank = d₂ + 2) :
    (freeSum L₁ L₂ h₁ h₂).f (d₁ + d₂ + 1) = L₁.f d₁ * L₂.f d₂ := by
  classical
  rw [freeSum_f h₁ h₂ _ (by omega), f, f, ← L₁.card_rank _ (by omega), ← L₂.card_rank _ (by omega),
    ← card_product]
  congr 1
  ext z
  have := L₁.proper_rank_lt z.1
  have := L₂.proper_rank_lt z.2
  simp only [mem_filter, mem_univ, true_and, mem_product]
  omega

end FreeSum

end EulerianLattice

/-! ### Complexes with the Euler characteristic of a sphere, and polygons -/

/-- Adding a top to a closed Eulerian complex with the Euler characteristic of a sphere. -/
noncomputable def EulerianComplex.addTop {D : ℕ} (M : EulerianComplex D)
    (h : M.chi = 1 + (-1) ^ D) : EulerianLattice.{0} :=
  EulerianLattice.ofProper M.carrier M.rank (D + 2) M.rank_bot M.rank_strictMono
    (fun x => by have := M.rank_le x; omega) M.gap
    (by
      intro x hx
      obtain ⟨y, h1, h2⟩ := M.pure x
      exact ⟨y, lt_of_le_of_ne h1 (by rintro rfl; omega)⟩)
    M.lower
    (by
      intro x
      by_cases hx : x = ⊥
      · subst hx
        have e0 : (univ.filter fun z : M.carrier => ⊥ ≤ z) =
            insert ⊥ (univ.filter fun z => z ≠ ⊥) := by
          ext z
          by_cases hz : z = ⊥ <;> simp [hz]
        rw [e0, sum_insert (by simp), M.sum_nonbot, h, M.rank_bot]
        simp only [sg, pow_add]; ring
      · rw [M.upper x hx, sg_succ (D + 1), neg_neg])

lemma EulerianComplex.addTop_f {D : ℕ} (M : EulerianComplex D) (h : M.chi = 1 + (-1) ^ D)
    (i : ℕ) (hi : i ≤ D) : (M.addTop h).f i = M.f i :=
  EulerianLattice.ofProper_f _ _ _ _ _ _ _ _ _ _ i (by omega)

section Polygon

variable (p : ℕ) [NeZero p]

/-- The edge between the vertices `i` and `i + 1` of a polygon. -/
def edge (i : ZMod p) : Finset (ZMod p) := {i, i + 1}

/-- The edges of a polygon with vertices `ZMod p`. -/
def edges : Finset (Finset (ZMod p)) := univ.image (edge p)

variable {p}

omit [NeZero p] in
lemma one_ne (hp : 3 ≤ p) : (1 : ZMod p) ≠ 0 := by
  have := (ZMod.natCast_eq_zero_iff 1 p).not.2 (by intro h; have := Nat.le_of_dvd (by omega) h; omega)
  simpa using this

omit [NeZero p] in
lemma two_ne (hp : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  have := (ZMod.natCast_eq_zero_iff 2 p).not.2 (by intro h; have := Nat.le_of_dvd (by omega) h; omega)
  simpa using this

omit [NeZero p] in
lemma edge_card (hp : 3 ≤ p) (i : ZMod p) : #(edge p i) = 2 :=
  card_pair (by simpa using one_ne hp)

omit [NeZero p] in
lemma edge_inj (hp : 3 ≤ p) : Function.Injective (edge p) := by
  intro i j h
  have h1 : i ∈ edge p j := h ▸ mem_insert_self _ _
  have h2 : i + 1 ∈ edge p j := h ▸ mem_insert_of_mem (mem_singleton_self _)
  simp only [edge, mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1
  · exact h1
  · exfalso
    rcases h2 with h2 | h2
    · apply two_ne hp
      linear_combination h2 - h1
    · apply one_ne hp
      linear_combination h2 - h1

lemma edges_two (hp : 3 ≤ p) : ∀ t ∈ edges p, #t = 2 := by
  intro t ht
  obtain ⟨i, -, rfl⟩ := mem_image.1 ht
  exact edge_card hp i

lemma polygonData (hp : 3 ≤ p) : SimplicialData (ZMod p) 1 (closure (edges p)) where
  down := by
    intro S hS R hR
    obtain ⟨t, h, h'⟩ := mem_closure.1 hS
    exact mem_closure.2 ⟨t, h, hR.trans h'⟩
  empty := mem_closure.2 ⟨edge p 0, mem_image_of_mem _ (mem_univ _), empty_subset _⟩
  pure := by
    intro S hS
    obtain ⟨t, h, h'⟩ := mem_closure.1 hS
    exact ⟨t, mem_closure.2 ⟨t, h, Subset.rfl⟩, h', edges_two hp t h⟩
  upper := by
    intro S hS h0
    have hN : ∀ S ∈ closure (edges p), #S ≤ 2 := fun S hS => by
      obtain ⟨t, h, h'⟩ := mem_closure.1 hS
      exact edges_two hp t h ▸ card_le_card h'
    have hpos := card_pos.2 (nonempty_iff_ne_empty.2 h0)
    have hle := hN S hS
    have hself := star_self hS
    rw [sum_star 2 hN S]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    rw [star_lt hpos]
    have hcase : #S = 1 ∨ #S = 2 := by omega
    rcases hcase with h | h
    · rw [h] at hself
      obtain ⟨v, rfl⟩ := card_eq_one.1 h
      have e : (edges p).filter (fun t => {v} ⊆ t) = {edge p v, edge p (v - 1)} := by
        ext t
        simp only [edges, mem_filter, mem_image, mem_univ, true_and, singleton_subset_iff,
          mem_insert, mem_singleton]
        constructor
        · rintro ⟨⟨i, rfl⟩, h⟩
          simp only [edge, mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact Or.inl rfl
          · right; rw [add_sub_cancel_right]
        · rintro (rfl | rfl)
          · exact ⟨⟨_, rfl⟩, mem_insert_self _ _⟩
          · exact ⟨⟨_, rfl⟩, by simp [edge]⟩
      rw [hself, star_top (edges_two hp), e, card_pair]
      · simp [sg]
      · intro h
        have := edge_inj hp h
        apply one_ne hp
        linear_combination this
    · rw [h] at hself
      rw [star_lt (by omega : 1 < #S), hself]
      simp [sg]

lemma polygon_f (hp : 3 ≤ p) : (EulerianComplex.ofFaces (polygonData hp)).f 0 = p ∧
    (EulerianComplex.ofFaces (polygonData hp)).f 1 = p := by
  simp only [EulerianComplex.ofFaces_f]
  constructor
  · have e : (closure (edges p)).filter (fun S => #S = 0 + 1) =
        (univ : Finset (ZMod p)).image fun v => {v} := by
      ext S
      simp only [mem_filter, mem_closure, zero_add, card_eq_one, mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨-, v, rfl⟩; exact ⟨v, rfl⟩
      · rintro ⟨v, rfl⟩
        exact ⟨⟨_, mem_image_of_mem (edge p) (mem_univ v), by simp [edge]⟩, _, rfl⟩
    rw [e, card_image_of_injective _ singleton_injective]
    simp [ZMod.card]
  · have := star_top (T := edges p) (edges_two hp) ∅
    simp only [empty_subset, true_and, filter_true] at this
    norm_num
    rw [this, edges, card_image_of_injective _ (edge_inj hp)]
    simp [ZMod.card]

end Polygon

/-- The face lattice of a polygon with `p` vertices. -/
lemma exists_polygon (p : ℕ) (hp : 3 ≤ p) :
    ∃ Q : EulerianLattice.{0}, Q.topRank = 3 ∧ Q.f 0 = p ∧ Q.f 1 = p := by
  have : NeZero p := ⟨by omega⟩
  obtain ⟨h0, h1⟩ := polygon_f hp
  have hc : (EulerianComplex.ofFaces (polygonData hp)).chi = 1 + (-1) ^ 1 := by
    simp [EulerianComplex.chi, sum_range_succ, h0, h1]
  exact ⟨EulerianComplex.addTop _ hc, rfl, by rw [EulerianComplex.addTop_f _ _ _ (by omega), h0],
    by rw [EulerianComplex.addTop_f _ _ _ (by omega), h1]⟩

/-! ### Iterated free sums -/

/-- The free sum of `a ≥ 1` copies of `L₀` and `b` copies of `Q`. -/
lemma exists_sum (L₀ Q : EulerianLattice.{0}) (h₀ : L₀.topRank = 6) (hQ : Q.topRank = 3)
    (a b : ℕ) : ∃ L : EulerianLattice.{0}, L.topRank = 5 * (a + 1) + 2 * b + 1 ∧
      L.f (5 * (a + 1) + 2 * b - 1) = L₀.f 4 ^ (a + 1) * Q.f 1 ^ b ∧
      ∀ t : ℝ, L.gen t = L₀.gen t ^ (a + 1) * Q.gen t ^ b := by
  induction b with
  | zero =>
    induction a with
    | zero => exact ⟨L₀, h₀, by simp, by simp⟩
    | succ a ih =>
      obtain ⟨L, h1, h2, h3⟩ := ih
      refine ⟨EulerianLattice.freeSum L L₀ (by omega) (by omega), ?_, ?_, ?_⟩
      · rw [EulerianLattice.freeSum_topRank]; omega
      · have := EulerianLattice.freeSum_facets (L₁ := L) (L₂ := L₀) (by omega) (by omega)
          (5 * (a + 1) - 1) 4 (by omega) h₀
        rw [show 5 * (a + 1 + 1) + 2 * 0 - 1 = 5 * (a + 1) - 1 + 4 + 1 by omega, this]
        rw [show 5 * (a + 1) + 2 * 0 - 1 = 5 * (a + 1) - 1 by omega] at h2
        rw [h2]; ring
      · intro t; rw [EulerianLattice.freeSum_gen, h3]; ring
  | succ b ih =>
    obtain ⟨L, h1, h2, h3⟩ := ih
    refine ⟨EulerianLattice.freeSum L Q (by omega) (by omega), ?_, ?_, ?_⟩
    · rw [EulerianLattice.freeSum_topRank]; omega
    · have := EulerianLattice.freeSum_facets (L₁ := L) (L₂ := Q) (by omega) (by omega)
        (5 * (a + 1) + 2 * b - 1) 1 (by omega) hQ
      rw [show 5 * (a + 1) + 2 * (b + 1) - 1 = 5 * (a + 1) + 2 * b - 1 + 1 + 1 by omega, this, h2]
      ring
    · intro t; rw [EulerianLattice.freeSum_gen, h3]; ring

lemma f_mul_pow_le (L : EulerianLattice.{0}) (j : ℕ) (hj : j + 1 < L.topRank) (t : ℝ)
    (ht : 0 ≤ t) : (L.f j : ℝ) * t ^ (j + 1) ≤ L.gen t := by
  rw [L.gen_eq t (by omega)]
  have h := single_le_sum (f := fun i => (L.f i : ℝ) * t ^ (i + 1))
    (fun i _ => by positivity) (mem_range.2 (by omega : j < L.topRank - 1))
  linarith

/-- The lattices used for Theorem 2: for `d = 5 a + 2 b` with `a ≥ 1` and `s = ⌊d / 2⌋`, the
quotient `f_{s-1} / f_{d-1}` is arbitrarily small. -/
lemma exists_small (a b : ℕ) (ha : 1 ≤ a) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : EulerianLattice.{0}, L.topRank = 5 * a + 2 * b + 1 ∧
      (L.f ((5 * a + 2 * b) / 2 - 1) : ℝ) ≤ δ * L.f (5 * a + 2 * b - 1) := by
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  -- the parameter `t`
  obtain ⟨t, t0, t1, tδ⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ 14 ^ (a + 1) * 3 ^ b * t ≤ δ := by
    set C : ℝ := 14 ^ (a + 1) * 3 ^ b with hC
    have hC0 : 0 < C := by positivity
    refine ⟨min 1 (δ / C), by positivity, min_le_left _ _, ?_⟩
    calc C * min 1 (δ / C) ≤ C * (δ / C) := by gcongr; exact min_le_right _ _
      _ = δ := by field_simp
  obtain ⟨L₀, r0, c1, c2, c3, c4, c5⟩ := lemma_5 (t ^ 3) (by positivity)
  obtain ⟨p, hp⟩ := exists_nat_ge (1 / t)
  obtain ⟨Q, q0, q1, q2⟩ := exists_polygon (p + 3) (by omega)
  obtain ⟨L, l0, l1, l2⟩ := exists_sum L₀ Q r0 q0 a b
  have hpt : 1 ≤ ((p + 3 : ℕ) : ℝ) * t := by
    rw [div_le_iff₀ t0] at hp
    push_cast; nlinarith
  set c : ℝ := (L₀.f 4 : ℝ) with hc
  set P : ℝ := ((p + 3 : ℕ) : ℝ) with hP
  have hc0 : 0 ≤ c := by positivity
  have hfacets : (L.f (5 * (a + 1) + 2 * b - 1) : ℝ) = c ^ (a + 1) * P ^ b := by
    rw [l1, q2]; push_cast; rw [hP, hc]; push_cast; ring
  have gL : L₀.gen t ≤ 14 * (c * t ^ 3) := by
    rw [L₀.gen_eq t (by omega), r0]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    have ht2 : t ^ 2 ≤ 1 := pow_le_one₀ t0.le t1
    have ht3 : 0 ≤ t ^ 3 := by positivity
    have e0 : (L₀.f 0 : ℝ) * t ≤ t ^ 3 * c := by
      calc (L₀.f 0 : ℝ) * t ≤ L₀.f 0 * 1 := by gcongr
        _ ≤ t ^ 3 * c := by rw [mul_one]; exact c2
    have e1 : (L₀.f 1 : ℝ) * t ^ 2 ≤ t ^ 3 * c := by
      calc (L₀.f 1 : ℝ) * t ^ 2 ≤ L₀.f 1 * 1 := by gcongr
        _ ≤ t ^ 3 * c := by rw [mul_one]; exact c3
    have e2 : (L₀.f 2 : ℝ) * t ^ 3 ≤ 5 * c * t ^ 3 := by gcongr
    have e3 : (L₀.f 3 : ℝ) * t ^ 4 ≤ 5 * c * t ^ 3 := by
      have := pow_le_pow_of_le_one t0.le t1 (by omega : 3 ≤ 4)
      gcongr
    have e4 : c * t ^ 5 ≤ c * t ^ 3 := by
      have := pow_le_pow_of_le_one t0.le t1 (by omega : 3 ≤ 5)
      gcongr
    norm_num
    linarith
  have gQ : Q.gen t ≤ 3 * (P * t) := by
    rw [Q.gen_eq t (by omega), q0]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, q1, q2]
    rw [← hP]
    have e2 : P * t ^ 2 ≤ P * t := by
      have := pow_le_pow_of_le_one t0.le t1 (by omega : 1 ≤ 2)
      rw [pow_one] at this
      gcongr
    norm_num
    linarith
  have g0 : 0 ≤ L₀.gen t := sum_nonneg fun x _ => by positivity
  have g1 : 0 ≤ Q.gen t := sum_nonneg fun x _ => by positivity
  refine ⟨L, l0, ?_⟩
  set s := (5 * (a + 1) + 2 * b) / 2 with hs
  have hs1 : s - 1 + 1 = s := by omega
  have h := f_mul_pow_le L (s - 1) (by omega) t t0.le
  rw [hs1, l2] at h
  have h' : (L.f (s - 1) : ℝ) * t ^ s ≤ (δ * (c ^ (a + 1) * P ^ b)) * t ^ s := by
    calc (L.f (s - 1) : ℝ) * t ^ s ≤ L₀.gen t ^ (a + 1) * Q.gen t ^ b := h
      _ ≤ (14 * (c * t ^ 3)) ^ (a + 1) * (3 * (P * t)) ^ b := by gcongr
      _ = 14 ^ (a + 1) * 3 ^ b * (c ^ (a + 1) * P ^ b) * t ^ (3 * (a + 1) + b) := by
          rw [mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
      _ ≤ 14 ^ (a + 1) * 3 ^ b * (c ^ (a + 1) * P ^ b) * t ^ (s + 1) := by
          have := pow_le_pow_of_le_one t0.le t1 (by omega : s + 1 ≤ 3 * (a + 1) + b)
          gcongr
      _ = (14 ^ (a + 1) * 3 ^ b * t) * (c ^ (a + 1) * P ^ b) * t ^ s := by ring
      _ ≤ δ * (c ^ (a + 1) * P ^ b) * t ^ s := by gcongr
  rw [hfacets]
  exact le_of_mul_le_mul_right h' (by positivity)

end EulerianLatticeUpperBound
