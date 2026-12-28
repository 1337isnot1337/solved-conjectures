import Conjectures.InterleavingConvexCurves.Blocks
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Order.IntermediateValue

/-!
# Interleaving sets on convex curves

Theorem 1 of the written proof, for every curve that meets each hyperplane in at most `q` points.
A convex curve in `ℝ^d` is the case `q = d`.
-/

open Real Set Filter Topology

namespace InterleavingConvexCurves

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `γ` is a continuous injective curve on the interval `T ⊆ ℝ`, and every hyperplane `f = 0`
contains at most `q` points of it. -/
structure CurveOfOrder (q : ℕ) (T : Set ℝ) (γ : ℝ → E) : Prop where
  interval : T.OrdConnected
  continuousOn : ContinuousOn γ T
  injOn : InjOn γ T
  hyperplane : ∀ f : E →ᵃ[ℝ] ℝ, f.linear ≠ 0 → (γ '' T ∩ {z | f z = 0}).encard ≤ q

/-- A convex curve in `ℝ^d`: every hyperplane contains at most `d` points of it. -/
def IsConvexCurve (d : ℕ) (T : Set ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin d)) : Prop :=
  CurveOfOrder d T γ

/-- The coordinates of an affine function on `ℝ^d`. -/
lemma affine_apply {d : ℕ} (f : EuclideanSpace ℝ (Fin d) →ᵃ[ℝ] ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    f z = f 0 + ∑ i, z i * f.linear (EuclideanSpace.single i 1) := by
  have h1 : f z = f.linear z + f 0 := by
    have := f.linear_apply_vsub z 0
    simp only [vsub_eq_sub, sub_zero] at this
    linarith
  have h2 : z = ∑ i, z i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h1, add_comm]
  congr 1
  conv_lhs => rw [h2, map_sum]
  simp

/-- `B` has a point in each open arc of the curve between consecutive points of `A`. -/
def MeetsArcs {F : Type*} (T : Set ℝ) (γ : ℝ → F) (A B : Set F) : Prop :=
  ∀ s ∈ T, ∀ t ∈ T, s < t → γ s ∈ A → γ t ∈ A → (∀ u ∈ Ioo s t, γ u ∉ A) →
    ∃ u ∈ Ioo s t, γ u ∈ B

/-- Two sets on the curve are interleaving if strictly between any two points of one of them there
is a point of the other. -/
def Interleaving {F : Type*} (T : Set ℝ) (γ : ℝ → F) (A B : Set F) : Prop :=
  A ⊆ γ '' T ∧ B ⊆ γ '' T ∧
  (∀ s ∈ T, ∀ t ∈ T, s < t → γ s ∈ A → γ t ∈ A → ∃ u ∈ Ioo s t, γ u ∈ B) ∧
  (∀ s ∈ T, ∀ t ∈ T, s < t → γ s ∈ B → γ t ∈ B → ∃ u ∈ Ioo s t, γ u ∈ A)

lemma Interleaving.meetsArcs {F : Type*} {T : Set ℝ} {γ : ℝ → F} {A B : Set F} (h : Interleaving T γ A B) :
    MeetsArcs T γ A B :=
  fun s hs t ht hst hsA htA _ => h.2.2.1 s hs t ht hst hsA htA

/-- Different sign changes occupy disjoint intervals of positions. -/
lemma changes_separated {n : ℕ} {a : Fin n → ℝ} {p p' : Fin n × Fin n} (hp : p ∈ changes a)
    (hp' : p' ∈ changes a) (h : p ≠ p') : p.2 ≤ p'.1 ∨ p'.2 ≤ p.1 := by
  obtain ⟨h1, h2, h3⟩ := mem_changes.1 hp
  obtain ⟨h1', h2', h3'⟩ := mem_changes.1 hp'
  have n1 : a p.1 ≠ 0 := fun h0 => by simp [h0] at h2
  have n2 : a p.2 ≠ 0 := fun h0 => by simp [h0] at h2
  have n1' : a p'.1 ≠ 0 := fun h0 => by simp [h0] at h2'
  have n2' : a p'.2 ≠ 0 := fun h0 => by simp [h0] at h2'
  rcases lt_trichotomy p.1 p'.1 with h4 | h4 | h4
  · exact Or.inl (not_lt.1 fun h5 => n1' (h3 _ h4 h5))
  · exfalso
    rcases lt_trichotomy p.2 p'.2 with h5 | h5 | h5
    · exact n2 (h3' _ (h4 ▸ h1) h5)
    · exact h (Prod.ext h4 h5)
    · exact n2' (h3 _ (h4 ▸ h1') h5)
  · exact Or.inr (not_lt.1 fun h5 => n1 (h3' _ h4 h5))

variable [FiniteDimensional ℝ E]

/-- A sequence of points in order along a curve of order `q` has order at most `q`. -/
lemma CurveOfOrder.orderAtMost {q : ℕ} {T : Set ℝ} {γ : ℝ → E} (h : CurveOfOrder q T γ) {n : ℕ}
    {t : Fin n → ℝ} (ht : Monotone t) (htT : ∀ i, t i ∈ T) : OrderAtMost q fun i => γ (t i) := by
  classical
  intro f
  by_cases hf : f.linear = 0
  · have hconst : ∀ z w, f z = f w := by
      intro z w
      have := f.linear_apply_vsub z w
      rw [hf] at this
      exact sub_eq_zero.1 this.symm
    have : changes (fun i => f (γ (t i))) = ∅ := by
      ext p
      simp only [mem_changes, Finset.notMem_empty, iff_false]
      rintro ⟨-, h1, -⟩
      rw [hconst (γ (t p.2)) (γ (t p.1))] at h1
      exact absurd h1 (not_lt.2 (mul_self_nonneg _))
    rw [signChanges, this]
    simp
  · have hcont : ContinuousOn (fun s => f (γ s)) T :=
      f.continuous_of_finiteDimensional.comp_continuousOn h.continuousOn
    have hzero : ∀ p ∈ changes (fun i => f (γ (t i))),
        ∃ z ∈ Ioo (t p.1) (t p.2), f (γ z) = 0 := by
      intro p hp
      obtain ⟨h1, h2, -⟩ := mem_changes.1 hp
      have hle : t p.1 ≤ t p.2 := ht h1.le
      have hsub : Icc (t p.1) (t p.2) ⊆ T := h.interval.out (htT _) (htT _)
      have hc := hcont.mono hsub
      have n1 : f (γ (t p.1)) ≠ 0 := fun h0 => by simp [h0] at h2
      have n2 : f (γ (t p.2)) ≠ 0 := fun h0 => by simp [h0] at h2
      have : ∃ z ∈ Icc (t p.1) (t p.2), f (γ z) = 0 := by
        rcases mul_neg_iff.1 h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
        · exact intermediate_value_Icc' hle hc ⟨h4.le, h3.le⟩
        · exact intermediate_value_Icc hle hc ⟨h3.le, h4.le⟩
      obtain ⟨z, hz, hz0⟩ := this
      refine ⟨z, ⟨lt_of_le_of_ne hz.1 ?_, lt_of_le_of_ne hz.2 ?_⟩, hz0⟩
      · rintro rfl; exact n1 hz0
      · rintro rfl; exact n2 hz0
    choose! z hz hz0 using hzero
    have hzT : ∀ p ∈ changes (fun i => f (γ (t i))), z p ∈ T := fun p hp =>
      h.interval.out (htT p.1) (htT p.2) (Ioo_subset_Icc_self (hz p hp))
    have hinj : Set.InjOn (fun p => γ (z p)) (changes fun i => f (γ (t i))) := by
      intro p hp p' hp' he
      by_contra hne
      have he' : z p = z p' := h.injOn (hzT p hp) (hzT p' hp') he
      have h1 := hz p hp
      have h2 := hz p' hp'
      rcases changes_separated hp hp' hne with h3 | h3
      · linarith [ht h3, h1.2, h2.1]
      · linarith [ht h3, h1.1, h2.2]
    have hsub : (fun p => γ (z p)) '' (changes fun i => f (γ (t i)) : Set (Fin n × Fin n))
        ⊆ γ '' T ∩ {w | f w = 0} := by
      rintro _ ⟨p, hp, rfl⟩
      exact ⟨⟨z p, hzT p hp, rfl⟩, hz0 p hp⟩
    have h1 := (Set.encard_le_encard hsub).trans (h.hyperplane f hf)
    rw [hinj.encard_image, Set.encard_coe_eq_coe_finsetCard] at h1
    exact_mod_cast h1

/-- Theorem 1 in terms of the parameters `a 0 < a 1 < ... < a (13q)` of the points of `A` and
sets `B` with exactly one point in each arc. -/
lemma CurveOfOrder.common_point_param {q : ℕ} (hq : 1 ≤ q) {T : Set ℝ} {γ : ℝ → E}
    (h : CurveOfOrder q T γ) (a : Fin (13 * q + 1) → ℝ) (ha : StrictMono a) (haT : ∀ k, a k ∈ T) :
    ∃ x ∈ convexHull ℝ (range fun k => γ (a k)), ∀ u : Fin (13 * q) → ℝ,
      (∀ k, u k ∈ Ioo (a k.castSucc) (a k.succ)) → x ∈ convexHull ℝ (range fun k => γ (u k)) := by
  classical
  let U := {u : Fin (13 * q) → ℝ // ∀ k, u k ∈ Ioo (a k.castSucc) (a k.succ)}
  let K : U → Set E := fun u => convexHull ℝ (range fun k => γ (u.1 k))
  have hsubT : ∀ k : Fin (13 * q), Ioo (a k.castSucc) (a k.succ) ⊆ T := fun k =>
    Ioo_subset_Icc_self.trans (h.interval.out (haT _) (haT _))
  -- the arcs are in order
  have horder : ∀ {k l : Fin (13 * q)} {s t : ℝ}, s ∈ Ioo (a k.castSucc) (a k.succ) →
      t ∈ Ioo (a l.castSucc) (a l.succ) → s ≤ t → k ≤ l := by
    intro k l s t hs ht hst
    by_contra hcon
    have h1 : l.succ ≤ k.castSucc := by
      rw [Fin.le_def]; simp only [Fin.val_succ, Fin.val_castSucc]
      have : (l : ℕ) < k := not_le.1 hcon
      omega
    linarith [ha.monotone h1, hs.1, ht.2]
  have hfin : ∀ F : Finset U, (⋂ u ∈ F, K u).Nonempty := by
    intro F
    let S : Finset ℝ := F.biUnion fun u => Finset.univ.image u.1
    have hS : ∀ s ∈ S, ∃ k : Fin (13 * q), s ∈ Ioo (a k.castSucc) (a k.succ) := by
      intro s hs
      obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hs
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hu
      exact ⟨k, u.2 k⟩
    let t : Fin S.card → ℝ := S.orderEmbOfFin rfl
    have htS : ∀ i, t i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
    choose β hβ using fun i => hS (t i) (htS i)
    have htm : Monotone t := (S.orderEmbOfFin rfl).monotone
    obtain ⟨p, hp⟩ := blocks_common_point hq (fun i => γ (t i))
      (h.orderAtMost htm fun i => hsubT _ (hβ i)) β
      (fun i j hij => horder (hβ i) (hβ j) (htm hij)) le_rfl
    refine ⟨p, Set.mem_iInter₂.2 fun u hu => ?_⟩
    refine convexHull_mono ?_ (hp {i | ∃ k, t i = u.1 k} fun k => ?_)
    · rintro _ ⟨i, ⟨k, hk⟩, rfl⟩
      exact ⟨k, by simp only [hk]⟩
    · have hk : u.1 k ∈ S :=
        Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_image_of_mem _ (Finset.mem_univ k)⟩
      have : u.1 k ∈ range t := by
        rw [Finset.range_orderEmbOfFin]; exact hk
      obtain ⟨i, hi⟩ := this
      refine ⟨i, ⟨k, hi⟩, ?_⟩
      have h1 := hβ i
      rw [hi] at h1
      exact le_antisymm (horder h1 (u.2 k) le_rfl) (horder (u.2 k) h1 le_rfl)
  have hcomp : ∀ u, IsCompact (K u) := fun u => (Set.finite_range _).isCompact_convexHull ℝ
  have hexu : ∀ k : Fin (13 * q), ∃ s, s ∈ Ioo (a k.castSucc) (a k.succ) := fun k =>
    nonempty_Ioo.2 (ha (Fin.castSucc_lt_succ))
  choose u0 hu0 using hexu
  obtain ⟨x, -, hx⟩ := (hcomp ⟨u0, hu0⟩).inter_iInter_nonempty K (fun u => (hcomp u).isClosed)
    fun F => by
      obtain ⟨p, hp⟩ := hfin (insert ⟨u0, hu0⟩ F)
      rw [Set.mem_iInter₂] at hp
      exact ⟨p, hp _ (Finset.mem_insert_self _ _),
        Set.mem_iInter₂.2 fun u hu => hp u (Finset.mem_insert_of_mem hu)⟩
  refine ⟨x, ?_, fun u hu => Set.mem_iInter.1 hx ⟨u, hu⟩⟩
  by_contra hxA
  obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((Set.finite_range fun k => γ (a k)).isCompact_convexHull ℝ).isClosed hxA
  have hnear : ∀ k : Fin (13 * q), ∃ s ∈ Ioo (a k.castSucc) (a k.succ), f (γ s) < c := by
    intro k
    have hlt : a k.castSucc < a k.succ := ha Fin.castSucc_lt_succ
    have h1 : ContinuousWithinAt (fun s => f (γ s)) (Ioo (a k.castSucc) (a k.succ))
        (a k.castSucc) :=
      (f.continuous.comp_continuousOn h.continuousOn _ (haT _)).mono (hsubT k)
    have h2 : f (γ (a k.castSucc)) < c := hf1 _ (subset_convexHull ℝ _ (mem_range_self _))
    have : (𝓝[Ioo (a k.castSucc) (a k.succ)] (a k.castSucc)).NeBot := left_nhdsWithin_Ioo_neBot hlt
    obtain ⟨s, hs1, hs2⟩ := ((h1.eventually_lt_const h2).and self_mem_nhdsWithin).exists
    exact ⟨s, hs2, hs1⟩
  choose u hu huc using hnear
  have h1 := Set.mem_iInter.1 hx ⟨u, hu⟩
  have h2 : K ⟨u, hu⟩ ⊆ {z | f z < c} :=
    convexHull_min (by rintro _ ⟨k, rfl⟩; exact huc k)
      (convex_halfSpace_lt f.toLinearMap.isLinear c)
  exact lt_asymm hf2 (h2 h1)

/-- **Theorem 1**, for curves that meet every hyperplane in at most `q ≥ 1` points. For every set
`A` of `13q + 1` points on the curve there is a point `x` in the convex hull of `A` that lies in the
convex hull of every set `B` of points on the curve with a point in each of the `13q` open arcs
between consecutive points of `A`. -/
theorem CurveOfOrder.exists_common_point {q : ℕ} (hq : 1 ≤ q) {T : Set ℝ} {γ : ℝ → E}
    (h : CurveOfOrder q T γ) (A : Finset E) (hA : (A : Set E) ⊆ γ '' T)
    (hcard : A.card = 13 * q + 1) :
    ∃ x ∈ convexHull ℝ (A : Set E), ∀ B ⊆ γ '' T, MeetsArcs T γ A B → x ∈ convexHull ℝ B := by
  classical
  have hA' : ∀ z ∈ A, ∃ t, t ∈ T ∧ γ t = z := fun z hz => hA hz
  choose! p hpT hp using hA'
  have hpinj : Set.InjOn p A := fun x hx y hy hxy => by rw [← hp x hx, ← hp y hy, hxy]
  set S : Finset ℝ := A.image p with hSdef
  have hS : S.card = 13 * q + 1 := by rw [Finset.card_image_of_injOn hpinj, hcard]
  let a : Fin (13 * q + 1) → ℝ := S.orderEmbOfFin hS
  have ha : StrictMono a := (S.orderEmbOfFin hS).strictMono
  have hrange : range a = S := S.range_orderEmbOfFin hS
  have haS : ∀ k, a k ∈ S := S.orderEmbOfFin_mem hS
  have haT : ∀ k, a k ∈ T := by
    intro k
    obtain ⟨z, hz, hzk⟩ := Finset.mem_image.1 (haS k)
    rw [← hzk]; exact hpT z hz
  have haA : ∀ k, γ (a k) ∈ A := by
    intro k
    obtain ⟨z, hz, hzk⟩ := Finset.mem_image.1 (haS k)
    rw [← hzk, hp z hz]; exact hz
  obtain ⟨x, hx, hx'⟩ := h.common_point_param hq a ha haT
  refine ⟨x, convexHull_mono (by rintro _ ⟨k, rfl⟩; exact haA k) hx, fun B _ hB => ?_⟩
  have hex : ∀ k : Fin (13 * q), ∃ s ∈ Ioo (a k.castSucc) (a k.succ), γ s ∈ B := by
    intro k
    refine hB _ (haT _) _ (haT _) (ha Fin.castSucc_lt_succ) (haA _) (haA _) fun s hs hsA => ?_
    have hsT : s ∈ T := h.interval.out (haT _) (haT _) (Ioo_subset_Icc_self hs)
    have h1 : p (γ s) = s := h.injOn (hpT _ hsA) hsT (hp _ hsA)
    have h2 : s ∈ range a := by
      rw [hrange, ← h1]; exact Finset.mem_image_of_mem p hsA
    obtain ⟨l, rfl⟩ := h2
    have h3 := ha.lt_iff_lt.1 hs.1
    have h4 := ha.lt_iff_lt.1 hs.2
    rw [Fin.lt_def] at h3 h4
    simp only [Fin.val_succ, Fin.val_castSucc] at h3 h4
    omega
  choose u hu huB using hex
  exact convexHull_mono (by rintro _ ⟨k, rfl⟩; exact huB k) (hx' u hu)

/-- **Theorem 1.** Let `γ` be a convex curve in `ℝ^d`, `d ≥ 1`, and let `A` be a set of `13d + 1`
points on it. There is a point `x` in the convex hull of `A` that lies in the convex hull of every
set `B` of points on the curve with a point in each open arc between consecutive points of `A`. -/
theorem convex_curve_common_point {d : ℕ} (hd : 1 ≤ d) {T : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsConvexCurve d T γ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ γ '' T)
    (hcard : A.card = 13 * d + 1) :
    ∃ x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))),
      ∀ B ⊆ γ '' T, MeetsArcs T γ A B → x ∈ convexHull ℝ B :=
  CurveOfOrder.exists_common_point hd h A hA hcard

/-- Theorem 1 for interleaving sets: the point `x` lies in the convex hull of every set `B`
interleaving with `A`, whatever its size. -/
theorem convex_curve_interleaving {d : ℕ} (hd : 1 ≤ d) {T : Set ℝ}
    {γ : ℝ → EuclideanSpace ℝ (Fin d)} (h : IsConvexCurve d T γ)
    (A : Finset (EuclideanSpace ℝ (Fin d))) (hA : (A : Set (EuclideanSpace ℝ (Fin d))) ⊆ γ '' T)
    (hcard : A.card = 13 * d + 1) :
    ∃ x ∈ convexHull ℝ (A : Set (EuclideanSpace ℝ (Fin d))),
      ∀ B, Interleaving T γ A B → x ∈ convexHull ℝ B := by
  obtain ⟨x, hx, hx'⟩ := convex_curve_common_point hd h A hA hcard
  exact ⟨x, hx, fun B hB => hx' B hB.2.1 hB.meetsArcs⟩

end InterleavingConvexCurves
