import Conjectures.AmenableNonElementaryGroup.Means
import Mathlib.Algebra.BigOperators.Field
import Mathlib.GroupTheory.Index

/-!
# Orbit averages and almost invariant vectors

If `m` is a `G`-invariant mean on `X` and `S` is a subgroup with finite orbits on `X`, then
`f ↦ m (oavg S f)` averages over the orbits of `S`.  It takes the same value for commensurable
subgroups (`mean_oavg_eq_of_le`), and it is again a `G`-invariant mean (`mean_oavg_smul`).
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

section Orbits

variable {G X : Type*} [Group G] [MulAction G X]

/-- `S` has finite orbits on `X`. -/
def FinOrb (S : Subgroup G) (X : Type*) [MulAction G X] : Prop :=
  ∀ x : X, (MulAction.orbit S x).Finite

open Classical in
/-- The orbit of `x` as a finite set (empty if the orbit is infinite). -/
noncomputable def orb (S : Subgroup G) (x : X) : Finset X :=
  if h : (MulAction.orbit S x).Finite then h.toFinset else ∅

theorem mem_orb {S : Subgroup G} (hS : FinOrb S X) {x y : X} :
    y ∈ orb S x ↔ ∃ s ∈ S, s • x = y := by
  rw [orb, dite_eq_left (hS x), Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
  exact ⟨fun ⟨s, h⟩ => ⟨s, s.2, h⟩, fun ⟨s, hs, h⟩ => ⟨⟨s, hs⟩, h⟩⟩

theorem self_mem_orb {S : Subgroup G} (hS : FinOrb S X) (x : X) : x ∈ orb S x :=
  (mem_orb hS).2 ⟨1, S.one_mem, one_smul _ _⟩

theorem FinOrb.mono {S T : Subgroup G} (hT : FinOrb T X) (h : S ≤ T) : FinOrb S X := fun x =>
  (hT x).subset (by rintro _ ⟨s, rfl⟩; exact ⟨⟨s, h s.2⟩, rfl⟩)

theorem orb_smul {S : Subgroup G} (hS : FinOrb S X) {s : G} (hs : s ∈ S) (x : X) :
    orb S (s • x) = orb S x := by
  ext y
  rw [mem_orb hS, mem_orb hS]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * s, S.mul_mem ht hs, mul_smul _ _ _⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * s⁻¹, S.mul_mem ht (S.inv_mem hs), by rw [mul_smul, inv_smul_smul]⟩

/-- The average of `f` over the orbit of `x` under `S`. -/
noncomputable def oavg (S : Subgroup G) (f : X → ℝ) (x : X) : ℝ := favg (orb S x) f

theorem Bdd.oavg {f : X → ℝ} (hf : Bdd f) (S : Subgroup G) : Bdd (oavg S f) :=
  let ⟨C, hC⟩ := hf
  ⟨C, fun x => abs_favg_le _ hC x⟩

theorem FinOrb.conj {S : Subgroup G} (hS : FinOrb S X) (g : G) :
    FinOrb (S.map (MulAut.conj g).toMonoidHom) X := by
  intro x
  refine ((hS (g⁻¹ • x)).image (g • ·)).subset ?_
  rintro _ ⟨⟨_, s, hs, rfl⟩, rfl⟩
  refine ⟨s • g⁻¹ • x, ⟨⟨s, hs⟩, rfl⟩, ?_⟩
  change g • s • g⁻¹ • x = (g * s * g⁻¹) • x
  simp only [mul_smul]

theorem oavg_conj {S : Subgroup G} (hS : FinOrb S X) (g : G) (f : X → ℝ) (x : X) :
    oavg (S.map (MulAut.conj g).toMonoidHom) f (g • x) = oavg S (fun y => f (g • y)) x := by
  classical
  have : orb (S.map (MulAut.conj g).toMonoidHom) (g • x) = (orb S x).image (g • ·) := by
    ext y
    rw [mem_orb (hS.conj g), Finset.mem_image]
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s • x, (mem_orb hS).2 ⟨s, hs, rfl⟩, by simp [mul_smul]⟩
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨s, hs, rfl⟩ := (mem_orb hS).1 hy
      exact ⟨_, ⟨s, hs, rfl⟩, by simp [mul_smul]⟩
  rw [oavg, oavg, favg, favg, this, Finset.card_image_of_injective _ (MulAction.injective g),
    Finset.sum_image (MulAction.injective g).injOn]

/-- The average over an orbit of `S` as an average over the orbits of a normal subgroup `N`. -/
theorem sum_oavg_normal {S N : Subgroup G} (hS : FinOrb S X) (hNS : N ≤ S)
    (hn : ∀ s ∈ S, ∀ n ∈ N, s * n * s⁻¹ ∈ N) [Fintype (S ⧸ N.subgroupOf S)] (f : X → ℝ) (x : X) :
    ∑ c : S ⧸ N.subgroupOf S, oavg N f ((c.out : G) • x) =
      Fintype.card (S ⧸ N.subgroupOf S) * oavg S f x := by
  classical
  have hN := hS.mono hNS
  -- membership in the `N`-orbit does not depend on the representative
  have hrep : ∀ (s t : S), (s : S ⧸ N.subgroupOf S) = t → ∀ y,
      y ∈ orb N ((s : G) • x) ↔ y ∈ orb N ((t : G) • x) := by
    intro s t hst y
    have h1 : (s : G)⁻¹ * t ∈ N := by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 hst
    have h2 : (t : G) = (s * ((s : G)⁻¹ * t) * (s : G)⁻¹) * s := by group
    rw [h2, mul_smul, orb_smul hN (hn s s.2 _ h1)]
  have hout : ∀ (a : S) (c : S ⧸ N.subgroupOf S),
      (((a • c).out : S) : S ⧸ N.subgroupOf S) = (a * c.out : S) := by
    intro a c
    rw [QuotientGroup.out_eq']
    conv_lhs => rw [← QuotientGroup.out_eq' c]
    rfl
  have hcard : ∀ s ∈ S, (orb N (s • x)).card = (orb N x).card := by
    intro s hs
    refine (Finset.card_bij' (fun y _ => s • y) (fun y _ => s⁻¹ • y) ?_ ?_ ?_ ?_).symm
    · intro y hy
      obtain ⟨n, hn', rfl⟩ := (mem_orb hN).1 hy
      exact (mem_orb hN).2 ⟨_, hn s hs n hn', by simp [mul_smul]⟩
    · intro y hy
      obtain ⟨n, hn', rfl⟩ := (mem_orb hN).1 hy
      exact (mem_orb hN).2 ⟨_, hn s⁻¹ (S.inv_mem hs) n hn', by simp [mul_smul]⟩
    · simp
    · simp
  have hx0 : ((orb N x).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, self_mem_orb hN x⟩).ne'
  have hS0 : ((orb S x).card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.2 ⟨x, self_mem_orb hS x⟩).ne'
  let l : X → ℕ := fun y =>
    (Finset.univ.filter fun c : S ⧸ N.subgroupOf S => y ∈ orb N ((c.out : G) • x)).card
  have hl : ∀ y ∈ orb S x, l y = l x := by
    intro y hy
    obtain ⟨s, hs, rfl⟩ := (mem_orb hS).1 hy
    refine Finset.card_bij' (fun c _ => (⟨s, hs⟩ : S)⁻¹ • c) (fun c _ => (⟨s, hs⟩ : S) • c)
      ?_ ?_ ?_ ?_
    · intro c hc
      obtain ⟨n, hn', h⟩ := (mem_orb hN).1 (Finset.mem_filter.1 hc).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hrep _ ((⟨s, hs⟩ : S)⁻¹ * c.out) (hout _ c)]
      exact (mem_orb hN).2 ⟨_, hn s⁻¹ (S.inv_mem hs) n hn', by
        simp [mul_smul, h]⟩
    · intro c hc
      obtain ⟨n, hn', h⟩ := (mem_orb hN).1 (Finset.mem_filter.1 hc).2
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      rw [hrep _ ((⟨s, hs⟩ : S) * c.out) (hout _ c)]
      exact (mem_orb hN).2 ⟨_, hn s hs n hn', by
        simp [mul_smul, h]⟩
    · simp
    · simp
  have hdc : ∀ φ : X → ℝ, ∑ c : S ⧸ N.subgroupOf S, ∑ y ∈ orb N ((c.out : G) • x), φ y =
      l x * ∑ y ∈ orb S x, φ y := by
    intro φ
    rw [Finset.sum_comm' (t' := orb S x)
      (s' := fun y => Finset.univ.filter fun c : S ⧸ N.subgroupOf S => y ∈ orb N ((c.out : G) • x))]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← hl y hy]
    · intro c y
      simp only [Finset.mem_univ, true_and, Finset.mem_filter]
      refine ⟨fun h => ⟨h, ?_⟩, fun h => h.1⟩
      obtain ⟨n, hn', rfl⟩ := (mem_orb hN).1 h
      exact (mem_orb hS).2 ⟨n * c.out, S.mul_mem (hNS hn') c.out.2, mul_smul _ _ _⟩
  have h1 := hdc fun _ => 1
  have h2 := hdc f
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one, hcard _ (SetLike.coe_mem _),
    Finset.card_univ] at h1
  have h3 : ∑ c : S ⧸ N.subgroupOf S, oavg N f ((c.out : G) • x) =
      (∑ c : S ⧸ N.subgroupOf S, ∑ y ∈ orb N ((c.out : G) • x), f y) / (orb N x).card := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [oavg, favg, hcard _ (SetLike.coe_mem _)]
  rw [h3, h2, oavg, favg]
  field_simp
  linear_combination (∑ y ∈ orb S x, f y) * (-h1)

variable {m : Mean X} {f : X → ℝ}

theorem mean_oavg_normal (hm : ∀ g : G, InvUnder m g) (hf : Bdd f) {S N : Subgroup G}
    (hS : FinOrb S X) (hNS : N ≤ S) (hn : ∀ s ∈ S, ∀ n ∈ N, s * n * s⁻¹ ∈ N)
    (hfin : (N.subgroupOf S).FiniteIndex) : m.val (oavg N f) = m.val (oavg S f) := by
  have : Fintype (S ⧸ N.subgroupOf S) := Fintype.ofFinite _
  have h1 : m.val (fun x => ∑ c : S ⧸ N.subgroupOf S, oavg N f ((c.out : G) • x)) =
      Fintype.card (S ⧸ N.subgroupOf S) * m.val (oavg N f) := by
    rw [m.sum _ fun c _ => (hf.oavg N).comp _]
    simp_rw [hm _ _ (hf.oavg N)]
    simp
  simp_rw [sum_oavg_normal hS hNS hn] at h1
  rw [m.smul _ _ (hf.oavg S)] at h1
  have : (Fintype.card (S ⧸ N.subgroupOf S) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  exact (mul_left_cancel₀ this h1).symm

theorem mean_oavg_eq_of_le (hm : ∀ g : G, InvUnder m g) (hf : Bdd f) {S W : Subgroup G}
    (hS : FinOrb S X) (hWS : W ≤ S) (hfin : (W.subgroupOf S).FiniteIndex) :
    m.val (oavg W f) = m.val (oavg S f) := by
  let N : Subgroup G := (W.subgroupOf S).normalCore.map S.subtype
  have hNW : N ≤ W := by
    rintro _ ⟨n, hn, rfl⟩
    exact (Subgroup.normalCore_le (W.subgroupOf S) hn : n ∈ W.subgroupOf S)
  have hn : ∀ s ∈ S, ∀ n ∈ N, s * n * s⁻¹ ∈ N := by
    rintro s hs _ ⟨n, hn, rfl⟩
    exact ⟨⟨s, hs⟩ * n * ⟨s, hs⟩⁻¹, (Subgroup.normalCore_normal _).conj_mem n hn _, rfl⟩
  have hNS : N.subgroupOf S = (W.subgroupOf S).normalCore := by
    rw [Subgroup.subgroupOf, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
  have h1 : (N.subgroupOf S).FiniteIndex := by rw [hNS]; infer_instance
  have h2 : (N.subgroupOf W).FiniteIndex := by
    have : N.IsFiniteRelIndex S := ⟨h1.index_ne_zero⟩
    have := Subgroup.isFiniteRelIndex_of_le_right (H := N) hWS
    infer_instance
  rw [← mean_oavg_normal hm hf hS (hNW.trans hWS) hn h1,
    mean_oavg_normal hm hf (hS.mono hWS) hNW (fun s hs => hn s (hWS hs)) h2]

/-- `S` has finite index over its intersection with each conjugate, on both sides. -/
def Commensurated (S : Subgroup G) : Prop :=
  ∀ g : G, ((S ⊓ S.map (MulAut.conj g).toMonoidHom).subgroupOf S).FiniteIndex ∧
    ((S ⊓ S.map (MulAut.conj g).toMonoidHom).subgroupOf
      (S.map (MulAut.conj g).toMonoidHom)).FiniteIndex

theorem mean_oavg_smul (hm : ∀ g : G, InvUnder m g) (hf : Bdd f) {S : Subgroup G}
    (hS : FinOrb S X) (hc : Commensurated S) (g : G) :
    m.val (oavg S fun x => f (g • x)) = m.val (oavg S f) := by
  have h1 : m.val (oavg S fun x => f (g • x)) =
      m.val (oavg (S.map (MulAut.conj g).toMonoidHom) f) := by
    rw [← hm g _ (hf.oavg _)]
    exact congrArg m.val (funext fun x => (oavg_conj hS g f x).symm)
  rw [h1, ← mean_oavg_eq_of_le hm hf (hS.conj g) inf_le_right (hc g).2,
    mean_oavg_eq_of_le hm hf hS inf_le_left (hc g).1]

end Orbits

end AmenableNonElementaryGroup
