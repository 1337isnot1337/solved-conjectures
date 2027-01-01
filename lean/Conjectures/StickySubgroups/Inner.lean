import Conjectures.StickySubgroups.Structure
import Conjectures.FreeProPPerfectAutomorphisms.Automorphism

/-!
# The inner automorphisms of `S`: Theorem 2(2)

The topology on the automorphism group is `FreeProPPerfectAutomorphisms.autTopology`: the coarsest
one for which `α ↦ α` and `α ↦ α⁻¹` are continuous for the compact-open topology.  This is the
Braconnier topology.

The proof here does not use that `Aut(S)` is a Polish group.  The group `G` acts on `S` by
conjugation, and `G → Aut(S)` is continuous.  If `Inn(S)` were closed, then all elements of `G`
would act on `S` by inner automorphisms, because `S` is dense in `G`.  This is not so.
-/

namespace StickySubgroups

open Filter Topology Pointwise
open scoped FreeProPPerfectAutomorphisms
open FreeProPPerfectAutomorphisms (autMap)

/-- The homomorphism `G → Aut(G)` that sends `g` to the conjugation by `g`. -/
def innHom (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : G →* (G ≃ₜ* G) where
  toFun g :=
    { MulAut.conj g with
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  map_one' := by ext x; exact (by simp : (1 : G) * x * 1⁻¹ = x)
  map_mul' g h := by ext x; exact (by group : g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹)

/-- The group `Inn(G)` of inner automorphisms. -/
def Inn (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] : Subgroup (G ≃ₜ* G) :=
  (innHom G).range

theorem innHom_apply {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (g x : G) :
    innHom G g x = g * x * g⁻¹ := rfl

namespace Data

variable {p : ℕ} [Fact p.Prime] (D : Data p)

theorem conj_mem_S {g s : Equiv.Perm D.Word} (hg : g ∈ D.G) (hs : s ∈ D.S) : g * s * g⁻¹ ∈ D.S :=
  (inferInstance : D.SG.Normal).conj_mem ⟨s, D.S_le_G hs⟩ hs ⟨g, hg⟩

/-- Conjugation by an element of `G`, on `S`. -/
def conjS (g : D.G) : D.S →* D.S where
  toFun s := ⟨g * s * (g : Equiv.Perm D.Word)⁻¹, D.conj_mem_S g.2 s.2⟩
  map_one' := Subtype.ext (by simp)
  map_mul' s t := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

theorem conjS_mul (g h : D.G) (s : D.S) : D.conjS (g * h) s = D.conjS g (D.conjS h s) :=
  Subtype.ext (by simp only [conjS, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul]; group)

theorem conjS_one (s : D.S) : D.conjS 1 s = s := Subtype.ext (by simp [conjS])

theorem continuous_conjS (g : D.G) : Continuous (D.conjS g) := by
  refine continuous_of_continuousAt_one (D.conjS g) ?_
  rw [ContinuousAt, map_one]
  refine (nhds_one D.admS).tendsto_right_iff.2 fun F _ => ?_
  obtain ⟨F', h⟩ := D.conj_W0 g.2 F
  exact mem_of_superset ((nhds_one D.admS).mem_of_mem (i := F') trivial)
    fun s hs => h _ hs.1 hs.2

/-- `r s r⁻¹ → s` in `S` for `r → 1` in `G`. -/
theorem tendsto_conjS_left (s : D.S) : Tendsto (fun r : D.G => D.conjS r s) (𝓝 1) (𝓝 s) := by
  refine (nhds_eq D.admS s).tendsto_right_iff.2 fun F _ => ?_
  obtain ⟨F', h⟩ := D.lemma5_stab (inv_mem (D.S_le_G s.2)) F
  refine mem_of_superset (inter_mem ((nhds_one D.admG).mem_of_mem (i := F') trivial)
    ((nhds_one D.admG).mem_of_mem (i := F) trivial)) ?_
  rintro r ⟨⟨r1, r2⟩, -, r3⟩
  obtain ⟨h1, h2, h3⟩ := h _ r1 r2
  rw [inv_inv] at h1 h2 h3
  refine ⟨s⁻¹ * D.conjS r s, ⟨?_, fun x hx => ?_⟩, mul_inv_cancel_left _ _⟩
  · have e : ((s⁻¹ * D.conjS r s : D.S) : Equiv.Perm D.Word) =
        (s : Equiv.Perm D.Word)⁻¹ * r * s * (r : Equiv.Perm D.Word)⁻¹ := by
      simp only [conjS, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv]; group
    have hW := mul_mem h1 (inv_mem r1)
    rw [e, D.mem_W0 hW, D.cg_mul (D.W_le_G h1) (inv_mem r.2), D.cg_inv r.2, D.cg_const h1, h3,
      D.cg_const r1 ((r : Equiv.Perm D.Word)⁻¹ []), add_neg_cancel]
  · have e : ((s⁻¹ * D.conjS r s : D.S) : Equiv.Perm D.Word) x =
        ((s : Equiv.Perm D.Word)⁻¹ * r * s) ((r : Equiv.Perm D.Word)⁻¹ x) := by
      simp only [conjS, MonoidHom.coe_mk, OneHom.coe_mk, Subgroup.coe_mul, Subgroup.coe_inv,
        Equiv.Perm.mul_apply]
    rw [e, Equiv.Perm.inv_eq_iff_eq.2 (r3 x hx).symm, h2 x hx]

/-- `r s r⁻¹ → 1` in `S` for `r → 1` in `G` and `s → 1` in `S`. -/
theorem tendsto_conjS_one :
    Tendsto (fun q : D.G × D.S => D.conjS q.1 q.2) (𝓝 1 ×ˢ 𝓝 1) (𝓝 1) := by
  refine (nhds_one D.admS).tendsto_right_iff.2 fun F _ => ?_
  refine mem_of_superset (prod_mem_prod ((nhds_one D.admG).mem_of_mem (i := F) trivial)
    ((nhds_one D.admS).mem_of_mem (i := F) trivial)) ?_
  rintro ⟨r, s⟩ ⟨⟨r1, r2⟩, s1, s2⟩
  have hW : (r : Equiv.Perm D.Word) * s * (r : Equiv.Perm D.Word)⁻¹ ∈ D.W :=
    mul_mem (mul_mem r1 s1.1) (inv_mem r1)
  refine ⟨(D.mem_W0 hW).2 ?_, fun x hx => ?_⟩
  · have h1 := D.W_le_G (D.W0_le_W s1)
    rw [D.cg_mul (mul_mem r.2 h1) (inv_mem r.2), D.cg_mul r.2 h1, D.cg_inv r.2, s1.2.2,
      D.cg_const r1, D.cg_const r1 ((r : Equiv.Perm D.Word)⁻¹ [])]
    ring
  · change (r : Equiv.Perm D.Word) ((s : Equiv.Perm D.Word) ((r : Equiv.Perm D.Word)⁻¹ x)) = x
    rw [Equiv.Perm.inv_eq_iff_eq.2 (r2 x hx).symm, s2 x hx, r2 x hx]

/-- The action of `G` on `S` by conjugation is jointly continuous. -/
theorem continuous_conjS_uncurry : Continuous fun q : D.G × D.S => D.conjS q.1 q.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨r0, s0⟩ => ?_
  have e : (fun q : D.G × D.S => D.conjS q.1 q.2) = fun q =>
      D.conjS r0 (D.conjS (r0⁻¹ * q.1) s0 * D.conjS (r0⁻¹ * q.1) (s0⁻¹ * q.2)) := by
    funext q
    rw [← map_mul, mul_inv_cancel_left, ← conjS_mul, mul_inv_cancel_left]
  have h1 : Tendsto (fun q : D.G × D.S => r0⁻¹ * q.1) (𝓝 (r0, s0)) (𝓝 1) := by
    have : Continuous fun q : D.G × D.S => r0⁻¹ * q.1 := continuous_const.mul continuous_fst
    simpa using this.tendsto (r0, s0)
  have h2 : Tendsto (fun q : D.G × D.S => s0⁻¹ * q.2) (𝓝 (r0, s0)) (𝓝 1) := by
    have : Continuous fun q : D.G × D.S => s0⁻¹ * q.2 := continuous_const.mul continuous_snd
    simpa using this.tendsto (r0, s0)
  have h3 := ((D.tendsto_conjS_left s0).comp h1).mul (D.tendsto_conjS_one.comp (h1.prodMk h2))
  have h4 := ((D.continuous_conjS r0).tendsto (s0 * 1)).comp h3
  rw [ContinuousAt, e]
  rw [show D.conjS (r0, s0).1 (r0, s0).2 = D.conjS r0 (s0 * 1) by rw [mul_one]]
  exact h4

/-- The homomorphism `G → Aut(S)` given by conjugation. -/
def AdG : D.G →* (D.S ≃ₜ* D.S) where
  toFun g :=
    { D.conjS g with
      invFun := D.conjS g⁻¹
      left_inv := fun s => by
        change D.conjS g⁻¹ (D.conjS g s) = s
        rw [← conjS_mul, inv_mul_cancel, conjS_one]
      right_inv := fun s => by
        change D.conjS g (D.conjS g⁻¹ s) = s
        rw [← conjS_mul, mul_inv_cancel, conjS_one]
      continuous_toFun := D.continuous_conjS g
      continuous_invFun := D.continuous_conjS g⁻¹ }
  map_one' := by ext1 s; exact D.conjS_one s
  map_mul' g h := by ext1 s; exact D.conjS_mul g h s

theorem AdG_apply (g : D.G) (s : D.S) : D.AdG g s = D.conjS g s := rfl

/-- The homomorphism `G → Aut(S)` is continuous for the Braconnier topology. -/
theorem continuous_AdG : Continuous D.AdG := by
  have h : Continuous fun g : D.G => autMap (D.AdG g) :=
    ContinuousMap.continuous_of_continuous_uncurry _ D.continuous_conjS_uncurry
  refine continuous_induced_rng.2 (h.prodMk ?_)
  have h2 : (fun g : D.G => autMap (D.AdG g)⁻¹) = fun g => autMap (D.AdG g⁻¹) := by
    funext g; rw [map_inv]
  rw [h2]
  exact h.comp continuous_inv

/-- On `S`, the homomorphism `AdG` is the usual one. -/
theorem AdG_S (s : D.S) : D.AdG (Subgroup.inclusion D.S_le_G s) = innHom D.S s := by
  ext1 t; exact Subtype.ext rfl

/-- The centraliser of `S` in `G` is trivial. -/
theorem eq_one_of_centralizes {t : D.G} (h : ∀ s ∈ D.SG, s * t = t * s) : t = 1 := by
  by_contra ht
  have h1 : Subgroup.centralizer (D.SG : Set D.G) ≠ ⊥ := fun hb => by
    have : t ∈ Subgroup.centralizer (D.SG : Set D.G) := Subgroup.mem_centralizer_iff.2 h
    rw [hb, Subgroup.mem_bot] at this
    exact ht this
  have h2 := D.proposition10_G _ h1
  obtain ⟨a, ha, b, hb, hab⟩ := D.bin.exists_not_commute
  have ha' := D.H_le_S (D.V_le_H ha)
  have hb' := D.H_le_S (D.V_le_H hb)
  have h3 : (⟨b, D.S_le_G hb'⟩ : D.G) ∈ Subgroup.centralizer (D.SG : Set D.G) := h2 hb'
  exact hab (congrArg Subtype.val (Subgroup.mem_centralizer_iff.1 h3 ⟨a, D.S_le_G ha'⟩ ha'))

/-- There are `p`-adic integers that are not integers. -/
theorem exists_not_int (p : ℕ) [Fact p.Prime] : ∃ a : ℤ_[p], ∀ k : ℤ, a ≠ k := by
  have hu : IsUnit ((p + 1 : ℕ) : ℤ_[p]) := by
    rw [PadicInt.isUnit_iff]
    refine le_antisymm (PadicInt.norm_le_one _) (not_lt.1 fun h => ?_)
    have h1 := (PadicInt.norm_int_lt_one_iff_dvd (p := p) ((p + 1 : ℕ) : ℤ)).1 (by simpa using h)
    have h2 : p ∣ p + 1 := by exact_mod_cast h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 ((Nat.dvd_add_right dvd_rfl).1 h2))
  obtain ⟨a, ha⟩ := hu.exists_right_inv
  refine ⟨a, fun k hk => ?_⟩
  rw [hk] at ha
  have h1 : ((p + 1 : ℕ) : ℤ) * k = 1 := by exact_mod_cast ha
  have h2 := Int.eq_one_or_neg_one_of_mul_eq_one h1
  have h3 := (Fact.out : p.Prime).two_le
  omega

/-- `S` is a proper subgroup of `G`. -/
theorem exists_notMem_S : ∃ t : D.G, t ∉ D.SG := by
  obtain ⟨a, ha⟩ := exists_not_int p
  obtain ⟨s, hs, h⟩ := D.exists_mem_W a
  refine ⟨⟨s, D.W_le_G hs⟩, fun h' => ?_⟩
  obtain ⟨k, hk⟩ := h'.2 []
  exact ha k ((h []).symm.trans hk)

/-- **Theorem 2(2)**, last part: `Inn(S)` is not closed in `Aut(S)` for the Braconnier topology. -/
theorem not_isClosed_Inn : ¬IsClosed (Inn D.S : Set (D.S ≃ₜ* D.S)) := by
  intro hc
  obtain ⟨t, ht⟩ := D.exists_notMem_S
  have h1 : (D.SG : Set D.G) ⊆ D.AdG ⁻¹' (Inn D.S : Set (D.S ≃ₜ* D.S)) := fun g hg =>
    ⟨⟨g, hg⟩, (D.AdG_S ⟨g, hg⟩).symm⟩
  obtain ⟨s, hs⟩ := (hc.preimage D.continuous_AdG).closure_subset_iff.2 h1 (D.dense_S t)
  rw [← D.AdG_S] at hs
  set s' : D.G := Subgroup.inclusion D.S_le_G s with hs'
  have h2 : D.AdG (s'⁻¹ * t) = 1 := by rw [map_mul, map_inv, hs, inv_mul_cancel]
  have h3 : s'⁻¹ * t = 1 := D.eq_one_of_centralizes fun u hu => by
    have h4 : D.AdG (s'⁻¹ * t) ⟨u, hu⟩ = ⟨u, hu⟩ := by rw [h2]; rfl
    have h5 : (s'⁻¹ * t) * u * (s'⁻¹ * t)⁻¹ = u :=
      Subtype.ext (congrArg (fun s : D.S => (s : Equiv.Perm D.Word)) h4)
    exact (mul_inv_eq_iff_eq_mul.1 h5).symm
  have h6 : t = s' := (inv_mul_eq_one.1 h3).symm
  exact ht (h6 ▸ s.2)

/-! ### The elements `s_m` -/

theorem zr_mul (a b : D.A) : D.zr (a * b) = D.zr a * D.zr b := by
  refine Equiv.ext fun w => ?_
  change D.walk _ w = D.walk _ (D.walk _ w)
  induction w with
  | nil => rfl
  | cons i w ih => simp only [walk, map_mul, Equiv.Perm.mul_apply, ih]

theorem zr_pow (a : D.A) (n : ℕ) : D.zr a ^ n = D.zr (a ^ n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact (Equiv.ext D.walk_const_one).symm
  | succ n ih => rw [pow_succ, pow_succ, ih, zr_mul]

/-- The element `s_m = z_∅ ^ (p ^ m)` of `S`. -/
def sm (m : ℕ) : D.S := ⟨D.zroot ^ p ^ m, pow_mem D.zroot_mem_S _⟩

/-- If `μ ^ (p ^ m) → 1`, then `s_m → 1` in `G`. -/
theorem tendsto_sm_G (hμ : Tendsto (fun m : ℕ => D.μ ^ p ^ m) atTop (𝓝 1)) :
    Tendsto (fun m => Subgroup.inclusion D.S_le_G (D.sm m)) atTop (𝓝 1) := by
  refine (nhds_one D.admG).tendsto_right_iff.2 fun F _ => ?_
  have h1 : ∀ᶠ a : D.A in 𝓝 1, ∀ x ∈ F, D.zr a x = x := by
    refine (eventually_all_finset F).2 fun x _ => ?_
    refine ((D.isLocallyConstant_walk x (fun (a : D.A) _ => a) fun _ => continuous_id).eventually_eq
      1).mono fun a ha => ?_
    exact ha.trans (D.walk_const_one x)
  refine (hμ.eventually h1).mono fun m hm => ⟨pow_mem D.zroot_mem_W _, fun x hx => ?_⟩
  change (D.zr D.μ ^ p ^ m) x = x
  rw [zr_pow]
  exact hm x hx

/-- If `μ ^ (p ^ m) → 1`, then `Ad(s_m) → 1` in `Aut(S)` for the Braconnier topology. -/
theorem tendsto_Ad_sm (hμ : Tendsto (fun m : ℕ => D.μ ^ p ^ m) atTop (𝓝 1)) :
    Tendsto (fun m => innHom D.S (D.sm m)) atTop (𝓝 1) := by
  have h := (D.continuous_AdG.tendsto 1).comp (D.tendsto_sm_G hμ)
  rw [map_one] at h
  exact h.congr fun m => D.AdG_S _

/-- The elements `s_m` do not converge to `1` in `S`. -/
theorem not_tendsto_sm : ¬Tendsto D.sm atTop (𝓝 1) := by
  intro h
  obtain ⟨m, hm⟩ := (h.eventually ((nhds_one D.admS).mem_of_mem (i := ∅) trivial)).exists
  have h1 : D.cg (D.zroot ^ p ^ m) [] = 0 := hm.1.2.2 []
  have h2 := D.cg_zroot_zpow (p ^ m : ℕ) []
  rw [zpow_natCast, h1] at h2
  have h3 : ((p ^ m : ℕ) : ℤ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact h3 (by simpa using h2.symm)

end Data

end StickySubgroups
