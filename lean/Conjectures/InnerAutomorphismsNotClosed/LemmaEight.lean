import Conjectures.InnerAutomorphismsNotClosed.TopologyG
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Solvable

/-!
# Lemmas 8 and 9: closed normal subgroups of `G`

* `lemma8_X`, `lemma8_proP`, `lemma8_comm`: a continuous homomorphism from `G` to a Hausdorff group is
  trivial if it is trivial at `X^{(1)}`, or if its image is a pro-`p` group, or if its image is
  abelian.
* `lemma9`: the closure of the union of a nonempty chain of proper closed normal subgroups of `G` is a
  proper subgroup.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms FreeProPCommensuratorRank

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
theorem tendsto_pow_of_proP {U : Type} [Group U] [TopologicalSpace U] (hU : ProP p U) (u : U) :
    Tendsto (fun n => u ^ p ^ n) atTop (𝓝 1) := by
  have := hU.toProfin
  intro W hW
  obtain ⟨N, hN⟩ := exists_openNormal_le isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
  obtain ⟨k, hk⟩ := hU.exists_pow_mem N.isOpen' u
  refine mem_map.2 (mem_of_superset (eventually_ge_atTop k) fun n hn => ?_)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h : u ^ p ^ (k + m) ∈ N.toSubgroup := by rw [pow_add, pow_mul]; exact pow_mem hk _
  exact (interior_subset (hN h) : u ^ p ^ (k + m) ∈ W)

/-- A homomorphism from `H = SL₃(ℤ/p)` is trivial if the `p^n`-th powers of its values converge
to 1. -/
theorem eq_one_of_tendsto_pow {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (f : HH p →* H)
    (h : ∀ u, Tendsto (fun n => f u ^ p ^ n) atTop (𝓝 1)) (u : HH p) : f u = 1 := by
  have : Finite f.range := Set.finite_range f
  have h1 : IsPGroup p f.range := by
    rintro ⟨_, v, rfl⟩
    have h2 : IsClosed (Set.range f \ {1}) := (Set.toFinite _).isClosed
    obtain ⟨n, hn⟩ := ((h v).eventually (h2.isOpen_compl.mem_nhds fun h3 => h3.2 rfl)).exists
    refine ⟨n, Subtype.ext ?_⟩
    by_contra h3
    exact hn ⟨⟨v ^ p ^ n, map_pow f v _⟩, h3⟩
  have h2 : Group.IsNilpotent f.range := h1.isNilpotent
  have h3 : commutator f.range = ⊤ := by
    have h4 : (commutator (HH p)).map f.rangeRestrict = commutator f.range := by
      rw [commutator, Subgroup.map_commutator, ← MonoidHom.range_eq_map,
        MonoidHom.range_eq_top.2 f.rangeRestrict_surjective]; rfl
    rw [← h4, sl3_perfect, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 f.rangeRestrict_surjective]
  by_contra hu
  have : Nontrivial f.range := ⟨⟨f.rangeRestrict u, 1, fun h5 => hu (congrArg Subtype.val h5)⟩⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial f.range).ne h3

namespace Choice

variable (d : Choice p) {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (φ : d.GG →* H)
  (hφ : Continuous φ)

theorem aJ_conj (i : Bool) (a : JJ p) (y : Y0 p) :
    ∃ z, d.aJ i a * d.j0 i y * (d.aJ i a)⁻¹ = d.j0 i z := by
  let e : M1 p := ⟨_, je_mem_M1 a⟩
  let z : Y0 p := ⟨je p a * y * (je p a)⁻¹, (inferInstance : (Y0 p).Normal).conj_mem _ y.2 _⟩
  have h : e * y0M y * e⁻¹ = y0M z := rfl
  refine ⟨z, Eq.trans ?_ (congrArg (d.ee i) h)⟩
  rw [map_mul, map_mul, map_inv]; rfl

omit [TopologicalSpace H] [T2Space H] in
/-- `φ` is trivial on `J^{(i)}` if it is trivial on the free factors. -/
theorem aJ_trivial {i : Bool} (h : ∀ k u, φ (d.aJ i (io k u)) = 1) (g : JJ p) : φ (d.aJ i g) = 1 := by
  induction g using Monoid.CoprodI.induction_on with
  | one => rw [map_one, map_one]
  | of k u => exact h k u
  | mul a b ha hb => rw [map_mul, map_mul, ha, hb, one_mul]

include hφ in
/-- Part (i) of the proof of Lemma 8. -/
theorem lemma8_i {i : Bool} (h : φ (d.ee i x1) = 1) (g : JJ p) : φ (d.aJ i g) = 1 := by
  let L : Subgroup (JJ p) := ((φ.comp (d.j0 i)).range).comap (φ.comp (d.aJ i))
  have hL : L.Normal := ⟨by
    rintro g ⟨y, hy⟩ a
    obtain ⟨z, hz⟩ := d.aJ_conj i a y
    exact ⟨z, by
      change φ (d.j0 i z) = φ (d.aJ i (a * g * a⁻¹))
      rw [← hz, map_mul, map_mul, map_inv, map_mul (d.aJ i), map_mul (d.aJ i), map_inv (d.aJ i),
        map_mul φ, map_mul φ, map_inv φ]
      exact congrArg (fun w => φ (d.aJ i a) * w * (φ (d.aJ i a))⁻¹) hy⟩⟩
  have hN : N0J p ≤ L := fun n hn => ⟨⟨_, je_mem_Y0 hn⟩, rfl⟩
  have hx : xJ p ∈ L := ⟨1, by rw [map_one]; exact h.symm⟩
  have hh : hJ p ∈ L := by
    have h1 := mul_mem (inv_mem (hN (xJ_mul_mem (p := p)))) hx
    rwa [mul_inv_rev, inv_inv, inv_mul_cancel_right] at h1
  refine d.aJ_trivial φ (fun k u => ?_) g
  have hk : L.comap (io k) = ⊤ := by
    have : (L.comap (io k)).Normal := hL.comap _
    refine sl3_eq_top_of_mem ?_
    obtain ⟨γ, hγ⟩ := al_surjective (gg p k)
    have h2 : io k x3 * (γ * hJ p * γ⁻¹)⁻¹ ∈ N0J p := by
      change al p _ = 1
      rw [map_mul, map_inv, map_mul, map_mul, map_inv, al_io, al_hJ, hγ, mul_inv_cancel]
    have h3 := mul_mem (hN h2) (hL.conj_mem _ hh γ)
    rwa [inv_mul_cancel_right] at h3
  refine eq_one_of_tendsto_pow ((φ.comp (d.aJ i)).comp (io k)) (fun v => ?_) u
  obtain ⟨y, hy⟩ : v ∈ L.comap (io k) := hk ▸ Subgroup.mem_top v
  have h4 := ((hφ.comp (d.isOpenEmbedding_j0 i).continuous).tendsto 1).comp
    (tendsto_pow_of_proP proP_Y0 y)
  rw [Function.comp_apply, map_one, map_one] at h4
  refine h4.congr fun n => ?_
  rw [Function.comp_apply, Function.comp_apply, map_pow, map_pow]
  exact congrArg (· ^ p ^ n) hy

theorem dense_N0 : Dense {y : Y0 p | ∃ n ∈ N0J p, je p n = y} := by
  refine fun y => (closure_subtype (p := (· ∈ Y0 p))).2 (closure_mono ?_ y.2)
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨⟨_, je_mem_Y0 hg⟩, ⟨g, hg, rfl⟩, rfl⟩

include hφ in
theorem copy_trivial {i : Bool} (h : ∀ g, φ (d.aJ i g) = 1) :
    (∀ e, φ (d.ee i e) = 1) ∧ ∀ q, φ (d.qq i q) = 1 := by
  have h1 : ∀ y, φ (d.j0 i y) = 1 := by
    have hc : IsClosed {y : Y0 p | φ (d.j0 i y) = 1} :=
      isClosed_eq (hφ.comp (d.isOpenEmbedding_j0 i).continuous) continuous_const
    intro y
    refine closure_minimal ?_ hc (dense_N0 (p := p) y)
    rintro ⟨_, hn⟩ ⟨n, hn', rfl⟩
    exact h n
  have h2 : ∀ e, φ (d.ee i e) = 1 := fun e => by
    obtain ⟨g, y, h3⟩ := d.ee_eq i e
    rw [h3, map_mul, h, h1, one_mul]
  refine ⟨h2, fun q => ?_⟩
  have h4 : (φ.comp (d.qq i)).ker = ⊤ := lemma7a d.basis_b (by
    change φ (d.qq i d.r) = 1
    rw [← ee_rM]; exact h2 _)
  exact (h4 ▸ Subgroup.mem_top q : q ∈ (φ.comp (d.qq i)).ker)

include hφ in
/-- Part (ii) of the proof of Lemma 8. -/
theorem lemma8_ii {i : Bool} (h : ∀ g, φ (d.aJ i g) = 1) (g : d.GG) : φ g = 1 := by
  obtain ⟨h1, h2⟩ := d.copy_trivial φ hφ h
  have h3 : φ (d.ee (!i) x1) = 1 := by rw [← ee_X]; exact h1 _
  obtain ⟨h4, h5⟩ := d.copy_trivial φ hφ (d.lemma8_i φ hφ h3)
  have key : ∀ k, (∀ e, φ (d.ee k e) = 1) ∧ ∀ q, φ (d.qq k q) = 1 := fun k => by
    rcases Bool.eq_or_eq_not k i with rfl | rfl
    · exact ⟨h1, h2⟩
    · exact ⟨h4, h5⟩
  exact d.GG_mem (H := φ.ker) (fun k => (key k).1) (fun k => (key k).2) g

include hφ in
/-- **Lemma 8**, first case. -/
theorem lemma8_X {i : Bool} (h : φ (d.ee i d.X1) = 1) (g : d.GG) : φ g = 1 := by
  rw [ee_X] at h
  exact d.lemma8_ii φ hφ (d.lemma8_i φ hφ h) g

include hφ in
/-- A variant of the second case of Lemma 8. -/
theorem lemma8_pow (h : ∀ g, Tendsto (fun n => φ g ^ p ^ n) atTop (𝓝 1)) (g : d.GG) : φ g = 1 :=
  d.lemma8_ii φ hφ (i := true) (d.aJ_trivial φ fun k =>
    eq_one_of_tendsto_pow ((φ.comp (d.aJ true)).comp (io k)) fun _ => h _) g

include hφ in
/-- **Lemma 8**, second case. -/
theorem lemma8_proP (h : ProP p φ.range) (g : d.GG) : φ g = 1 :=
  d.lemma8_pow φ hφ (fun g =>
    (continuous_subtype_val.tendsto (1 : φ.range)).comp (tendsto_pow_of_proP h ⟨φ g, g, rfl⟩)) g

include hφ in
/-- **Lemma 8**, third case. -/
theorem lemma8_comm (h : ∀ a b, φ a * φ b = φ b * φ a) (g : d.GG) : φ g = 1 := by
  refine d.lemma8_ii φ hφ (i := true) (d.aJ_trivial φ fun k u => ?_) g
  have h1 : commutator (HH p) ≤ ((φ.comp (d.aJ true)).comp (io k)).ker :=
    Subgroup.commutator_le.2 fun a _ b _ => by
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
      exact h _ _
  rw [sl3_perfect] at h1
  exact h1 (Subgroup.mem_top u)

/-- A proper closed normal subgroup `K` of `G` does not satisfy `G = K Y₀^{(1)}`. -/
theorem sup_ne_top {K : Subgroup d.GG} [K.Normal] (hK : IsClosed (K : Set d.GG)) (hne : K ≠ ⊤) :
    K ⊔ (d.j0 true).range ≠ ⊤ := by
  intro h
  refine hne ((Subgroup.eq_top_iff' _).2 fun g => ?_)
  have : T3Space (d.GG ⧸ K) := QuotientGroup.instT3Space (hN := hK)
  rw [← QuotientGroup.eq_one_iff]
  refine d.lemma8_pow (QuotientGroup.mk' K) QuotientGroup.continuous_mk (fun g => ?_) g
  have hg : g ∈ K ⊔ (d.j0 true).range := h ▸ Subgroup.mem_top g
  obtain ⟨k, hk, _, ⟨y, rfl⟩, rfl⟩ := Subgroup.mem_sup_of_normal_left.1 hg
  have h4 := (((QuotientGroup.continuous_mk (N := K)).comp
    (d.isOpenEmbedding_j0 true).continuous).tendsto 1).comp (tendsto_pow_of_proP proP_Y0 y)
  have h5 : (QuotientGroup.mk' K) (k * d.j0 true y) = QuotientGroup.mk' K (d.j0 true y) := by
    rw [map_mul, show QuotientGroup.mk' K k = 1 from (QuotientGroup.eq_one_iff k).2 hk, one_mul]
  rw [h5]
  have h6 : ((QuotientGroup.mk' K).comp (d.j0 true)) 1 = 1 := map_one _
  rw [show (QuotientGroup.mk ∘ d.j0 true) 1 = (1 : d.GG ⧸ K) from h6] at h4
  refine h4.congr fun n => ?_
  exact map_pow ((QuotientGroup.mk' K).comp (d.j0 true)) y _

/-- **Lemma 9.** -/
theorem lemma9 {c : Set (Subgroup d.GG)} (hc : c.Nonempty) (hchain : IsChain (· ≤ ·) c)
    (h : ∀ K ∈ c, K.Normal ∧ IsClosed (K : Set d.GG) ∧ K ≠ ⊤) :
    (sSup c).topologicalClosure ≠ ⊤ := by
  intro htop
  obtain ⟨T, hT, hTc⟩ := d.exists_compact
  have hopen : IsOpen ((d.j0 true).range : Set d.GG) := (d.isOpenEmbedding_j0 true).isOpen_range
  have : Nonempty c := hc.to_subtype
  have hdir : DirectedOn (· ≤ ·) c := hchain.directedOn
  obtain ⟨K, hK⟩ := hT.elim_directed_cover
    (fun K : c => ((K.1 ⊔ (d.j0 true).range : Subgroup d.GG) : Set d.GG))
    (fun K => Subgroup.isOpen_mono le_sup_right hopen) (fun g _ => by
      have hg : g ∈ closure ((sSup c : Subgroup d.GG) : Set d.GG) := by
        have : g ∈ (sSup c).topologicalClosure := htop ▸ Subgroup.mem_top g
        exact this
      obtain ⟨k, hk1, hk2⟩ := mem_closure_iff.1 hg _
        (hopen.preimage (continuous_const_mul g⁻¹)) (by
          rw [Set.mem_preimage, inv_mul_cancel]; exact one_mem _)
      obtain ⟨K, hK, hkK⟩ := (Subgroup.mem_sSup_of_directedOn hc hdir).1 hk2
      refine Set.mem_iUnion.2 ⟨⟨K, hK⟩, ?_⟩
      have h1 := mul_mem (Subgroup.mem_sup_left hkK : k ∈ K ⊔ (d.j0 true).range)
        (Subgroup.mem_sup_right (inv_mem hk1))
      rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at h1)
    (fun K L => by
      rcases hchain.total K.2 L.2 with h1 | h1
      · exact ⟨L, sup_le_sup_right h1 _, le_rfl⟩
      · exact ⟨K, le_rfl, sup_le_sup_right h1 _⟩)
  obtain ⟨h1, h2, h3⟩ := h K.1 K.2
  refine d.sup_ne_top h2 h3 (top_le_iff.1 ?_)
  rw [← hTc]
  exact (Subgroup.closure_le _).2 hK

end Choice

end InnerAutomorphismsNotClosed
