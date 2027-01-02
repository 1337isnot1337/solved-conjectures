import Conjectures.MetschPlaneBlockers.Family

/-!
# Metsch's family blocks every plane
-/

namespace MetschPlaneBlockers

open Module

section Blocking

variable {K L : Type*} [Field K] [Fintype K] [Field L] [Fintype L] [Algebra K L]

theorem mem_metschFamily_II (e : Projectivization K (K × K) ≃ Projectivization K L)
    (P : Projectivization K (K × K)) {x : Amb K L} (hxH : x ∈ hypOf (e P))
    (hxg : x ∉ gLine K L) : ptOf P ⊔ K ∙ x ∈ metschFamily e := by
  classical
  unfold metschFamily famII
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨P, Finset.mem_univ _, (mem_linesII_iff e P _).mpr ⟨x, hxH, hxg, rfl⟩⟩)

theorem mem_metschFamily_I (e : Projectivization K (K × K) ≃ Projectivization K L)
    (p : Projectivization L (L × L)) (f : spreadElt (K := K) p →ₗ[K] (K × K)) :
    graphSub f ∈ metschFamily e := by
  classical
  unfold metschFamily famI
  exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr
    ⟨p, Finset.mem_univ _, Finset.mem_image.mpr ⟨f, Finset.mem_univ _, rfl⟩⟩)

/-- A plane skew to `g` contains a line of the first part of the family. -/
theorem blocks_skew (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) (π : Submodule K (Amb K L))
    (hπ : finrank K π = 3) (hd : Disjoint π (gLine K L)) :
    ∃ ℓ ∈ metschFamily e, ℓ ≤ π := by
  set U := π.map (LinearMap.snd K (K × K) (L × L)) with hUdef
  have hU : finrank K U = 3 := by
    rw [hUdef, ← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj, hπ]
    intro a b hab
    have h2 : (a : Amb K L).2 = (b : Amb K L).2 := hab
    have hmem : (a : Amb K L) - b ∈ gLine K L := by
      rw [mem_gLine, Prod.snd_sub, h2, sub_self]
    have := (Submodule.disjoint_def.mp hd) _ (π.sub_mem a.2 b.2) hmem
    exact Subtype.ext (sub_eq_zero.mp this)
  obtain ⟨w, hw0, hw⟩ := exists_L_line_le hL U hU
  set p := Projectivization.mk L w hw0
  have hsubU : ∀ y ∈ spreadElt (K := K) p, y ∈ U := by
    intro y hy
    obtain ⟨t, rfl⟩ := (mem_spreadElt p y).mp hy
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep L w hw0
    have : t • p.rep = (t * (a : L)) • w := by
      rw [mul_smul]; congr 1; rw [← ha]; rfl
    rw [this]; exact hw _
  obtain ⟨f, hf⟩ := exists_graphSub_eq (σ := spreadElt (K := K) p)
    (π ⊓ (spreadElt (K := K) p).comap (LinearMap.snd K (K × K) (L × L)))
    (hd.mono_left inf_le_left) (fun v hv => (Submodule.mem_inf.mp hv).2)
    (by
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp (hsubU y hy)
      exact ⟨a, Submodule.mem_inf.mpr ⟨ha, hy⟩, rfl⟩)
  exact ⟨graphSub f, mem_metschFamily_I e p f, hf ▸ inf_le_left⟩

/-- A plane through `g` lies in one of the hyperplanes `H_P`. -/
theorem blocks_through (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) (π : Submodule K (Amb K L))
    (hπ : finrank K π = 3) (hg : gLine K L ≤ π) :
    ∃ ℓ ∈ metschFamily e, ℓ ≤ π := by
  have hlt : gLine K L < π := lt_of_le_of_ne hg (by
    intro h; have := finrank_gLine (K := K) hL; rw [h, hπ] at this; omega)
  obtain ⟨x, hxπ, hxg⟩ := IsConcreteLE.exists_of_lt hlt
  have hQ : ∃ Q : Projectivization K L, x.2.2 ∈ Q.submodule := by
    by_cases hb : x.2.2 = 0
    · obtain ⟨Q⟩ := (inferInstance : Nonempty (Projectivization K L))
      exact ⟨Q, hb ▸ Submodule.zero_mem _⟩
    · refine ⟨Projectivization.mk K _ hb, ?_⟩
      rw [Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self _
  obtain ⟨Q, hxQ⟩ := hQ
  have hxH : x ∈ hypOf (e (e.symm Q)) := by
    rw [mem_hypOf, Equiv.apply_symm_apply]; exact hxQ
  refine ⟨_, mem_metschFamily_II e (e.symm Q) hxH hxg, sup_le ((ptOf_le_gLine _).trans hg)
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hxπ)⟩

/-- A plane meeting `g` in a point `P` meets `H_P` in a line through `P`. -/
theorem blocks_point (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) (π : Submodule K (Amb K L))
    (hπ : finrank K π = 3) (hd : ¬ Disjoint π (gLine K L)) (hg : ¬ gLine K L ≤ π) :
    ∃ ℓ ∈ metschFamily e, ℓ ≤ π := by
  rw [Submodule.disjoint_def] at hd
  push Not at hd
  obtain ⟨u, huπ, hug, hu0⟩ := hd
  have hu2 : u.2 = 0 := hug
  have hu1 : u.1 ≠ 0 := fun h => hu0 (Prod.ext h hu2)
  set P := Projectivization.mk K u.1 hu1
  have hptπ : ptOf (L := L) P ≤ π := by
    rw [ptOf, Submodule.span_singleton_le_iff_mem]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep K u.1 hu1
    have : ((P.rep, 0) : Amb K L) = (a : K) • u := by
      refine Prod.ext ?_ ?_
      · simp only [Prod.smul_fst]; rw [← ha]; rfl
      · simp [hu2]
    rw [this]; exact π.smul_mem _ huπ
  have hnle : ¬ (π ⊓ hypOf (e P) ≤ gLine K L) := by
    intro hle
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq π (hypOf (e P))
    have h2 := Submodule.finrank_le (π ⊔ hypOf (e P))
    rw [finrank_amb hL] at h2
    rw [hπ, finrank_hypOf hL] at h1
    have heq : π ⊓ hypOf (e P) = gLine K L :=
      Submodule.eq_of_le_of_finrank_eq hle (by
        have := Submodule.finrank_mono hle
        rw [finrank_gLine hL] at this ⊢; omega)
    exact hg (heq ▸ inf_le_left)
  obtain ⟨x, hx, hxg⟩ := Set.not_subset.mp hnle
  obtain ⟨hxπ, hxH⟩ := Submodule.mem_inf.mp hx
  exact ⟨_, mem_metschFamily_II e P hxH hxg,
    sup_le hptπ ((Submodule.span_singleton_le_iff_mem _ _).mpr hxπ)⟩

theorem metschFamily_blocks (hL : finrank K L = 2)
    (e : Projectivization K (K × K) ≃ Projectivization K L) :
    BlocksPlanes (metschFamily e) := by
  intro π hπ
  by_cases hd : Disjoint π (gLine K L)
  · exact blocks_skew hL e π hπ hd
  · by_cases hg : gLine K L ≤ π
    · exact blocks_through hL e π hπ hg
    · exact blocks_point hL e π hπ hd hg

end Blocking

end MetschPlaneBlockers
