import Conjectures.JustInfiniteDenseNormalSubgroup.Step
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Separation.Regular

/-!
# The inverse limit

`Lim` is the inverse limit of the groups `(stage n).G`.  We prove the statements about it from
Sections 3 and 4 of the written proof: `exists_K_le` (closed subgroups normalized by an open
subgroup are open), `normalClosure_ne_top` (the normal closure of a finite set is proper) and
`topologicalClosure_closure_ne_top` (no finite set generates a dense subgroup).
-/

open scoped Pointwise

namespace JustInfiniteDenseNormalSubgroup

instance {H A : Type} [Group H] [AddCommGroup A] (ρ : H →* AddMonoid.End A) :
    TopologicalSpace (SD ρ) := ⊥

instance {H A : Type} [Group H] [AddCommGroup A] (ρ : H →* AddMonoid.End A) :
    DiscreteTopology (SD ρ) := ⟨rfl⟩

/-- The inverse limit of the groups `(stage n).G`, as a subgroup of their product. -/
def Lim : Subgroup (∀ n, (stage n).G) where
  carrier := {x | ∀ n, down n (x (n + 1)) = x n}
  one_mem' := fun n => map_one (down n)
  mul_mem' := fun {x y} hx hy n => by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, hx n, hy n]
  inv_mem' := fun {x} hx n => by rw [Pi.inv_apply, Pi.inv_apply, map_inv, hx n]

theorem isClosed_Lim : IsClosed (Lim : Set (∀ n, (stage n).G)) := by
  have : (Lim : Set (∀ n, (stage n).G)) = ⋂ n, {x | down n (x (n + 1)) = x n} := by
    ext x
    rw [Set.mem_iInter]
    rfl
  rw [this]
  exact isClosed_iInter fun n => isClosed_eq
    (continuous_of_discreteTopology.comp (continuous_apply (n + 1))) (continuous_apply n)

instance : CompactSpace Lim := isCompact_iff_compactSpace.mp isClosed_Lim.isCompact

instance (n : ℕ) : SecondCountableTopology (stage n).G :=
  have : Countable (stage n).G := Finite.to_countable
  inferInstance

instance : SecondCountableTopology Lim :=
  inferInstanceAs (SecondCountableTopology (Lim : Set (∀ n, (stage n).G)))

/-- The projection `G → G_n`. -/
noncomputable def pr (n : ℕ) : Lim →* (stage n).G := (Pi.evalMonoidHom _ n).comp Lim.subtype

theorem down_pr (n : ℕ) (x : Lim) : down n (pr (n + 1) x) = pr n x := x.2 n

theorem continuous_pr (n : ℕ) : Continuous (pr n) :=
  (continuous_apply n).comp continuous_subtype_val

theorem pr_ext {x y : Lim} (h : ∀ n, pr n x = pr n y) : x = y := Subtype.ext (funext h)

theorem pr_eq_of_le {x y : Lim} {m n : ℕ} (h : m ≤ n) (hn : pr n x = pr n y) :
    pr m x = pr m y := by
  induction n, h using Nat.le_induction with
  | base => exact hn
  | succ n _ ih => exact ih (by rw [← down_pr n x, ← down_pr n y, hn])

theorem pr_surjective (n : ℕ) : Function.Surjective (pr n) := by
  classical
  have hy : ∀ n (g : (stage n).G), ∃ y : ∀ k, (stage k).G,
      y n = g ∧ ∀ k < n, down k (y (k + 1)) = y k := by
    intro n
    induction n with
    | zero => exact fun g => ⟨Function.update 1 0 g, by simp, fun k hk => absurd hk (by omega)⟩
    | succ n ih =>
      intro g
      obtain ⟨y, h1, h2⟩ := ih (down n g)
      refine ⟨Function.update y (n + 1) g, by simp, fun k hk => ?_⟩
      rw [Function.update_of_ne (by omega : k ≠ n + 1)]
      by_cases h : k = n
      · subst h
        rw [Function.update_self, h1]
      · rw [Function.update_of_ne (by omega : k + 1 ≠ n + 1)]
        exact h2 k (by omega)
  intro g
  obtain ⟨y, h1, h2⟩ := hy n g
  let x : ∀ k, (stage k).G := fun k => Nat.rec (motive := fun k => (stage k).G) (y 0) (fun k xk =>
    if down k (y (k + 1)) = xk then y (k + 1) else Function.surjInv (down_surjective k) xk) k
  have hx : ∀ k, x (k + 1) =
    if down k (y (k + 1)) = x k then y (k + 1)
      else Function.surjInv (down_surjective k) (x k) := fun k => rfl
  have hxL : x ∈ Lim := by
    intro k
    rw [hx]
    split_ifs with h
    · exact h
    · exact Function.surjInv_eq _ _
  have hxy : ∀ k ≤ n, x k = y k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro hk
      rw [hx, ite_eq_left ((h2 k (by omega)).trans (ih (by omega)).symm)]
  exact ⟨⟨x, hxL⟩, (hxy n le_rfl).trans h1⟩

/-- The kernel `K_n` of `G → G_n`. -/
noncomputable def K (n : ℕ) : Subgroup Lim := (pr n).ker

theorem mem_K {n : ℕ} {x : Lim} : x ∈ K n ↔ pr n x = 1 := Iff.rfl

theorem K_anti {m n : ℕ} (h : m ≤ n) : K n ≤ K m := fun x hx => by
  rw [mem_K, ← map_one (pr m)]
  exact pr_eq_of_le h (hx.trans (map_one (pr n)).symm)

theorem isOpen_K (n : ℕ) : IsOpen (K n : Set Lim) :=
  (isOpen_discrete {(1 : (stage n).G)}).preimage (continuous_pr n)

/-- The subgroups `K_n` are a neighbourhood basis of `1`. -/
theorem exists_K_subset {O : Set Lim} (hO : IsOpen O) (h1 : (1 : Lim) ∈ O) :
    ∃ n, (K n : Set Lim) ⊆ O := by
  obtain ⟨O', hO', rfl⟩ := isOpen_induced_iff.mp hO
  obtain ⟨I, u, hu, hI⟩ := isOpen_pi_iff.mp hO' 1 h1
  refine ⟨I.sup id, fun x hx => hI fun i hi => ?_⟩
  have h2 : pr i x = 1 := K_anti (Finset.le_sup (f := id) hi) hx
  change pr i x ∈ u i
  rw [h2]
  exact (hu i hi).2

/-- An element of the kernel of `G_{n+1} → G_n` lifts to `K_n`. -/
theorem exists_lift_ker {n : ℕ} {k : (stage (n + 1)).G} (hk : k ∈ (down n).ker) :
    ∃ x ∈ K n, pr (n + 1) x = k := by
  obtain ⟨x, rfl⟩ := pr_surjective (n + 1) k
  exact ⟨x, by rwa [mem_K, ← down_pr], rfl⟩

theorem K_noncomm (n : ℕ) : ∃ a ∈ K n, ∃ b ∈ K n, a * b ≠ b * a := by
  obtain ⟨a, ha, b, hb, hab⟩ := ker_down_noncomm n
  obtain ⟨a, ha', rfl⟩ := exists_lift_ker ha
  obtain ⟨b, hb', rfl⟩ := exists_lift_ker hb
  exact ⟨a, ha', b, hb', fun h => hab (by rw [← map_mul, h, map_mul])⟩

/-! ### Section 3 -/

/-- Step 1: a nontrivial subgroup of `G_n` that is normalized by `V` meets `V`. -/
theorem exists_inl_mem {S : Stage} (D : Subgroup S.G) (hD : D ≠ ⊥)
    (hN : ∀ v, ∀ d ∈ D, SD.inl S.ρ v * d * (SD.inl S.ρ v)⁻¹ ∈ D) :
    ∃ v ≠ 0, SD.inl S.ρ v ∈ D := by
  obtain ⟨d, hd, hd1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hD).elim
    fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ D, d ≠ 1)
  by_cases h : ∀ v, S.ρ d.grp v = v
  · have h1 : d.grp = 1 := S.faithful _ h
    refine ⟨d.vec, fun h0 => hd1 (SD.ext h0 h1), ?_⟩
    rwa [← SD.eq_inl h1]
  · push Not at h
    obtain ⟨v, hv⟩ := h
    refine ⟨v - S.ρ d.grp v, fun h0 => hv (sub_eq_zero.mp h0).symm, ?_⟩
    rw [← SD.inl_conj_mul_inv]
    exact D.mul_mem (hN v d hd) (D.inv_mem hd)

/-- Section 3: a nontrivial closed subgroup that is normalized by an open subgroup contains some
`K_n`. -/
theorem exists_K_le (O M : Subgroup Lim) (hO : IsOpen (O : Set Lim)) (hM : IsClosed (M : Set Lim))
    (hM1 : M ≠ ⊥) (hOM : ∀ o ∈ O, ∀ m ∈ M, o * m * o⁻¹ ∈ M) : ∃ n, K n ≤ M := by
  obtain ⟨n₀, hn₀⟩ := exists_K_subset hO O.one_mem
  obtain ⟨g, hg, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.mp hM1).elim
    fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ M, d ≠ 1)
  obtain ⟨n₁, hn₁⟩ : ∃ n, pr n g ≠ 1 := by
    by_contra! h
    exact hg1 (pr_ext fun n => (h n).trans (map_one _).symm)
  let n := max n₀ n₁
  -- `D m` is the image of `M` in `G_m`
  let D : ∀ m, Subgroup (stage m).G := fun m => M.map (pr m)
  have hDn : ∀ m ≥ n, ∀ k ∈ (down m).ker, ∀ d ∈ D (m + 1), k * d * k⁻¹ ∈ D (m + 1) := by
    rintro m hm k hk _ ⟨d, hd, rfl⟩
    obtain ⟨x, hx, rfl⟩ := exists_lift_ker hk
    have hxO : x ∈ O := hn₀ (K_anti ((le_max_left n₀ n₁).trans hm) hx)
    exact ⟨x * d * x⁻¹, hOM x hxO d hd, by rw [map_mul, map_mul, map_inv]⟩
  have hstep : ∀ m ≥ n, (∃ v ≠ 0, SD.inl (stage (m + 1)).ρ v ∈ D (m + 1)) →
      (down (m + 1)).ker ≤ D (m + 2) := by
    rintro m hm ⟨v, hv, hvD⟩
    let B : AddSubgroup (stage (m + 1)).V :=
      { carrier := {v | SD.inl (stage (m + 1)).ρ v ∈ D (m + 1)}
        zero_mem' := (D (m + 1)).one_mem
        add_mem' := fun {a b} ha hb => by
          change SD.inl (stage (m + 1)).ρ (a + b) ∈ D (m + 1)
          rw [SD.inl_add]
          exact (D (m + 1)).mul_mem ha hb
        neg_mem' := fun {a} ha => by
          change SD.inl (stage (m + 1)).ρ (-a) ∈ D (m + 1)
          rw [SD.inl_neg]
          exact (D (m + 1)).inv_mem ha }
    refine ker_down_le (m + 1) (D (m + 2)) (hDn (m + 1) (by omega)) B ?_ ?_ ?_
    · intro h
      have : v ∈ B := hvD
      rw [h, AddSubgroup.mem_bot] at this
      exact hv this
    · intro q hq b hb
      have := hDn m hm ⟨0, q⟩ (down_of_mem_N m q hq) _ hb
      rwa [SD.conj_inl] at this
    · rintro b ⟨d, hd, hd'⟩
      exact ⟨pr (m + 2) d, ⟨d, hd, rfl⟩, by rw [down_pr, hd']⟩
  have hV : ∀ m ≥ n, ∃ v ≠ 0, SD.inl (stage (m + 1)).ρ v ∈ D (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      refine exists_inl_mem (D (n + 1)) (fun h => hn₁ ?_)
        fun v d hd => hDn n le_rfl _ (down_inl n v) d hd
      have h1 : pr (n + 1) g ∈ D (n + 1) := ⟨g, hg, rfl⟩
      rw [h, Subgroup.mem_bot, ← map_one (pr (n + 1))] at h1
      rw [← map_one (pr n₁)]
      exact pr_eq_of_le ((le_max_right n₀ n₁).trans (Nat.le_succ n)) h1
    | succ m hm ih =>
      obtain ⟨v, hv⟩ := exists_ne (0 : (stage (m + 2)).V)
      exact ⟨v, hv, hstep m hm ih (down_inl (m + 1) v)⟩
  refine ⟨n + 1, fun g hg => ?_⟩
  -- every image of `g` agrees with the image of an element of `M`
  have hm : ∀ m ≥ n, pr (m + 1) g ∈ D (m + 1) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rw [mem_K.mp hg]
      exact (D (n + 1)).one_mem
    | succ m hm ih =>
      obtain ⟨d, hd, hd'⟩ := ih
      have h1 : pr (m + 2) (g * d⁻¹) ∈ (down (m + 1)).ker := by
        rw [MonoidHom.mem_ker, down_pr, map_mul, map_inv, hd', mul_inv_cancel]
      obtain ⟨e, he, he'⟩ := hstep m hm (hV m hm) h1
      refine ⟨e * d, M.mul_mem he hd, ?_⟩
      rw [map_mul, he', ← map_mul, inv_mul_cancel_right]
  rw [← SetLike.mem_coe, ← hM.closure_eq, mem_closure_iff]
  intro o ho hgo
  obtain ⟨j, hj⟩ := exists_K_subset (ho.preimage (continuous_const_mul g))
    (by simpa using hgo)
  obtain ⟨d, hd, hd'⟩ := hm (max n j) (le_max_left _ _)
  refine ⟨d, ?_, hd⟩
  have h2 : g⁻¹ * d ∈ K j := K_anti ((le_max_right n j).trans (Nat.le_succ _))
    (by rw [mem_K, map_mul, map_inv, hd', inv_mul_cancel])
  have h3 := hj h2
  rwa [Set.mem_preimage, mul_inv_cancel_left] at h3

/-! ### Section 4 -/

theorem mem_normalClosure_iff {G : Type*} [Group G] (E : Set G) (x : G) :
    x ∈ Subgroup.normalClosure E ↔
      ∃ c : ℕ, x ∈ {x | ∃ a ∈ E ∪ E⁻¹, ∃ k, x = k * a * k⁻¹} ^ c := by
  set C : Set G := {x | ∃ a ∈ E ∪ E⁻¹, ∃ k, x = k * a * k⁻¹} with hC
  have hCinv : C⁻¹ = C := by
    have h : ∀ x ∈ C, x⁻¹ ∈ C := by
      rintro _ ⟨a, ha, k, rfl⟩
      refine ⟨a⁻¹, ?_, k, by group⟩
      rcases ha with ha | ha
      · exact Or.inr (by simpa using ha)
      · exact Or.inl ha
    ext x
    exact ⟨fun hx => inv_inv x ▸ h _ hx, fun hx => h x hx⟩
  have hCN : C ⊆ Subgroup.normalClosure E := by
    rintro _ ⟨a, ha, k, rfl⟩
    refine Subgroup.normalClosure_normal.conj_mem a ?_ k
    rcases ha with ha | ha
    · exact Subgroup.subset_normalClosure ha
    · exact inv_mem_iff.mp (Subgroup.subset_normalClosure ha)
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, hax⟩ := Group.mem_conjugatesOfSet_iff.mp hx
      obtain ⟨k, hk⟩ := isConj_iff.mp hax
      exact ⟨1, by rw [pow_one]; exact ⟨a, Or.inl ha, k, hk.symm⟩⟩
    | one => exact ⟨0, by rw [pow_zero]; exact Set.one_mem_one⟩
    | mul x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx
      obtain ⟨d, hd⟩ := hy
      exact ⟨c + d, by rw [pow_add]; exact Set.mul_mem_mul hc hd⟩
    | inv x _ hx =>
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, by rw [← hCinv, inv_pow]; exact Set.inv_mem_inv.mpr hc⟩
  · rintro ⟨c, hc⟩
    induction c generalizing x with
    | zero =>
      rw [pow_zero, Set.mem_one] at hc
      exact hc ▸ one_mem _
    | succ c ih =>
      rw [pow_succ] at hc
      obtain ⟨y, hy, z, hz, rfl⟩ := hc
      exact mul_mem (ih y hy) (hCN hz)

/-- Section 4: the normal closure of a finite subset of `G` is a proper subgroup. -/
theorem normalClosure_ne_top (E : Set Lim) (hE : E.Finite) : Subgroup.normalClosure E ≠ ⊤ := by
  classical
  intro htop
  set E' : Set Lim := E ∪ E⁻¹ with hE'
  have hfin : E'.Finite := hE.union hE.inv
  set C : Set Lim := {x | ∃ a ∈ E', ∃ k, x = k * a * k⁻¹} with hC
  have hCc : IsCompact C := by
    have : C = ⋃ a ∈ E', Set.range fun k : Lim => k * a * k⁻¹ := by
      ext x
      simp only [hC, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_range, exists_prop, eq_comm]
    rw [this]
    exact hfin.isCompact_biUnion fun a _ => isCompact_range (by fun_prop)
  have hCpow : ∀ c : ℕ, IsCompact (C ^ c) := by
    intro c
    induction c with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ c ih => rw [pow_succ]; exact ih.mul hCc
  have hcov : ⋃ c : ℕ, C ^ c = Set.univ := by
    refine Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ?_
    exact (mem_normalClosure_iff E x).mp (htop ▸ Subgroup.mem_top x)
  obtain ⟨c, x, hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun c : ℕ => (hCpow c).isClosed) hcov
  obtain ⟨j, hj⟩ := exists_K_subset
    (isOpen_interior.preimage (continuous_const_mul x)) (by simpa using hx)
  let n := max (max c j) E'.ncard
  let φ := pr (n + 1)
  have hlt := stage_ncard_lt (n := n) (c := c) (by omega) (φ '' E')
    ((Set.ncard_image_le hfin).trans (le_max_right _ _))
  refine absurd hlt (not_lt.mpr ?_)
  rw [← Set.ncard_univ]
  refine Set.ncard_le_ncard_of_injOn (fun v => φ x * SD.inl _ v) (fun v _ => ?_) ?_
    (Set.toFinite _)
  · obtain ⟨y, hy, hy'⟩ := exists_lift_ker (n := n) (MonoidHom.mem_ker.mpr (down_inl n v))
    have h1 : x * y ∈ C ^ c := interior_subset (hj (K_anti (by omega) hy))
    obtain ⟨f, hf⟩ := Set.mem_pow.mp h1
    change φ x * SD.inl _ v ∈ _
    rw [← hy', ← map_mul, ← hf, map_list_prod, List.map_ofFn]
    refine Set.mem_pow.mpr ⟨fun i => ⟨φ (f i), ?_⟩, rfl⟩
    obtain ⟨a, ha, k, hk⟩ := (f i).2
    exact ⟨φ a, ⟨a, ha, rfl⟩, φ k, by rw [hk, map_mul, map_mul, map_inv]⟩
  · intro v _ w _ h
    exact congrArg SD.vec (mul_left_cancel h)

/-- `G` is not finitely generated as a profinite group. -/
theorem topologicalClosure_closure_ne_top (E : Set Lim) (hE : E.Finite) :
    (Subgroup.closure E).topologicalClosure ≠ ⊤ := by
  intro htop
  have := hE.to_subtype
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin E
  let a : Fin n → Lim := fun i => (e.symm i).1
  refine stage_closure_ne_top le_rfl (fun i => pr (n + 1) (a i)) ?_
  let D : Subgroup (stage (n + 1)).G := Subgroup.closure (Set.range fun i => pr (n + 1) (a i))
  have h1 : (Subgroup.closure E).topologicalClosure ≤ D.comap (pr (n + 1)) := by
    refine Subgroup.topologicalClosure_minimal _ ?_
      ((isClosed_discrete (D : Set (stage (n + 1)).G)).preimage (continuous_pr (n + 1)))
    rw [Subgroup.closure_le]
    intro x hx
    exact Subgroup.subset_closure ⟨e ⟨x, hx⟩, by simp [a]⟩
  rw [eq_top_iff]
  intro g _
  obtain ⟨x, rfl⟩ := pr_surjective (n + 1) g
  have h2 : x ∈ (Subgroup.closure E).topologicalClosure := htop ▸ Subgroup.mem_top x
  exact h1 h2

end JustInfiniteDenseNormalSubgroup
