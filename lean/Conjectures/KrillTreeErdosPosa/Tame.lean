import Conjectures.KrillTreeErdosPosa.Extend
import Conjectures.KrillTreeErdosPosa.Game
import Conjectures.KrillTreeErdosPosa.Partition

/-!
# Tame trees

The singular case of the induction, and with it Theorem 5.2 of the written proof
(`exists_disjoint_copies`): a tame tree has `κ` disjoint copies in every graph in which no set of
fewer than `κ` vertices meets all copies. At the first `ω`-Erdős cardinal all trees are tame
(`tame_of_erdos`, Lemma 5.1).
-/

universe u

namespace KrillTreeErdosPosa

open Set Cardinal Order Forest

section Singular

variable {V W : Type u} {T : Forest V} {Γ : SimpleGraph W} {o : V} {lam : Cardinal.{u}}

/-- The case of a singular number of new vertices. -/
theorem Good.extend_singular (hT : Tame T lam) {σ : Cardinal.{u}}
    (IH : ∀ σ' < σ, ∀ μ : Cardinal.{u}, μ.IsRegular → lam ≤ μ → ∀ U : Set V, o ∈ U →
      (∀ x ∈ U, nbh T μ x ⊆ U) → #U < μ → ∀ f : V → W, Good T Γ o U f → ∀ A : Set V, #A ≤ σ' →
        ∃ f' : V → W, Good T Γ o (U ∪ A) f' ∧ EqOn f f' U)
    {μ : Cardinal.{u}} (hμ : μ.IsRegular) (hlμ : lam ≤ μ) (hμσ : μ < σ) (hσ : σ.ord.cof < σ)
    {U : Set V} (hoU : o ∈ U) (hU : ∀ x ∈ U, nbh T μ x ⊆ U) (hUc : #U < μ) {f : V → W}
    (hf : Good T Γ o U f) (A : Set V) (hA : #A ≤ σ) :
    ∃ f' : V → W, Good T Γ o (U ∪ A) f' ∧ EqOn f f' U := by
  classical
  have hσ0 : ℵ₀ ≤ σ := hμ.aleph0_le.trans hμσ.le
  let J := σ.ord.ToType
  obtain ⟨e, he⟩ : ∃ e : J → V, A ⊆ range e := by
    rw [← mk_ord_toType σ] at hA
    obtain ⟨j⟩ := hA
    refine ⟨fun i => if h : ∃ a : A, j a = i then h.choose else o, fun a ha => ⟨j ⟨a, ha⟩, ?_⟩⟩
    have h : ∃ b : A, j b = j ⟨a, ha⟩ := ⟨_, rfl⟩
    simp only [h, ↓reduceDIte]
    exact congrArg Subtype.val (j.injective h.choose_spec)
  obtain ⟨I, hI, hIc⟩ := Order.exists_cof_eq (α := J)
  rw [Ordinal.cof_toType] at hIc
  -- the bounds for the sizes of the stages
  let m₀ : Cardinal.{u} := max μ #I
  have hm₀ : m₀ < σ := max_lt hμσ (hIc ▸ hσ)
  have hm₀' : ℵ₀ ≤ m₀ := hμ.aleph0_le.trans (le_max_left _ _)
  let s : I → Cardinal.{u} := fun i => max m₀ #(Iic (i : J))
  have hs : Monotone s := fun i j hij =>
    max_le_max le_rfl (mk_le_mk_of_subset (Iic_subset_Iic.2 hij))
  have hsσ : ∀ i, s i < σ := fun i => by
    refine max_lt hm₀ ?_
    rw [← Iio_insert]
    exact mk_insert_le.trans_lt (add_lt_of_lt hσ0 (card_Iio_ord _) (one_lt_aleph0.trans_le hσ0))
  let θ : I → Cardinal.{u} := fun i => max m₀ (⨆ j : Iio i, s j)
  have hsθ : ∀ i j, j < i → s j ≤ θ i := fun i j hij =>
    (le_ciSup (f := fun j : Iio i => s j) bddAbove_of_small ⟨j, hij⟩).trans (le_max_right _ _)
  have hlθ : ∀ i, lam ≤ succ (θ i) := fun i =>
    hlμ.trans ((le_max_left _ _).trans ((le_max_left _ _).trans (le_succ _)))
  have hθ0 : ∀ i, ℵ₀ ≤ θ i := fun i => hm₀'.trans (le_max_left _ _)
  -- enumerations of the poor children
  have hp : ∀ x : V, ∀ i : I, ∃ p : Ordinal.{u} → V,
      ∀ c, T.Child x c → Poor T (succ (θ i)) c → ∃ ξ < (θ i).ord, p ξ = c := by
    intro x i
    have h1 := lt_succ_iff.1 (hT _ (hlθ i) (isRegular_succ (hθ0 i)) x)
    obtain ⟨j⟩ := h1.trans_eq (mk_ord_toType (θ i)).symm
    let q : {c | T.Child x c ∧ Poor T (succ (θ i)) c} → Ordinal.{u} := fun c =>
      (Ordinal.ToType.toOrd (j c)).1
    have hq : Function.Injective q := fun a b h =>
      j.injective (Ordinal.ToType.mk.symm.injective (Subtype.ext h))
    refine ⟨fun ξ => if h : ∃ c, q c = ξ then h.choose else o, fun c h1 h2 =>
      ⟨q ⟨c, h1, h2⟩, (Ordinal.ToType.toOrd (j ⟨c, h1, h2⟩)).2, ?_⟩⟩
    have h : ∃ d, q d = q ⟨c, h1, h2⟩ := ⟨_, rfl⟩
    simp only [h, ↓reduceDIte]
    exact congrArg Subtype.val (hq h.choose_spec)
  choose p hp using hp
  let N : I → V → Set V := fun i x =>
    insert (T.par x) (range fun q : I × (s i).ord.ToType => p x q.1 (Ordinal.ToType.toOrd q.2))
  have hNmem : ∀ i x k, ∀ ξ < (s i).ord, p x k ξ ∈ N i x := fun i x k ξ hξ =>
    Or.inr ⟨(k, Ordinal.ToType.mk ⟨ξ, hξ⟩), by simp⟩
  have hNm : ∀ i j, i ≤ j → ∀ x, N i x ⊆ N j x := by
    rintro i j hij x y (rfl | ⟨⟨k, ξ⟩, rfl⟩)
    · exact Or.inl rfl
    · exact hNmem j x k _ ((Ordinal.ToType.toOrd ξ).2.trans_le (ord_le_ord.2 (hs hij)))
  have hs0 : ∀ i, ℵ₀ ≤ s i := fun i => hm₀'.trans (le_max_left _ _)
  have hNc : ∀ i x, #(N i x) < succ (s i) := by
    intro i x
    rw [lt_succ_iff]
    refine mk_insert_le.trans (add_le_of_le (hs0 i) (mk_range_le.trans ?_)
      (one_lt_aleph0.le.trans (hs0 i)))
    rw [mk_prod, lift_id, lift_id, mk_ord_toType]
    exact mul_le_of_le (hs0 i) ((le_max_right _ _).trans (le_max_left _ _)) le_rfl
  let K : I → Set V := fun i => Cl (N i) (U ∪ e '' Iic (i : J))
  have hK₀ : ∀ i, U ⊆ K i := fun i => subset_union_left.trans (subset_Cl _ _)
  have hKm : Monotone K := fun i j hij => Cl_mono (hNm i j hij)
    (union_subset_union_right _ (image_mono (Iic_subset_Iic.2 hij)))
  have hKc : ∀ i, #(K i) < succ (s i) := by
    intro i
    refine card_Cl_lt (isRegular_succ (hs0 i)) (lt_succ_of_le (hs0 i)) (hNc i) ?_
    rw [lt_succ_iff]
    refine (mk_union_le _ _).trans (add_le_of_le (hs0 i) ?_ (mk_image_le.trans (le_max_right _ _)))
    exact hUc.le.trans ((le_max_left _ _).trans (le_max_left _ _))
  have H : ∀ i, ∀ f : V → W, Good T Γ o (U ∪ ⋃ j : Iio i, K j) f →
      ∃ f' : V → W, Good T Γ o (K i) f' ∧ EqOn f f' (U ∪ ⋃ j : Iio i, K j) := by
    intro i f hf
    have hKi : #(K i) ≤ s i := lt_succ_iff.1 (hKc i)
    by_cases hi : ∃ j, j < i
    · obtain ⟨j₀, hj₀⟩ := hi
      have hmem : ∀ x ∈ U ∪ ⋃ j : Iio i, K j, ∃ j, j < i ∧ x ∈ K j := by
        rintro x (hx | hx)
        · exact ⟨j₀, hj₀, hK₀ _ hx⟩
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
          exact ⟨j, j.2, hj⟩
      have hmem' : ∀ j, j < i → K j ⊆ U ∪ ⋃ j : Iio i, K j := fun j hj =>
        (subset_iUnion (fun j : Iio i => K j) ⟨j, hj⟩).trans subset_union_right
      have hc : ∀ x ∈ U ∪ ⋃ j : Iio i, K j, nbh T (succ (θ i)) x ⊆ U ∪ ⋃ j : Iio i, K j := by
        intro x hx y hy
        obtain ⟨j, hj, hxj⟩ := hmem x hx
        rcases hy with rfl | hy
        · exact hmem' j hj (Cl_closed _ _ x hxj (Or.inl rfl))
        · obtain ⟨ξ, hξ, rfl⟩ := hp x i y hy.1 hy.2
          obtain ⟨k, hk, hξk⟩ : ∃ k, k < i ∧ ξ < (s k).ord := by
            rw [lt_ord] at hξ
            rcases lt_max_iff.1 hξ with h | h
            · exact ⟨j, hj, lt_ord.2 (h.trans_le (le_max_left _ _))⟩
            · have : Nonempty (Iio i) := ⟨⟨j, hj⟩⟩
              obtain ⟨k, hk⟩ := exists_lt_of_lt_ciSup h
              exact ⟨k, k.2, lt_ord.2 hk⟩
          refine hmem' (max j k) (max_lt hj hk) ?_
          refine Cl_closed _ _ x (hKm (le_max_left _ _) hxj) (hNmem _ x i ξ ?_)
          exact hξk.trans_le (ord_le_ord.2 (hs (le_max_right _ _)))
      have hcard : #(U ∪ ⋃ j : Iio i, K j : Set V) < succ (θ i) := by
        have hr := isRegular_succ (hθ0 i)
        refine (mk_union_le _ _).trans_lt (add_lt_of_lt hr.aleph0_le ?_ ?_)
        · exact hUc.trans_le ((le_max_left _ _).trans ((le_max_left _ _).trans (le_succ _)))
        · refine (card_iUnion_lt_iff_forall_of_isRegular hr ?_).2 fun j => ?_
          · rw [lt_succ_iff]
            exact (mk_set_le _).trans ((le_max_right _ _).trans (le_max_left _ _))
          · exact (hKc j).trans_le (succ_le_succ (hsθ i j j.2))
      obtain ⟨f', hf', hff'⟩ := IH (s i) (hsσ i) _ (isRegular_succ (hθ0 i)) (hlθ i) _ (Or.inl hoU)
        hc hcard f hf (K i) hKi
      exact ⟨f', hf'.mono subset_union_right, hff'⟩
    · have he : U ∪ ⋃ j : Iio i, K j = U := by
        rw [union_eq_left]
        exact iUnion_subset fun j => absurd ⟨j.1, j.2⟩ hi
      rw [he] at hf ⊢
      obtain ⟨f', hf', hff'⟩ := IH (s i) (hsσ i) _ hμ hlμ _ hoU hU hUc f hf (K i) hKi
      exact ⟨f', hf'.mono subset_union_right, hff'⟩
  obtain ⟨f', hf', hff'⟩ := Good.chain hK₀ hKm H hf
  refine ⟨f', hf'.mono (union_subset_union_right _ fun a ha => ?_), hff'⟩
  obtain ⟨j, rfl⟩ := he ha
  obtain ⟨i, hi, hji⟩ := hI j
  exact mem_iUnion.2 ⟨⟨i, hi⟩, subset_Cl _ _ (Or.inr (mem_image_of_mem _ hji))⟩

/-- The Claim in the proof of Theorem 5.2: a good map on a small `μ`-closed set extends to any
larger set. -/
theorem exists_good_extension (hroot : RootRich T Γ o) (ho : ∀ v, T.lev v = 0 ↔ v = o)
    (hT : Tame T lam) (hlam : ℵ₀ < lam) (σ : Cardinal.{u}) :
    ∀ μ : Cardinal.{u}, μ.IsRegular → lam ≤ μ → ∀ U : Set V, o ∈ U →
      (∀ x ∈ U, nbh T μ x ⊆ U) → #U < μ → ∀ f : V → W, Good T Γ o U f → ∀ A : Set V, #A ≤ σ →
        ∃ f' : V → W, Good T Γ o (U ∪ A) f' ∧ EqOn f f' U := by
  induction σ using WellFoundedLT.induction with
  | _ σ ih =>
    intro μ hμ hlμ U hoU hU hUc f hf A hA
    rcases le_or_gt σ μ with hσ | hσ
    · exact hf.extend_le hroot ho hT hlam hμ hlμ hoU hU hUc A (hA.trans hσ)
    have hσ0 : ℵ₀ ≤ σ := hμ.aleph0_le.trans hσ.le
    by_cases hr : σ.IsRegular
    · have hlσ : lam ≤ σ := hlμ.trans hσ.le
      have hc : #(Cl (nbh T σ) U) < σ := card_Cl_lt hr (hlam.trans_le hlσ)
        (card_nbh_lt hT hlσ hr) (hUc.trans hσ)
      obtain ⟨f₁, hf₁, h₁⟩ := ih _ hc μ hμ hlμ U hoU hU hUc f hf _ le_rfl
      obtain ⟨f₂, hf₂, h₂⟩ := (hf₁.mono subset_union_right).extend_le hroot ho hT hlam hr hlσ
        (subset_Cl _ _ hoU) (Cl_closed _ _) hc A hA
      exact ⟨f₂, hf₂.mono (union_subset_union_left _ (subset_Cl _ _)), fun x hx =>
        (h₁ hx).trans (h₂ (subset_Cl _ _ hx))⟩
    · exact hf.extend_singular hT ih hμ hlμ hσ (IsSingular.of_not_isRegular hσ0 hr).cof_ord_lt
        hoU hU hUc A hA

end Singular

/-! ### Many copies of a tree above a new root -/

section Hat

variable {V W : Type u} (K : Type u) (T : Forest V)

/-- The tree whose root has the roots of disjoint copies of `T`, one for each element of `K`, as
children. -/
noncomputable def hat : Forest (Option (K × V)) where
  par
    | none => none
    | some (i, v) => if T.lev v = 0 then none else some (i, T.par v)
  lev
    | none => 0
    | some (_, v) => T.lev v + 1
  par_root
    | none, _ => rfl
    | some (_, v), h => by simp at h
  lev_par
    | none, h => absurd rfl h
    | some (i, v), _ => by
        by_cases h : T.lev v = 0
        · simp [h]
        · simp [h, T.lev_par v h]

variable {K T}

theorem hat_child {i j : K} {v c : V} :
    (hat K T).Child (some (i, v)) (some (j, c)) ↔ i = j ∧ T.Child v c := by
  by_cases h : T.lev c = 0
  · simp [Forest.Child, hat, h]
  · have h' : ¬ 0 = T.lev c := fun e => h e.symm
    simp [Forest.Child, hat, h, h', eq_comm]

theorem hat_desc {i : K} {v : V} {y : Option (K × V)} :
    (hat K T).Desc (some (i, v)) y ↔ ∃ x, y = some (i, x) ∧ T.Desc v x := by
  constructor
  · intro h
    refine Desc.rec_child (T := hat K T) (v := some (i, v))
      (P := fun y => ∃ x, y = some (i, x) ∧ T.Desc v x) ⟨v, rfl, T.desc_refl v⟩ ?_ y h
    rintro (_ | ⟨j, w⟩) hy hne ⟨x, hx, hvx⟩
    · exact absurd hx (by simp [hat])
    · by_cases h0 : T.lev w = 0
      · exact absurd hx (by simp [hat, h0])
      · have : j = i ∧ T.par w = x := by simpa [hat, h0] using hx
        obtain ⟨rfl, rfl⟩ := this
        exact ⟨w, rfl, hvx.trans (T.desc_par w)⟩
  · rintro ⟨x, rfl, hx⟩
    revert x
    refine Desc.rec_child (desc_refl _ _) fun x hx hne ih => ih.trans ?_
    exact (hat_child.2 ⟨rfl, hx.child hne⟩).desc

theorem hat_bLe {i j : K} {v w : V} (h : BLe T v T w) :
    BLe (hat K T) (some (i, v)) (hat K T) (some (j, w)) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨fun y => y.map fun x => (j, f x.2), by simp [hf.root], ?_, ?_⟩
  · intro y hy hne
    obtain ⟨x, rfl, hx⟩ := hat_desc.1 hy
    have hne' : x ≠ v := fun h => hne (by rw [h])
    have h1 := (hx.child hne').1
    have h2 : (hat K T).par (some (i, x)) = some (i, T.par x) := by simp [hat, h1]
    rw [h2]
    exact hat_child.2 ⟨rfl, hf.child x hx hne'⟩
  · intro y hy z hz hyz
    obtain ⟨x, rfl, hx⟩ := hat_desc.1 hy
    obtain ⟨x', rfl, hx'⟩ := hat_desc.1 hz
    have := hf.inj hx hx' (by simpa using hyz)
    rw [this]

theorem hat_child_none {c : Option (K × V)} {r : V} (hr : ∀ v, T.lev v = 0 ↔ v = r) :
    (hat K T).Child none c ↔ ∃ i, c = some (i, r) := by
  rcases c with _ | ⟨i, v⟩
  · simp [Forest.Child, hat]
  · by_cases h : T.lev v = 0
    · simp [Forest.Child, hat, (hr v).1 h, (hr r).2 rfl]
    · have : v ≠ r := fun e => h ((hr v).2 e)
      simp [Forest.Child, hat, h, this]

theorem hat_tame {lam : Cardinal.{u}} {r : V} (hr : ∀ v, T.lev v = 0 ↔ v = r) (hT : Tame T lam) :
    Tame (hat K T) lam := by
  intro μ hlμ hμ x
  rcases x with _ | ⟨i, v⟩
  · by_cases hK : #K < μ
    · refine lt_of_le_of_lt ?_ hK
      refine (mk_le_mk_of_subset (t := range fun i : K => some (i, r)) ?_).trans mk_range_le
      rintro c ⟨hc, -⟩
      obtain ⟨i, rfl⟩ := (hat_child_none hr).1 hc
      exact ⟨i, rfl⟩
    · refine lt_of_le_of_lt (le_of_eq ?_) hμ.pos
      rw [mk_set_eq_zero_iff, eq_empty_iff_forall_notMem]
      rintro c ⟨hc, hpoor⟩
      refine hK (lt_of_le_of_lt ?_ hpoor)
      obtain ⟨i, rfl⟩ := (hat_child_none hr).1 hc
      refine mk_le_of_injective (f := fun j => ⟨some (j, r), ?_, ?_⟩) fun j k h => ?_
      · rw [hc.2]; exact (hat_child_none hr).2 ⟨j, rfl⟩
      · exact hat_bLe (BLe.refl T r)
      · simpa using h
  · refine lt_of_le_of_lt ?_ (hT μ hlμ hμ v)
    refine (mk_le_mk_of_subset (t := (fun c => some (i, c)) ''
      {c | T.Child v c ∧ Poor T μ c}) ?_).trans mk_image_le
    rintro c ⟨hc, hpoor⟩
    obtain ⟨c, rfl, -⟩ := hat_desc.1 hc.desc
    have hc' := (hat_child.1 hc).2
    refine ⟨c, ⟨hc', lt_of_le_of_lt ?_ hpoor⟩, rfl⟩
    refine mk_le_of_injective (f := fun d => ⟨some (i, d.1), ?_, ?_⟩) fun d e h => ?_
    · rw [hc.2, ← hc'.2]; exact hat_child.2 ⟨rfl, d.2.1⟩
    · exact hat_bLe d.2.2
    · exact Subtype.ext (by simpa using h)

/-- **Theorem 5.2.** Let `T` be a tame tree and `κ ≥ lam`. If `Γ` has a copy of `T` outside every
set of fewer than `κ` vertices, then `Γ` has `κ` disjoint copies of `T`. -/
theorem exists_disjoint_copies {lam : Cardinal.{u}} (hlam : lam.IsRegular) (hlam' : ℵ₀ < lam) {r : V}
    (hr : ∀ v, T.lev v = 0 ↔ v = r) (hT : Tame T lam) (hK : lam ≤ #K) (Γ : SimpleGraph W)
    (hΓ : ∀ X : Set W, #X < #K → ∃ f : SimpleGraph.Copy T.graph Γ, ∀ v, f v ∉ X) :
    ∃ f : K → SimpleGraph.Copy T.graph Γ, ∀ i j, i ≠ j → ∀ v w, f i v ≠ f j w := by
  have ho : ∀ x, (hat K T).lev x = 0 ↔ x = none := by
    rintro (_ | ⟨i, v⟩) <;> simp [hat]
  obtain ⟨g₀, -⟩ := hΓ ∅ (by
    rw [mk_set_eq_zero_iff.2 rfl]
    exact hlam.pos.trans_le hK)
  have hdr : ∀ v, T.Desc r v := fun v => by
    obtain ⟨t, ht, htv⟩ := T.exists_root v
    exact (hr t).1 ht ▸ htv
  have hroot : RootRich (hat K T) Γ none := by
    intro μ c hc hrich Z hZ
    obtain ⟨i, rfl⟩ := (hat_child_none hr).1 hc
    have hle : #{c' | (hat K T).Child ((hat K T).par (some (i, r))) c' ∧
        BLe (hat K T) (some (i, r)) (hat K T) c'} ≤ #K := by
      refine (mk_le_mk_of_subset (t := range fun i : K => some (i, r)) ?_).trans mk_range_le
      rintro c' ⟨hc', -⟩
      rw [hc.2] at hc'
      obtain ⟨j, rfl⟩ := (hat_child_none hr).1 hc'
      exact ⟨j, rfl⟩
    obtain ⟨f, hf⟩ := hΓ Z (hZ.trans_le ((not_lt.1 hrich).trans hle))
    refine ⟨fun y => f ((y.map Prod.snd).getD r), ⟨?_, ?_⟩, fun x _ => hf _⟩
    · intro y hy z hz hyz
      obtain ⟨x, rfl, hx⟩ := hat_desc.1 hy
      obtain ⟨x', rfl, hx'⟩ := hat_desc.1 hz
      have := f.injective hyz
      simp only [Option.map_some, Option.getD_some] at this
      rw [this]
    · intro y hy hne
      obtain ⟨x, rfl, hx⟩ := hat_desc.1 hy
      have hne' : x ≠ r := fun h => hne (by rw [h])
      have h1 := hx.child hne'
      have h2 : (hat K T).par (some (i, x)) = some (i, T.par x) := by simp [hat, h1.1]
      rw [h2]
      exact f.toHom.map_adj (Or.inl h1)
  have hg : Good (hat K T) Γ none {none} fun _ => g₀ r := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x rfl _ _ h; exact absurd rfl h
    · rintro x rfl _ h; exact absurd rfl h
    · rintro x rfl h; exact absurd rfl h
  obtain ⟨f, hf, -⟩ := exists_good_extension hroot ho (hat_tame hr hT) hlam' _ lam hlam le_rfl
    {none} rfl (by
      rintro x rfl y (rfl | ⟨hc, hpoor⟩)
      · rfl
      · exfalso
        obtain ⟨i, rfl⟩ := (hat_child_none hr).1 hc
        refine (lt_of_lt_of_le hpoor hK).not_ge ?_
        refine mk_le_of_injective (f := fun j => ⟨some (j, r), ?_, ?_⟩) fun j k h => ?_
        · rw [hc.2]; exact (hat_child_none hr).2 ⟨j, rfl⟩
        · exact hat_bLe (BLe.refl T r)
        · simpa using h) (by
      rw [mk_singleton]; exact one_lt_aleph0.trans hlam') _ hg univ le_rfl
  have hf' := hf.mono (S' := univ) subset_union_right
  have hadj : ∀ i v c, T.Child v c → Γ.Adj (f (some (i, v))) (f (some (i, c))) := by
    intro i v c hc
    have h1 := hat_child.2 ⟨(rfl : i = i), hc⟩
    have := hf'.adj (some (i, c)) trivial trivial (by simp) (by rw [h1.2]; simp)
    rwa [h1.2] at this
  have hinj : ∀ i j v w, f (some (i, v)) = f (some (j, w)) → i = j ∧ v = w := by
    intro i j v w h
    simpa using hf'.inj _ trivial _ trivial (by simp) (by simp) h
  refine ⟨fun i => ⟨⟨fun v => f (some (i, v)), fun {a b} h => ?_⟩, fun v w h => (hinj i i v w h).2⟩,
    fun i j hij v w h => hij (hinj i j v w h).1⟩
  rcases h with h | h
  · exact hadj i a b h
  · exact (hadj i b a h).symm

end Hat

/-- Recursive choice of a sequence in a large set, where each term excludes few later ones. -/
theorem exists_seq_avoid {V M : Type u} [LinearOrder M] [WellFoundedLT M] {μ : Cardinal.{u}}
    (hμ : μ.IsRegular) (hM : ∀ i : M, #(Iio i) < μ) {Q : Set V} (hQ : μ ≤ #Q) {B : V → Set V}
    (hB : ∀ v ∈ Q, #(B v) < μ) : ∃ c : M → V, ∀ i, c i ∈ Q ∧ ∀ j < i, c i ∉ B (c j) := by
  classical
  have step : ∀ S : Set V, S ⊆ Q → #S < μ → ∃ c ∈ Q, ∀ d ∈ S, c ∉ B d := by
    intro S hS hSc
    by_contra h
    push Not at h
    have hsub : Q ⊆ ⋃ d ∈ S, B d := fun c hc => by
      obtain ⟨d, hd, hdc⟩ := h c hc
      exact mem_biUnion hd hdc
    exact ((mk_le_mk_of_subset hsub).trans_lt
      ((card_biUnion_lt_iff_forall_of_isRegular hμ hSc).2 fun d hd => hB d (hS hd))).not_ge hQ
  obtain ⟨⟨v, -⟩⟩ : Nonempty Q := mk_ne_zero_iff.1 (hμ.pos.trans_le hQ).ne'
  have : Nonempty V := ⟨v⟩
  choose! F hF using step
  let c : M → V := (wellFounded_lt (α := M)).fix fun i ih => F (range fun j : Iio i => ih j j.2)
  have hc : ∀ i, c i = F (range fun j : Iio i => c j) := fun i => WellFounded.fix_eq _ _ _
  have h1 : ∀ i, c i ∈ Q := by
    intro i
    induction i using WellFoundedLT.induction with
    | _ i ih =>
      rw [hc]
      refine (hF _ ?_ (mk_range_le.trans_lt (hM i))).1
      rintro _ ⟨j, rfl⟩
      exact ih j j.2
  refine ⟨c, fun i => ⟨h1 i, fun j hj => ?_⟩⟩
  rw [hc i]
  refine (hF _ ?_ (mk_range_le.trans_lt (hM i))).2 _ ⟨⟨j, hj⟩, rfl⟩
  rintro _ ⟨j, rfl⟩
  exact h1 j

/-- **Lemma 5.1.** If `lam` is the first `ω`-Erdős cardinal, every rooted tree is `lam`-tame. -/
theorem tame_of_erdos {V : Type u} {lam : Cardinal.{u}} (hlam : IsErdosCardinal lam)
    (T : Forest V) : Tame T lam := by
  intro μ hlμ hμ v
  by_contra hcon
  rw [not_lt] at hcon
  have hα : ErdosProp lam.ord.ToType := arrow_mk.1 (by rw [mk_ord_toType]; exact hlam.1)
  obtain ⟨c, hc⟩ := exists_seq_avoid (M := lam.ord.ToType) hμ
    (fun i => (card_Iio_ord i).trans_le hlμ) hcon (fun d hd => hd.2)
  obtain ⟨x, hx, h⟩ := exists_increasing_branches hα T c
  refine (hc (x 1)).2 (x 0) (hx Nat.zero_lt_one) ⟨?_, h 0 1 Nat.zero_lt_one⟩
  rw [(hc (x 0)).1.1.2]
  exact (hc (x 1)).1.1

end KrillTreeErdosPosa
