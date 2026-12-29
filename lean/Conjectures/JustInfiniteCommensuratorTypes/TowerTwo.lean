import Conjectures.JustInfiniteCommensuratorTypes.TowerOne
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.ViaEmbedding

/-!
# The tower with coordinates

`towerTwo` is the tower of Section 4 of the written proof.  Here `P_j` is the wreath product
`D_j ^ (j + 1) ⋊ Sym(j + 1)` with `D_j = Alt(Δ_j)`, acting on `Y_j = Δ_j ^ (j + 1)`.  The
coordinates are numbered `0, …, j`, so that the coordinate with number `z` in the written proof has
the number `z - 1` here.
-/

namespace JustInfiniteCommensuratorTypes

open SemidirectProduct Equiv

/-! ### Subgroups of different orders in an alternating group -/

theorem exists_alt_orderOf {N m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) (hN : m ≤ N) :
    ∃ g : alternatingGroup (Fin N), orderOf g = m := by
  obtain ⟨g, hg⟩ := (Equiv.Perm.exists_with_cycleType_iff (Fin N) (m := {m})).2
    ⟨by simpa using hN, by simp; omega⟩
  have hs : g ∈ alternatingGroup (Fin N) := by
    rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_of_cycleType, hg]
    simpa using (hm.add_odd odd_one).neg_one_pow
  refine ⟨⟨g, hs⟩, ?_⟩
  rw [Subgroup.orderOf_mk, ← Equiv.Perm.lcm_cycleType, hg]
  simp

theorem exists_subgroups (Y : Type) [Fintype Y] {N : ℕ} (hN : 2 * Fintype.card Y + 5 ≤ N) :
    ∃ A : Y → Subgroup (alternatingGroup (Fin N)), (∀ y, A y ≠ ⊤) ∧
      Function.Injective fun y => Nat.card (A y) := by
  let k : Y ≃ Fin (Fintype.card Y) := Fintype.equivFin Y
  have h : ∀ y, ∃ g : alternatingGroup (Fin N), orderOf g = 2 * (k y : ℕ) + 3 := fun y =>
    exists_alt_orderOf ⟨k y + 1, by ring⟩ (by omega) (by have := (k y).2; omega)
  choose g hg using h
  refine ⟨fun y => Subgroup.zpowers (g y), fun y hy => ?_, fun y y' hyy => ?_⟩
  · obtain ⟨a, b, hab⟩ := alt_nonabelian (X := Fin N) (by rw [Fintype.card_fin]; omega)
    obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hy ▸ Subgroup.mem_top a)
    obtain ⟨l, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hy ▸ Subgroup.mem_top b)
    exact hab (by rw [← zpow_add, ← zpow_add, add_comm])
  · simp only [Nat.card_zpowers, hg] at hyy
    exact k.injective (Fin.ext (by omega))

theorem lt_card_alt {N : ℕ} (hN : 5 ≤ N) : N ≤ Nat.card (alternatingGroup (Fin N)) ∧
    60 ≤ Nat.card (alternatingGroup (Fin N)) := by
  have : Nontrivial (Fin N) := Fin.nontrivial_iff_two_le.2 (by omega)
  rw [nat_card_alternatingGroup, Nat.card_fin]
  constructor
  · rw [Nat.le_div_iff_mul_le two_pos]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.factorial_succ]
    exact Nat.mul_le_mul_left _ ((by omega : 2 ≤ M).trans (Nat.self_le_factorial M))
  · rw [Nat.le_div_iff_mul_le two_pos]
    exact (by decide : 60 * 2 ≤ Nat.factorial 5).trans (Nat.factorial_le hN)

/-! ### The product action of a wreath product -/

section Product

variable {X D Δ : Type} [Group D] [MulAction D Δ]

/-- `D ^ X ⋊ Sym(X)` acts on `Δ ^ X`. -/
instance productAction : MulAction (Wr X D (Perm X)) (X → Δ) where
  smul e f := fun z => e.left z • f (e.right⁻¹ z)
  one_smul f := by
    funext z
    change (1 : D) • f z = f z
    rw [one_smul]
  mul_smul e e' f := by
    funext z
    change (e.left z * e'.left (e.right⁻¹ z)) • f ((e.right * e'.right)⁻¹ z) =
      e.left z • e'.left (e.right⁻¹ z) • f (e'.right⁻¹ (e.right⁻¹ z))
    rw [mul_smul, mul_inv_rev]
    rfl

theorem product_smul_apply (e : Wr X D (Perm X)) (f : X → Δ) (z : X) :
    (e • f) z = e.left z • f (e.right⁻¹ z) := rfl

instance product_faithful [FaithfulSMul D Δ] [Nontrivial Δ] :
    FaithfulSMul (Wr X D (Perm X)) (X → Δ) := by
  classical
  refine ⟨fun {e e'} h => ?_⟩
  have hl : e.left = e'.left := funext fun z =>
    FaithfulSMul.eq_of_smul_eq_smul (α := Δ) fun d => congrFun (h fun _ => d) z
  refine SemidirectProduct.ext hl ?_
  refine inv_injective (Equiv.ext fun z => ?_)
  by_contra hne
  obtain ⟨a, b, hab⟩ := exists_pair_ne Δ
  have h1 := congrFun (h (Function.update (fun _ => a) (e.right⁻¹ z) b)) z
  rw [product_smul_apply, product_smul_apply, hl] at h1
  have h2 := MulAction.injective _ h1
  rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at h2
  exact hab h2.symm

end Product

/-- The extension of a permutation of the first `n` coordinates by a new fixed last coordinate. -/
noncomputable def extP (n : ℕ) : Perm (Fin n) →* Perm (Fin (n + 1)) :=
  Equiv.Perm.viaEmbeddingHom Fin.castSuccEmb

theorem extP_castSucc {n : ℕ} (π : Perm (Fin n)) (z : Fin n) :
    extP n π z.castSucc = (π z).castSucc :=
  Equiv.Perm.viaEmbedding_apply π Fin.castSuccEmb z

theorem extP_last {n : ℕ} (π : Perm (Fin n)) : extP n π (Fin.last n) = Fin.last n :=
  Equiv.Perm.viaEmbedding_apply_of_notMem π Fin.castSuccEmb _ (by
    rintro ⟨z, hz⟩
    exact Fin.castSucc_ne_last z hz)

/-- A vector of length `n + 1` with a given last coordinate. -/
def addLast {n : ℕ} {A : Type} (u : Fin n → A) (a : A) : Fin (n + 1) → A :=
  Fin.snoc (α := fun _ => A) u a

theorem addLast_last {n : ℕ} {A : Type} (u : Fin n → A) (a : A) :
    addLast u a (Fin.last n) = a := Fin.snoc_last (α := fun _ => A) _ _

theorem addLast_castSucc {n : ℕ} {A : Type} (u : Fin n → A) (a : A) (z : Fin n) :
    addLast u a z.castSucc = u z := Fin.snoc_castSucc (α := fun _ => A) _ _ _

/-- A finite set `Δ` with at least 5 elements. -/
structure StageTwo where
  Δ : Type
  [fintypeΔ : Fintype Δ]
  [decΔ : DecidableEq Δ]
  card : 5 ≤ Fintype.card Δ

namespace StageTwo

attribute [instance] fintypeΔ decΔ

variable (Z : StageTwo) (j : ℕ)

/-- The group `D = Alt(Δ)`. -/
abbrev D : Type := alternatingGroup Z.Δ

instance : IsSimpleGroup Z.D := alt_simple Z.card

instance : Nontrivial Z.Δ := Fintype.one_lt_card_iff_nontrivial.1 (by have := Z.card; omega)

/-- The wreath product `P = D ^ (j + 1) ⋊ Sym(j + 1)`. -/
abbrev P : Type := Wr (Fin (j + 1)) Z.D (Perm (Fin (j + 1)))

/-- The set `Y = Δ ^ (j + 1)`. -/
abbrev Y : Type := Fin (j + 1) → Z.Δ

instance : Finite (Z.P j) :=
  Finite.of_equiv ((Fin (j + 1) → Z.D) × Perm (Fin (j + 1))) SemidirectProduct.equivProd.symm

instance : Nontrivial (Z.P j) := by
  obtain ⟨d, hd⟩ := exists_ne (1 : Z.D)
  exact ⟨inl (Pi.mulSingle 0 d), 1, fun h => hd (by
    simpa using congrFun (inl_injective (h.trans (map_one _).symm)) 0)⟩

/-- The degree of the alternating group `S`. -/
noncomputable def deg : ℕ := 2 * Fintype.card (Z.Y j) + 5 + Nat.card (Z.P j)

/-- The simple group `S`. -/
abbrev S : Type := alternatingGroup (Fin (Z.deg j))

instance : IsSimpleGroup (Z.S j) := alt_simple (by rw [Fintype.card_fin, deg]; omega)

theorem S_nonabelian : ∃ a b : Z.S j, a * b ≠ b * a :=
  alt_nonabelian (by rw [Fintype.card_fin, deg]; omega)

theorem card_P_lt : Nat.card (Z.P j) < Nat.card (Z.S j) :=
  lt_of_lt_of_le (by rw [deg]; omega) (lt_card_alt (N := Z.deg j) (by rw [deg]; omega)).1

/-- The proper subgroups `A_y` of `S`, of pairwise different orders. -/
noncomputable def A : Z.Y j → Subgroup (Z.S j) :=
  (exists_subgroups (Z.Y j) (N := Z.deg j) (by rw [deg]; omega)).choose

theorem A_ne_top (y : Z.Y j) : Z.A j y ≠ ⊤ :=
  (exists_subgroups (Z.Y j) (N := Z.deg j) (by rw [deg]; omega)).choose_spec.1 y

theorem card_A_injective : Function.Injective fun y => Nat.card (Z.A j y) :=
  (exists_subgroups (Z.Y j) (N := Z.deg j) (by rw [deg]; omega)).choose_spec.2

/-- The group `E = S ^ Y ⋊ P`. -/
abbrev E : Type := Wr (Z.Y j) (Z.S j) (Z.P j)

instance : Finite (Z.E j) :=
  Finite.of_equiv ((Z.Y j → Z.S j) × Z.P j) SemidirectProduct.equivProd.symm

/-- The subgroup `H`, the product of the groups `A_y`. -/
noncomputable def H : Subgroup (Z.E j) := (Subgroup.pi Set.univ (Z.A j)).map inl

theorem inl_mem_H {u : Z.Y j → Z.S j} : inl u ∈ Z.H j ↔ ∀ y, u y ∈ Z.A j y := by
  constructor
  · rintro ⟨v, hv, h⟩ y
    exact inl_injective h ▸ hv y trivial
  · exact fun h => ⟨u, fun y _ => h y, rfl⟩

theorem eq_inl_of_mem_H {e : Z.E j} (h : e ∈ Z.H j) : e = inl e.left := by
  obtain ⟨v, -, rfl⟩ := h
  rfl

/-- The `E`-set `F = E / H`. -/
abbrev F : Type := Z.E j ⧸ Z.H j

/-- The conjugates of `H` contain no factor of `S ^ Y`. -/
theorem exists_not_conj_mem (g : Z.E j) (y : Z.Y j) :
    ∃ u : Z.Y j → Z.S j, Supp y u ∧ g⁻¹ * inl u * g ∉ Z.H j := by
  classical
  by_contra! h
  refine Z.A_ne_top j (g.right⁻¹ • y) (eq_top_iff.2 fun s _ => ?_)
  have h1 := h _ (supp_mulSingle y (g.left y * s * (g.left y)⁻¹))
  rw [Wr.inv_conj_inl, inl_mem_H] at h1
  simpa [mul_assoc] using h1 (g.right⁻¹ • y)

/-- The action of `E` on two copies of `F`. -/
noncomputable def η₀ : Z.E j →* Perm (Z.F j × Bool) where
  toFun e := (MulAction.toPerm e).prodCongr (Equiv.refl _)
  map_one' := Equiv.ext fun x => Prod.ext (one_smul (Z.E j) x.1) rfl
  map_mul' a b := Equiv.ext fun x => Prod.ext (mul_smul a b x.1) rfl

theorem η₀_injective : Function.Injective (Z.η₀ j) := by
  classical
  rw [injective_iff_map_eq_one]
  intro e he
  have h1 : ∀ g : Z.E j, g⁻¹ * e * g ∈ Z.H j := fun g => by
    have h2 := congrArg Prod.fst (DFunLike.congr_fun he ((g : Z.F j), false))
    have h3 : ((e * g : Z.E j) : Z.F j) = g := h2
    rw [mul_assoc]
    exact QuotientGroup.eq.1 h3.symm
  by_contra hne
  have h2 : e = inl e.left := Z.eq_inl_of_mem_H j (by simpa using h1 1)
  obtain ⟨y, hy⟩ : ∃ y, e.left y ≠ 1 := by
    by_contra! h
    exact hne (by rw [h2, show e.left = 1 from funext h, map_one])
  -- the kernel is a normal subgroup, so it contains a factor
  obtain ⟨u, hu, hu'⟩ := Z.exists_not_conj_mem j 1 y
  refine hu' ?_
  let N := (Z.η₀ j).ker
  have h3 : inl u ∈ N := Wr.mem_of_inl_mem (Z.S_nonabelian j)
    (fun t n hn => (MonoidHom.normal_ker _).conj_mem n hn _) hy
    (by rw [← h2]; exact he) hu
  have h4 := congrArg Prod.fst (DFunLike.congr_fun h3 (((1 : Z.E j) : Z.F j), false))
  have h5 : ((inl u * 1 : Z.E j) : Z.F j) = (1 : Z.E j) := h4
  have h6 := QuotientGroup.eq.1 h5.symm
  rwa [← mul_assoc] at h6

noncomputable instance : Fintype (Z.F j) := Fintype.ofFinite _

noncomputable instance : DecidableEq (Z.F j) := Classical.decEq _

/-- The homomorphism `η` to the alternating group of two copies of `F`. -/
noncomputable def η : Z.E j →* alternatingGroup (Z.F j × Bool) :=
  (Z.η₀ j).codRestrict _ fun e => Equiv.Perm.mem_alternatingGroup.2 (by
    have : Z.η₀ j e = Equiv.prodCongrLeft fun _ : Bool => MulAction.toPerm e := by
      ext1 ⟨x, b⟩; rfl
    rw [this, Equiv.Perm.sign_prodCongrLeft]
    simp)

theorem η_injective : Function.Injective (Z.η j) := fun _ _ h =>
  Z.η₀_injective j (congrArg Subtype.val h)

/-- The next set: two copies of `F`. -/
noncomputable def next : StageTwo where
  Δ := Z.F j × Bool
  card := by
    by_contra! h
    obtain ⟨y⟩ : Nonempty (Z.Y j) := inferInstance
    classical
    have h1 : Nat.card (Z.S j) ≤ Nat.card (alternatingGroup (Z.F j × Bool)) :=
      Nat.card_le_card_of_injective (fun s => Z.η j (inl (Pi.mulSingle y s))) fun s t h =>
        Pi.mulSingle_injective y (inl_injective (Z.η_injective j h))
    have h2 := (lt_card_alt (N := Z.deg j) (by rw [deg]; omega)).2
    have h3 : Nat.card (alternatingGroup (Z.F j × Bool)) ≤ Nat.card (Perm (Z.F j × Bool)) :=
      Subgroup.card_le_card_group _
    rw [Nat.card_perm, Nat.card_eq_fintype_card (α := Z.F j × Bool)] at h3
    have h4 := Nat.factorial_le (Nat.le_of_lt_succ h)
    have h5 : Nat.factorial 4 = 24 := rfl
    have h6 : 60 ≤ Nat.card (Z.S j) := h2
    omega

/-- The restriction `η⁰` of `η` to the first coordinate subgroup of `P`. -/
noncomputable def ηD : Z.D →* (Z.next j).D :=
  (Z.η j).comp ((inr : Z.P j →* Z.E j).comp
    ((inl : (Fin (j + 1) → Z.D) →* Z.P j).comp (MonoidHom.mulSingle (fun _ => Z.D) 0)))

theorem ηD_injective : Function.Injective (Z.ηD j) := fun _ _ h =>
  Pi.mulSingle_injective (M := fun _ : Fin (j + 1) => Z.D) 0
    (inl_injective (inr_injective (Z.η_injective j h)))

/-- The vector of the coordinates of `ι(e)`: `η⁰(d_z)` for the old coordinates, and `η(e)` for the
new one. -/
noncomputable def ιvec (e : Z.E j) : Fin (j + 1 + 1) → (Z.next j).D :=
  addLast (fun z => Z.ηD j (e.right.left z)) (Z.η j e)

theorem ιvec_castSucc (e : Z.E j) (z : Fin (j + 1)) :
    Z.ιvec j e z.castSucc = Z.ηD j (e.right.left z) :=
  addLast_castSucc (A := (Z.next j).D) _ _ _

theorem ιvec_last (e : Z.E j) : Z.ιvec j e (Fin.last (j + 1)) = Z.η j e :=
  addLast_last (A := (Z.next j).D) _ _

/-- The homomorphism `ι : E → P⁺`. -/
noncomputable def ι : Z.E j →* (Z.next j).P (j + 1) where
  toFun e := ⟨Z.ιvec j e, extP (j + 1) e.right.right⟩
  map_one' := by
    refine SemidirectProduct.ext (funext fun z => ?_) (map_one _)
    refine Fin.lastCases ?_ (fun z => ?_) z
    · exact (Z.ιvec_last j 1).trans (map_one (Z.η j))
    · exact (Z.ιvec_castSucc j 1 z).trans (map_one (Z.ηD j))
  map_mul' e e' := by
    refine SemidirectProduct.ext (funext fun z => ?_) (map_mul (extP (j + 1)) _ _)
    rw [Wr.mul_left_apply]
    refine Fin.lastCases ?_ (fun z => ?_) z
    · have : (extP (j + 1) e.right.right)⁻¹ • Fin.last (j + 1) = Fin.last (j + 1) := by
        rw [← map_inv]; exact extP_last _
      simp only [this, ιvec_last]
      exact map_mul (Z.η j) _ _
    · have : (extP (j + 1) e.right.right)⁻¹ • z.castSucc = (e.right.right⁻¹ z).castSucc := by
        rw [← map_inv]; exact extP_castSucc _ _
      simp only [this, ιvec_castSucc]
      exact map_mul (Z.ηD j) _ _

theorem ι_castSucc (e : Z.E j) (z : Fin (j + 1)) :
    (Z.ι j e).left z.castSucc = Z.ηD j (e.right.left z) := Z.ιvec_castSucc j e z

theorem ι_last (e : Z.E j) : (Z.ι j e).left (Fin.last (j + 1)) = Z.η j e := Z.ιvec_last j e

theorem ι_right (e : Z.E j) : (Z.ι j e).right = extP (j + 1) e.right.right := rfl

theorem ι_injective : Function.Injective (Z.ι j) := fun e e' h => Z.η_injective j (by
  rw [← ι_last, ← ι_last, h])

/-- The points of `Y⁺` whose stabilizer contains `t ∈ S ^ Y`: this depends only on the last
coordinate. -/
theorem ι_inl_smul_iff (t : Z.Y j → Z.S j) (f : (Z.next j).Y (j + 1)) (g : Z.E j)
    (hg : ((g : Z.F j) : Z.F j) = (f (Fin.last (j + 1)) : Z.F j × Bool).1) :
    Z.ι j (inl t) • f = f ↔ g⁻¹ * inl t * g ∈ Z.H j := by
  have hr : (Z.ι j (inl t)).right⁻¹ = 1 := by
    rw [ι_right, right_inl]
    exact inv_eq_one.2 (map_one _)
  have h1 : ∀ f' : Z.F j × Bool, f'.1 = (g : Z.F j) →
      (Z.η j (inl t) • f' = f' ↔ g⁻¹ * inl t * g ∈ Z.H j) := by
    rintro ⟨_, b⟩ rfl
    have h2 : Z.η j (inl t) • ((g : Z.F j), b) = (((inl t * g : Z.E j) : Z.F j), b) := rfl
    rw [h2, Prod.mk.injEq, eq_comm, QuotientGroup.eq, mul_assoc]
    simp
  rw [← h1 _ hg.symm]
  constructor
  · intro h
    have h2 := congrFun h (Fin.last (j + 1))
    rw [product_smul_apply, ι_last, hr] at h2
    exact h2
  · intro h
    funext z
    rw [product_smul_apply, hr]
    refine Fin.lastCases ?_ (fun z => ?_) z
    · rw [ι_last]; exact h
    · rw [ι_castSucc, right_inl]
      exact (congrArg (· • f z.castSucc) (map_one (Z.ηD j))).trans (one_smul _ _)

end StageTwo

/-- The sets `Δ_j`. -/
noncomputable def stageTwo : ℕ → StageTwo := fun n =>
  Nat.rec { Δ := Fin 5, card := by simp } (fun j Z => Z.next j) n

/-- The tower of Section 4. -/
noncomputable def towerTwo : Tower where
  P j := (stageTwo j).P j
  S j := (stageTwo j).S j
  Y j := (stageTwo j).Y j
  nonabelian j := (stageTwo j).S_nonabelian j
  ι j := (stageTwo j).ι j
  ι_injective j := (stageTwo j).ι_injective j
  condA j y y' := by
    obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective
      ((y' (Fin.last (j + 1)) : (stageTwo j).F j × Bool)).1
    obtain ⟨u, hu, hu'⟩ := (stageTwo j).exists_not_conj_mem j g y
    exact ⟨u, hu, fun h => hu' (((stageTwo j).ι_inl_smul_iff j u y' g hg).1 h)⟩

theorem card_P_lt_card_S {j l : ℕ} (h : j ≤ l) :
    Nat.card (towerTwo.P j) < Nat.card (towerTwo.S l) := by
  induction l, h using Nat.le_induction with
  | base => exact (stageTwo j).card_P_lt j
  | succ l _ ih =>
    refine ih.trans (lt_of_le_of_lt ?_ ((stageTwo (l + 1)).card_P_lt (l + 1)))
    classical
    obtain ⟨y⟩ := towerTwo.nonempty_Y l
    exact Nat.card_le_card_of_injective (β := towerTwo.P (l + 1))
      (fun s => towerTwo.ι l (inl (Pi.mulSingle y s))) fun s t h =>
        Pi.mulSingle_injective y (inl_injective (towerTwo.ι_injective l h))

end JustInfiniteCommensuratorTypes
