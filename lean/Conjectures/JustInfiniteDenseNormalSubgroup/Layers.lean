import Conjectures.JustInfiniteDenseNormalSubgroup.Monomial
import Mathlib.Data.FunLike.Fintype

/-!
# One step of the construction

A `Stage` is a finite group `V ⋊ Q` with the data (a), (b) of Section 2 of the written proof.  From
a stage `S` and parameters `P : Par S` (three primes, three characters and the number `κ`) we build
the three layers `U`, `W`, `V'` and the next stage `V' ⋊ (W ⋊ (U ⋊ (V ⋊ Q)))`.

The index sets of the layers `W` and `V'` differ from the written proof.  For `W` we use
`G × {1, …, κ}` with left multiplication, and for `V'` the product of the nonzero dual vectors of
`W` with the set `U`, on which `U ⋊ G` acts by affine maps.
-/

namespace JustInfiniteDenseNormalSubgroup

/-- A finite group `V ⋊ Q`, with a normal subgroup `N` of `Q` (so that `R = V ⋊ N`), and with a
functional `lam` on `V`, such that (a) and (b) of the written proof hold. -/
structure Stage where
  /-- The characteristic of `V`. -/
  p : ℕ
  [prime : Fact p.Prime]
  /-- The complement of `V`. -/
  Q : Type
  [groupQ : Group Q]
  [finiteQ : Finite Q]
  /-- The last layer. -/
  V : Type
  [groupV : AddCommGroup V]
  [finiteV : Finite V]
  [nontrivialV : Nontrivial V]
  /-- The action of `Q` on `V`. -/
  ρ : Q →* AddMonoid.End V
  /-- The image in `Q` of the subgroup `R`. -/
  N : Subgroup Q
  normalN : N.Normal
  /-- The functional `λ`. -/
  lam : V →+ ZMod p
  lam_ne : ∀ B : AddSubgroup V, B ≠ ⊥ → (∀ q ∈ N, ∀ b ∈ B, ρ q b ∈ B) → ∃ b ∈ B, lam b ≠ 0
  faithful : ∀ q, (∀ v, ρ q v = v) → q = 1

attribute [instance] Stage.prime Stage.groupQ Stage.finiteQ Stage.groupV Stage.finiteV
  Stage.nontrivialV

/-- The group `V ⋊ Q` of a stage. -/
abbrev Stage.G (S : Stage) : Type := SD S.ρ

/-- The choices made in one step: primes `q`, `r`, `s` with characters, and the number `κ ≥ 1`. -/
structure Par (S : Stage) where
  /-- The characteristic of the layer `U`. -/
  q : ℕ
  /-- The characteristic of the layer `W`. -/
  r : ℕ
  /-- The characteristic of the layer `V`. -/
  s : ℕ
  [hq : Fact q.Prime]
  [hr : Fact r.Prime]
  [hs : Fact s.Prime]
  /-- The number of copies in the layers `U` and `W`. -/
  κ : ℕ
  [hκ : NeZero κ]
  hrs : r ≠ s
  /-- The character used for `U`. -/
  χU : AddChar (ZMod S.p) (ZMod q)
  /-- The character used for `W`. -/
  χW : AddChar (ZMod q) (ZMod r)
  /-- The character used for `V`. -/
  χV : AddChar (ZMod r) (ZMod s)
  injU : ∀ z, χU z = 1 → z = 0
  injW : ∀ z, χW z = 1 → z = 0
  injV : ∀ z, χV z = 1 → z = 0

attribute [instance] Par.hq Par.hr Par.hs Par.hκ

namespace Par

variable {S : Stage} (P : Par S)

/-- The layer `U`. -/
abbrev U : Type := S.Q × Fin P.κ → ZMod P.q

/-- The character `h λ` of `V` at the index `(h, j)`. -/
def πU (x : S.Q × Fin P.κ) : S.V →+ ZMod S.p := S.lam.comp (S.ρ x.1⁻¹)

theorem πU_apply (x : S.Q × Fin P.κ) (v : S.V) : P.πU x v = S.lam (S.ρ x.1⁻¹ v) := rfl

/-- The action of `G = V ⋊ Q` on `U`. -/
def ρU : S.G →* AddMonoid.End P.U :=
  mono P.χU P.πU (leftPerm S.Q (Fin P.κ)) (fun h x a => by
    simp only [πU_apply, leftPerm_apply, mul_inv_rev, act_mul, act_inv_self])

/-- The layer `W`. -/
abbrev W : Type := S.G × Fin P.κ → ZMod P.r

/-- The functional `g e_{1, j}` on `U` at the index `(g, j)`. -/
def πW (x : S.G × Fin P.κ) : P.U →+ ZMod P.q :=
  (Pi.evalAddMonoidHom (fun _ => ZMod P.q) (1, x.2)).comp (P.ρU x.1⁻¹)

theorem πW_apply (x : S.G × Fin P.κ) (u : P.U) : P.πW x u = P.ρU x.1⁻¹ u (1, x.2) := rfl

/-- The action of `L = U ⋊ G` on `W`. -/
def ρW : SD P.ρU →* AddMonoid.End P.W :=
  mono P.χW P.πW (leftPerm S.G (Fin P.κ)) (fun h x a => by
    simp only [πW_apply, leftPerm_apply, mul_inv_rev, act_mul, act_inv_self])

/-- The nonzero elements of the dual of `W`. -/
abbrev Ξ : Type := {x : P.W →+ ZMod P.r // x ≠ 0}

/-- The new layer `V`. -/
abbrev V : Type := P.Ξ × P.U → ZMod P.s

/-- The action of `L = U ⋊ G` on the index set of the layer `V`. -/
def σV : SD P.ρU →* Equiv.Perm (P.Ξ × P.U) := prodPerm (dualPerm P.ρW P.r) (affPerm P.ρU)

theorem σV_apply (l : SD P.ρU) (x : P.Ξ × P.U) :
    P.σV l x = (dualPerm P.ρW P.r l x.1, l.vec + P.ρU l.grp x.2) := rfl

/-- The character of `W` at an index of the layer `V`. -/
def πV (x : P.Ξ × P.U) : P.W →+ ZMod P.r := x.1.1

/-- The action of `W ⋊ L` on the layer `V`. -/
def ρV : SD P.ρW →* AddMonoid.End P.V :=
  mono P.χV P.πV P.σV (fun h x a => by
    change x.1.1 (P.ρW h⁻¹ (P.ρW h a)) = x.1.1 a
    rw [act_inv_self])

theorem ρV_apply (g : SD P.ρW) (v : P.V) (x : P.Ξ × P.U) :
    P.ρV g v x = P.χV (x.1.1 g.vec) * v (P.σV g.grp⁻¹ x) := rfl

/-! ### Faithfulness -/

/-- `G` acts faithfully on `U`.  The written proof uses this for the layer `W`; the index set
`G × {1, …, κ}` of our layer `W` makes it unnecessary, and it is recorded only for comparison. -/
theorem faithfulU (g : S.G) (hg : ∀ u, P.ρU g u = u) : g = 1 := by
  obtain ⟨h1, h2⟩ := mono_faithful P.injU hg
  have hgrp : g.grp = 1 := by
    have := congrArg Prod.fst (h1 (1, 0))
    simpa using this
  let B : AddSubgroup S.V :=
    { carrier := {v | ∀ h, S.lam (S.ρ h v) = 0}
      zero_mem' := fun h => by simp
      add_mem' := fun {a b} ha hb h => by rw [map_add, map_add, ha h, hb h, add_zero]
      neg_mem' := fun {a} ha h => by rw [map_neg, map_neg, ha h, neg_zero] }
  have hB : B = ⊥ := by
    by_contra hne
    obtain ⟨b, hb, hb'⟩ := S.lam_ne B hne (fun q _ b hb h => by
      rw [← act_mul]
      exact hb (h * q))
    apply hb'
    have := hb 1
    rwa [act_one] at this
  have hv : g.vec ∈ B := fun h => by
    have := h2 (h⁻¹, 0)
    rwa [πU_apply, inv_inv] at this
  rw [hB, AddSubgroup.mem_bot] at hv
  exact SD.ext hv hgrp

/-- `L = U ⋊ G` acts faithfully on `W`. -/
theorem faithfulW (l : SD P.ρU) (hl : ∀ w, P.ρW l w = w) : l = 1 := by
  obtain ⟨h1, h2⟩ := mono_faithful P.injW hl
  refine SD.ext ?_ ?_
  · ext ⟨h, j⟩
    have := h2 (⟨0, h⟩, j)
    rw [πW_apply] at this
    change P.χU (S.lam (S.ρ 1⁻¹ (-S.ρ h⁻¹ 0))) * l.vec (h⁻¹⁻¹ * 1, j) = 0 at this
    simpa using this
  · have := congrArg Prod.fst (h1 (1, 0))
    simpa using this

/-- The evaluation at an index, as an element of the dual of `W`. -/
def evW (z : S.G × Fin P.κ) : P.Ξ :=
  ⟨Pi.evalAddMonoidHom (fun _ => ZMod P.r) z, fun h => by
    classical
    have := DFunLike.congr_fun h (Pi.single z 1)
    simp at this⟩

/-- Property (b): `W ⋊ L` acts faithfully on the new layer `V`. -/
theorem faithfulV (g : SD P.ρW) (hg : ∀ v, P.ρV g v = v) : g = 1 := by
  obtain ⟨h1, h2⟩ := mono_faithful P.injV hg
  refine SD.ext ?_ ?_
  · ext z
    exact h2 (P.evW z, 0)
  · refine inv_eq_one.mp (P.faithfulW _ fun w => ?_)
    ext z
    have := congrArg (fun y : P.Ξ × P.U => y.1.1 w) (h1 (P.evW z, 0))
    exact this

/-! ### Property (a) -/

instance : Finite P.Ξ :=
  have : Finite (P.W →+ ZMod P.r) := DFunLike.finite _
  inferInstance

/-- The functional `λ` of the next stage, `v ↦ ∑ v (x, 0)`. -/
noncomputable def lamV : P.V →+ ZMod P.s :=
  letI := Fintype.ofFinite P.Ξ
  { toFun := fun v => ∑ x : P.Ξ, v (x, 0)
    map_zero' := by simp
    map_add' := fun v w => by simp [Finset.sum_add_distrib] }

/-- The kernel of the map from `W ⋊ (U ⋊ G)` to `G`. -/
def N : Subgroup (SD P.ρW) := ((SD.proj P.ρU).comp (SD.proj P.ρW)).ker

theorem mem_N {g : SD P.ρW} : g ∈ P.N ↔ g.grp.grp = 1 := Iff.rfl

theorem card_W_ne_zero : (Nat.card P.W : ZMod P.s) ≠ 0 := by
  rw [Nat.card_fun, Nat.card_zmod, Nat.cast_pow]
  refine pow_ne_zero _ fun h => P.hrs ?_
  rw [ZMod.natCast_eq_zero_iff] at h
  exact ((Nat.prime_dvd_prime_iff_eq P.hs.out P.hr.out).mp h).symm

/-- Property (a) for the next stage. -/
theorem lamV_ne (B : AddSubgroup P.V) (hB : B ≠ ⊥)
    (hN : ∀ g ∈ P.N, ∀ b ∈ B, P.ρV g b ∈ B) : ∃ b ∈ B, P.lamV b ≠ 0 := by
  classical
  let _ := Fintype.ofFinite P.Ξ
  let _ := Fintype.ofFinite P.W
  obtain ⟨v, hv, hv0⟩ := (AddSubgroup.ne_bot_iff_exists_ne_zero).mp hB |>.elim
    fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ a : P.V, a ∈ B ∧ a ≠ 0)
  obtain ⟨⟨x₀, y₀⟩, hxy⟩ := Function.ne_iff.mp hv0
  -- the projection to the component of the character `x₀` of `W`
  let v' : P.V := ∑ w : P.W, P.χV (-(x₀.1 w)) • P.ρV (SD.inl P.ρW w) v
  have hv' : v' ∈ B := B.sum_mem fun w _ =>
    ZMod.smul_mem (hN (SD.inl P.ρW w) (P.mem_N.mpr rfl) v hv) _
  have hval : ∀ x y, v' (x, y) = if x = x₀ then (Nat.card P.W : ZMod P.s) * v (x, y) else 0 := by
    intro x y
    have h1 : v' (x, y) = (∑ w : P.W, (P.χV.compAddMonoidHom (x.1 - x₀.1)) w) * v (x, y) := by
      simp only [v', Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [ρV_apply, SD.inl_grp, inv_one, map_one, Equiv.Perm.one_apply, SD.inl_vec, ← mul_assoc,
        ← AddChar.map_add_eq_mul, AddChar.compAddMonoidHom_apply, AddMonoidHom.sub_apply,
        neg_add_eq_sub]
    rw [h1, AddChar.sum_eq_ite]
    have h2 : P.χV.compAddMonoidHom (x.1 - x₀.1) = 0 ↔ x = x₀ := by
      constructor
      · intro h
        refine Subtype.ext (DFunLike.ext _ _ fun w => ?_)
        have := DFunLike.congr_fun h w
        exact sub_eq_zero.mp (P.injV _ this)
      · rintro rfl
        refine DFunLike.ext _ _ fun w => ?_
        simp
    simp only [h2, Nat.card_eq_fintype_card, ite_mul, zero_mul]
  let l : SD P.ρU := SD.inl P.ρU (-y₀)
  let m : SD P.ρW := ⟨0, l⟩
  refine ⟨P.ρV m v', hN m (P.mem_N.mpr rfl) v' hv', ?_⟩
  have h3 : P.lamV (P.ρV m v') = ∑ x : P.Ξ, v' (dualPerm P.ρW P.r l⁻¹ x, y₀) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ρV_apply, map_zero, AddChar.map_zero_eq_one, one_mul, σV_apply]
    congr 2
    simp [l, m]
  rw [h3, Equiv.sum_comp (dualPerm P.ρW P.r l⁻¹) fun x => v' (x, y₀)]
  simp only [hval, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact mul_ne_zero P.card_W_ne_zero hxy

/-! ### The next stage -/

instance : Nonempty P.Ξ := ⟨P.evW (1, 0)⟩

instance : Nontrivial P.V :=
  have : Nonempty (P.Ξ × P.U) := inferInstance
  Function.nontrivial

/-- The next stage `V ⋊ (W ⋊ (U ⋊ G))`. -/
noncomputable def next : Stage where
  p := P.s
  Q := SD P.ρW
  V := P.V
  ρ := P.ρV
  N := P.N
  normalN := MonoidHom.normal_ker _
  lam := P.lamV
  lam_ne := P.lamV_ne
  faithful := P.faithfulV

/-- The surjection from the next stage to `G`. -/
def down : SD P.ρV →* S.G := ((SD.proj P.ρU).comp (SD.proj P.ρW)).comp (SD.proj P.ρV)

theorem down_surjective : Function.Surjective P.down := fun g => ⟨⟨0, 0, 0, g⟩, rfl⟩

theorem exists_πW_ne (x : S.G × Fin P.κ) : ∃ u, P.πW x u ≠ 0 := by
  classical
  refine ⟨P.ρU x.1 (Pi.single (1, x.2) 1), ?_⟩
  rw [πW_apply, act_inv_self, Pi.single_eq_same]
  exact one_ne_zero

theorem exists_πV_ne (x : P.Ξ × P.U) : ∃ w, P.πV x w ≠ 0 := by
  by_contra! h
  exact x.1.2 (by ext w; exact h w)

/-- Step 2 in Section 3 of the written proof.  Let `D` be a subgroup of the new group that is
normalized by the kernel of `down`.  If the image of `D` in `G` contains a nonzero subgroup `B` of
the layer `V` of `S` that is invariant under `N`, then `D` contains the kernel of `down`. -/
theorem ker_down_le (D : Subgroup (SD P.ρV))
    (hD : ∀ k ∈ P.down.ker, ∀ d ∈ D, k * d * k⁻¹ ∈ D) (B : AddSubgroup S.V) (hB : B ≠ ⊥)
    (hN : ∀ q ∈ S.N, ∀ b ∈ B, S.ρ q b ∈ B)
    (hBD : ∀ b ∈ B, ∃ d ∈ D, P.down d = SD.inl S.ρ b) : P.down.ker ≤ D := by
  -- the image in `U ⋊ G` contains `U`
  let D₁ := D.map ((SD.proj P.ρW).comp (SD.proj P.ρV))
  have h1 : ∀ u, SD.inl P.ρU u ∈ D₁ := by
    refine inl_mem_of_normalized P.injU D₁ ?_ ?_
    · rintro u _ ⟨d, hd, rfl⟩
      let k : SD P.ρV := ⟨0, 0, SD.inl _ u⟩
      have hk : k ∈ P.down.ker := MonoidHom.mem_ker.mpr rfl
      have hk' : (SD.proj P.ρW).comp (SD.proj P.ρV) k = SD.inl _ u := rfl
      exact ⟨k * d * k⁻¹, hD k hk d hd, by rw [map_mul, map_mul, map_inv, hk']; rfl⟩
    · rintro ⟨h, j⟩
      have := S.normalN
      let B' : AddSubgroup S.V := B.map (S.ρ h⁻¹)
      obtain ⟨_, ⟨b, hb, rfl⟩, hb'⟩ := S.lam_ne B'
        (fun h0 => hB (by
          rw [eq_bot_iff]
          intro b hb
          have h1 : S.ρ h⁻¹ b ∈ B' := ⟨b, hb, rfl⟩
          rw [h0, AddSubgroup.mem_bot] at h1
          rw [AddSubgroup.mem_bot, ← act_self_inv S.ρ h b, h1, map_zero]))
        (by
          rintro q hq _ ⟨b, hb, rfl⟩
          refine ⟨S.ρ (h * q * h⁻¹) b, hN _ (this.conj_mem q hq h) b hb, ?_⟩
          change S.ρ h⁻¹ (S.ρ (h * q * h⁻¹) b) = S.ρ q (S.ρ h⁻¹ b)
          rw [← act_mul, ← act_mul]
          congr 2
          group)
      obtain ⟨d, hd, hd'⟩ := hBD b hb
      exact ⟨_, ⟨d, hd, rfl⟩, b, hd', hb'⟩
  -- the image in `W ⋊ L` contains `W`
  let D₂ := D.map (SD.proj P.ρV)
  have h2 : ∀ w, SD.inl P.ρW w ∈ D₂ := by
    refine inl_mem_of_normalized P.injW D₂ ?_ ?_
    · rintro w _ ⟨d, hd, rfl⟩
      let k : SD P.ρV := ⟨0, SD.inl _ w⟩
      have hk : k ∈ P.down.ker := MonoidHom.mem_ker.mpr rfl
      have hk' : SD.proj P.ρV k = SD.inl _ w := rfl
      exact ⟨k * d * k⁻¹, hD k hk d hd, by rw [map_mul, map_mul, map_inv, hk']; rfl⟩
    · intro x
      obtain ⟨u, hu⟩ := P.exists_πW_ne x
      obtain ⟨d, hd, hd'⟩ := h1 u
      exact ⟨_, ⟨d, hd, rfl⟩, u, hd', hu⟩
  have h3 : ∀ v, SD.inl P.ρV v ∈ D := by
    refine inl_mem_of_normalized P.injV D (fun v d hd => hD _ rfl d hd) ?_
    intro x
    obtain ⟨w, hw⟩ := P.exists_πV_ne x
    obtain ⟨d, hd, hd'⟩ := h2 w
    exact ⟨d, hd, w, hd', hw⟩
  intro k hk
  obtain ⟨d₁, hd₁, hd₁'⟩ := h1 k.grp.grp.vec
  have e1 : (k * d₁⁻¹).grp.grp = 1 := by
    change k.grp.grp * (d₁.grp.grp)⁻¹ = 1
    rw [mul_inv_eq_one]
    exact (SD.eq_inl hk).trans hd₁'.symm
  obtain ⟨d₂, hd₂, hd₂'⟩ := h2 (k * d₁⁻¹).grp.vec
  have e2 : (k * d₁⁻¹ * d₂⁻¹).grp = 1 := by
    change (k * d₁⁻¹).grp * (d₂.grp)⁻¹ = 1
    rw [mul_inv_eq_one]
    exact (SD.eq_inl e1).trans hd₂'.symm
  have e3 : k * d₁⁻¹ * d₂⁻¹ ∈ D := by
    rw [SD.eq_inl e2]
    exact h3 _
  have := D.mul_mem (D.mul_mem e3 hd₂) hd₁
  rwa [inv_mul_cancel_right, inv_mul_cancel_right] at this

/-- The kernel of `down` is not abelian. -/
theorem ker_down_noncomm : ∃ a ∈ P.down.ker, ∃ b ∈ P.down.ker, a * b ≠ b * a := by
  by_contra! h
  obtain ⟨w, hw⟩ := P.exists_πV_ne (P.evW (1, 0), 0)
  have h0 : w ≠ 0 := fun h => hw (by rw [h, map_zero])
  apply h0
  have := P.faithfulV (SD.inl P.ρW w) fun v => by
    have := congrArg SD.vec (h ⟨0, SD.inl _ w⟩ rfl (SD.inl _ v) rfl)
    simpa using this
  exact congrArg SD.vec this

end Par

end JustInfiniteDenseNormalSubgroup
