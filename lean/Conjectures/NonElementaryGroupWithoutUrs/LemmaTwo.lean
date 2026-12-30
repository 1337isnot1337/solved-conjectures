import Conjectures.NonElementaryGroupWithoutUrs.Labels
import Conjectures.NonElementaryGroupWithoutUrs.PropertyF
import Conjectures.NonElementaryGroupWithoutUrs.Shift

/-!
# Lemma 2: the group `H'` has property (F)
-/

namespace NonElementaryGroupWithoutUrs

open Topology Set Filter AmenableNonElementaryGroup SimpleElementaryGroupsRank
open SimpleElementaryGroupsRank.NN
open scoped commutatorElement

universe u

/-- Condition (b) of Lemma 2: `H` has no proper closed subgroup of finite index, and there is a compact open
subgroup `K` that fixes `o` such that `U` is normal in `K`, the group `K / U` is perfect, and every closed
subgroup `C ≤ K` with `C U = K` equals `K`. -/
structure CondB {H : Type u} [Group H] [TopologicalSpace H] (D : Base H) (K : Subgroup H) : Prop where
  noClosedFin : NoClosedFin H
  isOpen : IsOpen (K : Set H)
  isCompact : IsCompact (K : Set H)
  fix : ∀ k ∈ K, k • D.o = D.o
  le : D.U ≤ K
  normal : (D.U.subgroupOf K).Normal
  perfect : Group.IsPerfect (K ⧸ D.U.subgroupOf K)
  eq_of_mul : ∀ C : Subgroup H, IsClosed (C : Set H) → C ≤ K →
    (∀ k ∈ K, ∃ c ∈ C, ∃ u ∈ D.U, k = c * u) → C = K

theorem CondB.conj_mem {H : Type u} [Group H] [TopologicalSpace H] {D : Base H} {K : Subgroup H}
    (h : CondB D K) {k u : H} (hk : k ∈ K) (hu : u ∈ D.U) : k * u * k⁻¹ ∈ D.U :=
  h.normal.conj_mem ⟨u, h.le hu⟩ hu ⟨k, hk⟩

/-- A subgroup that contains `U` and the commutators of `K` contains `K`. -/
theorem CondB.le_of_commutators {H : Type u} [Group H] [TopologicalSpace H] {D : Base H} {K : Subgroup H}
    (h : CondB D K) {R : Subgroup H} (hU : D.U ≤ R) (hR : ∀ a ∈ K, ∀ b ∈ K, ⁅a, b⁆ ∈ R) : K ≤ R := by
  have := h.normal
  have := h.perfect
  let π := QuotientGroup.mk' (D.U.subgroupOf K)
  have h1 : (R.subgroupOf K).map π = ⊤ := by
    refine eq_top_iff.2 ?_
    rw [← Group.IsPerfect.commutator_eq_top (G := K ⧸ D.U.subgroupOf K), commutator_def,
      Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ b
    exact ⟨⁅a, b⁆, hR a a.2 b b.2, map_commutatorElement _ _ _⟩
  intro k hk
  obtain ⟨r, hr, hrk⟩ : π ⟨k, hk⟩ ∈ (R.subgroupOf K).map π := by rw [h1]; trivial
  have h2 : r⁻¹ * ⟨k, hk⟩ ∈ D.U.subgroupOf K := QuotientGroup.eq.1 hrk
  have h2 : r.1⁻¹ * k ∈ D.U := h2
  have hr : r.1 ∈ R := hr
  simpa using R.mul_mem hr (hU h2)

/-- A version of `exists_comm_trivial` for the action of a group on the set of the orbits of a
subgroup `T` that it normalises. -/
theorem exists_comm_orbit {A Y : Type*} [Group A] [MulAction A Y] (T : Subgroup A) {s : Set Y}
    (hs : s.Finite) (hsY : ∀ y, ∃ x ∈ s, ∃ t ∈ T, y = t • x) (a b : ℕ → A)
    (ha : ∀ r, ∀ t, t ∈ T ↔ a r * t * (a r)⁻¹ ∈ T) (hb : ∀ r, ∀ t, t ∈ T ↔ b r * t * (b r)⁻¹ ∈ T)
    (h : ∀ r s, r ≠ s → Commute (a r) (b s)) : ∃ r, ∀ y : Y, ∃ t ∈ T, ⁅a r, b r⁆ • y = t • y := by
  let N := Subgroup.normalizer (T : Set A)
  let O := MulAction.orbitRel.Quotient T Y
  let sm : N → O → O := fun n => Quotient.map' (fun y => n.1 • y) fun x y hxy => by
    obtain ⟨t, rfl⟩ := hxy
    refine ⟨⟨_, (Subgroup.mem_normalizer_iff.1 n.2 t).1 t.2⟩, ?_⟩
    change (n.1 * t.1 * n.1⁻¹) • n.1 • y = n.1 • t.1 • y
    rw [← mul_smul, ← mul_smul]; simp
  let π : Y → O := Quotient.mk''
  have hsm : ∀ n y, sm n (π y) = π (n.1 • y) := fun _ _ => rfl
  let _ : MulAction N O :=
    { smul := sm
      one_smul := fun z => by
        obtain ⟨y, rfl⟩ := Quotient.mk''_surjective z
        exact (hsm 1 y).trans (congrArg π (one_smul A y))
      mul_smul := fun a b z => by
        obtain ⟨y, rfl⟩ := Quotient.mk''_surjective z
        exact congrArg π (mul_smul a.1 b.1 y) }
  have : Finite O := by
    have := hs.to_subtype
    refine Finite.of_surjective (fun x : s => π x.1) fun q => ?_
    obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
    obtain ⟨x, hx, t, ht, rfl⟩ := hsY y
    have h1 : MulAction.orbitRel T Y (t • x) x := ⟨⟨t, ht⟩, rfl⟩
    exact ⟨⟨x, hx⟩, (Quotient.sound' h1).symm⟩
  obtain ⟨r, hr⟩ := exists_comm_trivial (G := N) (O := O)
    (fun r => ⟨a r, Subgroup.mem_normalizer_iff.2 (ha r)⟩)
    (fun r => ⟨b r, Subgroup.mem_normalizer_iff.2 (hb r)⟩) fun r s hrs => Subtype.ext (h r s hrs)
  refine ⟨r, fun y => ?_⟩
  obtain ⟨t, ht⟩ : MulAction.orbitRel T Y (⁅a r, b r⁆ • y) y := Quotient.exact' (hr (π y))
  exact ⟨t, t.2, ht.symm⟩

section

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Y : Type u}
  [MulAction (NN Λ D) Y]

/-- The element `h^[i]` preserves the orbits of `W`. -/
def Pres (Y : Type u) [MulAction (NN Λ D) Y] (i : Idx Λ D) (h : H) : Prop :=
  ∀ y : Y, ∃ w ∈ wU Λ D, sg i h • y = w • y

theorem Pres.mul {i : Idx Λ D} {g h : H} (hg : Pres Y i g) (hh : Pres Y i h) : Pres Y i (g * h) := by
  intro y
  obtain ⟨w, hw, h1⟩ := hh y
  obtain ⟨v, hv, h2⟩ := hg (w • y)
  exact ⟨v * w, mul_mem hv hw, by rw [map_mul, mul_smul, h1, h2, mul_smul]⟩

theorem Pres.inv {i : Idx Λ D} {g : H} (hg : Pres Y i g) : Pres Y i g⁻¹ := by
  intro y
  obtain ⟨w, hw, h1⟩ := hg ((sg i g⁻¹) • y)
  refine ⟨w⁻¹, inv_mem hw, ?_⟩
  rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul] at h1
  rw [eq_inv_smul_iff, ← h1]

/-- Two elements `a^[i]` and `b^[j]` commute if `j` is `(κ, s)` and `i` is `(κ', s)` with `κ < κ'` and
`s` has the value `o` up to `κ'`, and `a` fixes `o`. -/
theorem commute_sg {s : Om Λ D} {k l : Λ} (hkl : k < l) (hs : ∀ m ≤ l, s m = D.o) {a : H}
    (ha : a • D.o = D.o) (b : H) : Commute (sg (Idx.mk' l s) a) (sg (Idx.mk' k s) b) := by
  have h1 : sg (Idx.mk' l s) a • Idx.mk' k s = Idx.mk' k s := by
    rw [smul_mk']
    refine Idx.mk'_eq.2 fun m _ => ?_
    rw [NN.smul_apply]
    by_cases hm : m = l
    · subst hm
      rw [sg_same, hs m le_rfl, ha]
    · rw [sg_ne (Idx.ne_of_lev hm), one_smul]
  have h2 := conj_sg (g := sg (Idx.mk' l s) a) (k := Idx.mk' k s)
    (fun i hi => sg_ne (Idx.ne_of_lev (hi.trans_lt hkl).ne) a) b
  rw [h1, mul_inv_eq_iff_eq_mul] at h2
  exact h2

variable [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ]
  [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] [ContinuousSMul (NN Λ D) Y]

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ] [TopologicalSpace Y]
  [CompactSpace Y] [T2Space Y] [ContinuousSMul (NN Λ D) Y] in
/-- Formula (4): `W_{E \ {j}} = W_E U^[j]` for an element `j` of lowest level of `E`. -/
theorem exists_WE_mul {E : Set (Idx Λ D)} (hE : AncClosed E) {j : Idx Λ D}
    (hj : ∀ e ∈ E, j.lev ≤ e.lev) (hE₀ : AncClosed (E \ {j})) {w : NN Λ D} (hw : w ∈ WE (E \ {j}) hE₀) :
    ∃ v ∈ WE E hE, w = v * sg j (w j) := by
  refine ⟨w * sg j (w j)⁻¹, ⟨mul_mem hw.1 (sg_mem_wU j (D.U.inv_mem (hw.1 j))), fun e he => ?_⟩, ?_⟩
  · rw [NN.mul_apply, sg_smul_of_le (hj e he)]
    by_cases hej : e = j
    · rw [hej, sg_same, mul_inv_cancel]
    · rw [sg_ne hej, hw.2 e ⟨he, hej⟩, mul_one]
  · rw [mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]

/-- Formula (3) of the written proof: `W_E y = W y` for all finite closed sets `E`.  The hypothesis `hT`
collects what is used about the group `Q`. -/
theorem exists_WE_smul (h : PropF H ∨ ∃ K, CondB D K) {s : Set Y} (hs : s.Finite)
    (hsY : ∀ y, ∃ x ∈ s, ∃ w ∈ wU Λ D, y = w • x)
    (hT : ∀ (j : Idx Λ D) (k : Λ) (h : H), k < j.lev → Pres Y (Idx.mk' k j.s) h → Pres Y j h)
    {E : Set (Idx Λ D)} (hEf : E.Finite) (hE : AncClosed E) (y : Y) {w : NN Λ D} (hw : w ∈ wU Λ D) :
    ∃ v ∈ WE E hE, w • y = v • y := by
  obtain ⟨n, hn⟩ : ∃ n, E.ncard = n := ⟨_, rfl⟩
  induction n generalizing E y w with
  | zero =>
    rw [ncard_eq_zero hEf] at hn
    subst hn
    exact ⟨w, ⟨hw, fun _ h => h.elim⟩, rfl⟩
  | succ n ih =>
    have hne : E.Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hn
    obtain ⟨j, hjE, hj⟩ := exists_min_image E Idx.lev hEf hne
    have hE₀ : AncClosed (E \ {j}) := fun i hi k hk h =>
      ⟨hE i hi.1 k hk h, Idx.ne_of_lev ((hj i hi.1).trans_lt hk).ne'⟩
    have hE₀f : (E \ {j}).Finite := hEf.sdiff
    have hn₀ : (E \ {j}).ncard = n := by rw [ncard_sdiff_singleton_of_mem hjE, hn]; rfl
    have ih' : ∀ y, ∀ w ∈ wU Λ D, ∃ v ∈ WE (E \ {j}) hE₀, w • y = v • y := fun y w hw =>
      ih hE₀f hE₀ y hw hn₀
    -- `H^[j]` normalises `W_E`
    have hnorm : ∀ h, ∀ v ∈ WE E hE, sg j h * v * (sg j h)⁻¹ ∈ WE E hE := fun h v hv =>
      sg_conj_mem_WE hj (hE.anc_subset hjE) hv (by
        rw [hv.2 j hjE, mul_one, mul_inv_cancel]; exact D.U.one_mem)
    -- formula (5)
    have key : ∀ u ∈ D.U, ∀ y : Y, ∃ v ∈ WE E hE, sg j u • y = v • y := by
      rcases h with hF | ⟨K, hK⟩
      · intro u _ y
        refine hF.of_normalizes (isCompact_WE E hE) (sg j) (isClosedEmbedding_sg j).continuous hnorm
          (Base.CompactOpen.isOpen (D := D)) Base.CompactOpen.isCompact hs (fun y => ?_) u y
        obtain ⟨x, hx, w, hw, rfl⟩ := hsY y
        obtain ⟨v₀, hv₀, h1⟩ := ih' x w hw
        obtain ⟨v, hv, h2⟩ := exists_WE_mul hE hj hE₀ hv₀
        exact ⟨x, hx, v, hv, v₀ j, hv₀.1 j, by rw [h1, ← mul_smul, ← h2]⟩
      · -- the group `W_B` for the set `B` of the ancestors of `j`
        have hBE : anc j ⊆ E \ {j} := fun i hi =>
          ⟨hE.anc_subset hjE hi, Idx.ne_of_lev (lev_of_mem_anc hi).ne'⟩
        have hB : ∀ y, ∀ w ∈ wU Λ D, ∃ v ∈ WE (anc j) (ancClosed_anc j), w • y = v • y :=
          fun y w hw => by
            obtain ⟨v, hv, h1⟩ := ih' y w hw
            exact ⟨v, WE_anti _ hE₀ hBE hv, h1⟩
        let κ : ℕ ↪ Iio j.lev := (Iio_infinite j.lev).natEmbedding
        let jr : ℕ → Idx Λ D := fun r => Idx.mk' (κ r).1 j.s
        have hs0 : ∀ r, ∀ m ≤ (κ r).1, j.s m = D.o := fun r m hm =>
          j.eq_o m (hm.trans (κ r).2.le)
        have hanc : ∀ r, anc (jr r) ⊆ anc j := by
          rintro r _ ⟨k, ⟨hk, hk'⟩, rfl⟩
          have hk : (κ r).1 < k := hk
          have h1 : (jr r).s k = j.s k := Om.res_of_lt hk j.s
          rw [h1] at hk'
          have h2 : j.lev < k := by
            by_contra h; exact hk' (j.eq_o k (not_lt.1 h))
          exact ⟨k, ⟨h2, hk'⟩, (Idx.mk'_res hk.le j.s).symm⟩
        have hnB : ∀ r, ∀ k ∈ K, ∀ v ∈ WE (anc j) (ancClosed_anc j),
            sg (jr r) k * v * (sg (jr r) k)⁻¹ ∈ WE (anc j) (ancClosed_anc j) := fun r k hk v hv =>
          sg_conj_mem_WE (fun e he => ((κ r).2.trans (lev_of_mem_anc he)).le) (hanc r) hv
            (hK.conj_mem hk (hv.1 _))
        have hnB' : ∀ r, ∀ k ∈ K, ∀ v, v ∈ WE (anc j) (ancClosed_anc j) ↔
            sg (jr r) k * v * (sg (jr r) k)⁻¹ ∈ WE (anc j) (ancClosed_anc j) := fun r k hk v => by
          refine ⟨hnB r k hk v, fun hv => ?_⟩
          have := hnB r k⁻¹ (K.inv_mem hk) _ hv
          simpa [mul_assoc] using this
        -- commutators preserve the orbits of `W`
        have hcomm : ∀ a ∈ K, ∀ b ∈ K, Pres Y j ⁅a, b⁆ := by
          intro a ha b hb
          obtain ⟨r, hr⟩ := exists_comm_orbit (Y := Y) (WE (anc j) (ancClosed_anc j)) hs
            (fun y => by
              obtain ⟨x, hx, w, hw, rfl⟩ := hsY y
              obtain ⟨v, hv, h1⟩ := hB x w hw
              exact ⟨x, hx, v, hv, h1⟩)
            (fun r => sg (jr r) a) (fun r => sg (jr r) b) (fun r => hnB' r a ha)
            (fun r => hnB' r b hb) fun r t hrt => by
              rcases lt_or_gt_of_ne (fun h => hrt (κ.injective (Subtype.ext h)) :
                (κ r).1 ≠ (κ t).1) with h1 | h1
              · exact (commute_sg h1 (hs0 t) (hK.fix b hb) a).symm
              · exact commute_sg h1 (hs0 r) (hK.fix a ha) b
          refine hT j (κ r).1 _ (κ r).2 fun y => ?_
          obtain ⟨t, ht, h1⟩ := hr y
          exact ⟨t, ht.1, by rw [← h1, map_commutatorElement]⟩
        let R : Subgroup H :=
          { carrier := {k | Pres Y j k}
            one_mem' := fun y => ⟨1, one_mem _, by rw [map_one]⟩
            mul_mem' := Pres.mul
            inv_mem' := Pres.inv }
        have hKR : K ≤ R := hK.le_of_commutators
          (fun u hu y => ⟨_, sg_mem_wU j hu, rfl⟩) hcomm
        intro u hu y
        -- the stabiliser of the image of `y` in `Y / W_E`
        let C : Subgroup H :=
          { carrier := {k | k ∈ K ∧ ∃ v ∈ WE E hE, sg j k • y = v • y}
            one_mem' := ⟨K.one_mem, 1, one_mem _, by rw [map_one]⟩
            mul_mem' := by
              rintro k k' ⟨hk, v, hv, h1⟩ ⟨hk', v', hv', h2⟩
              refine ⟨K.mul_mem hk hk', _, mul_mem (hnorm k v' hv') hv, ?_⟩
              rw [map_mul, mul_smul, h2, mul_smul, ← h1, ← mul_smul, ← mul_smul, inv_mul_cancel_right]
            inv_mem' := by
              rintro k ⟨hk, v, hv, h1⟩
              refine ⟨K.inv_mem hk, _, hnorm k⁻¹ v⁻¹ (inv_mem hv), ?_⟩
              rw [map_inv, inv_inv, mul_smul, h1, ← mul_smul, inv_mul_cancel_right] }
        have hC : IsClosed (C : Set H) := by
          have h1 : IsClosed ((fun v : NN Λ D => v • y) '' (WE E hE : Set (NN Λ D))) :=
            ((isCompact_WE E hE).image (by fun_prop)).isClosed
          have h2 : Continuous fun k : H => sg j k • y :=
            (isClosedEmbedding_sg j).continuous.smul continuous_const
          have h3 : (C : Set H) = (K : Set H) ∩ (fun k : H => sg j k • y) ⁻¹'
              ((fun v : NN Λ D => v • y) '' (WE E hE : Set (NN Λ D))) := by
            ext k
            exact and_congr_right fun _ => exists_congr fun v => and_congr_right fun _ => eq_comm
          rw [h3]
          exact hK.isCompact.isClosed.inter (h1.preimage h2)
        have hCK := hK.eq_of_mul C hC (fun k hk => hk.1) fun k hk => by
          obtain ⟨w, hw, h1⟩ := hKR (K.inv_mem hk) y
          obtain ⟨v₀, hv₀, h2⟩ := ih' y w hw
          obtain ⟨v, hv, h3⟩ := exists_WE_mul hE hj hE₀ hv₀
          have hu' := hv₀.1 j
          generalize v₀ j = u' at hu' h3
          -- `k⁻¹ = c⁻¹ u'` modulo `W_E`
          refine ⟨k * u', ⟨K.mul_mem hk (hK.le hu'), ?_⟩, u'⁻¹, D.U.inv_mem hu', by group⟩
          have h4 : sg j k⁻¹ • y = v • sg j u' • y := by rw [h1, h2, h3, mul_smul]
          refine ⟨_, hnorm k v⁻¹ (inv_mem hv), ?_⟩
          have h5 : sg j u' • y = v⁻¹ • sg j k⁻¹ • y := by rw [h4, inv_smul_smul]
          rw [map_mul, mul_smul, h5, map_inv, ← mul_smul, ← mul_smul]
        have h6 : u ∈ C := by rw [hCK]; exact hK.le hu
        exact h6.2
    obtain ⟨v₀, hv₀, h1⟩ := ih' y w hw
    obtain ⟨v, hv, h2⟩ := exists_WE_mul hE hj hE₀ hv₀
    obtain ⟨v', hv', h3⟩ := key _ (hv₀.1 j) y
    exact ⟨v * v', mul_mem hv hv', by rw [h1, h2, mul_smul, h3, mul_smul]⟩

end

section

variable {H : Type u} [Group H] {Λ : Type} [LinearOrder Λ] {D : Base H} {Q : Type} [Group Q]
  {τ : Q →* (Λ ≃o Λ)} [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ]
  [TopologicalSpace Q] [DiscreteTopology Q]

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ]
  [TopologicalSpace Q] [DiscreteTopology Q] in
theorem inr_inl (q : Q) (g : NN Λ D) : (SemidirectProduct.inr q * SemidirectProduct.inl g : HH D τ) =
    SemidirectProduct.inl (shN (τ q) g) * SemidirectProduct.inr q := by
  rw [← mul_inv_eq_iff_eq_mul, ← map_inv]
  exact (SemidirectProduct.inl_aut (φ := (shN (D := D)).comp τ) q g).symm

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] [NoMinOrder Λ] in
theorem shN_mem_wU (q : Λ ≃o Λ) {g : NN Λ D} (hg : g ∈ wU Λ D) : shN q g ∈ wU Λ D := fun j => by
  rw [shN_apply]; exact hg _

variable (D τ) in
/-- The group `W` as a subgroup of `H'`. -/
noncomputable def WW : Subgroup (HH D τ) := (wU Λ D).map SemidirectProduct.inl

omit [NoMinOrder Λ] in
theorem isOpen_WW : IsOpen (WW D τ : Set (HH D τ)) :=
  isOpenEmbedding_inl.isOpenMap _ (isOpen_of_wU_le le_rfl)

omit [NoMinOrder Λ] [DiscreteTopology Q] in
theorem isCompact_WW : IsCompact (WW D τ : Set (HH D τ)) := isCompact_wU.image continuous_inl

/-- **Lemma 2.** If `H` has property (F) or satisfies condition (b), then `H'` has property (F). -/
theorem lemma_2 (hτ : GoodShift τ) (h : PropF H ∨ ∃ K, CondB D K) : PropF (HH D τ) := by
  intro Y _ _ _ _ _ _ V hV hVc hfin
  have hfin := finite_orbits_of_compactOpen hVc (isOpen_WW (D := D) (τ := τ)) hfin
  let ι : NN Λ D →* HH D τ := SemidirectProduct.inl
  let ρ : Q →* HH D τ := SemidirectProduct.inr
  let _ : MulAction (NN Λ D) Y := MulAction.compHom Y ι
  have hι : ∀ (g : NN Λ D) (y : Y), g • y = ι g • y := fun _ _ => rfl
  have : ContinuousSMul (NN Λ D) Y :=
    ⟨((continuous_inl (φ := (shN (D := D)).comp τ)).comp continuous_fst).smul continuous_snd⟩
  let s : Set Y := range fun q : MulAction.orbitRel.Quotient (WW D τ) Y => q.out
  have hs : s.Finite := finite_range _
  have hsY : ∀ y : Y, ∃ x ∈ s, ∃ w ∈ wU Λ D, y = w • x := by
    intro y
    refine ⟨_, ⟨Quotient.mk'' y, rfl⟩, ?_⟩
    obtain ⟨⟨_, w, hw, rfl⟩, h1⟩ : MulAction.orbitRel (WW D τ) Y y
      (Quotient.mk'' y : MulAction.orbitRel.Quotient (WW D τ) Y).out :=
        Quotient.exact' (Quotient.out_eq' _).symm
    exact ⟨w, hw, h1.symm⟩
  have hρ : ∀ (q : Q) (g : NN Λ D) (y : Y), ρ q • g • y = shN (τ q) g • ρ q • y := fun q g y => by
    rw [hι, hι, ← mul_smul, ← mul_smul, inr_inl]
  -- formula (2)
  have h2 : ∀ (q : Q) (y : Y), ∃ w ∈ wU Λ D, ρ q • y = w • y := by
    intro q y
    let S : Subgroup Q :=
      { carrier := {q | ∃ w ∈ wU Λ D, ρ q • y = w • y}
        one_mem' := ⟨1, one_mem _, by rw [map_one, one_smul, one_smul]⟩
        mul_mem' := by
          rintro a b ⟨v, hv, h1⟩ ⟨w, hw, h2⟩
          refine ⟨shN (τ a) w * v, mul_mem (shN_mem_wU _ hw) hv, ?_⟩
          rw [map_mul, mul_smul, h2, hρ, h1, mul_smul]
        inv_mem' := by
          rintro a ⟨v, hv, h1⟩
          refine ⟨shN (τ a⁻¹) v⁻¹, shN_mem_wU _ (inv_mem hv), ?_⟩
          have h3 : y = v⁻¹ • ρ a • y := by rw [h1, inv_smul_smul]
          conv_lhs => rw [h3]
          rw [hρ, ← mul_smul (ρ a⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul] }
    have hS : S = ⊤ := by
      choose f hf w hw hfw using hsY
      refine hτ.noFin.eq_top (fun q => f (ρ q • y)) (hs.subset ?_) fun a b hab => ?_
      · rintro _ ⟨q, rfl⟩; exact hf _
      · obtain ⟨g, hg, h3⟩ : ∃ g ∈ wU Λ D, ρ b • y = g • ρ a • y := by
          refine ⟨_, mul_mem (hw (ρ b • y)) (inv_mem (hw (ρ a • y))), ?_⟩
          have hab : f (ρ a • y) = f (ρ b • y) := hab
          rw [mul_smul, inv_smul_eq_iff.2 (hfw (ρ a • y)), hab]
          exact hfw _
        refine ⟨_, shN_mem_wU (τ a⁻¹) hg, ?_⟩
        rw [map_mul, mul_smul, h3, hρ, ← mul_smul (ρ a⁻¹), ← map_mul, inv_mul_cancel, map_one, one_smul]
    have : q ∈ S := by rw [hS]; trivial
    exact this
  have hT₀ : ∀ (q : Q) (i : Idx Λ D) (h : H), Pres Y i h → Pres Y (τ q • i) h := by
    intro q i h hi y
    obtain ⟨w₁, hw₁, h3⟩ := h2 q⁻¹ y
    obtain ⟨w₂, hw₂, h4⟩ := hi (w₁ • y)
    obtain ⟨w₃, hw₃, h5⟩ := h2 q y
    refine ⟨shN (τ q) (w₂ * w₁) * w₃, mul_mem (shN_mem_wU _ (mul_mem hw₂ hw₁)) hw₃, ?_⟩
    have h6 : y = ρ q • ρ q⁻¹ • y := by rw [← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]
    conv_lhs => rw [h6]
    rw [← shN_sg, ← hρ, h3, h4, ← mul_smul w₂, hρ, h5, mul_smul]
  have hT : ∀ (j : Idx Λ D) (k : Λ) (h : H), k < j.lev → Pres Y (Idx.mk' k j.s) h → Pres Y j h := by
    intro j k h hk hp
    obtain ⟨q, hq, hq'⟩ := hτ.move k j.lev _ j.s.fin fun x hx => by
      have : j.lev < x := by by_contra h; exact hx (j.eq_o x (not_lt.1 h))
      exact ⟨hk.trans this, this⟩
    have h3 : τ q • Idx.mk' k j.s = j := by
      rw [sh_mk', hq, ← Idx.mk'_self j]
      refine Idx.mk'_eq.2 fun m _ => ?_
      rw [Idx.mk'_self, sh_apply]
      by_cases hm : j.s m = D.o
      · by_contra h4
        rw [hm] at h4
        have h5 := hq' _ h4
        rw [RelIso.apply_inv_self] at h5
        rw [← h5] at h4
        exact h4 hm
      · conv_lhs => rw [← hq' m hm]
        rw [RelIso.inv_apply_self]
    rw [← h3]
    exact hT₀ q _ h hp
  -- `W` acts trivially
  have hW : ∀ w ∈ wU Λ D, ∀ y : Y, w • y = y := by
    intro w hw y
    by_contra hne
    obtain ⟨O, O', hO, -, hyO, hyO', hOO'⟩ := t2_separation (Ne.symm hne)
    have h3 : (fun g : NN Λ D => g • y) ⁻¹' O ∈ 𝓝 1 :=
      (by fun_prop : Continuous fun g : NN Λ D => g • y).continuousAt.preimage_mem_nhds
        (hO.mem_nhds (by simpa using hyO))
    obtain ⟨E, hE, hEf, hEO⟩ := exists_WE_subset h3
    obtain ⟨v, hv, h4⟩ := exists_WE_smul h hs hsY hT hEf hE y hw
    have h5 : v • y ∈ O := hEO hv
    rw [← h4] at h5
    exact disjoint_left.1 hOO' h5 hyO'
  have : Finite Y := by
    refine Set.finite_univ_iff.1 (hs.subset fun y _ => ?_)
    obtain ⟨x, hx, w, hw, rfl⟩ := hsY y
    rwa [hW w hw]
  have hH : NoClosedFin H := by
    rcases h with h | ⟨K, h⟩
    exacts [h.noClosedFin, h.noClosedFin]
  have hN : ∀ (g : NN Λ D) (y : Y), g • y = y := by
    intro g y
    have h3 : IsClosed (MulAction.stabilizer (NN Λ D) y : Set (NN Λ D)) :=
      isClosed_singleton.preimage (by fun_prop : Continuous fun g : NN Λ D => g • y)
    have h4 : (⨆ i : Idx Λ D, (sg i).range : Subgroup (NN Λ D)) ≤ MulAction.stabilizer (NN Λ D) y := by
      refine iSup_le fun i => ?_
      rintro _ ⟨h, rfl⟩
      exact hH.smul_eq (sg i) (isClosedEmbedding_sg i).continuous h y
    have h5 := closure_mono (show _ ⊆ (MulAction.stabilizer (NN Λ D) y : Set (NN Λ D)) from h4)
      (dense_iSup_sg g)
    rw [h3.closure_eq] at h5
    exact h5
  intro x y
  rw [← SemidirectProduct.inl_left_mul_inr_right x, mul_smul]
  obtain ⟨w, hw, h3⟩ := h2 x.right y
  rw [show (SemidirectProduct.inr x.right : HH D τ) • y = w • y from h3, hW w hw]
  exact hN x.left y

end

end NonElementaryGroupWithoutUrs
