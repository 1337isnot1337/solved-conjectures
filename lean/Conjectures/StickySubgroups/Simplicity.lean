import Conjectures.StickySubgroups.Generation
import Mathlib.GroupTheory.Subgroup.Simple

/-!
# Simplicity: Lemma 8 and Propositions 9 and 10

The normal subgroups of `H`, `S` and `G` are first treated as groups of permutations of the words.
-/

namespace StickySubgroups

open scoped commutatorElement

namespace Data

variable {p : ℕ} [Fact p.Prime] (D : Data p)

/-- `N` is normalised by `K`. -/
def NormBy (N K : Subgroup (Equiv.Perm D.Word)) : Prop := ∀ h ∈ K, ∀ n ∈ N, h * n * h⁻¹ ∈ N

theorem finite_children {F : Set D.Word} (hF : F.Finite) (v : D.Word) :
    {j : ℕ | ∃ w, v ++ .inr j :: w ∈ F}.Finite := by
  let f : D.Word → ℕ := fun u => match u.drop v.length with
    | .inr j :: _ => j
    | _ => 0
  refine (hF.image f).subset ?_
  rintro j ⟨w, hw⟩
  refine ⟨_, hw, ?_⟩
  simp only [f, List.drop_left]

/-- **Lemma 8.** Here `N` is a nontrivial subgroup of `G` that is normalised by `H`.  This covers
the normal subgroups of `H`, of `S` and of `G`. -/
theorem lemma8 {N : Subgroup (Equiv.Perm D.Word)} (hN : N ≤ D.G) (hn : D.NormBy N D.H)
    (h1 : N ≠ ⊥) :
    ∃ x : D.Word, x ≠ [] ∧ ∀ a ∈ D.H, ∀ b ∈ D.H, ⁅D.copy x a, D.copy x b⁆ ∈ N := by
  obtain ⟨g, hg, g1⟩ := N.bot_or_exists_ne_one.resolve_left h1
  obtain ⟨v, hv⟩ : ∃ v, g v ≠ v := by
    by_contra c; push Not at c; exact g1 (Equiv.ext c)
  have L := D.lab_of_mem (hN hg)
  set m := D.lm g
  set n := D.ln g
  have f2 : {j : ℕ | (Sum.inr j : D.Letter) ∈ g v}.Finite :=
    Set.Finite.preimage Sum.inr_injective.injOn (g v).finite_toSet
  have f3 : {j : ℕ | ∃ k : ℕ, (k : ℤ) = j + n v ∧ (Sum.inr k : D.Letter) ∈ v}.Finite := by
    have this : {k : ℕ | (Sum.inr k : D.Letter) ∈ v}.Finite :=
      Set.Finite.preimage Sum.inr_injective.injOn v.finite_toSet
    refine (this.image fun k : ℕ => ((k : ℤ) - n v).toNat).subset ?_
    rintro j ⟨k, hk, hk'⟩
    exact ⟨k, hk', by simp only; omega⟩
  obtain ⟨j, hj⟩ := ((D.finite_children (D.finite_bad L.exc) v).union (f2.union f3)).exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hj
  obtain ⟨j1, j2, j3⟩ := hj
  obtain ⟨-, i', ⟨k, hk, rfl⟩, e⟩ := D.good_of_not_mem_bad (j1 [])
  have cone : ∀ w, ∃ w', g (v ++ .inr j :: w) = g v ++ .inr k :: w' := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨[], e⟩
    | append_singleton w i ih =>
      obtain ⟨w', hw'⟩ := ih
      have h3 := j1 (w ++ [i])
      have e3 : v ++ .inr j :: (w ++ [i]) = (v ++ .inr j :: w) ++ [i] := by simp
      rw [e3] at h3 ⊢
      obtain ⟨-, i', -, e4⟩ := D.good_of_not_mem_bad h3
      exact ⟨w' ++ [i'], by rw [e4, hw']; simp⟩
  have disj : ∀ w u, g (v ++ .inr j :: w) ≠ v ++ .inr j :: u := by
    intro w u c
    obtain ⟨w', hw'⟩ := cone w
    rw [hw'] at c
    rcases lt_trichotomy (g v).length v.length with h | h | h
    · refine j3 k hk ?_
      have := congrArg (fun l => l[(g v).length]?) c
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left h] at this
      exact List.mem_of_getElem? this.symm
    · exact hv (List.append_inj c h).1
    · refine j2 ?_
      have := congrArg (fun l => l[v.length]?) c
      simp only [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left h] at this
      exact List.mem_of_getElem? this
  refine ⟨v ++ [.inr j], by simp, fun a ha b hb => ?_⟩
  set x : D.Word := v ++ [.inr j] with hx
  have disj' : ∀ u, x <+: u → ¬x <+: g⁻¹ u := by
    rintro _ ⟨u, rfl⟩ ⟨w, hw⟩
    refine disj w u ?_
    have : g (x ++ w) = x ++ u := by rw [hw, app_inv]
    simpa [hx] using this
  set A := D.copy x a
  set B := D.copy x b
  -- the element `a'` of the written proof commutes with the copies at `x`
  have comm : ∀ c : Equiv.Perm D.Word, D.copy x c * (g * A⁻¹ * g⁻¹) =
      g * A⁻¹ * g⁻¹ * D.copy x c := by
    intro c
    have hA : A⁻¹ = D.copy x a⁻¹ := (map_inv _ _).symm
    have fix1 : ∀ u, x <+: u → (g * A⁻¹ * g⁻¹) u = u := fun u hu => by
      simp only [Equiv.Perm.mul_apply, hA, D.copy_off (disj' u hu), app_inv]
    refine Equiv.ext fun u => ?_
    generalize g * A⁻¹ * g⁻¹ = T at fix1 ⊢
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    by_cases hu : x <+: u
    · rw [fix1 u hu]
      obtain ⟨w, rfl⟩ := hu
      rw [copy_append, fix1 _ (List.prefix_append _ _)]
    · rw [D.copy_off hu, D.copy_off]
      intro h
      have := fix1 _ h
      exact hu ((Equiv.injective _ this) ▸ h)
  have hAH : A ∈ D.H := D.copy_mem_H ha x
  have hBH : B ∈ D.H := D.copy_mem_H hb x
  set A' := g * A⁻¹ * g⁻¹ with hA'
  have h2 : A * A' ∈ N := by
    have := mul_mem (hn A hAH g hg) (inv_mem hg)
    convert this using 1
    rw [hA']; group
  have h3 := mul_mem h2 (hn B hBH _ (inv_mem h2))
  convert h3 using 1
  have cB : B * A' = A' * B := comm b
  have cA : A * A' = A' * A := comm a
  have cA2 : A⁻¹ * A' = A' * A⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, cA, mul_inv_cancel_right]
  rw [commutatorElement_def, mul_inv_rev]
  calc A * B * A⁻¹ * B⁻¹ = A * (B * A') * A'⁻¹ * A⁻¹ * B⁻¹ := by group
    _ = A * A' * (B * (A'⁻¹ * A⁻¹) * B⁻¹) := by rw [cB]; group

variable {D} in
/-- Copies can be moved. -/
theorem NormBy.copy_mem {N : Subgroup (Equiv.Perm D.Word)} (hn : D.NormBy N D.H) {x y : D.Word}
    (hx : x ≠ []) (hy : y ≠ []) {g : Equiv.Perm D.Word} (h : D.copy x g ∈ N) :
    D.copy y g ∈ N := by
  obtain ⟨t, ht, e⟩ := D.lemma7d hx hy
  rw [← D.conj_copy e]
  exact hn _ (D.H1_le_H ht) _ h

/-- `V⁰` is contained in `V`. -/
theorem copy0_mem_V {g : Equiv.Perm D.Word} (hg : g ∈ D.V) : D.copy [.inr 0] g ∈ D.V := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n + 1, fun s hs => ?_⟩
  rcases s with _ | ⟨_ | _, s⟩
  · simp at hs
  · obtain ⟨t, ht⟩ := hn s (by simpa using hs)
    exact ⟨false :: t, fun w => by
      simp only [Binary.φ_cons, letter_false, copy0_al, ht w]⟩
  · exact ⟨true :: s, fun w => D.copy0_be _ _⟩

theorem rho_ne_one : D.rho ≠ 1 := fun h => by
  have := D.rho_al []
  rw [h] at this
  exact absurd this (by simp)

/-- The element with `j w ↦ j s(w)` for `j ∈ ℕ`, for `s` with the labels `m`. -/
def shM (m : D.Word → D.A) : D.Word → D.A
  | .inr _ :: w => m w
  | _ => 1

theorem walk_shM_inr (m : D.Word → D.A) (j : ℕ) (w : D.Word) :
    D.walk (D.shM m) (.inr j :: w) = .inr j :: D.walk m w := rfl

theorem walk_shM_be (m : D.Word → D.A) (w : D.Word) :
    D.walk (D.shM m) (D.be w) = D.be (D.walk (D.shM m) w) := by
  rcases w with _ | ⟨b | j, w⟩
  · rfl
  · simp [walk, shM]
  · rfl

variable {D} in
/-- If a group contains `f` and is normalised by `H`, then it contains the copies of `W₀`. -/
theorem NormBy.copy_W0 {N : Subgroup (Equiv.Perm D.Word)} (hn : D.NormBy N D.H) (hf : D.ff ∈ N)
    {s : Equiv.Perm D.Word} (hs : s ∈ D.W0) : D.copy [.inr 0] s ∈ N := by
  obtain ⟨m, hm, rfl⟩ := D.exists_labelsW0 hs
  set sh := D.wp (D.shM m) with hsh
  have hshW : sh ∈ D.W0 := D.wp_mem_W0 fun x => by
    rcases x with _ | ⟨b | j, w⟩
    · exact one_mem _
    · exact one_mem _
    · exact hm w
  set t := D.copy [.inr 0] sh with ht
  have htH : t ∈ D.H := D.copy_mem_H (D.W0_le_H hshW) _
  have key : t = D.copy [.inr 0, .inr 0] (D.wp m) * (D.ff * t * D.ff⁻¹) := by
    refine Equiv.ext fun v => ?_
    rw [Equiv.Perm.mul_apply, ht]
    obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := D.al_or_be v
    · obtain ⟨u, rfl⟩ | ⟨u, rfl⟩ := D.al_or_be w
      · rw [conj_ff_al_al, copy00_al_al, copy0_al]; rfl
      · rw [conj_ff_al_be, copy00_al_be, copy0_al]
        exact congrArg _ (D.walk_shM_be m u)
    · rw [conj_ff_be, copy00_be, copy0_be]
  have h2 : D.copy [.inr 0, .inr 0] (D.wp m) = t * D.ff * t⁻¹ * D.ff⁻¹ := by
    have := eq_mul_inv_of_mul_eq key.symm
    rw [this]; group
  refine hn.copy_mem (x := [.inr 0, .inr 0]) (by simp) (by simp) ?_
  rw [h2]
  exact mul_mem (hn t htH _ hf) (inv_mem hf)

/-- An element of `W₀` is the product of a copy at `0` and the conjugate of a copy at `0` by
`ρ`. -/
theorem W0_split {r : Equiv.Perm D.Word} (hr : r ∈ D.W0) : ∃ s ∈ D.W0, ∃ s' ∈ D.W0,
    r = D.copy [.inr 0] s * (D.rho * D.copy [.inr 0] s' * D.rho) := by
  obtain ⟨m, hm, rfl⟩ := D.exists_labelsW0 hr
  refine ⟨D.wp fun w => m (.inr 0 :: w), D.wp_mem_W0 fun _ => hm _, D.wp fun w => m (D.be w),
    D.wp_mem_W0 fun _ => hm _, Equiv.ext fun v => ?_⟩
  rw [Equiv.Perm.mul_apply]
  obtain ⟨w, rfl⟩ | ⟨w, rfl⟩ := D.al_or_be v
  · rw [rho_copy_al, copy0_al]; rfl
  · rw [rho_copy_be, copy0_be]
    rcases w with _ | ⟨_ | _, w⟩ <;> rfl

theorem qroot_mem_W0 {a : D.A} (ha : a ∈ D.P0) : D.qx [] a ∈ D.W0 := by
  have : D.qx [] a = D.wp (D.rootM a) := Equiv.ext fun v => D.copy_append [] v _
  rw [this]
  exact D.wp_mem_W0 fun x => by
    cases x
    · exact ha
    · exact one_mem _

/-- **Proposition 9** for groups of permutations. -/
theorem H_le_of_normBy {N : Subgroup (Equiv.Perm D.Word)} (hN : N ≤ D.H) (hn : D.NormBy N D.H)
    (h1 : N ≠ ⊥) : D.H ≤ N := by
  obtain ⟨x, hx, h⟩ := D.lemma8 (hN.trans D.H_le_G) hn h1
  have hV0 : ∀ g ∈ D.V, D.copy [.inr 0] g ∈ N := by
    intro g hg
    refine hn.copy_mem hx (by simp) ?_
    have hle : ⁅D.V, D.V⁆ ≤ N.comap (D.copy x) := Subgroup.commutator_le.2 fun a ha b hb => by
      rw [Subgroup.mem_comap, map_commutatorElement]
      exact h a (D.V_le_H ha) b (D.V_le_H hb)
    rw [D.bin.commutator_V] at hle
    exact hle hg
  have hV : D.V ≤ N := by
    refine (D.bin.eq_V_of_normal (N := N ⊓ D.V) inf_le_right (fun g hg n hn' => ?_)
      fun hb => ?_).trans inf_le_left
    · exact ⟨hn g (D.V_le_H hg) n hn'.1, D.V.mul_mem (D.V.mul_mem hg hn'.2) (D.V.inv_mem hg)⟩
    · have h2 : D.copy [.inr 0] D.rho ∈ N ⊓ D.V := ⟨hV0 _ D.rho_mem, D.copy0_mem_V D.rho_mem⟩
      rw [hb, Subgroup.mem_bot] at h2
      exact D.rho_ne_one (D.copy_injective [.inr 0] (h2.trans (map_one _).symm))
  have hc : ∀ s ∈ D.W0, D.copy [.inr 0] s ∈ N := fun s hs => hn.copy_W0 (hV D.ff_mem) hs
  have hW : D.W0 ≤ N := by
    intro r hr
    obtain ⟨s, hs, s', hs', rfl⟩ := D.W0_split hr
    have := hV D.rho_mem
    exact mul_mem (hc s hs) (mul_mem (mul_mem this (hc s' hs')) this)
  have hq : ∀ a, D.κ a = 1 → D.qx [] a ∈ N := by
    let M : Subgroup D.κ.ker := (N.comap (D.qx [])).subgroupOf D.κ.ker
    have hM : M.Normal := ⟨fun a ha g => by
      change D.qx [] ((g : D.A) * a * (g : D.A)⁻¹) ∈ N
      rw [map_mul, map_mul, map_inv]
      exact hn _ (D.qx_mem_H (D.c_eq_zero.2 g.2) _) _ ha⟩
    have hle : Subgroup.normalClosure ((D.P.subgroupOf D.κ.ker : Subgroup D.κ.ker) :
        Set D.κ.ker) ≤ M :=
      Subgroup.normalClosure_le_normal fun a ha => hW (D.qroot_mem_W0 ⟨ha, a.2⟩)
    rw [D.gen_conj] at hle
    exact fun a ha => hle (Subgroup.mem_top (⟨a, ha⟩ : D.κ.ker))
  rw [← D.lemma7a, Subgroup.closure_le]
  rintro g (((h | h) | h) | ⟨a, ha, rfl⟩)
  · exact hW h
  · exact hV h
  · have i0 : D.Inc [.inr 1] [.inl D.o] := D.inc_letters (by simp)
    have i1 : D.Inc [.inr 0] [.inr 1] := D.inc_letters (by simp)
    have i2 : D.Inc [.inr 0] [.inl D.o] := D.inc_letters (by simp)
    have := D.conj_tau (h := D.tau [.inr 1] [.inl D.o]) (x := [.inr 0]) (x' := [.inr 0])
      (y := [.inr 1]) (y' := [.inl D.o])
      (fun w => D.tau_off i0 ((i1.symm D).not_prefix_append D w)
        ((i2.symm D).not_prefix_append D w)) (D.tau_left i0) i1 i2
    rw [Set.mem_singleton_iff.1 h, ← this]
    exact hn _ (D.tau_mem_H i0) _ (hV (D.tau_mem_V [0] [1]))
  · exact hq a ha

/-- `H` is perfect. -/
theorem commutator_H : ⁅D.H, D.H⁆ = D.H := by
  have hle : ⁅D.H, D.H⁆ ≤ D.H := Subgroup.commutator_le_self _
  refine le_antisymm hle (D.H_le_of_normBy hle (fun g hg n hn => ?_) fun h => ?_)
  · have : ⁅g, n⁆ * n = g * n * g⁻¹ := by rw [commutatorElement_def]; group
    rw [← this]
    exact mul_mem (Subgroup.commutator_mem_commutator hg (hle hn)) hn
  · have h2 : D.V ≤ ⊥ := by
      rw [← h]
      exact D.bin.commutator_V.symm.le.trans (Subgroup.commutator_mono D.V_le_H D.V_le_H)
    exact D.rho_ne_one (Subgroup.mem_bot.1 (h2 D.rho_mem))

/-- **Proposition 10** for groups of permutations: a nontrivial subgroup of `G` that is
normalised by `S` contains `S`. -/
theorem S_le_of_normBy {N : Subgroup (Equiv.Perm D.Word)} (hN : N ≤ D.G) (hn : D.NormBy N D.S)
    (h1 : N ≠ ⊥) : D.S ≤ N := by
  have hnH : D.NormBy N D.H := fun h hh => hn h (D.H_le_S hh)
  obtain ⟨x, hx, h⟩ := D.lemma8 hN hnH h1
  have hH : D.H ≤ N := by
    refine (D.H_le_of_normBy (N := N ⊓ D.H) inf_le_right (fun g hg n hn' => ?_)
      fun hb => ?_).trans inf_le_left
    · exact ⟨hnH g hg n hn'.1, D.H.mul_mem (D.H.mul_mem hg hn'.2) (D.H.inv_mem hg)⟩
    · have hle : ⁅D.H, D.H⁆ ≤ N.comap (D.copy x) := Subgroup.commutator_le.2 fun a ha b hb => by
        rw [Subgroup.mem_comap, map_commutatorElement]
        exact h a ha b hb
      rw [D.commutator_H] at hle
      have hr := D.V_le_H D.rho_mem
      have h2 : D.copy x D.rho ∈ N ⊓ D.H := ⟨hle hr, D.copy_mem_H hr x⟩
      rw [hb, Subgroup.mem_bot] at h2
      exact D.rho_ne_one (D.copy_injective x (h2.trans (map_one _).symm))
  have hz : D.z [.inr 0] ∈ N := by
    obtain ⟨t, ht, e⟩ := D.lemma7d (x := [.inr 0]) (y := [.inr 0, .inr 0]) (by simp) (by simp)
    have h3 := D.formula3c
    rw [← D.conj_z e] at h3
    set z := D.z [.inr 0] with hzdef
    have hzS : z ∈ D.S := D.z_mem_S _
    have hf : D.ff ∈ N := hH (D.V_le_H D.ff_mem)
    have ht' : t ∈ N := hH (D.H1_le_H ht)
    have a1 : D.ff * (z * D.ff⁻¹ * z⁻¹) ∈ N := mul_mem hf (hn z hzS _ (inv_mem hf))
    have a2 : t * (z * t⁻¹ * z⁻¹) ∈ N := mul_mem ht' (hn z hzS _ (inv_mem ht'))
    have h4 : D.ff * (z * D.ff⁻¹ * z⁻¹) * z * (t * (z * t⁻¹ * z⁻¹)) = 1 := by
      calc _ = D.ff * z * D.ff⁻¹ * (t * z * t⁻¹) * z⁻¹ := by group
        _ = z * z⁻¹ := by rw [← h3]
        _ = 1 := mul_inv_cancel z
    have h5 : D.ff * (z * D.ff⁻¹ * z⁻¹) * z ∈ N := by
      rw [eq_inv_of_mul_eq_one_left h4]; exact inv_mem a2
    exact (Subgroup.mul_mem_cancel_left _ a1).1 h5
  rw [← D.lemma7b_S, Subgroup.closure_le]
  rintro g (h | rfl)
  · exact hH h
  · exact hz

/-! ### The statements for the groups -/

theorem normBy_map {K : Subgroup (Equiv.Perm D.Word)} (N : Subgroup K) [hN : N.Normal] :
    D.NormBy (N.map K.subtype) K := by
  rintro h hh _ ⟨n, hn, rfl⟩
  exact ⟨⟨h, hh⟩ * n * ⟨h, hh⟩⁻¹, hN.conj_mem n hn _, rfl⟩

theorem map_ne_bot {K : Subgroup (Equiv.Perm D.Word)} {N : Subgroup K} (h : N ≠ ⊥) :
    N.map K.subtype ≠ ⊥ := fun e =>
  h ((Subgroup.map_eq_bot_iff_of_injective N K.subtype_injective).1 e)

theorem eq_top_of_le_map {K : Subgroup (Equiv.Perm D.Word)} {N : Subgroup K}
    (h : K ≤ N.map K.subtype) : N = ⊤ := by
  refine (Subgroup.eq_top_iff' N).2 fun x => ?_
  obtain ⟨n, hn, e⟩ := h x.2
  rwa [← Subtype.ext e]

/-- **Proposition 9.** The group `H` is simple as an abstract group. -/
theorem proposition9 : IsSimpleGroup D.H where
  exists_pair_ne := ⟨⟨D.rho, D.V_le_H D.rho_mem⟩, 1, fun h => D.rho_ne_one (congrArg Subtype.val h)⟩
  eq_bot_or_eq_top_of_normal N _ := by
    by_cases h : N = ⊥
    · exact .inl h
    · exact .inr (D.eq_top_of_le_map (D.H_le_of_normBy (Subgroup.map_subtype_le N)
        (D.normBy_map N) (D.map_ne_bot h)))

/-- **Proposition 10**, for the group `G`: every nontrivial normal subgroup contains `S`. -/
theorem proposition10_G (N : Subgroup D.G) [N.Normal] (h : N ≠ ⊥) : D.S.subgroupOf D.G ≤ N := by
  have h1 := D.S_le_of_normBy (Subgroup.map_subtype_le N)
    (fun g hg => D.normBy_map N g (D.S_le_G hg)) (D.map_ne_bot h)
  intro x hx
  obtain ⟨n, hn, e⟩ := h1 hx
  rwa [← Subtype.ext e]

/-- **Proposition 10**, for the group `S`: it is simple as an abstract group. -/
theorem proposition10_S : IsSimpleGroup D.S where
  exists_pair_ne := ⟨⟨D.rho, D.H_le_S (D.V_le_H D.rho_mem)⟩, 1,
    fun h => D.rho_ne_one (congrArg Subtype.val h)⟩
  eq_bot_or_eq_top_of_normal N _ := by
    by_cases h : N = ⊥
    · exact .inl h
    · exact .inr (D.eq_top_of_le_map (D.S_le_of_normBy
        ((Subgroup.map_subtype_le N).trans D.S_le_G) (D.normBy_map N) (D.map_ne_bot h)))

end Data

end StickySubgroups
