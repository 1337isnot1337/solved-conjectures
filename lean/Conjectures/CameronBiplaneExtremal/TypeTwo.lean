import Conjectures.CameronBiplaneExtremal.Spread
import Conjectures.CameronBiplaneExtremal.Parts

/-!
# The blocks of type 2 and Lemma 6

The pieces are the sets `Φ(w)`, one for every point `[w]`. The key of a point on an axis is the
point itself. A point `[w]` with `w ∈ W_c` gets as key the part that contains the one-dimensional
subspace of `w`, and the class modulo `H` of the scalar `t` with `w = t · w_D(d)`. The blocks of
type 2 are the unions of the pieces with a common key.
-/

namespace CameronBiplaneExtremal

open Finset

variable {K F : Type} [Field K] [Field F] [Algebra K F] [Fintype K] [DecidableEq K]
  [Fintype F] [DecidableEq F]

/-- **The blocks of type 2, with Lemma 6.** Here `|K| = r`, `|F| = q = r²` and `|H| = lam`; `k`
bounds the size of the parts and `M` is the number of labels. The family `Y` on the index set `s`
has these properties: a block has at most `k r` points, meets each `r`-class in at most one point
(no pair of type 3 lies in it), and meets a `q`-class in no point or in at least `r` points; every
pair of type 2 lies in exactly `lam` blocks; two of the blocks meet in at most `lam` points, and each
meets every `B_a` in at most two points. The last inequality bounds the number of blocks. -/
theorem typeTwo (C : Coords K F) (D : Twist K F) (H : Subgroup Kˣ) [Fintype H]
    (hF : Fintype.card F = Fintype.card K ^ 2) {k M : ℕ} (hk : 0 < k) (hM : 0 < M)
    (hH : Fintype.card H ^ 3 * k ^ 2 < Fintype.card K - 1) :
    ∃ (I : Type) (_ : DecidableEq I) (s : Finset I) (Y : I → Finset (Finset (F × F))),
      (∀ i ∈ s, Y i ⊆ points H) ∧
      (∀ i ∈ s, (Y i).card ≤ k * Fintype.card K) ∧
      (∀ i ∈ s, ∀ p ∈ Y i, ∀ p' ∈ Y i, ray (K := K) p = ray (K := K) p' → p = p') ∧
      (∀ i ∈ s, ∀ p ∈ Y i, Fintype.card K ≤ ((Y i).filter fun p' => cl p' = cl p).card) ∧
      (∀ p ∈ points H, ∀ p' ∈ points H, cl p = cl p' → ray (K := K) p ≠ ray (K := K) p' →
        (s.filter fun i => p ∈ Y i ∧ p' ∈ Y i).card = Fintype.card H) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → (Y i ∩ Y j).card ≤ Fintype.card H) ∧
      (∀ i ∈ s, ∀ a, (Y i ∩ blockB H a).card ≤ 2) ∧
      M ^ 2 * k * s.card ≤ Fintype.card K * (M ^ 2 * (Fintype.card F * (Fintype.card K + 1)
        + k * (Fintype.card F * M)) + k * (4 * Fintype.card F ^ 2))
        + M ^ 2 * k * (2 * Fintype.card F) := by
  classical
  -- the pairs of a plane and a one-dimensional subspace
  let T : Type := {t : F × F // t.1 ≠ 0 ∧ t.2 ∈ D.dirs}
  let co : T → F := fun t => t.1.1
  let sl : T → F := fun t => t.1.1 * (t.1.2 + D.δ)
  have hinj : ∀ t t', co t = co t' → sl t = sl t' → t = t' := by
    rintro ⟨⟨c, u⟩, hc, hu⟩ ⟨⟨c', u'⟩, hc', hu'⟩ h1 h2
    simp only [co, sl] at h1 h2
    subst h1
    have := add_right_cancel (mul_left_cancel₀ hc h2)
    subst this
    rfl
  have hT : Fintype.card T ≤ Fintype.card F * (Fintype.card K + 1) := by
    rw [← D.card_dirs hF, ← card_univ (α := F), ← card_product, ← Fintype.card_coe]
    refine Fintype.card_le_of_injective
      (fun t : T => (⟨t.1, mem_product.2 ⟨mem_univ _, t.2.2⟩⟩ : (univ ×ˢ D.dirs : Finset _))) ?_
    intro t t' h
    simp only [Subtype.mk.injEq] at h
    exact Subtype.ext h
  obtain ⟨g, g1, g2, g3, g4⟩ := exists_parts co sl hk hM hinj (card_le_univ _) hT (by
    intro c c' hne
    by_cases hc : c = 0
    · subst hc
      have : (univ.filter fun t : T => co t = 0) = ∅ :=
        filter_eq_empty_iff.2 fun t _ => t.2.1
      rw [this]; simp
    by_cases hc' : c' = 0
    · subst hc'
      have : (univ.filter fun t : T => co t = 0) = ∅ :=
        filter_eq_empty_iff.2 fun t _ => t.2.1
      rw [this]; simp
    refine (card_le_card ?_).trans (D.lemma4_common hc hc' hne)
    intro z hz
    obtain ⟨h1, h2⟩ := mem_inter.1 hz
    obtain ⟨t, ht, rfl⟩ := mem_image.1 h1
    obtain ⟨t', ht', h3⟩ := mem_image.1 h2
    have e1 : t.1.1 = c := (mem_filter.1 ht).2
    have e2 : t'.1.1 = c' := (mem_filter.1 ht').2
    exact mem_filter.2 ⟨mem_univ _, ⟨t.1.2, t.2.2, by rw [← e1]⟩, t'.1.2, t'.2.2, by
      rw [← e2]; exact h3.symm⟩)
  -- vectors for the one-dimensional subspaces
  have he : ∀ t : T, ∃ x : F, x ≠ 0 ∧ D.dir x = t.1.2 := by
    intro t
    obtain ⟨x, hx, h⟩ := mem_image.1 t.2.2
    exact ⟨x, (mem_erase.1 hx).1, h⟩
  choose e he0 hedir using he
  have h5 : ∀ γ, ∃ τ : T → Kˣ, ∀ f : F →ₗ[K] K,
      ((univ.filter fun t => g t = γ).filter fun t => ∃ h : H,
        f (algebraMap K F (τ t : K) * e t) = ((h : Kˣ) : K)).card ≤ 2 := by
    intro γ
    refine lemma5 (C := C) _ e (fun t _ => he0 t) ?_ (lt_of_le_of_lt ?_
      (hH.trans_le (Nat.le_mul_of_pos_left _ two_pos)))
    · intro t ht t' ht' hne a h
      have e1 : co t = co t' := g1 _ _ ((mem_filter.1 ht).2.trans (mem_filter.1 ht').2.symm)
      have ha : a ≠ 0 := by
        rintro rfl; exact he0 t' (by rw [h, map_zero, zero_mul])
      refine hne (hinj _ _ e1 ?_)
      have : t.1.2 = t'.1.2 := by rw [← hedir t, ← hedir t', h, D.dir_smul ha]
      simp only [sl]; rw [this]; congr 1
    · exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (g2 γ) 2)
  choose τ hτ using h5
  let y : T → F := fun t => algebraMap K F (τ (g t) t : K) * e t
  have hy0 : ∀ t, y t ≠ 0 := fun t => mul_ne_zero (by simp) (he0 t)
  have hydir : ∀ t, D.dir (y t) = t.1.2 := fun t => by
    rw [← hedir t]; exact D.dir_smul (Units.ne_zero _) _
  -- the key of a point
  let ax : F × F → Prop := fun w => w.1 ≠ 0 ∧ w.2 ≠ 0
  let tt : ∀ w : F × F, ax w → T := fun w h =>
    ⟨(D.par w, D.dir w.1), div_ne_zero h.2 (D.factor_ne h.1), D.dir_mem h.1⟩
  let cos : F → Finset F := fun z => univ.image fun h : H => el F h * z
  let key : points H → ((F × Fin M × ℕ) ⊕ T) × Finset F ⊕ Finset (F × F) := fun p =>
    if h : ax (rep p.1) then Sum.inl (g (tt _ h), cos ((rep p.1).1 / y (tt _ h))) else Sum.inr p.1
  have key_ax : ∀ p (h : ax (rep p.1)),
      key p = Sum.inl (g (tt _ h), cos ((rep p.1).1 / y (tt _ h))) := fun p h => by
    simp only [key]; rw [dite_eq_left h]
  have key_inr : ∀ p p', key p = Sum.inr p' → p.1 = p' := by
    intro p p' h
    simp only [key] at h
    split_ifs at h
    exact Sum.inr.inj h
  have key_inl : ∀ p γ z, key p = Sum.inl (γ, z) → ∃ h : ax (rep p.1),
      g (tt _ h) = γ ∧ cos ((rep p.1).1 / y (tt _ h)) = z := by
    intro p γ z h
    by_cases hax : ax (rep p.1)
    · rw [key_ax p hax, Sum.inl.injEq, Prod.mk.injEq] at h
      exact ⟨hax, h⟩
    · simp only [key] at h
      rw [dite_eq_right hax] at h
      cases h
  have hcos : ∀ z z', cos z = cos z' → ∃ h : H, z = el F h * z' := by
    intro z z' h
    have : z ∈ cos z := mem_image.2 ⟨1, mem_univ _, by rw [el_one, one_mul]⟩
    rw [h] at this
    obtain ⟨a, _, ha⟩ := mem_image.1 this
    exact ⟨a, ha.symm⟩
  have hslope : ∀ w (h : ax w), slope w = some (sl (tt w h)) := fun w h => D.slope_eq h.1
  have hdir : ∀ w (h : ax w), ∃ a : K, a ≠ 0 ∧ w.1 = algebraMap K F a * y (tt w h) := fun w h =>
    D.dir_eq (hy0 _) h.1 (hydir _)
  have hemb : ∀ w (h : ax w), w = D.emb (co (tt w h)) w.1 := fun w h => by
    refine Prod.ext rfl ?_
    exact (div_mul_cancel₀ _ (D.factor_ne h.1)).symm
  -- same key and same `tt` give the same point
  have hsame : ∀ (p p' : points H) (h : ax (rep p.1)) (h' : ax (rep p'.1)), key p = key p' →
      tt _ h = tt _ h' → p = p' := by
    intro p p' h h' hk htt
    rw [key_ax p h, key_ax p' h', Sum.inl.injEq, Prod.mk.injEq] at hk
    obtain ⟨a, ha⟩ := hcos _ _ hk.2.symm
    rw [htt, div_eq_iff (hy0 _), mul_assoc, div_mul_cancel₀ _ (hy0 _)] at ha
    refine Subtype.ext ?_
    rw [← (rep_spec p.2).2, ← (rep_spec p'.2).2]
    refine orb_eq_iff.2 ⟨a, ?_⟩
    have e2 : D.par (rep p.1) = D.par (rep p'.1) := congrArg (fun t : T => t.1.1) htt
    refine Prod.ext ha ?_
    have h1 := congrArg Prod.snd (hemb _ h)
    have h2 := congrArg Prod.snd (hemb _ h')
    simp only [D.emb_apply, co, tt] at h1 h2
    rw [Prod.smul_snd, h2, h1, ha, ← e2, smul_eq_mul, map_mul, el, AlgHom.commutes]
    ring
  let piece : points H → Finset (Finset (F × F)) := fun p => fan C H (rep p.1)
  have hpc : ∀ p, ∀ x ∈ piece p, cl x = cl p.1 := fun p x hx => fan_cl hx
  have hkc : ∀ p p' : points H, key p = key p' → cl p.1 = cl p'.1 → p = p' := by
    intro p p' h hc
    rcases h' : key p' with ⟨γ, z⟩ | u
    · obtain ⟨a, h1, -⟩ := key_inl _ _ _ (h.trans h')
      obtain ⟨a', h2, -⟩ := key_inl _ _ _ h'
      refine hsame p p' a a' h (hinj _ _ (g1 _ _ (h1.trans h2.symm)) ?_)
      have : slope (rep p.1) = slope (rep p'.1) := hc
      rw [hslope _ a, hslope _ a'] at this
      exact Option.some.inj this
    · exact Subtype.ext ((key_inr _ _ (h.trans h')).trans (key_inr _ _ h').symm)
  have hmeet : ∀ p p' : points H, (piece p ∩ piece p').Nonempty → cl p.1 = cl p'.1 := by
    rintro p p' ⟨x, hx⟩
    rw [mem_inter] at hx
    rw [← hpc p x hx.1, ← hpc p' x hx.2]
  have hconf : ∀ i j, i ≠ j → ∀ p₁ p₂ p₁' p₂' : points H, key p₁ = i → key p₂ = i → key p₁' = j →
      key p₂' = j → (piece p₁ ∩ piece p₁').Nonempty → (piece p₂ ∩ piece p₂').Nonempty →
      cl p₁.1 = cl p₂.1 := by
    intro i j hij p₁ p₂ p₁' p₂' h1 h2 h1' h2' hm1 hm2
    have m1 := hmeet _ _ hm1
    have m2 := hmeet _ _ hm2
    rcases i with ⟨γ, z⟩ | u
    · rcases j with ⟨γ', z'⟩ | u'
      · obtain ⟨a1, b1, c1⟩ := key_inl _ _ _ h1
        obtain ⟨a2, b2, -⟩ := key_inl _ _ _ h2
        obtain ⟨a1', b1', c1'⟩ := key_inl _ _ _ h1'
        obtain ⟨a2', b2', -⟩ := key_inl _ _ _ h2'
        have s1 : sl (tt _ a1) = sl (tt _ a1') := by
          have : slope (rep p₁.1) = slope (rep p₁'.1) := m1
          rw [hslope _ a1, hslope _ a1'] at this
          exact Option.some.inj this
        have s2 : sl (tt _ a2) = sl (tt _ a2') := by
          have : slope (rep p₂.1) = slope (rep p₂'.1) := m2
          rw [hslope _ a2, hslope _ a2'] at this
          exact Option.some.inj this
        by_cases hc : co (tt _ a1) = co (tt _ a1')
        · -- the same plane: same part, and the pieces are disjoint
          exfalso
          have htt := hinj _ _ hc s1
          obtain ⟨α, hα, e1⟩ := hdir _ a1
          obtain ⟨α', hα', e1'⟩ := hdir _ a1'
          have hαF : algebraMap K F α ≠ 0 := by simpa using hα
          have hne : orb H (rep p₁.1) ≠ orb H (rep p₁'.1) := by
            intro h
            rw [(rep_spec p₁.2).2, (rep_spec p₁'.2).2] at h
            exact hij (by rw [← h1, ← h1', Subtype.ext h])
          have := (lemma2_inter (C := C) (rep_spec p₁.2).1 (rep_spec p₁'.2).1 hne).2
            ⟨α' / α, by
              have e3 : (rep p₁'.1).1 = algebraMap K F (α' / α) * (rep p₁.1).1 := by
                rw [e1', e1, ← htt, map_div₀]; field_simp
              conv_lhs => rw [hemb _ a1', ← hc, e3]
              conv_rhs => rw [hemb _ a1]
              rw [← Algebra.smul_def, map_smul, algebraMap_smul]⟩
          exact hm1.ne_empty this
        · have := g3 _ _ _ _ (b1.trans b2.symm) (b1'.trans b2'.symm) hc s1 s2
          change slope (rep p₁.1) = slope (rep p₂.1)
          rw [hslope _ a1, hslope _ a2, this]
      · have : p₁' = p₂' := Subtype.ext ((key_inr _ _ h1').trans (key_inr _ _ h2').symm)
        rw [m1, m2, this]
    · have : p₁ = p₂ := Subtype.ext ((key_inr _ _ h1).trans (key_inr _ _ h2).symm)
      rw [this]
  -- a bound for the number of pieces with a given key and a property
  have hfib : ∀ (i) (Q : points H → Prop) (Q' : T → Prop) [DecidablePred Q]
      [DecidablePred Q'] (n : ℕ), 0 < n →
      (∀ γ z, i = Sum.inl (γ, z) → ((univ.filter fun t => g t = γ).filter Q').card ≤ n) →
      (∀ p (h : ax (rep p.1)), key p = i → Q p → Q' (tt _ h)) →
      ((univ.filter fun p => key p = i).filter Q).card ≤ n := by
    intro i Q Q' _ _ n hn h1 h2
    rcases i with ⟨γ, z⟩ | u
    · by_cases hne : ((univ.filter fun p => key p = Sum.inl (γ, z)).filter Q).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨a₀, -, -⟩ := key_inl _ _ _ (mem_filter.1 (mem_filter.1 hp₀).1).2
        let φ : points H → T := fun p => if h : ax (rep p.1) then tt _ h else tt _ a₀
        have hφ : ∀ p (h : ax (rep p.1)), φ p = tt _ h := fun p h => by
          simp only [φ]; rw [dite_eq_left h]
        refine (card_le_card_of_injOn φ ?_ ?_).trans (h1 γ z rfl)
        · intro p hp
          rw [mem_coe, mem_filter, mem_filter] at hp
          obtain ⟨a, b, -⟩ := key_inl _ _ _ hp.1.2
          rw [hφ p a]
          exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, b⟩, h2 p a hp.1.2 hp.2⟩
        · intro p hp p' hp' h
          rw [mem_coe, mem_filter, mem_filter] at hp hp'
          obtain ⟨a, -, -⟩ := key_inl _ _ _ hp.1.2
          obtain ⟨a', -, -⟩ := key_inl _ _ _ hp'.1.2
          rw [hφ p a, hφ p' a'] at h
          exact hsame p p' a a' (hp.1.2.trans hp'.1.2.symm) h
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    · refine (card_le_one.2 ?_).trans hn
      intro p hp p' hp'
      rw [mem_filter, mem_filter] at hp hp'
      exact Subtype.ext ((key_inr _ _ hp.1.2).trans (key_inr _ _ hp'.1.2).symm)
  refine ⟨_, inferInstance, univ.image key, merged piece key, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i _ x hx
    obtain ⟨p, _, h⟩ := mem_merged.1 hx
    exact fan_subset (rep_spec p.2).1 h
  · intro i _
    refine (card_biUnion_le_card_mul _ _ (Fintype.card K) fun p _ =>
      (card_fan (rep_spec p.2).1).le).trans (Nat.mul_le_mul_right _ ?_)
    have := hfib i (fun _ => True) (fun _ => True) k hk (fun γ _ _ => by simpa using g2 γ)
      (fun _ _ _ _ => trivial)
    simpa using this
  · intro i _ x hx x' hx' h
    obtain ⟨p, hp, hxp⟩ := mem_merged.1 hx
    obtain ⟨p', hp', hxp'⟩ := mem_merged.1 hx'
    obtain ⟨v, rfl⟩ := exists_of_mem_fan hxp
    obtain ⟨v', rfl⟩ := exists_of_mem_fan hxp'
    obtain ⟨u, hu⟩ := ray_eq_iff.1 h
    rw [units_smul_vec] at hu
    have hu0 : algebraMap K F (u : K) ≠ 0 := by simp
    have : p = p' := hkc p p' (hp.trans hp'.symm) (by
      rw [← hpc p _ hxp, ← hpc p' _ hxp', cl_orb, cl_orb, hu, slope_smul hu0])
    subst this
    have hv : v ≠ 0 := by
      rintro rfl
      obtain ⟨g, b, hg⟩ := orb_mem_fan.1 hxp
      exact (rep_spec p.2).1 (by rw [hg, smul_zero])
    exact lemma2_ray hv hu hxp hxp'
  · intro i _ x hx
    obtain ⟨p, hp, hxp⟩ := mem_merged.1 hx
    rw [← card_fan (C := C) (H := H) (rep_spec p.2).1]
    refine card_le_card fun x' hx' => mem_filter.2 ⟨mem_merged.2 ⟨p, hp, hx'⟩, ?_⟩
    rw [hpc p x hxp, hpc p x' hx']
  · intro x hx x' hx' hc hr
    rw [merged_count hpc hkc hc]
    obtain ⟨v, hv, rfl⟩ := mem_points.1 hx
    obtain ⟨v', hv', rfl⟩ := mem_points.1 hx'
    rw [cl_orb, cl_orb, slope_eq_iff_smul hv hv'] at hc
    obtain ⟨c, rfl⟩ := hc
    have hcK : ∀ a : K, c ≠ algebraMap K F a := by
      rintro a rfl
      have ha : a ≠ 0 := by rintro rfl; exact hv' (by simp)
      exact hr (ray_eq_iff.2 ⟨Units.mk0 a ha, by rw [units_smul_vec]; rfl⟩)
    rw [← lemma2_count (C := C) (H := H) hv hcK]
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact mem_filter.2 ⟨p.2, (mem_filter.1 hp).2⟩
    · intro p _ p' _ h; exact Subtype.ext h
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact ⟨⟨p, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩
  · intro i _ j _ hij
    rcases merged_inter hpc hkc hij (hconf i j hij) with h | ⟨p, p', hne, h⟩
    · rw [h]; simp
    · refine (card_le_card h).trans (lemma2_inter (rep_spec p.2).1 (rep_spec p'.2).1 ?_).1
      rw [(rep_spec p.2).2, (rep_spec p'.2).2]
      exact fun h => hne (Subtype.ext h)
  · intro i _ a
    refine lemma3 (C := C) (univ.filter fun p => key p = i) (fun p => rep p.1) (fun f => ?_) a
    rcases i with ⟨γ, z⟩ | u
    · by_cases hne : (univ.filter fun p => key p = Sum.inl (γ, z)).Nonempty
      · obtain ⟨p₀, hp₀⟩ := hne
        obtain ⟨a₀, b₀, c₀⟩ := key_inl _ _ _ (mem_filter.1 hp₀).2
        obtain ⟨α, hα, e₀⟩ := hdir _ a₀
        have hαF : algebraMap K F α ≠ 0 := by simpa using hα
        let f' : F →ₗ[K] K := f ∘ₗ D.emb (co (tt _ a₀)) ∘ₗ LinearMap.mulLeft K (algebraMap K F α)
        refine hfib _ _ (fun t => ∃ h : H, f' (algebraMap K F (τ γ t : K) * e t) = ((h : Kˣ) : K))
          2 (by norm_num) ?_ ?_
        · intro γ' z' h
          rw [Sum.inl.injEq, Prod.mk.injEq] at h
          rw [← h.1]; exact hτ γ f'
        · rintro p a hp ⟨h, hh⟩
          obtain ⟨_, b, c⟩ := key_inl _ _ _ hp
          obtain ⟨a', ha'⟩ := hcos _ _ (c.trans c₀.symm)
          rw [e₀, mul_div_cancel_right₀ _ (hy0 _), div_eq_iff (hy0 _)] at ha'
          have hco : co (tt _ a) = co (tt _ a₀) := g1 _ _ (b.trans b₀.symm)
          have hyt : algebraMap K F (τ γ (tt _ a) : K) * e (tt _ a) = y (tt _ a) := by
            simp only [y]; rw [b]
          refine ⟨(h * a')⁻¹, ?_⟩
          have h1 : f' (y (tt _ a)) = f (D.emb (co (tt _ a₀)) (algebraMap K F α * y (tt _ a))) := rfl
          have h2 : rep p.1 = ((a' : Kˣ) : K) •
              D.emb (co (tt _ a₀)) (algebraMap K F α * y (tt _ a)) := by
            conv_lhs => rw [hemb _ a, ha', hco]
            rw [← map_smul, Algebra.smul_def, mul_assoc]; rfl
          rw [hyt, h1]
          have h3 : h • rep p.1 = ((h : Kˣ) : K) • rep p.1 := rfl
          rw [h3, h2, map_smul, map_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc] at hh
          rw [Subgroup.coe_inv, Units.val_inv_eq_inv_val, Subgroup.coe_mul, Units.val_mul]
          exact eq_inv_of_mul_eq_one_right hh
      · rw [not_nonempty_iff_eq_empty.1 hne]; simp
    · refine (card_filter_le _ _).trans ((card_le_one.2 ?_).trans (by norm_num))
      intro p hp p' hp'
      exact Subtype.ext ((key_inr _ _ (mem_filter.1 hp).2).trans
        (key_inr _ _ (mem_filter.1 hp').2).symm)
  · -- the number of blocks
    let ks : Finset (Finset F) := univ.image fun a : K => cos (algebraMap K F a)
    let axes : Finset (Finset (F × F)) := (univ.image fun x : F => orb H (x, 0)) ∪
      (univ.image fun x : F => orb H (0, x))
    have hsub : univ.image key ⊆ (univ.image g ×ˢ ks).disjSum axes := by
      intro i hi
      obtain ⟨p, _, rfl⟩ := mem_image.1 hi
      by_cases h : ax (rep p.1)
      · rw [key_ax p h, inl_mem_disjSum]
        refine mem_product.2 ⟨mem_image_of_mem _ (mem_univ _), ?_⟩
        obtain ⟨α, _, e1⟩ := hdir _ h
        refine mem_image.2 ⟨α, mem_univ _, ?_⟩
        rw [e1, mul_div_cancel_right₀ _ (hy0 _)]
      · have : key p = Sum.inr p.1 := by simp only [key]; rw [dite_eq_right h]
        rw [this, inr_mem_disjSum]
        have h2 := (rep_spec p.2).2
        simp only [ax, not_and_or, not_not] at h
        rcases h with h | h
        · exact mem_union_right _ (mem_image.2 ⟨(rep p.1).2, mem_univ _, by
            rw [← h, h2]⟩)
        · exact mem_union_left _ (mem_image.2 ⟨(rep p.1).1, mem_univ _, by
            rw [← h, h2]⟩)
    have hks : ks.card ≤ Fintype.card K := card_image_le.trans_eq card_univ
    have hax : axes.card ≤ 2 * Fintype.card F := by
      refine (card_union_le _ _).trans ?_
      rw [two_mul]
      exact Nat.add_le_add (card_image_le.trans_eq card_univ) (card_image_le.trans_eq card_univ)
    have h1 : (univ.image key).card ≤ (univ.image g).card * Fintype.card K + 2 * Fintype.card F := by
      refine (card_le_card hsub).trans ?_
      rw [card_disjSum, card_product]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hks) hax
    calc _ ≤ M ^ 2 * k * ((univ.image g).card * Fintype.card K + 2 * Fintype.card F) :=
          Nat.mul_le_mul_left _ h1
      _ = Fintype.card K * (M ^ 2 * k * (univ.image g).card) + M ^ 2 * k * (2 * Fintype.card F) := by
          ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ g4) _

end CameronBiplaneExtremal
