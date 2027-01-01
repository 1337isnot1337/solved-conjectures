import Conjectures.UniquenessThresholdSpanningTrees.OneEnd
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Two infinite connected sets in `A`

This file contains the deterministic part of the uniqueness statement in Lemma 1. The group `A` is
finitely presented and has one end. So two disjoint infinite sets that are connected in the Cayley
graph for the ball of radius `R` force an infinite component of the set of bad vertices, if each
step between the first set and its complement has a bad endpoint (`false_of_two`).
-/

open Set
open MinimalSpanningForests (ltr)

namespace UniquenessThresholdSpanningTrees

noncomputable section

open scoped Classical

variable {R : ℕ}

lemma letter_induction {P : A → Prop} (x₀ : A) (h0 : P x₀)
    (h : ∀ x z t u, P x → P (x * lt z t u)) (x : A) : P x := by
  have h1 : ∀ z c x, P x → P (x * az z c) := fun z c ↦ by
    induction c using c_induction with
    | h1 => intro x hx; rwa [map_one, mul_one]
    | h2 g t u ih => intro x hx; rw [map_mul, ← mul_assoc, az_ltr]; exact h _ _ _ _ (ih x hx)
  have h2 : P (x₀ * (x₀⁻¹ * x)) := by
    generalize x₀⁻¹ * x = y
    induction y using a_induction with
    | h1 => rwa [mul_one]
    | h2 y c ih => rw [← mul_assoc]; exact h1 true c _ ih
    | h3 y c ih => rw [← mul_assoc]; exact h1 false c _ ih
  rwa [mul_inv_cancel_left] at h2

lemma lt_Ball (hR : 2 ≤ R) (z t : Bool) (u : Z3) : lt z t u ∈ Ball R :=
  B1_sub (by omega) (lt_mem z t u)

lemma lt_mul_Ball (hR : 2 ≤ R) (z t z' t' : Bool) (u u' : Z3) : lt z t u * lt z' t' u' ∈ Ball R :=
  Ball_mono hR (Ball_mul (B1_sub le_rfl (lt_mem _ _ _)) (B1_sub le_rfl (lt_mem _ _ _)))

/-- A cochain that vanishes on the boundaries of the triangles is a coboundary, because `A` has a
presentation with relations of length at most four. -/
lemma exists_potential (hR : 2 ≤ R) (f : A → A → ZMod 2)
    (hf : ∀ x s t, s ∈ Ball R → t ∈ Ball R → s * t ∈ Ball R → f x (s * t) = f x s + f (x * s) t) :
    ∃ ψ : A → ZMod 2, ∀ x, ∀ s ∈ Ball R, ψ (x * s) = ψ x + f x s := by
  have h0 : ∀ x, f x 1 = 0 := fun x ↦ by
    have := hf x 1 1 (one_mem_Ball R) (one_mem_Ball R) (by rw [one_mul]; exact one_mem_Ball R)
    rw [one_mul, mul_one] at this
    exact (add_eq_left.1 this.symm)
  let pl : ∀ z t : Bool, Z3 →* Equiv.Perm (A × ZMod 2) := fun z t ↦ MonoidHom.mk'
    (fun u ↦ ⟨fun q ↦ (q.1 * (lt z t u)⁻¹, q.2 + f q.1 (lt z t u)⁻¹),
      fun q ↦ (q.1 * lt z t u, q.2 + f (q.1 * lt z t u) (lt z t u)⁻¹),
      fun q ↦ Prod.ext (inv_mul_cancel_right _ _) (by
        dsimp only
        rw [inv_mul_cancel_right, add_assoc, CharTwo.add_self_eq_zero, add_zero]),
      fun q ↦ Prod.ext (mul_inv_cancel_right _ _) (by
        dsimp only
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero])⟩) fun u v ↦ by
      have e : (lt z t (u * v))⁻¹ = (lt z t v)⁻¹ * (lt z t u)⁻¹ := by
        rw [← mul_inv_rev, ← az_ltr, ← az_ltr, ← az_ltr, map_mul, map_mul]
      refine Equiv.ext fun q ↦ Prod.ext ?_ ?_
      · change q.1 * _ = q.1 * _ * _
        rw [e, mul_assoc]
      · change q.2 + f q.1 _ = q.2 + f q.1 _ + f (q.1 * _) _
        rw [e, hf, add_assoc]
        · rw [lt_inv]; exact lt_Ball hR _ _ _
        · rw [lt_inv]; exact lt_Ball hR _ _ _
        · rw [← e, lt_inv]; exact lt_Ball hR _ _ _
  have hpl : ∀ z t u q, pl z t u q = (q.1 * (lt z t u)⁻¹, q.2 + f q.1 (lt z t u)⁻¹) :=
    fun _ _ _ _ ↦ rfl
  let F : ∀ z : Bool, C →* Equiv.Perm (A × ZMod 2) := fun z ↦ Monoid.CoprodI.lift (pl z)
  have hF : ∀ z t u, F z (ltr t u) = pl z t u := fun z t u ↦ Monoid.CoprodI.lift_of _ _
  have hc : ∀ z q, F z cc q = (q.1 * cA⁻¹, q.2 + f q.1 cA⁻¹) := by
    intro z q
    have e : cA⁻¹ = (lt z false gn)⁻¹ * (lt z true gn)⁻¹ := by
      rw [← mul_inv_rev]; cases z; exacts [congrArg _ cA_eq', congrArg _ cA_eq]
    have h1 : cA⁻¹ ∈ Ball R := by rw [e, lt_inv, lt_inv]; exact lt_mul_Ball hR _ _ _ _ _ _
    rw [cc, map_mul, hF, hF, Equiv.Perm.mul_apply, hpl, hpl]
    refine Prod.ext ?_ ?_
    · dsimp only; rw [e, mul_assoc]
    · dsimp only
      rw [e, hf _ _ _ _ _ (e ▸ h1), add_assoc]
      · rw [lt_inv]; exact lt_Ball hR _ _ _
      · rw [lt_inv]; exact lt_Ball hR _ _ _
  let Φ : A →* Equiv.Perm (A × ZMod 2) := aLift (F true) (F false)
    (Equiv.ext fun q ↦ (hc true q).trans (hc false q).symm)
  have hΦ : ∀ z t u q, Φ (lt z t u) q = (q.1 * (lt z t u)⁻¹, q.2 + f q.1 (lt z t u)⁻¹) := by
    intro z t u q
    have : Φ (lt z t u) = F z (ltr t u) := by
      cases z
      · exact aLift_aZ _ _ _ _
      · exact aLift_aC _ _ _ _
    rw [this, hF, hpl]
  have h1 : ∀ x, (Φ x⁻¹ (1, 0)).1 = x := by
    refine letter_induction 1 (by rw [inv_one, map_one]; rfl) fun x z t u ih ↦ ?_
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, lt_inv, hΦ, ih, ← lt_inv, inv_inv]
  have h2 : ∀ x z t u, (Φ (x * lt z t u)⁻¹ (1, 0)).2 = (Φ x⁻¹ (1, 0)).2 + f x (lt z t u) := by
    intro x z t u
    rw [mul_inv_rev, map_mul, Equiv.Perm.mul_apply, lt_inv, hΦ, h1, ← lt_inv, inv_inv]
  refine ⟨fun x ↦ (Φ x⁻¹ (1, 0)).2, fun x s hs ↦ ?_⟩
  have key : ∀ n ≤ R, ∀ s ∈ Ball n, (Φ (x * s)⁻¹ (1, 0)).2 = (Φ x⁻¹ (1, 0)).2 + f x s := by
    intro n
    induction n with
    | zero =>
      intro _ s hs
      rw [Finset.mem_singleton.1 hs, mul_one, h0, add_zero]
    | succ n ih =>
      intro hn s hs
      obtain ⟨b, hb, s, hs', rfl⟩ := mem_Ball_succ.1 hs
      obtain ⟨z, t, u, rfl⟩ := mem_B1.1 hs'
      rw [← mul_assoc, h2, ih (by omega) b hb, hf x _ _ (Ball_mono (by omega) hb) (lt_Ball hR _ _ _)
        (Ball_mono hn hs), add_assoc]
  exact key R le_rfl s hs

/-- Two different bad elements are adjacent if they differ by an element of the ball. -/
def bg (R : ℕ) (Bad : A → Prop) : SimpleGraph A where
  Adj k l := k ≠ l ∧ Bad k ∧ Bad l ∧ k⁻¹ * l ∈ Ball R
  symm := ⟨fun k l ⟨h1, h2, h3, h4⟩ ↦ ⟨h1.symm, h3, h2, by
    have := Ball_inv h4; rwa [mul_inv_rev, inv_inv] at this⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma bg_comp {Bad : A → Prop} {k l : A} (hk : Bad k) (hl : Bad l) (h : k⁻¹ * l ∈ Ball R) :
    (bg R Bad).connectedComponentMk k = (bg R Bad).connectedComponentMk l := by
  by_cases e : k = l
  · rw [e]
  · exact SimpleGraph.ConnectedComponent.eq.2 (SimpleGraph.Adj.reachable ⟨e, hk, hl, h⟩)

/-- **The deterministic part of the uniqueness in Lemma 1.** -/
theorem false_of_two (hR : 2 ≤ R) {Bad : A → Prop} {X Y : Set A} (hXi : X.Infinite)
    (hYi : Y.Infinite) (hXY : Disjoint X Y)
    (hX : ∀ ψ : A → ZMod 2, (∀ k, ∀ s ∈ Ball R, k ∈ X → k * s ∈ X → ψ (k * s) = ψ k) →
      ∀ k ∈ X, ∀ l ∈ X, ψ k = ψ l)
    (hY : ∀ ψ : A → ZMod 2, (∀ k, ∀ s ∈ Ball R, k ∈ Y → k * s ∈ Y → ψ (k * s) = ψ k) →
      ∀ k ∈ Y, ∀ l ∈ Y, ψ k = ψ l)
    (h1 : ∀ k, ∀ s ∈ Ball R, ¬ (k ∈ X ↔ k * s ∈ X) → Bad k ∨ Bad (k * s))
    (hfin : ∀ k, Bad k → {l | (bg R Bad).Reachable k l}.Finite) : False := by
  let κ : A → (bg R Bad).ConnectedComponent := (bg R Bad).connectedComponentMk
  have hfin' : ∀ K, {l | Bad l ∧ κ l = K}.Finite := by
    intro K
    induction K using SimpleGraph.ConnectedComponent.ind with | h k => ?_
    by_cases hk : Bad k
    · exact (hfin k hk).subset fun l hl ↦ (SimpleGraph.ConnectedComponent.eq.1 hl.2).symm
    · refine finite_empty.subset fun l hl ↦ ?_
      obtain ⟨q⟩ := (SimpleGraph.ConnectedComponent.eq.1 hl.2).symm
      cases q with
      | nil => exact hk hl.1
      | cons h _ => exact hk h.2.1
  let χ : A → ZMod 2 := X.indicator 1
  let bd : A → A → ZMod 2 := fun k s ↦ χ (k * s) + χ k
  have hbd : ∀ k s, s ∈ Ball R → bd k s ≠ 0 → Bad k ∨ Bad (k * s) := fun k s hs h ↦ by
    refine h1 k s hs fun h' ↦ h ?_
    have e : χ (k * s) = χ k := indicator_const_eq_indicator_const (c := (1 : ZMod 2)) h'.symm
    change χ (k * s) + χ k = 0
    rw [e, CharTwo.add_self_eq_zero]
  -- the part of the boundary of `X` that belongs to a component of the bad elements
  let f : (bg R Bad).ConnectedComponent → A → A → ZMod 2 := fun K k s ↦
    if (Bad k ∧ κ k = K) ∨ (Bad (k * s) ∧ κ (k * s) = K) then bd k s else 0
  have hf1 : ∀ v, Bad v → ∀ k s, s ∈ Ball R → v⁻¹ * k ∈ Ball R → v⁻¹ * (k * s) ∈ Ball R → ∀ K,
      f K k s = if K = κ v then bd k s else 0 := by
    intro v hv k s hs h2 h3 K
    by_cases h0 : bd k s = 0
    · simp only [f, h0, ite_self]
    · refine ite_congr (propext ⟨?_, ?_⟩) (fun _ ↦ rfl) fun _ ↦ rfl
      · rintro (⟨h4, h5⟩ | ⟨h4, h5⟩)
        · rw [← h5]; exact (bg_comp hv h4 h2).symm
        · rw [← h5]; exact (bg_comp hv h4 h3).symm
      · rintro rfl
        rcases hbd k s hs h0 with h4 | h4
        · exact Or.inl ⟨h4, (bg_comp hv h4 h2).symm⟩
        · exact Or.inr ⟨h4, (bg_comp hv h4 h3).symm⟩
  have hinv : ∀ {k s : A}, s ∈ Ball R → (k * s)⁻¹ * k ∈ Ball R := fun {k s} hs ↦ by
    rw [mul_inv_rev, inv_mul_cancel_right]; exact Ball_inv hs
  have hf : ∀ K x s t, s ∈ Ball R → t ∈ Ball R → s * t ∈ Ball R →
      f K x (s * t) = f K x s + f K (x * s) t := by
    intro K x s t hs ht hst
    have hsum : bd x (s * t) = bd x s + bd (x * s) t := by
      change χ (x * (s * t)) + χ x = χ (x * s) + χ x + (χ (x * s * t) + χ (x * s))
      rw [mul_assoc]
      generalize χ x = a; generalize χ (x * s) = b; generalize χ _ = c
      revert a b c; decide
    have h11 : ∀ v : A, v⁻¹ * v ∈ Ball R := fun v ↦ by
      rw [inv_mul_cancel]; exact one_mem_Ball R
    have h3 : (∃ v, Bad v ∧ v⁻¹ * x ∈ Ball R ∧ v⁻¹ * (x * s) ∈ Ball R ∧ v⁻¹ * (x * s * t) ∈ Ball R) ∨
        ¬ Bad x ∧ ¬ Bad (x * s) ∧ ¬ Bad (x * s * t) := by
      by_cases b1 : Bad x
      · exact Or.inl ⟨x, b1, h11 x, by rwa [inv_mul_cancel_left],
          by rwa [mul_assoc, inv_mul_cancel_left]⟩
      by_cases b2 : Bad (x * s)
      · exact Or.inl ⟨x * s, b2, hinv hs, h11 _, by rwa [inv_mul_cancel_left]⟩
      by_cases b3 : Bad (x * s * t)
      · refine Or.inl ⟨x * s * t, b3, ?_, hinv ht, h11 _⟩
        rw [mul_assoc]; exact hinv hst
      · exact Or.inr ⟨b1, b2, b3⟩
    rcases h3 with ⟨v, hv, a1, a2, a3⟩ | ⟨b1, b2, b3⟩
    · rw [hf1 v hv x s hs a1 a2, hf1 v hv (x * s) t ht a2 a3, hf1 v hv x (s * t) hst a1
        (by rwa [← mul_assoc x]), hsum]
      split_ifs
      · rfl
      · rw [add_zero]
    · have z : ∀ k s, ¬ Bad k → ¬ Bad (k * s) → f K k s = 0 := fun k s h2 h3 ↦
        ite_eq_right (not_or.2 ⟨fun h ↦ h2 h.1, fun h ↦ h3 h.1⟩)
      rw [z _ _ b1 b2, z _ _ b2 b3, z _ _ b1 (by rwa [← mul_assoc]), add_zero]
  choose ψ hψ using fun K ↦ exists_potential hR (f K) (hf K)
  obtain ⟨x₀, hx₀⟩ := hXi.nonempty
  have hz : ∀ K k s, χ (k * s) = χ k → f K k s = 0 := fun K k s h ↦ by
    have : bd k s = 0 := by change χ (k * s) + χ k = 0; rw [h, CharTwo.add_self_eq_zero]
    simp only [f, this, ite_self]
  have hψX : ∀ K, ∀ k ∈ X, ψ K k = ψ K x₀ := fun K k hk ↦ by
    refine hX (ψ K) (fun k s hs hk hks ↦ ?_) k hk x₀ hx₀
    rw [hψ K k s hs, hz, add_zero]
    change X.indicator 1 (k * s) = X.indicator 1 k
    rw [indicator_of_mem hk, indicator_of_mem hks]; rfl
  have hψY : ∀ K, ∀ k ∈ Y, ∀ l ∈ Y, ψ K k = ψ K l := fun K ↦ by
    refine hY (ψ K) fun k s hs hk hks ↦ ?_
    rw [hψ K k s hs, hz, add_zero]
    change X.indicator 1 (k * s) = X.indicator 1 k
    rw [indicator_of_notMem (disjoint_right.1 hXY hk), indicator_of_notMem (disjoint_right.1 hXY hks)]
  -- the finite set that is separated from `X` by this part of the boundary
  have hT : ∀ K, {k | ψ K k ≠ ψ K x₀}.Finite := by
    intro K
    obtain ⟨c, hc⟩ := finite_or_cofinite (ψ := ψ K) fun z t ↦ by
      refine ((hfin' K).union ((hfin' K).preimage (mul_left_injective (lt z t gn)).injOn)).subset ?_
      intro k hk
      by_contra hr
      refine hk ?_
      rw [inc, hψ K k _ (lt_Ball hR _ _ _), show f K k (lt z t gn) = 0 from ite_eq_right hr, add_zero,
        CharTwo.add_self_eq_zero]
    by_cases he : c = ψ K x₀
    · rwa [he] at hc
    · exact (hXi (hc.subset fun k hk ↦ by
        change ψ K k ≠ c; rw [hψX K k hk]; exact Ne.symm he)).elim
  obtain ⟨y₀, hy₀⟩ := hYi.nonempty
  have hall : ∀ y, ∃ F : Finset (bg R Bad).ConnectedComponent, ∀ F', F ⊆ F' →
      χ y + χ x₀ = ∑ K ∈ F', (ψ K y + ψ K x₀) := by
    refine letter_induction x₀ ⟨∅, fun F' _ ↦ ?_⟩ fun k z t u ⟨F, hF⟩ ↦ ?_
    · rw [CharTwo.add_self_eq_zero, Finset.sum_eq_zero fun K _ ↦ CharTwo.add_self_eq_zero _]
    have hs := lt_Ball hR z t u
    set s := lt z t u
    have h0 : ∃ K₀, ∀ K, f K k s = if K = K₀ then bd k s else 0 := by
      by_cases hb : bd k s = 0
      · exact ⟨κ k, fun K ↦ by simp only [f, hb, ite_self]⟩
      · rcases hbd k s hs hb with h4 | h4
        · exact ⟨κ k, hf1 k h4 k s hs (by rw [inv_mul_cancel]; exact one_mem_Ball R)
            (by rwa [inv_mul_cancel_left])⟩
        · exact ⟨κ (k * s), hf1 _ h4 k s hs (hinv hs) (by rw [inv_mul_cancel]; exact one_mem_Ball R)⟩
    obtain ⟨K₀, hK₀⟩ := h0
    refine ⟨insert K₀ F, fun F' hF' ↦ ?_⟩
    have h5 := hF F' ((Finset.subset_insert _ _).trans hF')
    have h6 : ∑ K ∈ F', f K k s = bd k s := by
      rw [Finset.sum_congr rfl fun K _ ↦ hK₀ K, Finset.sum_ite_eq' F' K₀,
        ite_eq_left (hF' (Finset.mem_insert_self _ _))]
    have h7 : ∑ K ∈ F', (ψ K (k * s) + ψ K x₀) = ∑ K ∈ F', (ψ K k + ψ K x₀) + bd k s := by
      rw [← h6, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun K _ ↦ ?_
      rw [hψ K k s hs, add_right_comm]
    rw [h7, ← h5]
    change _ = _ + (χ (k * s) + χ k)
    generalize χ x₀ = a; generalize χ k = b; generalize χ _ = c
    revert a b c; decide
  obtain ⟨F, hF⟩ := hall y₀
  obtain ⟨K, hK⟩ : ∃ K, ψ K y₀ ≠ ψ K x₀ := by
    by_contra hcon
    push Not at hcon
    have h5 := hF F subset_rfl
    rw [Finset.sum_eq_zero fun K _ ↦ by rw [hcon K, CharTwo.add_self_eq_zero]] at h5
    change X.indicator 1 y₀ + X.indicator 1 x₀ = (0 : ZMod 2) at h5
    rw [indicator_of_notMem (disjoint_right.1 hXY hy₀), indicator_of_mem hx₀, zero_add] at h5
    exact one_ne_zero h5
  exact hYi ((hT K).subset fun y hy ↦ by
    change ψ K y ≠ _; rw [hψY K y hy y₀ hy₀]; exact hK)

end

end UniquenessThresholdSpanningTrees
