import Conjectures.WiredMinimalSpanningForestEnds.Forest

/-!
# Two-sided infinite paths in the forest

Steps (a) to (d) of the proof of Theorem 2, for a fixed labelling. If the forest contains a
two-sided infinite simple path, then some graph `D_q[q']` with `q < q'` from a given cover of
`(p_c, 1]` has an infinite component, or `G[p_c]` has one.
-/

open Set

namespace WiredMinimalSpanningForestEnds

variable {V : Type*} {G : SimpleGraph V} {U : Labels G}

/-- The label of the edge between two adjacent vertices of the forest. -/
private noncomputable def lab {x y : V} (h : (wmsf G U).Adj x y) : ℝ := U ⟨s(x, y), h.1⟩

private lemma lab_congr {x y x' y' : V} (h : (wmsf G U).Adj x y) (h' : (wmsf G U).Adj x' y')
    (he : s(x, y) = s(x', y')) : lab h = lab h' := by
  unfold lab
  congr 2
  exact Subtype.ext he

private lemma lower_adj {x y a b : V} (h : (wmsf G U).Adj x y) (h' : (wmsf G U).Adj a b)
    (hne : s(a, b) ≠ s(x, y)) (hle : lab h' ≤ lab h) :
    (sub G (lower U ⟨s(x, y), h.1⟩)).Adj a b :=
  ⟨h'.1, fun e ↦ hne (congrArg Subtype.val e), hle⟩

private lemma edge_inj {γ : ℤ → V} (hγ : Function.Injective γ) {a b : ℤ}
    (h : s(γ a, γ (a + 1)) = s(γ b, γ (b + 1))) : a = b := by
  rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
  · exact hγ h
  · have := hγ h1
    have := hγ h2
    omega

/-- Step (a): no label on the path is the largest one. -/
private lemma exists_lab_gt {γ : ℤ → V} (hγ : IsLine (wmsf G U) γ) (n : ℤ) :
    ∃ m, lab (hγ.adj n) < lab (hγ.adj m) := by
  by_contra! H
  refine not_extendedPath (hγ.adj n) (.rays (fun k : ℕ ↦ γ (n - k)) (fun k : ℕ ↦ γ (n + 1 + k))
    ⟨fun a b h ↦ ?_, fun k ↦ ?_⟩ ⟨fun a b h ↦ ?_, fun k ↦ ?_⟩ (by simp) (by simp) ?_)
  · have := hγ.inj h
    omega
  · have h0 := hγ.adj (n - (k + 1 : ℕ))
    have h1 : n - ((k + 1 : ℕ) : ℤ) + 1 = n - k := by push_cast; ring
    have h2 := H (n - (k + 1 : ℕ))
    have h3 : s(γ (n - (k + 1 : ℕ)), γ (n - (k + 1 : ℕ) + 1)) ≠ s(γ n, γ (n + 1)) := fun h ↦ by
      have := edge_inj hγ.inj h
      omega
    have := lower_adj (hγ.adj n) h0 h3 h2
    rw [h1] at this
    exact this.symm
  · have := hγ.inj h
    omega
  · have h3 : s(γ (n + 1 + k), γ (n + 1 + k + 1)) ≠ s(γ n, γ (n + 1)) := fun h ↦ by
      have := edge_inj hγ.inj h
      omega
    have := lower_adj (hγ.adj n) (hγ.adj (n + 1 + k)) h3 (H _)
    have h1 : n + 1 + ((k + 1 : ℕ) : ℤ) = n + 1 + k + 1 := by push_cast; ring
    change (sub G _).Adj (γ (n + 1 + k)) (γ (n + 1 + ((k + 1 : ℕ) : ℤ)))
    rwa [h1]
  · rw [Set.disjoint_left]
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    have := hγ.inj h
    omega

/-- A two-sided path contains a one-sided path whose labels are smaller than some `M ≤ 1` and exceed
every `q < M` infinitely often. -/
private lemma exists_good_ray {γ : ℤ → V} (hγ : IsLine (wmsf G U) γ) :
    ∃ (r : ℕ → V) (hr : IsRay (wmsf G U) r) (M : ℝ), M ≤ 1 ∧ (∀ k, lab (hr.adj k) < M) ∧
      ∀ q < M, ∀ N, ∃ k ≥ N, q < lab (hr.adj k) := by
  let f : ℤ → ℝ := fun n ↦ lab (hγ.adj n)
  have hf1 : ∀ n, f n ≤ 1 := fun n ↦ (U _).2.2
  have hbdd : BddAbove (range f) := ⟨1, by rintro _ ⟨n, rfl⟩; exact hf1 n⟩
  have hlt : ∀ n, f n < sSup (range f) := fun n ↦ by
    obtain ⟨m, hm⟩ := exists_lab_gt hγ n
    exact hm.trans_le (le_csSup hbdd ⟨m, rfl⟩)
  have hM1 : sSup (range f) ≤ 1 := csSup_le (range_nonempty f) (by rintro _ ⟨n, rfl⟩; exact hf1 n)
  by_cases h1 : ∀ q < sSup (range f), ∀ N : ℕ, ∃ k ≥ N, q < f k
  · refine ⟨fun k ↦ γ k, ⟨fun a b h ↦ by simpa using hγ.inj h, fun k ↦ ?_⟩, _, hM1, fun k ↦ ?_,
      fun q hq N ↦ ?_⟩
    · simpa using hγ.adj k
    · refine (lab_congr _ (hγ.adj k) ?_).trans_lt (hlt k)
      simp
    · obtain ⟨k, hk, h⟩ := h1 q hq N
      refine ⟨k, hk, h.trans_eq (lab_congr _ _ ?_)⟩
      simp
  by_cases h2 : ∀ q < sSup (range f), ∀ N : ℕ, ∃ k ≥ N, q < f (-(k + 1 : ℕ))
  · have he : ∀ k : ℕ, s(γ (-(k : ℤ)), γ (-((k + 1 : ℕ) : ℤ))) =
        s(γ (-((k + 1 : ℕ) : ℤ)), γ (-((k + 1 : ℕ) : ℤ) + 1)) := fun k ↦ by
      rw [show -((k + 1 : ℕ) : ℤ) + 1 = -(k : ℤ) by push_cast; ring, Sym2.eq_swap]
    refine ⟨fun k ↦ γ (-(k : ℤ)), ⟨fun a b h ↦ by simpa using hγ.inj h, fun k ↦ ?_⟩, _, hM1,
      fun k ↦ ?_, fun q hq N ↦ ?_⟩
    · have := hγ.adj (-((k + 1 : ℕ) : ℤ))
      rw [← SimpleGraph.mem_edgeSet, ← he] at this
      exact this
    · exact (lab_congr _ (hγ.adj _) (he k)).trans_lt (hlt _)
    · obtain ⟨k, hk, h⟩ := h2 q hq N
      exact ⟨k, hk, h.trans_eq (lab_congr _ _ (he k).symm)⟩
  exfalso
  push Not at h1 h2
  obtain ⟨q₁, hq₁, N₁, h1⟩ := h1
  obtain ⟨q₂, hq₂, N₂, h2⟩ := h2
  obtain ⟨m, -, hm⟩ := (Finset.Icc (-((N₂ + 1 : ℕ) : ℤ)) N₁).exists_max_image f ⟨0, by simp⟩
  have : sSup (range f) ≤ max (max q₁ q₂) (f m) := by
    refine csSup_le (range_nonempty f) ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn1 : (N₁ : ℤ) ≤ n
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ n)
      exact (h1 k (by omega)).trans ((le_max_left _ _).trans (le_max_left _ _))
    by_cases hn2 : n ≤ -((N₂ + 1 : ℕ) : ℤ)
    · obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le (by omega : 0 ≤ -n - 1)
      have : n = -((k + 1 : ℕ) : ℤ) := by push_cast; omega
      rw [this]
      exact (h2 k (by omega)).trans ((le_max_right _ _).trans (le_max_left _ _))
    · exact (hm n (Finset.mem_Icc.2 ⟨by omega, by omega⟩)).trans (le_max_right _ _)
  exact this.not_gt (max_lt (max_lt hq₁ hq₂) (hlt m))

/-- Step (c): if the labels on a one-sided path of the forest exceed `q` infinitely often, then all
but finitely many of its vertices are in finite components of `G[q]`. -/
private lemma eventually_finite (hG : LocallyFinite G) {r : ℕ → V} (hr : IsRay (wmsf G U) r)
    {q : ℝ} (hq : ∀ N, ∃ k ≥ N, q < lab (hr.adj k)) :
    ∃ N, ∀ k ≥ N, (cluster U q (r k)).Finite := by
  by_contra! H
  obtain ⟨i, -, hi⟩ := H 0
  obtain ⟨k, hik, hk⟩ := hq i
  obtain ⟨j, hkj, hj⟩ := H (k + 1)
  obtain ⟨m, hm, hmax⟩ := (Finset.Ico i j).exists_max_image (fun n ↦ lab (hr.adj n))
    ⟨k, Finset.mem_Ico.2 ⟨hik, by omega⟩⟩
  rw [Finset.mem_Ico] at hm
  have hqm : q < lab (hr.adj m) := hk.trans_le (hmax k (Finset.mem_Ico.2 ⟨hik, by omega⟩))
  set K := sub G (lower U ⟨s(r m, r (m + 1)), (hr.adj m).1⟩) with hKdef
  have hqK : openGraph U q ≤ K := sub_mono fun f hf ↦ by
    have hlt : (U f : ℝ) < U ⟨s(r m, r (m + 1)), (hr.adj m).1⟩ :=
      lt_of_le_of_lt (mem_ofPred.1 hf) hqm
    rw [Subtype.coe_lt_coe] at hlt
    exact ⟨fun h ↦ hlt.ne (congrArg U h), hlt.le⟩
  have hedge : ∀ n, i ≤ n → n < j → n ≠ m → K.Adj (r n) (r (n + 1)) := fun n h1 h2 h3 ↦ by
    refine lower_adj (hr.adj m) (hr.adj n) (fun h ↦ h3 ?_) (hmax n (Finset.mem_Ico.2 ⟨h1, h2⟩))
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨h1, h2⟩
    · exact hr.inj h
    · have := hr.inj h1
      have := hr.inj h2
      omega
  have hwalk : ∀ a b, a ≤ b → (∀ n, a ≤ n → n < b → K.Adj (r n) (r (n + 1))) →
      K.Reachable (r a) (r b) := fun a b hab h ↦ by
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      exact (ih fun n h1 h2 ↦ h n h1 (by omega)).trans (h b hab (by omega)).reachable
  have hx : K.Reachable (r m) (r i) :=
    (hwalk i m hm.1 fun n h1 h2 ↦ hedge n h1 (by omega) (by omega)).symm
  have hy : K.Reachable (r (m + 1)) (r j) :=
    hwalk (m + 1) j (by omega) fun n h1 h2 ↦ hedge n (by omega) h2 (by omega)
  have hKfin : LocallyFinite K := fun v ↦ (hG v).subset fun _ h ↦ h.1
  obtain ⟨s, hs, hs0⟩ := exists_ray hKfin (x := r m)
    (hi.mono fun z hz ↦ hx.trans (SimpleGraph.Reachable.mono hqK hz))
  obtain ⟨t, ht, ht0⟩ := exists_ray hKfin (x := r (m + 1))
    (hj.mono fun z hz ↦ hy.trans (SimpleGraph.Reachable.mono hqK hz))
  have hreach : ∀ {u : ℕ → V}, IsRay K u → ∀ n, K.Reachable (u 0) (u n) := fun hu n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => exact ih.trans (hu.adj n).reachable
  refine not_extendedPath (hr.adj m) (.rays s t hs ht hs0 ht0 (Set.disjoint_left.2 ?_))
  rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
  refine not_reachable (hr.adj m) ?_
  have h1 := (hreach hs a).trans (hb ▸ (hreach ht b).symm)
  rwa [hs0, ht0] at h1

/-- Steps (b) and (d): suppose that `G[p₀]` has no infinite component, that the intervals `(q, q']`
for the pairs `(q, q') ∈ P` cover `(p₀, 1]`, and that `D_q[q']` has no infinite component for these
pairs. Then the forest contains no two-sided infinite simple path. -/
theorem not_isLine (hG : LocallyFinite G) {p₀ : ℝ} (hA : ∀ x, (cluster U p₀ x).Finite)
    {P : Set (ℝ × ℝ)} (hP : ∀ M, p₀ < M → M ≤ 1 → ∃ z ∈ P, z.1 < M ∧ M ≤ z.2)
    (hD : ∀ z ∈ P, ∀ x, {y | (joinedGraph U z.1 z.2).Reachable x y}.Finite) (γ : ℤ → V) :
    ¬ IsLine (wmsf G U) γ := by
  intro hγ
  obtain ⟨r, hr, M, hM1, hlt, hfreq⟩ := exists_good_ray hγ
  have tail : ∀ {H : SimpleGraph V} (N : ℕ), (∀ k ≥ N, H.Adj (r k) (r (k + 1))) →
      {y | H.Reachable (r N) y}.Infinite := fun {H} N h ↦ by
    have : ∀ k, H.Reachable (r N) (r (N + k)) := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => exact ih.trans (h _ (by omega)).reachable
    refine (infinite_range_of_injective (f := fun k ↦ r (N + k)) fun a b h ↦ ?_).mono
      (range_subset_iff.2 this)
    have := hr.inj h
    omega
  have hM : p₀ < M := by
    by_contra h
    exact tail (H := openGraph U p₀) 0 (fun k _ ↦ ⟨(hr.adj k).1, (hlt k).le.trans (not_lt.1 h)⟩)
      (hA (r 0))
  obtain ⟨z, hz, h1, h2⟩ := hP M hM hM1
  obtain ⟨N, hN⟩ := eventually_finite hG hr (hfreq z.1 h1)
  exact tail (H := joinedGraph U z.1 z.2) N (fun k hk ↦ ⟨⟨(hr.adj k).1, (hlt k).le.trans h2⟩,
    hN k hk, hN (k + 1) (by omega)⟩) (hD z hz (r N))

end WiredMinimalSpanningForestEnds
