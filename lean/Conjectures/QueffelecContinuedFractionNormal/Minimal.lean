import Conjectures.QueffelecContinuedFractionNormal.Lower

/-!
# The two-sided limit set is a minimal subshift

For a continued fraction normal number with at most `3 n / 2 + C` blocks of each length `n`, every
block that occurs infinitely often has bounded gaps. The two-sided sequences all of whose blocks
occur arbitrarily far out form a minimal subshift without periodic points.
-/

namespace QueffelecContinuedFractionNormal

open Finset Filter Topology

/-- The two-sided sequences all of whose blocks occur arbitrarily far out in the digits of `x`. -/
def limitSet (b : ℕ) (x : ℝ) : Set (ℤ → ℕ) :=
  {y | ∀ (a : ℤ) (n N : ℕ), ∃ i, N ≤ i ∧ ∀ k < n, digit b x (i + k) = y (a + k)}

/-- The shift of two-sided sequences. -/
def shift (y : ℤ → ℕ) : ℤ → ℕ := fun a => y (a + 1)

variable {b : ℕ} {x : ℝ}

theorem limit_nonempty (hb : 0 < b) (x : ℝ) : (limitSet b x).Nonempty := by
  have hT : (Set.Iio b).Finite := Set.finite_Iio b
  have h1 : ∀ a : ℤ, ∃ c, ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
      digit b x ((i : ℤ) + a).toNat = c := by
    intro a
    have h2 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        ∃ c ∈ Set.Iio b, digit b x ((i : ℤ) + a).toNat = c :=
      Eventually.of_forall fun i => ⟨_, digit_lt hb x _, rfl⟩
    obtain ⟨c, _, hc⟩ := (Ultrafilter.eventually_exists_mem_iff hT).1 h2
    exact ⟨c, hc⟩
  choose y hy using h1
  refine ⟨y, fun a n N => ?_⟩
  have h3 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ k ∈ range n,
      digit b x ((i : ℤ) + (a + k)).toNat = y (a + k) :=
    (eventually_all_finset _).2 fun k _ => hy (a + k)
  have h4 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), N + a.natAbs ≤ i :=
    Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
  obtain ⟨i, h5, h6⟩ := (h3.and h4).exists
  refine ⟨((i : ℤ) + a).toNat, by omega, fun k hk => ?_⟩
  rw [← h5 k (mem_range.2 hk)]
  congr 1; omega

theorem limit_closed (b : ℕ) (x : ℝ) : IsClosed (limitSet b x) := by
  have : limitSet b x = ⋂ (a : ℤ) (n : ℕ) (N : ℕ), (fun (y : ℤ → ℕ) (k : Fin n) => y (a + k)) ⁻¹'
      {u | ∃ i, N ≤ i ∧ ∀ k : Fin n, digit b x (i + k) = u k} := by
    ext y
    simp only [Set.mem_iInter, Set.mem_preimage]
    exact forall₃_congr fun a n N => exists_congr fun i => and_congr_right fun _ =>
      ⟨fun h k => h k k.isLt, fun h k hk => h ⟨k, hk⟩⟩
  rw [this]
  refine isClosed_iInter fun a => isClosed_iInter fun n => isClosed_iInter fun N =>
    (isClosed_discrete _).preimage ?_
  exact continuous_pi fun k => continuous_apply _

theorem limit_shift (b : ℕ) (x : ℝ) : shift '' limitSet b x = limitSet b x := by
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩ a n N
    obtain ⟨i, h1, h2⟩ := hy (a + 1) n N
    refine ⟨i, h1, fun k hk => ?_⟩
    rw [h2 k hk, shift]; congr 1; ring
  · intro hy
    refine ⟨fun a => y (a - 1), fun a n N => ?_, funext fun a => by simp [shift]⟩
    obtain ⟨i, h1, h2⟩ := hy (a - 1) n N
    refine ⟨i, h1, fun k hk => ?_⟩
    rw [h2 k hk]; congr 1; ring

/-- A point of the limit set that is periodic to the right gives high powers. -/
theorem highPowers_of_right {y : ℤ → ℕ} (hy : y ∈ limitSet b x) {P : ℕ} (hP : 0 < P) {N : ℤ}
    (h : ∀ a, N ≤ a → y (a + P) = y a) : HighPowers b x := by
  refine ⟨P, hP, fun j => y (N + j.val), fun R => ?_⟩
  obtain ⟨i, -, hi⟩ := hy N (R * P) 0
  refine ⟨i, fun k hk => ?_⟩
  rw [hi k hk]
  have key : ∀ q r : ℕ, y (N + (r + P * q : ℕ)) = y (N + r) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      rw [← ih, ← h (N + (r + P * q : ℕ)) (by omega)]
      congr 1; push_cast; ring
  have := key (k / P) (k % P)
  rwa [Nat.mod_add_div] at this

/-- A point of the limit set that is periodic to the left gives high powers. -/
theorem highPowers_of_left {y : ℤ → ℕ} (hy : y ∈ limitSet b x) {P : ℕ} (hP : 0 < P) {N : ℤ}
    (h : ∀ a, a + P ≤ N → y (a + P) = y a) : HighPowers b x := by
  refine ⟨P, hP, fun j => y (N - P + j.val), fun R => ?_⟩
  obtain ⟨i, -, hi⟩ := hy (N - (R * P : ℕ)) (R * P) 0
  refine ⟨i, fun k hk => ?_⟩
  rw [hi k hk]
  have key : ∀ q r : ℕ, r < P → y (N - P + r) = y (N - P + r - (P * q : ℕ)) := by
    intro q r hr
    induction q with
    | zero => simp
    | succ q ih =>
      have h1 : (0 : ℤ) ≤ (P * q : ℕ) := by positivity
      have h2 : ((P * (q + 1) : ℕ) : ℤ) = (P * q : ℕ) + P := by push_cast; ring
      rw [ih, ← h (N - P + r - (P * (q + 1) : ℕ)) (by omega)]
      congr 1; omega
  have h1 := Nat.div_add_mod k P
  have h2 := Nat.mod_lt k hP
  have h3 : k / P + 1 ≤ R := (Nat.div_lt_iff_lt_mul hP).2 hk
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le h3
  show _ = y (N - P + (k % P : ℕ))
  rw [key q (k % P) h2]
  congr 1
  have h4 : (((k / P + 1 + q) * P : ℕ) : ℤ) = (P * (k / P) : ℕ) + P + (P * q : ℕ) := by
    push_cast; ring
  omega

/-- Under the bound on the block count, every block that occurs infinitely often has bounded gaps
between its occurrences. -/
theorem bounded_gaps (hb : 2 ≤ b) (hx : NormalCF x) {C : ℝ}
    (hC : ∀ n : ℕ, (complexity b x n : ℝ) ≤ 3 / 2 * n + C) {L : ℕ} (u : Fin L → ℕ)
    (hinf : ∀ N, ∃ i, N ≤ i ∧ blk (digit b x) L i = u) :
    ∃ G, ∀ i, ∃ j, i ≤ j ∧ j < i + G ∧ blk (digit b x) L j = u := by
  classical
  by_contra hcon
  push Not at hcon
  have hnp : ¬ HighPowers b x := fun hp =>
    not_eventually_bound hb hx hp C (Eventually.of_forall hC)
  set g := digit b x with hg
  have hT : (Set.Iio b).Finite := Set.finite_Iio b
  have hgT : ∀ i, g i ∈ Set.Iio b := fun i => digit_lt (by omega) x i
  -- a limit of windows without `u`
  choose p hp using hcon
  have h1 : ∀ k, ∃ c, ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), g (p i + k) = c := by
    intro k
    have h2 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ),
        ∃ c ∈ Set.Iio b, g (p i + k) = c := Eventually.of_forall fun i => ⟨_, hgT _, rfl⟩
    obtain ⟨c, _, hc⟩ := (Ultrafilter.eventually_exists_mem_iff hT).1 h2
    exact ⟨c, hc⟩
  choose y hy using h1
  have hwin : ∀ n, ∃ i, (∀ k < n, g (i + k) = y k) ∧ ∀ k < n, blk g L (i + k) ≠ u := by
    intro n
    have h3 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), ∀ k ∈ range n,
        g (p i + k) = y k := (eventually_all_finset _).2 fun k _ => hy k
    have h4 : ∀ᶠ i : ℕ in ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ), n ≤ i :=
      Nat.hyperfilter_le_atTop (eventually_ge_atTop _)
    obtain ⟨i, h5, h6⟩ := (h3.and h4).exists
    exact ⟨p i, fun k hk => h5 k (mem_range.2 hk),
      fun k hk => hp i (p i + k) (by omega) (by omega)⟩
  have hyT : ∀ i, y i ∈ Set.Iio b := fun i => by
    obtain ⟨j, h2, -⟩ := hwin (i + 1)
    rw [← h2 i (by omega)]; exact hgT _
  have hMH : ∀ n, n + 1 ≤ bc y n := by
    intro n
    by_contra h
    obtain ⟨i, P, hP, h2⟩ := eventually_periodic_of_bc_le hT hyT (by omega : bc y n ≤ n)
    refine hnp ⟨P, hP, fun j => y (i + j.val), fun R => ?_⟩
    obtain ⟨j, h3, -⟩ := hwin (i + R * P)
    refine ⟨j + i, fun k hk => ?_⟩
    have key : ∀ q r : ℕ, y (i + (r + P * q)) = y (i + r) := by
      intro q r
      induction q with
      | zero => simp
      | succ q ih => rw [← ih, ← h2 (i + (r + P * q)) (by omega)]; congr 1; ring
    have h4 := key (k / P) (k % P)
    rw [Nat.mod_add_div] at h4
    rw [add_assoc]
    exact (h3 (i + k) (by omega)).trans h4
  -- an occurrence of `u` followed by a long gap
  have hlast : ∀ n, ∃ i, n ≤ i ∧ blk g L i = u ∧ ∀ j, i < j → j ≤ i + n → blk g L j ≠ u := by
    intro n
    by_contra h
    push Not at h
    obtain ⟨j0, h2, h3⟩ := hinf n
    set i := p (j0 + n + 1)
    have h4 := hp (j0 + n + 1)
    have h5 : j0 < i := by
      by_contra h6
      exact h4 j0 (by omega) (by omega) h3
    set m := Nat.findGreatest (fun j => blk g L j = u) i
    have h6 : blk g L m = u := Nat.findGreatest_spec (P := fun j => blk g L j = u) h5.le h3
    have h7 : j0 ≤ m := Nat.le_findGreatest h5.le h3
    have h8 : m ≤ i := Nat.findGreatest_le _
    obtain ⟨j, h9, h10, h11⟩ := h m (by omega) h6
    rcases le_or_gt j i with h12 | h12
    · exact Nat.findGreatest_is_greatest (P := fun j => blk g L j = u) h9 h12 h11
    · exact h4 j (by omega) (by omega) h11
  -- the count
  obtain ⟨C1, hC1⟩ := exists_nat_ge C
  set n := 2 * L + 2 * C1 + 1 with hn
  obtain ⟨i0, h2, h3, h4⟩ := hlast n
  obtain ⟨j0, h5, h6⟩ := hwin (n + n)
  set A : Set (Fin n → ℕ) := {v | ∃ t, t + L ≤ n ∧ ∀ j : Fin L, ∀ h : t + j.val < n,
    v ⟨t + j.val, h⟩ = u j}
  have hocc : ∀ {i t}, t + L ≤ n → ((∀ j : Fin L, ∀ h : t + j.val < n,
      blk g n i ⟨t + j.val, h⟩ = u j) ↔ blk g L (i + t) = u) := by
    intro i t ht
    constructor
    · intro h; funext j
      have := h j (by omega)
      simpa [blk, add_assoc] using this
    · intro h j hj
      have := congrFun h j
      simpa [blk, add_assoc] using this
  have hyA : ∀ v ∈ Set.range (blk y n), v ∉ A := by
    rintro _ ⟨a, rfl⟩ ⟨t, ht, hv⟩
    obtain ⟨j1, h7, h8⟩ := hwin (a + n + 1)
    have e : blk y n a = blk g n (j1 + a) := by
      funext k
      simp only [blk]
      rw [add_assoc, h7 _ (by omega)]
    rw [e] at hv
    have := (hocc ht).1 hv
    rw [add_assoc] at this
    exact h8 (a + t) (by omega) this
  set S : Finset (Fin n → ℕ) := (range (n - L + 1)).image fun t => blk g n (i0 - t)
  have hSA : ∀ v ∈ S, v ∈ A := by
    intro v hv
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hv
    have ht := mem_range.1 ht
    refine ⟨t, by omega, (hocc (by omega)).2 ?_⟩
    rwa [Nat.sub_add_cancel (by omega)]
  have hSc : #S = n - L + 1 := by
    rw [card_image_of_injOn, card_range]
    have key : ∀ t < n - L + 1, ∀ t' < n - L + 1, blk g n (i0 - t) = blk g n (i0 - t') →
        ¬ t < t' := by
      intro t ht t' ht' he hlt
      have h7 := (hocc (i := i0 - t') (t := t') (by omega)).2
        (by rwa [Nat.sub_add_cancel (by omega)])
      rw [← he] at h7
      have h8 := (hocc (by omega)).1 h7
      exact h4 _ (by omega) (by omega) h8
    intro t ht t' ht' he
    have ht := mem_range.1 (mem_coe.1 ht)
    have ht' := mem_range.1 (mem_coe.1 ht')
    have := key t ht t' ht' he
    have := key t' ht' t ht he.symm
    omega
  have hfin : (Set.range (blk g n)).Finite := finite_blocks hT hgT n
  have hsub : Set.range (blk y n) ∪ (S : Set (Fin n → ℕ)) ⊆ Set.range (blk g n) := by
    rintro v (⟨a, rfl⟩ | hv)
    · obtain ⟨j1, h7, -⟩ := hwin (a + n)
      refine ⟨j1 + a, funext fun k => ?_⟩
      simp only [blk]
      rw [add_assoc, h7 _ (by omega)]
    · obtain ⟨t, _, rfl⟩ := mem_image.1 (mem_coe.1 hv)
      exact ⟨_, rfl⟩
  have h7 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_union_eq (Set.disjoint_left.2 fun v h8 h9 => hyA v h8 (hSA v (mem_coe.1 h9)))
    (finite_blocks hT hyT n) S.finite_toSet, Set.ncard_coe_finset, hSc] at h7
  have h8 : bc y n = (Set.range (blk y n)).ncard := rfl
  have h9 := hMH n
  have h10 := hC n
  rw [complexity_eq] at h10
  have h11 : ((2 * bc g n : ℕ) : ℝ) ≤ ((3 * n + 2 * C1 : ℕ) : ℝ) := by
    push_cast; linarith
  have h12 : 2 * bc g n ≤ 3 * n + 2 * C1 := by exact_mod_cast h11
  have h13 : bc g n = (Set.range (blk g n)).ncard := rfl
  omega

/-- The corollary of `LOWER.md`. If `p(n) ≤ 3 n / 2 + C` for all `n`, then the limit set is a
nonempty closed shift-invariant set, no point of it is eventually periodic in either direction, it
has no proper nonempty closed subset that is mapped into itself by the shift, and every block that
occurs infinitely often has bounded gaps. -/
theorem limitSet_minimal (hb : 2 ≤ b) (hx : NormalCF x) {C : ℝ}
    (hC : ∀ n : ℕ, (complexity b x n : ℝ) ≤ 3 / 2 * n + C) :
    (limitSet b x).Nonempty ∧ IsClosed (limitSet b x) ∧ shift '' limitSet b x = limitSet b x ∧
      (∀ y ∈ limitSet b x, ∀ P : ℕ, 0 < P → ∀ N : ℤ,
        (¬ ∀ a, N ≤ a → y (a + P) = y a) ∧ ¬ ∀ a, a + P ≤ N → y (a + P) = y a) ∧
      (∀ M ⊆ limitSet b x, M.Nonempty → IsClosed M → (∀ y ∈ M, shift y ∈ M) → M = limitSet b x) ∧
      ∀ (L : ℕ) (u : Fin L → ℕ), (∀ N, ∃ i, N ≤ i ∧ ∀ k : Fin L, digit b x (i + k) = u k) →
        ∃ G, ∀ i, ∃ j, i ≤ j ∧ j < i + G ∧ ∀ k : Fin L, digit b x (j + k) = u k := by
  have hnp : ¬ HighPowers b x := fun hp =>
    not_eventually_bound hb hx hp C (Eventually.of_forall hC)
  have hbg : ∀ (L : ℕ) (u : Fin L → ℕ),
      (∀ N, ∃ i, N ≤ i ∧ ∀ k : Fin L, digit b x (i + k) = u k) →
        ∃ G, ∀ i, ∃ j, i ≤ j ∧ j < i + G ∧ ∀ k : Fin L, digit b x (j + k) = u k := by
    intro L u hu
    obtain ⟨G, hG⟩ := bounded_gaps hb hx hC u fun N => by
      obtain ⟨i, h1, h2⟩ := hu N; exact ⟨i, h1, funext h2⟩
    refine ⟨G, fun i => ?_⟩
    obtain ⟨j, h1, h2, h3⟩ := hG i
    exact ⟨j, h1, h2, fun k => congrFun h3 k⟩
  refine ⟨limit_nonempty (by omega) x, limit_closed b x, limit_shift b x, fun y hy P hP N =>
    ⟨fun h => hnp (highPowers_of_right hy hP h), fun h => hnp (highPowers_of_left hy hP h)⟩,
    fun M hM hMn hMc hMs => ?_, hbg⟩
  refine Set.Subset.antisymm hM fun y' hy' => ?_
  rw [← hMc.closure_eq, mem_closure_iff]
  intro O hO hyO
  obtain ⟨y, hy⟩ := hMn
  obtain ⟨I, w, hw1, hw2⟩ := isOpen_pi_iff.1 hO y' hyO
  obtain ⟨r, hr⟩ : ∃ r : ℕ, ∀ a ∈ I, a.natAbs ≤ r :=
    ⟨I.sup Int.natAbs, fun a ha => le_sup (f := Int.natAbs) ha⟩
  obtain ⟨G, hG⟩ := hbg (2 * r + 1) (fun k => y' (-r + k)) fun N => by
    obtain ⟨i, h1, h2⟩ := hy' (-r) (2 * r + 1) N
    exact ⟨i, h1, fun k => h2 k k.isLt⟩
  obtain ⟨i, -, hi⟩ := hM hy 0 (G + (2 * r + 1)) 0
  obtain ⟨j, h1, h2, h3⟩ := hG i
  have hsh : ∀ q : ℕ, (fun a => y (a + q)) ∈ M := by
    intro q
    induction q with
    | zero => simpa using hy
    | succ q ih =>
      have := hMs _ ih
      convert this using 1
      funext a
      simp only [shift]
      congr 1; push_cast; ring
  refine ⟨_, hw2 fun a ha => ?_, hsh (j - i + r)⟩
  have h4 := hr a ha
  have h5 := h3 ⟨(a + r).toNat, by omega⟩
  have h6 := hi (j - i + (a + r).toNat) (by omega)
  have e1 : i + (j - i + (a + r).toNat) = j + (a + r).toNat := by omega
  rw [e1] at h6
  simp only at h5
  have h7 : y (a + (j - i + r : ℕ)) = y' a := by
    have e2 : (0 : ℤ) + (j - i + (a + r).toNat : ℕ) = a + (j - i + r : ℕ) := by omega
    have e3 : (-r : ℤ) + ((a + r).toNat : ℕ) = a := by omega
    rw [e2] at h6
    rw [e3] at h5
    rw [← h6, h5]
  rw [h7]
  exact (hw1 a ha).2

end QueffelecContinuedFractionNormal
