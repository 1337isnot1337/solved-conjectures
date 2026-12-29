import Conjectures.HegartyEssentialSubsets.LowerOrder

/-!
# The lower estimate at every exact order

`proof.md`, section "Lower bound at every exact order": if `q_1, …, q_s` are distinct
primes greater than `k` with `∑ D_k(q_i) ≤ h - 1`, there is an integer basis of exact order
`h` with `s` distinct essential sets of size exactly `k` (`lower_construction`).  The
leftover budget `t = h - 1 - ∑ D_k(q_i)` is absorbed by an extra prime `q > t^2 + 1`
with the residues `1, …, r`, `r = ⌈(q - 1)/t⌉`, whose directed diameter is exactly `t`
(`interval_covers`, `interval_far`, `exists_interval_radix`).
-/

namespace HegartyEssentialSubsets

open Multiset

/-- `D_k(q)` is attained, by a set that also has a residue at distance `D_k(q)`. -/
theorem exists_optimal_set {k q : ℕ} (hk : 1 ≤ k) (hkq : k < q) :
    ∃ S : Finset (ZMod q), S.card = k ∧ (0 : ZMod q) ∉ S ∧ CoversWithin S (minDiam k q) ∧
      ∃ x : ZMod q, ∀ m : Multiset (ZMod q), (∀ a ∈ m, a ∈ S) → m.sum = x →
        minDiam k q ≤ card m := by
  classical
  have : NeZero q := ⟨by omega⟩
  have h10 : (1 : ZMod q) ≠ 0 := by
    intro h
    have := (ZMod.natCast_eq_zero_iff 1 q).1 (by simpa using h)
    have := Nat.le_of_dvd one_pos this
    omega
  have hsub : ({1} : Finset (ZMod q)) ⊆ Finset.univ.erase 0 := by
    intro a ha
    rw [Finset.mem_singleton.1 ha]
    exact Finset.mem_erase.2 ⟨h10, Finset.mem_univ _⟩
  have hcard : k ≤ (Finset.univ.erase (0 : ZMod q)).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  obtain ⟨S₀, hS₀1, hS₀, hS₀k⟩ := Finset.exists_subsuperset_card_eq hsub (by simpa using hk)
    hcard
  have hne : Set.Nonempty
      {t | ∃ S : Finset (ZMod q), S.card = k ∧ (0 : ZMod q) ∉ S ∧ CoversWithin S t} := by
    refine ⟨q, S₀, hS₀k, fun h => (Finset.mem_erase.1 (hS₀ h)).1 rfl, fun x => ?_⟩
    refine ⟨replicate x.val 1, by simpa using (ZMod.val_lt x).le, fun a ha => ?_, by simp⟩
    rw [Multiset.eq_of_mem_replicate ha]
    exact hS₀1 (Finset.mem_singleton_self 1)
  obtain ⟨S, hSk, hS0, hScov⟩ := Nat.sInf_mem hne
  obtain ⟨x, hx⟩ := exists_far hkq S hSk.le hS0
  exact ⟨S, hSk, hS0, hScov, x, hx⟩

/-- Every `v ≤ t r` is a sum of at most `t` integers from `[1, r]`. -/
theorem exists_interval_sum (r : ℕ) (hr : 1 ≤ r) :
    ∀ t v : ℕ, v ≤ t * r → ∃ m : Multiset ℕ, card m ≤ t ∧ (∀ a ∈ m, 1 ≤ a ∧ a ≤ r) ∧
      m.sum = v := by
  intro t
  induction t with
  | zero =>
    intro v hv
    refine ⟨0, by simp, by simp, ?_⟩
    simp at hv; simp [hv]
  | succ t ih =>
    intro v hv
    by_cases hvr : v ≤ r
    · rcases Nat.eq_zero_or_pos v with rfl | hv0
      · exact ⟨0, by simp, by simp, by simp⟩
      · exact ⟨{v}, by simp, by simp; omega, by simp⟩
    · obtain ⟨m, hm, hmr, hms⟩ := ih (v - r) (by rw [Nat.succ_mul] at hv; omega)
      refine ⟨r ::ₘ m, by simp; omega, fun a ha => ?_, by simp [hms]; omega⟩
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · exact ⟨hr, le_rfl⟩
      · exact hmr a ha

/-- The residues `1, …, r` modulo `q`. -/
def intervalSet (q r : ℕ) : Finset (ZMod q) := (Finset.Icc 1 r).image (Nat.cast)

theorem intervalSet_zero_notMem {q r : ℕ} (hrq : r < q) : (0 : ZMod q) ∉ intervalSet q r := by
  intro h
  obtain ⟨a, ha, ha0⟩ := Finset.mem_image.1 h
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 ha
  have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff a q).1 ha0)
  omega

theorem intervalSet_card {q r : ℕ} (hrq : r < q) : (intervalSet q r).card = r := by
  rw [intervalSet, Finset.card_image_of_injOn, Nat.card_Icc]
  · omega
  · intro a ha b hb hab
    have ha' := (Finset.mem_Icc.1 ha).2
    have hb' := (Finset.mem_Icc.1 hb).2
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (by omega), ZMod.val_cast_of_lt (by omega)] at this

theorem interval_covers {q r t : ℕ} (hq : 1 ≤ q) (hr : 1 ≤ r) (hqt : q - 1 ≤ t * r) :
    CoversWithin (intervalSet q r) t := by
  have : NeZero q := ⟨by omega⟩
  intro x
  have hxv : x.val ≤ t * r := by have := ZMod.val_lt x; omega
  obtain ⟨m, hm, hmr, hms⟩ := exists_interval_sum r hr t x.val hxv
  refine ⟨m.map (Nat.cast), by simpa using hm, fun a ha => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 ha
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.2 (hmr b hb))
  · rw [← Nat.cast_multiset_sum, hms, ZMod.natCast_zmod_val]

theorem interval_far {q r t : ℕ} (hrq : r < q) (hqt : (t - 1) * r < q - 1) :
    ∀ m : Multiset (ZMod q), (∀ a ∈ m, a ∈ intervalSet q r) →
      m.sum = ((q - 1 : ℕ) : ZMod q) → t ≤ card m := by
  have : NeZero q := ⟨by omega⟩
  intro m hm hsum
  by_contra hlt
  push Not at hlt
  set m' := m.map ZMod.val
  have hval : ∀ a ∈ m, a.val ≤ r := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 (hm a ha)
    rw [ZMod.val_cast_of_lt (by have := (Finset.mem_Icc.1 hb).2; omega)]
    exact (Finset.mem_Icc.1 hb).2
  have hcast : ((m'.sum : ℕ) : ZMod q) = m.sum := by
    rw [Nat.cast_multiset_sum, Multiset.map_map]
    have : ((Nat.cast : ℕ → ZMod q) ∘ ZMod.val) = id := by
      funext a; exact ZMod.natCast_zmod_val a
    rw [this, Multiset.map_id]
  have hbound : m'.sum ≤ card m * r := by
    have := Multiset.sum_le_card_nsmul m' r (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hb
      exact hval a ha)
    simpa [m'] using this
  have hle : card m * r ≤ (t - 1) * r := Nat.mul_le_mul_right _ (by omega)
  rw [hsum] at hcast
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ _).1 hcast
  rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
  omega

/-- The radix `r = ⌈(q - 1)/t⌉` for a prime `q` with `q - 1 > t^2`. -/
theorem exists_interval_radix {q t : ℕ} (ht : 1 ≤ t) (hq : t * t < q - 1) :
    ∃ r, 1 ≤ r ∧ r < q ∧ q - 1 ≤ t * r ∧ (t - 1) * r < q - 1 := by
  refine ⟨(q - 1 + t - 1) / t, ?_⟩
  set r := (q - 1 + t - 1) / t
  have h1 : t * r ≤ q - 1 + t - 1 := Nat.mul_div_le _ _
  have h2 : q - 1 + t - 1 < t * r + t := by
    have := Nat.lt_div_mul_add (a := q - 1 + t - 1) (b := t) (by omega)
    rw [mul_comm] at this
    simpa [r] using this
  have h3 : q - 1 ≤ t * r := by omega
  have h4 : t < r := by
    by_contra hle
    push Not at hle
    have := Nat.mul_le_mul_left t hle
    omega
  have h6 : (t - 1) * r + r = t * r := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
  refine ⟨by omega, ?_, h3, ?_⟩
  · by_contra hrq
    push Not at hrq
    have e0 := Nat.mul_le_mul_left t hrq
    have e1 : (t - 1) * q + q = t * q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel ht]
    have e2 : t - 1 ≤ (t - 1) * q := Nat.le_mul_of_pos_right _ (by omega)
    generalize t * r = R at *
    generalize (t - 1) * q = R' at *
    generalize t * q = R'' at *
    omega
  · generalize t * r = R at *
    generalize (t - 1) * r = R' at *
    omega

end HegartyEssentialSubsets

namespace HegartyEssentialSubsets

open Multiset

theorem family_of_construction {s k h : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    {Q : J → ℕ} (hQ : ∀ j, (Q j).Prime) (hinj : Function.Injective Q)
    {T : (j : J) → Finset (ZMod (Q j))} (hT0 : ∀ j, (0 : ZMod (Q j)) ∉ T j)
    (hTne : ∀ j, (T j).Nonempty) {e : J → ℕ} (hh : 1 ≤ h)
    (hcov : ∀ j, CoversWithin (T j) (e j))
    (hfar : ∀ j, ∃ x : ZMod (Q j), ∀ m : Multiset (ZMod (Q j)), (∀ a ∈ m, a ∈ T j) →
      m.sum = x → e j ≤ card m)
    (hsum : ∑ j, e j = h - 1) (ι : Fin s → J) (hι : Function.Injective ι)
    (hTk : ∀ i, (T (ι i)).card = k) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      ∃ F : Finset (Finset ℕ), F.card = s ∧ ∀ Y ∈ F, IsEssential A Y ∧ Y.card = k := by
  classical
  obtain ⟨hpos, hord, hess, hdisj⟩ := construction hQ hinj hT0 hh hTne hcov hfar hsum
  refine ⟨basisSet hQ hinj T, hpos, hord, Finset.univ.image (fun i => lifts hQ hinj T (ι i)),
    ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ (fun i i' hii' => ?_), Finset.card_univ,
      Fintype.card_fin]
    by_contra hne
    have hd := hdisj (ι i) (ι i') (fun h => hne (hι h))
    rw [hii', disjoint_self, Finset.bot_eq_empty] at hd
    obtain ⟨τ, hτ⟩ := hTne (ι i')
    have h2 := (hess (ι i')).2
    rw [hd, Finset.card_empty] at h2
    exact Finset.card_ne_zero_of_mem hτ h2.symm
  · intro Y hY
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hY
    exact ⟨(hess (ι i)).1, (hess (ι i)).2.trans (hTk i)⟩

/-- **Lower estimate at exact order** (`proof.md`).  For distinct primes `q_1, …, q_s`
greater than `k ≥ 1` with `∑ D_k(q_i) ≤ h - 1`, there is a set of positive integers of
exact order `h` with (at least) `s` distinct essential sets of size exactly `k`. -/
theorem lower_construction {h k s : ℕ} (hk : 1 ≤ k) (hh : 1 ≤ h) (q : Fin s → ℕ)
    (hq : ∀ i, (q i).Prime ∧ k < q i) (hinj : Function.Injective q)
    (hsum : ∑ i, minDiam k (q i) ≤ h - 1) :
    ∃ A : Set ℕ, (∀ a ∈ A, 0 < a) ∧ HasExactOrder A h ∧
      ∃ F : Finset (Finset ℕ), F.card = s ∧ ∀ Y ∈ F, IsEssential A Y ∧ Y.card = k := by
  classical
  choose S hSk hS0 hScov hSfar using fun i => exists_optimal_set hk (hq i).2
  have hSne : ∀ i, (S i).Nonempty := fun i => Finset.card_pos.1 (by rw [hSk i]; omega)
  set t := h - 1 - ∑ i, minDiam k (q i) with ht
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · exact family_of_construction (fun i => (hq i).1) hinj hS0 hSne hh hScov hSfar
      (by omega) id Function.injective_id hSk
  · obtain ⟨q₀, hq₀, hq₀p⟩ := Nat.exists_infinite_primes (t * t + 2 + Finset.univ.sup q + 1)
    obtain ⟨r, hr1, hrq, hrt1, hrt2⟩ := exists_interval_radix (q := q₀) htpos (by omega)
    have hbig : ∀ i, q i < q₀ := fun i => by
      have := Finset.le_sup (f := q) (Finset.mem_univ i)
      omega
    let Q : Option (Fin s) → ℕ := fun j => Option.elim j q₀ q
    let T : (j : Option (Fin s)) → Finset (ZMod (Q j)) :=
      fun j => Option.rec (motive := fun j => Finset (ZMod (Q j))) (intervalSet q₀ r) S j
    let e : Option (Fin s) → ℕ := fun j => Option.elim j t (fun i => minDiam k (q i))
    have hQ : ∀ j, (Q j).Prime := fun j => by
      cases j with
      | none => exact hq₀p
      | some i => exact (hq i).1
    have hQinj : Function.Injective Q := by
      intro j j' hjj
      cases j with
      | none =>
        cases j' with
        | none => rfl
        | some i' => exact absurd hjj (by simp [Q]; have := hbig i'; omega)
      | some i =>
        cases j' with
        | none => exact absurd hjj (by simp [Q]; have := hbig i; omega)
        | some i' => exact congrArg some (hinj hjj)
    refine family_of_construction hQ hQinj (T := T) (e := e) ?_ ?_ hh ?_ ?_ ?_ some
      (Option.some_injective _) hSk
    · intro j
      cases j with
      | none => exact intervalSet_zero_notMem hrq
      | some i => exact hS0 i
    · intro j
      cases j with
      | none =>
        show (intervalSet q₀ r).Nonempty
        rw [← Finset.card_pos, intervalSet_card hrq]; omega
      | some i => exact hSne i
    · intro j
      cases j with
      | none => exact interval_covers hq₀p.one_lt.le hr1 hrt1
      | some i => exact hScov i
    · intro j
      cases j with
      | none => exact ⟨_, interval_far hrq hrt2⟩
      | some i => exact hSfar i
    · rw [Fintype.sum_option]
      simp only [e, Option.elim]
      omega

end HegartyEssentialSubsets
