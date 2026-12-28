import Conjectures.FullStarMatching.Estimate
import Mathlib.Combinatorics.Pigeonhole

/-!
# Templates with few noncenters

An extremal system is a blow-up of itself. Endpoints of missing pairs are marked and keep
multiplicity one. The multiplicities of the other noncenters may be moved along dependencies of
their word columns, which leaves few of them.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {ι : Type*} [Fintype ι] {s q : ℕ}

theorem sum_fin_eq (n : ℕ) (f : Fin n → ℝ) (r : ℝ) (h : ∀ y, f y = r) : ∑ y, f y = n * r := by
  simp [h]

/-- Weighted size of part `j` at the center `a`. -/
noncomputable def mg (c : Fin s → ι → Fin q) (x : ι → ℕ) (a : Fin s) (j : Fin q) : ℝ :=
  ∑ i, if c a i = j then (x i : ℝ) else 0

/-- Total weight. -/
noncomputable def mass (x : ι → ℕ) : ℝ := ∑ i, (x i : ℝ)

/-- Weighted number of doubles. -/
noncomputable def Sys.wd (S : Sys (Fin s) ι) (x : ι → ℕ) : ℝ := ∑ i, (x i : ℝ) * ne (S.D i)

theorem sum_mg (c : Fin s → ι → Fin q) (x : ι → ℕ) (a : Fin s) : ∑ j, mg c x a j = mass x := by
  simp only [mg, mass]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp

theorem le_mg (c : Fin s → ι → Fin q) (x : ι → ℕ) (a : Fin s) (i : ι) :
    (x i : ℝ) ≤ mg c x a (c a i) := by
  refine le_trans (by simp) (single_le_sum (f := fun k => if c a k = c a i then (x k : ℝ) else 0)
    (fun k _ => by split_ifs <;> positivity) (mem_univ i))

theorem mass_cast (x : ι → ℕ) : mass x = ((∑ i, x i : ℕ) : ℝ) := by rw [mass]; push_cast; rfl

/-- Adding a multiple. -/
theorem mg_add_mul (c : Fin s → ι → Fin q) (x y : ι → ℕ) (t : ℕ) (a : Fin s) (j : Fin q) :
    mg c (fun i => x i + t * y i) a j = mg c x a j + t * mg c y a j := by
  simp only [mg]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by split_ifs <;> push_cast <;> ring

theorem mass_add_mul (x y : ι → ℕ) (t : ℕ) :
    mass (fun i => x i + t * y i) = mass x + t * mass y := by
  simp only [mass]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

theorem Sys.wd_add_mul (S : Sys (Fin s) ι) (x y : ι → ℕ) (t : ℕ) :
    S.wd (fun i => x i + t * y i) = S.wd x + t * S.wd y := by
  simp only [Sys.wd]
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by push_cast; ring

/-- A template: part labels at every center, and marked noncenters containing the endpoints of all
missing pairs. -/
structure Frame (S : Sys (Fin s) ι) (q : ℕ) (c : Fin s → ι → Fin q) (Mk : Finset ι) : Prop where
  free : S.Free q
  proper : ∀ a i j, (S.G a).Adj i j → c a i ≠ c a j
  full : ∀ a i j, i ∉ Mk → c a i ≠ c a j → (S.G a).Adj i j

namespace Frame

variable {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q} {Mk : Finset ι}

theorem full' (F : Frame S q c Mk) (a : Fin s) (i j : ι) (hj : j ∉ Mk) (h : c a i ≠ c a j) :
    (S.G a).Adj i j := (F.full a j i hj h.symm).symm

/-- Twice the number of missing cross pairs. -/
noncomputable def missing (S : Sys (Fin s) ι) (c : Fin s → ι → Fin q) : ℝ :=
  ∑ a, ∑ i, (miss (S.G a) (c a) i : ℝ)

/-- The value of a blow-up which keeps the marked noncenters single. -/
theorem val_blow (hq : 1 ≤ q) (F : Frame S q c Mk) (x : ι → ℕ) (hx : ∀ i ∈ Mk, x i = 1) :
    ((S.blow x).val : ℝ) = s * (lam q * mass x ^ 2 / 2) -
      (∑ a, ∑ j, (mg c x a j - mass x / q) ^ 2) / 2 - missing S c / 2 + S.wd x + S.C.card := by
  have hcard : (Fintype.card (Σ i, Fin (x i)) : ℝ) = mass x := by simp [mass]
  have hG : ∀ a, (ne ((S.blow x).G a) : ℝ) = lam q * mass x ^ 2 / 2 -
      (∑ j, (mg c x a j - mass x / q) ^ 2) / 2 - (∑ i, (miss (S.G a) (c a) i : ℝ)) / 2 := by
    intro a
    have h1 := defect_eq hq ((S.blow x).G a) (fun y => c a y.1) (fun u v h => F.proper a _ _ h)
    have h2 : ∀ j, dev (fun y : Σ i, Fin (x i) => c a y.1) j = mg c x a j - mass x / q := by
      intro j
      rw [dev, hcard, sz_sigma, mg, sum_filter]
      push_cast; rfl
    have h3 : (∑ y, (miss ((S.blow x).G a) (fun y => c a y.1) y : ℝ)) =
        ∑ i, (miss (S.G a) (c a) i : ℝ) := by
      have h4 : ∀ y : Σ i, Fin (x i), (miss ((S.blow x).G a) (fun y => c a y.1) y : ℝ) =
          ∑ j, (x j : ℝ) * if c a y.1 ≠ c a j ∧ ¬ (S.G a).Adj y.1 j then 1 else 0 := by
        intro y
        rw [miss, card_filter]
        push_cast
        rw [Fintype.sum_sigma]
        refine sum_congr rfl fun j _ => ?_
        refine sum_fin_eq _ _ _ fun z => ?_
        have hz : ((S.blow x).G a).Adj y ⟨j, z⟩ ↔ (S.G a).Adj y.1 j := Iff.rfl
        simp only [hz]
      simp only [h4]
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_fin_eq _ _ (∑ j, (x j : ℝ) * if c a i ≠ c a j ∧ ¬ (S.G a).Adj i j then 1 else 0)
        fun _ => rfl, miss, card_filter, mul_sum]
      push_cast
      refine sum_congr rfl fun j _ => ?_
      by_cases h : c a i ≠ c a j ∧ ¬ (S.G a).Adj i j
      · have hi : i ∈ Mk := by by_contra hi; exact h.2 (F.full a i j hi h.1)
        have hj : j ∈ Mk := by by_contra hj; exact h.2 (F.full' a i j hj h.1)
        rw [hx i hi, hx j hj]; simp [h]
      · simp only [h, ite_false, mul_zero]
    rw [h3, hcard] at h1
    simp only [h2] at h1
    linarith
  rw [Sys.val]; push_cast
  rw [sum_congr rfl fun a _ => hG a]
  have h5 : ∑ y : (Σ i, Fin (x i)), (ne ((S.blow x).D y) : ℝ) = S.wd x := by
    rw [Fintype.sum_sigma, Sys.wd]
    refine sum_congr rfl fun i _ => ?_
    exact sum_fin_eq _ _ _ fun _ => rfl
  rw [h5]
  simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, missing,
    ← sum_div]
  rfl

theorem val_blow_le (hq : 1 ≤ q) (F : Frame S q c Mk) (x : ι → ℕ) {m : ℕ} (hm : ∑ i, x i = m) :
    (S.blow x).val ≤ E s q m :=
  (S.blow x).val_le_E' hq (Sys.free_blow hq F.free x) (Fintype.card_fin s) (by simp [hm])

end Frame

/-- The number of unmarked noncenters in use. -/
noncomputable def used (Mk : Finset ι) (x : ι → ℕ) : Finset ι := univ.filter fun i => i ∉ Mk ∧ x i ≠ 0

theorem pigeon_bound {d : ℕ} (hd : 1 ≤ d) : (4 * d ^ 2 + 1) ^ d < 2 ^ (4 * d ^ 2) := by
  have h1 : d + 1 ≤ 2 ^ d := Nat.lt_two_pow_self
  have h2 : 2 ≤ 2 ^ d := by calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hd
  have h3 : 2 * d + 1 < 2 ^ d * 2 ^ d := by nlinarith
  have h4 : 4 * d ^ 2 + 1 < 2 ^ (4 * d) := by
    have e : 2 ^ (4 * d) = (2 ^ d * 2 ^ d) ^ 2 := by rw [← pow_add, ← pow_mul]; congr 1; ring
    rw [e]
    calc 4 * d ^ 2 + 1 ≤ (2 * d + 1) ^ 2 := by nlinarith
      _ < _ := Nat.pow_lt_pow_left h3 (by norm_num)
  calc _ < (2 ^ (4 * d)) ^ d := Nat.pow_lt_pow_left h4 (by omega)
    _ = _ := by rw [← pow_mul]; congr 1; ring

/-- Two sets of columns with the same sum. -/
theorem exists_dependency (hs : 1 ≤ s) (hq : 1 ≤ q) (c : Fin s → ι → Fin q) (T : Finset ι)
    (hT : 4 * (s * q) ^ 2 ≤ T.card) : ∃ U ⊆ T, ∃ V ⊆ T, U ≠ V ∧
      ∀ a j, (U.filter fun i => c a i = j).card = (V.filter fun i => c a i = j).card := by
  obtain ⟨T', hT', hc⟩ := exists_subset_card_eq hT
  let f : Finset ι → (Fin s × Fin q → Fin (4 * (s * q) ^ 2 + 1)) := fun U r =>
    ⟨min (U.filter fun i => c r.1 i = r.2).card (4 * (s * q) ^ 2), by omega⟩
  have h1 : (univ : Finset (Fin s × Fin q → Fin (4 * (s * q) ^ 2 + 1))).card < T'.powerset.card := by
    rw [card_powerset, hc, card_univ]
    simpa using pigeon_bound (d := s * q) (Nat.mul_pos hs hq)
  obtain ⟨U, hU, V, hV, hUV, hf⟩ := exists_ne_map_eq_of_card_lt_of_maps_to h1
    (f := f) (fun _ _ => mem_univ _)
  rw [mem_powerset] at hU hV
  refine ⟨U, hU.trans hT', V, hV.trans hT', hUV, fun a j => ?_⟩
  have h2 := congrArg Fin.val (congrFun hf (a, j))
  have h3 := (card_le_card (filter_subset (fun i => c a i = j) U)).trans ((card_le_card hU).trans hc.le)
  have h4 := (card_le_card (filter_subset (fun i => c a i = j) V)).trans ((card_le_card hV).trans hc.le)
  simp only [f] at h2
  omega

theorem mg_indicator (c : Fin s → ι → Fin q) (U : Finset ι) (a : Fin s) (j : Fin q) :
    mg c (fun i => if i ∈ U then 1 else 0) a j = (U.filter fun i => c a i = j).card := by
  have : (U.filter fun i => c a i = j) = univ.filter fun i => c a i = j ∧ i ∈ U := by
    ext i; simp [and_comm]
  rw [mg, this, card_filter]
  push_cast
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : c a i = j <;> by_cases h2 : i ∈ U <;> simp [h1, h2]

/-- One move along a dependency removes a noncenter. -/
theorem Frame.reduce_step (hs : 1 ≤ s) (hq : 1 ≤ q) {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q}
    {Mk : Finset ι} (F : Frame S q c Mk) {m : ℕ} (x : ι → ℕ) (hx : ∀ i ∈ Mk, x i = 1)
    (hm : ∑ i, x i = m) (hE : (S.blow x).val = E s q m) (hT : 4 * (s * q) ^ 2 ≤ (used Mk x).card) :
    ∃ x' : ι → ℕ, (∀ i ∈ Mk, x' i = 1) ∧ ∑ i, x' i = m ∧ (S.blow x').val = E s q m ∧
      (∀ a j, mg c x' a j = mg c x a j) ∧ (used Mk x').card < (used Mk x).card := by
  obtain ⟨U, hU, V, hV, hUV, hc⟩ : ∃ U ⊆ used Mk x, ∃ V ⊆ used Mk x, U ≠ V ∧
      (∀ a j, (U.filter fun i => c a i = j).card = (V.filter fun i => c a i = j).card) ∧
      S.wd (fun i => if i ∈ U then 1 else 0) ≤ S.wd (fun i => if i ∈ V then 1 else 0) := by
    obtain ⟨U, hU, V, hV, h1, h2⟩ := exists_dependency hs hq c _ hT
    rcases le_total (S.wd (fun i => if i ∈ U then 1 else 0))
      (S.wd (fun i => if i ∈ V then 1 else 0)) with h | h
    · exact ⟨U, hU, V, hV, h1, h2, h⟩
    · exact ⟨V, hV, U, hU, h1.symm, fun a j => (h2 a j).symm, h⟩
  obtain ⟨hc, hw⟩ := hc
  have hcard : U.card = V.card := by
    rw [card_eq_sum_card_fiberwise (f := c ⟨0, hs⟩) (t := univ) (fun _ _ => mem_univ _),
      card_eq_sum_card_fiberwise (s := V) (f := c ⟨0, hs⟩) (t := univ) (fun _ _ => mem_univ _)]
    exact sum_congr rfl fun j _ => hc _ j
  have hne : (U \ V).Nonempty := by
    rw [sdiff_nonempty]
    intro h
    exact hUV (eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨k, hk, hkmin⟩ := exists_min_image (U \ V) x hne
  have hkU := (mem_sdiff.1 hk).1
  have hkV := (mem_sdiff.1 hk).2
  set t := x k with ht
  let u : ι → ℕ := fun i => if i ∈ U then 1 else 0
  let v : ι → ℕ := fun i => if i ∈ V then 1 else 0
  let x' : ι → ℕ := fun i => x i + t * v i - t * u i
  have hx' : ∀ i, x' i + t * u i = x i + t * v i := by
    intro i
    apply Nat.sub_add_cancel
    by_cases h1 : i ∈ U <;> by_cases h2 : i ∈ V <;> simp only [u, v, h1, h2, ite_true, ite_false]
    · omega
    · have := hkmin i (mem_sdiff.2 ⟨h1, h2⟩); omega
    · omega
    · omega
  have hfun : (fun i => x' i + t * u i) = fun i => x i + t * v i := funext hx'
  have hmg : ∀ a j, mg c x' a j = mg c x a j := by
    intro a j
    have h1 := mg_add_mul c x' u t a j
    have h2 := mg_add_mul c x v t a j
    rw [hfun, h2] at h1
    have h3 : mg c u a j = mg c v a j := by
      rw [mg_indicator, mg_indicator, hc]
    rw [h3] at h1; linarith
  have hmass : mass x' = mass x := by
    rw [← sum_mg c x' ⟨0, hs⟩, ← sum_mg c x ⟨0, hs⟩]
    exact sum_congr rfl fun j _ => hmg _ j
  have hwd : S.wd x ≤ S.wd x' := by
    have h1 := S.wd_add_mul x' u t
    rw [hfun, S.wd_add_mul x v t] at h1
    have : (t : ℝ) * S.wd u ≤ t * S.wd v := mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _)
    linarith
  have hadm : ∀ i ∈ Mk, x' i = 1 := by
    intro i hi
    have h1 : i ∉ U := fun h => (mem_filter.1 (hU h)).2.1 hi
    have h2 : i ∉ V := fun h => (mem_filter.1 (hV h)).2.1 hi
    simp [x', u, v, h1, h2, hx i hi]
  have hm' : ∑ i, x' i = m := by
    rw [mass_cast, mass_cast, hm] at hmass; exact_mod_cast hmass
  refine ⟨x', hadm, hm', le_antisymm (F.val_blow_le hq x' hm') ?_, hmg, ?_⟩
  · rw [← hE]
    have h1 := F.val_blow hq x hx
    have h2 := F.val_blow hq x' hadm
    simp only [hmg, hmass] at h2
    have : ((S.blow x).val : ℝ) ≤ (S.blow x').val := by linarith
    exact_mod_cast this
  · apply card_lt_card
    rw [ssubset_iff_of_subset]
    · refine ⟨k, hU hkU, fun h => (mem_filter.1 h).2.2 ?_⟩
      simp [x', u, v, hkU, hkV, ht]
    · intro i hi
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hi
      by_cases h3 : i ∈ V
      · exact hV h3
      · refine mem_filter.2 ⟨mem_univ _, h1, fun h0 => h2 ?_⟩
        simp [x', v, h3, h0]

theorem Frame.reduce (hs : 1 ≤ s) (hq : 1 ≤ q) {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q}
    {Mk : Finset ι} (F : Frame S q c Mk) {m : ℕ} (x : ι → ℕ) (hx : ∀ i ∈ Mk, x i = 1)
    (hm : ∑ i, x i = m) (hE : (S.blow x).val = E s q m) :
    ∃ x' : ι → ℕ, (∀ i ∈ Mk, x' i = 1) ∧ ∑ i, x' i = m ∧ (S.blow x').val = E s q m ∧
      (∀ a j, mg c x' a j = mg c x a j) ∧ (used Mk x').card < 4 * (s * q) ^ 2 := by
  induction hn : (used Mk x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases h : (used Mk x).card < 4 * (s * q) ^ 2
  · exact ⟨x, hx, hm, hE, fun _ _ => rfl, h⟩
  · obtain ⟨x1, h1, h2, h3, h4, h5⟩ := F.reduce_step hs hq x hx hm hE (not_lt.1 h)
    obtain ⟨x2, k1, k2, k3, k4, k5⟩ := ih _ (hn ▸ h5) x1 h1 h2 h3 rfl
    exact ⟨x2, k1, k2, k3, fun a j => (k4 a j).trans (h4 a j), k5⟩

/-- The single blow-up. -/
theorem val_blow_one (S : Sys (Fin s) ι) : (S.blow fun _ => 1).val = S.val := by
  let e : (Σ _ : ι, Fin 1) ≃ ι := Equiv.sigmaUnique ι fun _ => Fin 1
  rw [Sys.blow, Sys.val_pull, Sys.val]
  have h1 : ∀ a, ne ((S.G a).comap (Sigma.fst : (Σ _ : ι, Fin 1) → ι)) = ne (S.G a) :=
    fun a => ne_comap_equiv (S.G a) e
  have h2 : ∑ x : (Σ _ : ι, Fin 1), ne (S.D x.1) = ∑ i, ne (S.D i) :=
    e.sum_comp fun i => ne (S.D i)
  rw [sum_congr rfl fun a _ => h1 a, h2]

/-- The frame of an extremal system, with multiplicities supported on few noncenters. -/
theorem Sys.Ext.exists_frame {m : ℕ} {S : Sys (Fin s) (Fin m)} (hS : S.Ext q) (hs : 1 ≤ s)
    (hq : 2 ≤ q) (hm : 400 * s ^ 3 * q ^ 4 ≤ m) :
    ∃ (c : Fin s → Fin m → Fin q) (Mk : Finset (Fin m)) (x : Fin m → ℕ), Frame S q c Mk ∧
      (∀ i ∈ Mk, x i = 1) ∧ ∑ i, x i = m ∧ (S.blow x).val = E s q m ∧
      (Mk.card : ℝ) ≤ 32 * s ^ 5 * q ^ 4 ∧ (used Mk x).card < 4 * (s * q) ^ 2 ∧
      ∑ a, ∑ j, (mg c x a j - m / q) ^ 2 ≤ 32 * s ^ 5 * q ^ 4 := by
  obtain ⟨c, hc⟩ := hS.partite hs hq hm
  have hW := hS.W_bound hs hq hm
  let Mk : Finset (Fin m) := univ.filter fun i => S.wx c i ≠ 0
  have hw : ∀ a i, i ∉ Mk → miss (S.G a) (c a) i = 0 := by
    intro a i hi
    have h1 : S.wx c i = 0 := by by_contra h; exact hi (mem_filter.2 ⟨mem_univ _, h⟩)
    have := Sys.miss_le_wx (S := S) c a i
    omega
  have F : Frame S q c Mk := by
    refine ⟨hS.free, hc, fun a i j hi hij => ?_⟩
    by_contra h
    have h1 := hw a i hi
    rw [miss, card_eq_zero, filter_eq_empty_iff] at h1
    exact h1 (mem_univ j) ⟨hij, h⟩
  obtain ⟨x, h1, h2, h3, h4, h5⟩ := F.reduce hs (by omega) (m := m) (fun _ => 1) (fun _ _ => rfl)
    (by simp) (by rw [val_blow_one, hS.val_eq])
  refine ⟨c, Mk, x, F, h1, h2, h3, ?_, h5, ?_⟩
  · have h6 : (Mk.card : ℝ) ≤ ∑ i, (S.wx c i : ℝ) := by
      rw [card_filter]; push_cast
      refine sum_le_sum fun i _ => ?_
      split_ifs with h
      · exact_mod_cast Nat.one_le_iff_ne_zero.2 h
      · positivity
    have := Sys.sum_wx_le (by omega) hc
    linarith
  · have h6 : ∑ a, ∑ j, (mg c x a j - m / q) ^ 2 = dev2 c := by
      rw [dev2]
      refine sum_congr rfl fun a _ => sum_congr rfl fun j _ => ?_
      rw [h4, dev, Fintype.card_fin, mg, sz, card_filter]
      push_cast; rfl
    have := Sys.dev2_le (by omega) hc
    rw [h6]; linarith

end FullStarMatching
