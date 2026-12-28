import Conjectures.ErdosAdjacentGcdPermutations.Scale
import Mathlib.Tactic.IntervalCases

/-!
# Partitions built from dilates of two five-term blocks

The blocks are `k * (9, 36, 12, 24, 8)` and `k * (15, 60, 20, 80, 16)` for chosen scales `k`, and
all remaining integers are singletons.  The file computes the limiting cost of such a partition.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology

/-- The entries of the two blocks. -/
def mults : Finset ℕ := {9, 36, 12, 24, 8, 15, 60, 20, 80, 16}

/-- Successor inside the two blocks, `0` at the end. -/
def nx : ℕ → ℕ
  | 9 => 36 | 36 => 12 | 12 => 24 | 24 => 8
  | 15 => 60 | 60 => 20 | 20 => 80 | 80 => 16
  | _ => 0

/-- Smallest entry of the block containing a multiplier. -/
def lb : ℕ → ℕ
  | 9 => 8 | 36 => 8 | 12 => 8 | 24 => 8 | 8 => 8
  | _ => 15

/-- Place inside the block. -/
def rkm : ℕ → ℕ
  | 9 => 0 | 36 => 1 | 12 => 2 | 24 => 3 | 8 => 4
  | 15 => 0 | 60 => 1 | 20 => 2 | 80 => 3 | _ => 4

/-- Conditions on the scales: `K m k` says that `m * k` is an entry of a chosen block. -/
structure Fam (K : ℕ → ℕ → Prop) (j : ℕ) : Prop where
  uniq : ∀ m ∈ mults, ∀ m' ∈ mults, ∀ k k', 0 < k → 0 < k' → K m k → K m' k' →
    m * k = m' * k' → m = m'
  step : ∀ m ∈ mults, ∀ k, K m k → nx m ≠ 0 → K (nx m) k
  smooth : ∀ m ∈ mults, ∀ k, K m k → Smooth j m
  rough : ∀ m r k, Rough j r → 0 < k → (K m (r * k) ↔ K m k)
  res : ∀ m ∈ mults, ∀ k, 0 < k → K m k → m * k ∉ Part.Zf

/-- `n = m * k` is an entry of a chosen block. -/
def Is (K : ℕ → ℕ → Prop) (n m k : ℕ) : Prop := m ∈ mults ∧ 0 < k ∧ K m k ∧ n = m * k

lemma mults_spec : ∀ m ∈ mults, 0 < m ∧ (nx m ≠ 0 → nx m ∈ mults ∧ lb (nx m) = lb m ∧
    rkm (nx m) = rkm m + 1 ∧ lb m ≤ Nat.gcd m (nx m)) ∧ 8 ≤ lb m ∧ lb m ≤ m ∧ m ≤ 6 * lb m := by
  decide

lemma nx_inj : ∀ m ∈ mults, ∀ m' ∈ mults, nx m ≠ 0 → nx m = nx m' → m = m' := by decide

section

variable {K : ℕ → ℕ → Prop} {j : ℕ}

lemma Is.pos {n m k : ℕ} (h : Is K n m k) : 0 < n := by
  obtain ⟨h1, h2, -, rfl⟩ := h
  exact Nat.mul_pos (mults_spec m h1).1 h2

lemma Is.unique (hK : Fam K j) {n m k m' k' : ℕ} (h : Is K n m k) (h' : Is K n m' k') :
    m = m' ∧ k = k' := by
  have h1 := hK.uniq m h.1 m' h'.1 k k' h.2.1 h'.2.1 h.2.2.1 h'.2.2.1
    (h.2.2.2.symm.trans h'.2.2.2)
  subst h1
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (mults_spec m h.1).1 (h.2.2.2.symm.trans h'.2.2.2)⟩

lemma Is.next (hK : Fam K j) {n m k : ℕ} (h : Is K n m k) (hm : nx m ≠ 0) :
    Is K (nx m * k) (nx m) k :=
  ⟨((mults_spec m h.1).2.1 hm).1, h.2.1, hK.step m h.1 k h.2.2.1 hm, rfl⟩

open Classical in
/-- The value `f m k` at an entry `n = m * k` of a chosen block, and `d` elsewhere. -/
noncomputable def ev (K : ℕ → ℕ → Prop) (f : ℕ → ℕ → ℕ) (d n : ℕ) : ℕ :=
  if h : ∃ p : ℕ × ℕ, Is K n p.1 p.2 then f h.choose.1 h.choose.2 else d

lemma ev_is (hK : Fam K j) (f : ℕ → ℕ → ℕ) (d : ℕ) {n m k : ℕ} (h : Is K n m k) :
    ev K f d n = f m k := by
  have h1 : ∃ p : ℕ × ℕ, Is K n p.1 p.2 := ⟨(m, k), h⟩
  obtain ⟨h2, h3⟩ := h1.choose_spec.unique hK h
  rw [ev, dite_eq_left h1, h2, h3]

lemma ev_not (f : ℕ → ℕ → ℕ) (d : ℕ) {n : ℕ} (h : ∀ m k, ¬ Is K n m k) : ev K f d n = d :=
  dite_eq_right fun ⟨_, hp⟩ => h _ _ hp

lemma ev_ne {f : ℕ → ℕ → ℕ} {n : ℕ} (h : ev K f 0 n ≠ 0) : ∃ m k, Is K n m k := by
  by_contra hc
  push Not at hc
  exact h (ev_not f 0 hc)

lemma famNxt (hK : Fam K j) {n : ℕ} (h : ev K (fun m k => nx m * k) 0 n ≠ 0) :
    ∃ m k, Is K n m k ∧ nx m ≠ 0 ∧ ev K (fun m k => nx m * k) 0 n = nx m * k := by
  obtain ⟨m, k, hm⟩ := ev_ne h
  rw [ev_is hK _ _ hm] at h ⊢
  exact ⟨m, k, hm, left_ne_zero_of_mul h, rfl⟩

lemma fam_bound (hK : Fam K j) (n : ℕ) : n ≤ 6 * ev K (fun m k => lb m * k) n n := by
  by_cases h : ∃ m k, Is K n m k
  · obtain ⟨m, k, h⟩ := h
    rw [ev_is hK _ _ h, h.2.2.2, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (mults_spec m h.1).2.2.2.2
  · push Not at h
    rw [ev_not _ _ h]
    omega

/-- The partition given by the chosen scales. -/
noncomputable def famPart (hK : Fam K j) : Part where
  nxt := ev K (fun m k => nx m * k) 0
  lab n := ev K (fun m k => lb m * k) n n
  rk := ev K (fun m _ => rkm m) 0
  zero := ev_not _ _ fun m k h => absurd h.pos (lt_irrefl 0)
  inj a b h1 h2 := by
    obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK h1
    obtain ⟨m', k', hb, hm', eb⟩ := famNxt hK (h2 ▸ h1)
    have h3 := ha.next hK hm
    have h4 := hb.next hK hm'
    rw [← ea, h2, eb] at h3
    obtain ⟨h5, h6⟩ := h3.unique hK h4
    have h7 := nx_inj m ha.1 m' hb.1 hm h5
    rw [ha.2.2.2, hb.2.2.2, h6, h7]
  rk_nxt n h := by
    obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK h
    rw [ea, ev_is hK _ _ (ha.next hK hm), ev_is hK _ _ ha]
    exact ((mults_spec m ha.1).2.1 hm).2.2.1
  lab_nxt n h := by
    obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK h
    rw [ea, ev_is hK _ _ (ha.next hK hm), ev_is hK _ _ ha, ((mults_spec m ha.1).2.1 hm).2.1]
  gcd_ge n _ h := by
    obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK h
    rw [ea, ev_is hK _ _ ha, ha.2.2.2, Nat.gcd_mul_right]
    exact Nat.mul_le_mul_right _ ((mults_spec m ha.1).2.1 hm).2.2.2
  lab_le n _ := by
    by_cases h : ∃ m k, Is K n m k
    · obtain ⟨m, k, h⟩ := h
      rw [ev_is hK _ _ h, h.2.2.2]
      exact Nat.mul_le_mul_right _ (mults_spec m h.1).2.2.2.1
    · push Not at h
      rw [ev_not _ _ h]
  fin u := (Set.finite_Iic (6 * u)).subset fun n hn =>
    (fam_bound hK n).trans (Nat.mul_le_mul_left _ hn.2)

lemma famPart_nxt (hK : Fam K j) (n : ℕ) :
    (famPart hK).nxt n = ev K (fun m k => nx m * k) 0 n := rfl

lemma fam_nxt (hK : Fam K j) {n m k : ℕ} (h : Is K n m k) : (famPart hK).nxt n = nx m * k :=
  ev_is hK (fun m k => nx m * k) 0 h

lemma fam_lab (hK : Fam K j) {n m k : ℕ} (h : Is K n m k) : (famPart hK).lab n = lb m * k :=
  ev_is hK (fun m k => lb m * k) n h

lemma fam_nxt' (hK : Fam K j) {n : ℕ} (h : ∀ m k, ¬ Is K n m k) : (famPart hK).nxt n = 0 :=
  ev_not (fun m k => nx m * k) 0 h

lemma fam_lab' (hK : Fam K j) {n : ℕ} (h : ∀ m k, ¬ Is K n m k) : (famPart hK).lab n = n :=
  ev_not (fun m k => lb m * k) n h

lemma fam_reserve (hK : Fam K j) : (famPart hK).Reserve Part.Zf := by
  have h : ∀ z ∈ Part.Zf, ∀ m k, ¬ Is K z m k := fun z hz m k hm =>
    hK.res m hm.1 k hm.2.1 hm.2.2.1 (hm.2.2.2 ▸ hz)
  refine ⟨Part.Zf_pos, fun z hz => fam_nxt' hK (h z hz), fun z hz n hn => ?_,
    fun z hz => fam_lab' hK (h z hz), fun m N hm => Part.Zf_supply m N hm⟩
  have h0 := Part.Zf_pos z hz
  obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK (n := n) (by
    change (famPart hK).nxt n ≠ 0
    omega)
  have h1 := ha.next hK hm
  rw [← ea, ← famPart_nxt hK] at h1
  exact h z hz _ _ (hn ▸ h1)

/-- Being an entry of a chosen block is invariant under rough factors. -/
lemma is_mul (hK : Fam K j) {r s m k : ℕ} (hr : Rough j r) (h : Is K s m k) :
    Is K (r * s) m (r * k) :=
  ⟨h.1, Nat.mul_pos hr.1 h.2.1, (hK.rough m r k hr h.2.1).2 h.2.2.1, by
    rw [h.2.2.2, mul_left_comm]⟩

lemma is_of_mul (hK : Fam K j) {r s m k : ℕ} (hr : Rough j r) (h : Is K (r * s) m k) :
    ∃ k', Is K s m k' := by
  have h1 : r ∣ k := by
    refine (hr.coprime (hK.smooth m h.1 k h.2.2.1)).dvd_of_dvd_mul_left ?_
    rw [← h.2.2.2]
    exact Dvd.intro _ rfl
  obtain ⟨k', rfl⟩ := h1
  have h2 : 0 < k' := Nat.pos_of_mul_pos_left h.2.1
  refine ⟨k', h.1, h2, (hK.rough m r k' hr h2).1 h.2.2.1, ?_⟩
  have := h.2.2.2
  rw [mul_left_comm] at this
  exact Nat.eq_of_mul_eq_mul_left hr.1 this

lemma fam_scaled (hK : Fam K j) : (famPart hK).Scaled j 6 where
  rp_nxt n h := by
    obtain ⟨m, k, ha, hm, ea⟩ := famNxt hK h
    have h1 := ha.next hK hm
    rw [famPart_nxt, ea, ha.2.2.2, mul_comm _ k, mul_comm _ k, rp_mul_smooth ha.2.1 (hK.smooth _ h1.1 _ h1.2.2.1),
      rp_mul_smooth ha.2.1 (hK.smooth _ ha.1 _ ha.2.2.1)]
  nxt_mul r s hr _ := by
    by_cases h : ∃ m k, Is K s m k
    · obtain ⟨m, k, h⟩ := h
      rw [fam_nxt hK h, fam_nxt hK (is_mul hK hr h), mul_left_comm]
    · push Not at h
      rw [fam_nxt' hK h, fam_nxt' hK, mul_zero]
      intro m k h'
      obtain ⟨k', h'⟩ := is_of_mul hK hr h'
      exact h _ _ h'
  lab_mul r s hr _ := by
    by_cases h : ∃ m k, Is K s m k
    · obtain ⟨m, k, h⟩ := h
      rw [fam_lab hK h, fam_lab hK (is_mul hK hr h), mul_left_comm]
    · push Not at h
      rw [fam_lab' hK h, fam_lab' hK]
      intro m k h'
      obtain ⟨k', h'⟩ := is_of_mul hK hr h'
      exact h _ _ h'
  bound n _ := fam_bound hK n

/-- Change of `w / lab` at the multiplier `m`, compared with the singleton cost `2 / m`. -/
noncomputable def corr (m : ℕ) : ℝ := ((if nx m = 0 then 2 else 1 : ℕ) : ℝ) / lb m - 2 / m

lemma fam_mass (hK : Fam K j) (σ : ℕ → ℝ)
    (hσ : ∀ m ∈ mults, HasSum (Set.indicator {k | Smooth j k ∧ K m k} fun k : ℕ => 1 / (k : ℝ))
      (σ m)) :
    (famPart hK).mass j = 2 * (1 / delta j) + ∑ m ∈ mults, corr m * σ m := by
  classical
  let D : ℕ → ℕ → ℝ := fun m s =>
    if ∃ k, Is K s m k ∧ Smooth j k then corr m * (1 / ((s / m : ℕ) : ℝ)) else 0
  have hD : ∀ m ∈ mults, HasSum (D m) (corr m * σ m) := by
    intro m hm
    have hm0 := (mults_spec m hm).1
    have hinj : Function.Injective fun k => m * k := fun a b h =>
      Nat.eq_of_mul_eq_mul_left hm0 h
    refine (hinj.hasSum_iff fun s hs => ?_).1 ?_
    · refine ite_eq_right ?_
      rintro ⟨k, hk, -⟩
      exact hs ⟨k, hk.2.2.2.symm⟩
    · convert (hσ m hm).mul_left (corr m) using 1
      funext k
      simp only [Function.comp, D, Set.indicator, Set.mem_ofPred_eq]
      by_cases hk : Smooth j k ∧ K m k
      · rw [ite_eq_left ⟨k, ⟨hm, hk.1.1, hk.2, rfl⟩, hk.1⟩, ite_eq_left hk, Nat.mul_div_cancel_left _ hm0]
      · rw [ite_eq_right hk, ite_eq_right, mul_zero]
        rintro ⟨k', h1, h2⟩
        have := Nat.eq_of_mul_eq_mul_left hm0 h1.2.2.2
        subst this
        exact hk ⟨h2, h1.2.2.1⟩
  have hsum := ((hasSum_smooth j).mul_left 2).add (hasSum_sum hD)
  rw [Part.mass, ← hsum.tsum_eq]
  refine tsum_congr fun s => ?_
  by_cases hs : Smooth j s
  · simp only [Set.indicator, Set.mem_ofPred_eq, hs, ite_true]
    by_cases h : ∃ m k, Is K s m k
    · obtain ⟨m, k, h⟩ := h
      have hm0 := (mults_spec m h.1).1
      have hk : Smooth j k :=
        ⟨h.2.1, fun p hp hd => hs.2 p hp (h.2.2.2 ▸ Dvd.dvd.mul_left hd m)⟩
      rw [Finset.sum_eq_single m]
      · simp only [D]
        rw [ite_eq_left ⟨k, h, hk⟩, Part.w, fam_nxt hK h, fam_lab hK h, h.2.2.2,
          Nat.mul_div_cancel_left _ hm0, corr]
        have h1 : (nx m * k = 0) = (nx m = 0) := by simp [h.2.1.ne']
        have h2 : (k : ℝ) ≠ 0 := by exact_mod_cast h.2.1.ne'
        have h3 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
        have h4 : (lb m : ℝ) ≠ 0 := by
          have := (mults_spec m h.1).2.2.1
          exact_mod_cast (by omega : lb m ≠ 0)
        simp only [h1]
        push_cast
        field_simp
        ring
      · intro m' _ hne
        refine ite_eq_right ?_
        rintro ⟨k', h', -⟩
        exact hne (h'.unique hK h).1
      · exact fun h' => absurd h.1 h'
    · push Not at h
      rw [Finset.sum_eq_zero, Part.w, fam_nxt' hK h, fam_lab' hK h]
      · simp [div_eq_mul_inv]
      · intro m _
        refine ite_eq_right ?_
        rintro ⟨k', h', -⟩
        exact h _ _ h'
  · simp only [Set.indicator, Set.mem_ofPred_eq, hs, ite_false]
    rw [Finset.sum_eq_zero, mul_zero, add_zero]
    intro m _
    refine ite_eq_right ?_
    rintro ⟨k, h, hk⟩
    exact hs (h.2.2.2 ▸ (hK.smooth m h.1 k h.2.2.1).mul hk)

/-! ### From a family to a permutation -/

lemma lab_lt_eight (hK : Fam K j) (h1 : K 9 1) (n : ℕ) (hn : 0 < n) :
    ((famPart hK).lab n ≤ 8 ↔ n ∈ ({1, 2, 3, 4, 5, 6, 7, 9, 36, 12, 24, 8} : Finset ℕ)) ∧
      (n < 8 → (famPart hK).lab n = n ∧ (famPart hK).nxt n = 0) := by
  have h9 : Is K 9 9 1 := ⟨by decide, one_pos, h1, rfl⟩
  have h36 : Is K 36 36 1 := h9.next hK (by decide)
  have h12 : Is K 12 12 1 := h36.next hK (by decide)
  have h24 : Is K 24 24 1 := h12.next hK (by decide)
  have h8 : Is K 8 8 1 := h24.next hK (by decide)
  by_cases h : ∃ m k, Is K n m k
  · obtain ⟨m, k, h⟩ := h
    have h2 := (mults_spec m h.1).2.2
    have h3 : 8 ≤ n := by
      rw [h.2.2.2]
      exact (h2.1.trans h2.2.1).trans (Nat.le_mul_of_pos_right _ h.2.1)
    refine ⟨⟨fun hl => ?_, fun hl => ?_⟩, fun hl => by omega⟩
    · rw [fam_lab hK h] at hl
      have hk : k = 1 := by
        have := h.2.1
        nlinarith
      subst hk
      have h4 : lb m = 8 := by omega
      have h5 : ∀ m ∈ mults, lb m = 8 → m * 1 ∈
        ({1, 2, 3, 4, 5, 6, 7, 9, 36, 12, 24, 8} : Finset ℕ) := by decide
      exact h.2.2.2 ▸ h5 m h.1 h4
    · simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | omega
        | rw [fam_lab hK h9]; decide
        | rw [fam_lab hK h36]; decide
        | rw [fam_lab hK h12]; decide
        | rw [fam_lab hK h24]; decide
        | rw [fam_lab hK h8]; decide
  · push Not at h
    rw [fam_lab' hK h, fam_nxt' hK h]
    refine ⟨⟨fun hl => ?_, fun hl => ?_⟩, fun _ => ⟨rfl, rfl⟩⟩
    · interval_cases n <;> decide
    · simp only [mem_insert, mem_singleton] at hl
      rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        first
        | omega
        | exact absurd h9 (h _ _)
        | exact absurd h36 (h _ _)
        | exact absurd h12 (h _ _)
        | exact absurd h24 (h _ _)

/-- A family with limiting cost `α` gives a permutation with `L = 1 / α`, whose gcd at the
position `18` is `8`. -/
theorem fam_perm (hK : Fam K j) {α : ℝ} (hα : 0 < α) (hd : (famPart hK).dens j = α)
    (h1 : K 9 1) (hinf : ∀ N, ∃ k, N < k ∧ K 9 k) :
    ∃ π : Equiv.Perm ℕ+, L π = ENNReal.ofReal (1 / α) ∧ g π 18 = 8 := by
  have hr := fam_reserve hK
  obtain ⟨a, ha⟩ := Part.join hr
  obtain ⟨π, -, hπ⟩ := ha.exists_perm
  have hlim := (fam_scaled hK).H_tendsto
  rw [hd] at hlim
  refine ⟨π, le_antisymm ?_ ?_, ?_⟩
  · refine ha.L_le hr hπ hα (fun β hβ => ?_) fun N => ?_
    · filter_upwards [hlim.eventually_const_lt hβ, eventually_gt_atTop 0] with u h2 h3
      exact ((lt_div_iff₀ (by exact_mod_cast h3)).1 h2).le
    · obtain ⟨k, hk, hk9⟩ := hinf N
      have i9 : Is K (9 * k) 9 k := ⟨by decide, by omega, hk9, rfl⟩
      have i36 : Is K (36 * k) 36 k := i9.next hK (by decide)
      have i12 : Is K (12 * k) 12 k := i36.next hK (by decide)
      have i24 : Is K (24 * k) 24 k := i12.next hK (by decide)
      refine ⟨24 * k, ?_, by omega, hK.res 24 i24.1 k i24.2.1 i24.2.2.1, ?_, ?_⟩
      · rw [fam_lab hK i24]; simp only [lb]; omega
      · rw [fam_nxt hK i24]; simp only [nx]; omega
      · rw [fam_nxt hK i24, fam_lab hK i24, Nat.gcd_mul_right]
        rfl
  · refine ha.le_L hπ hα fun β hβ => ?_
    filter_upwards [hlim.eventually_lt_const hβ, eventually_gt_atTop 0] with u h2 h3
    exact ((div_lt_iff₀ (by exact_mod_cast h3)).1 h2).le
  · have i9 : Is K 9 9 1 := ⟨by decide, one_pos, h1, rfl⟩
    have i36 : Is K 36 36 1 := i9.next hK (by decide)
    have i12 : Is K 12 12 1 := i36.next hK (by decide)
    have i24 : Is K 24 24 1 := i12.next hK (by decide)
    have hlab : (famPart hK).lab 24 = 8 := fam_lab hK i24
    have hnx : (famPart hK).nxt 24 = 8 := fam_nxt hK i24
    obtain ⟨i, hi⟩ := ha.surj 24 (by norm_num)
    obtain ⟨V, C, h2, hC, hV, hlow, hpred, hnot, hnext, hcost⟩ :=
      ha.before i (hi ▸ hK.res 24 i24.1 1 one_pos i24.2.2.1)
    rw [hi] at h2 hV hlow hnot hnext hcost
    rw [hlab] at hV hlow
    rw [hnx] at hnot hnext hcost
    have hbig : ∀ c ∈ C, 8 ≤ c := by
      intro c hc
      obtain ⟨n, hn, rfl⟩ := hC c hc
      have := Nat.self_le_factorial n
      omega
    have h12 : 12 ∈ V := hpred 12 (by norm_num) (by rw [fam_nxt hK i12]; decide)
      (by rw [fam_nxt hK i12]; exact h2)
    have h36 : 36 ∈ V := hpred 36 (by norm_num) (by rw [fam_nxt hK i36]; decide)
      (by rw [fam_nxt hK i36]; exact h12)
    have h9 : 9 ∈ V := hpred 9 (by norm_num) (by rw [fam_nxt hK i9]; decide)
      (by rw [fam_nxt hK i9]; exact h36)
    have hVeq : V = {1, 2, 3, 4, 5, 6, 7, 9, 36, 12, 24} := by
      ext v
      constructor
      · intro hv
        have h3 := (lab_lt_eight hK h1 v (hV v hv).1).1.1 (hV v hv).2
        simp only [mem_insert, mem_singleton] at h3 ⊢
        have h4 : v ≠ 8 := fun h => hnot (h ▸ hv)
        omega
      · intro hv
        have h3 : v < 8 ∧ 0 < v ∨ v = 9 ∨ v = 36 ∨ v = 12 ∨ v = 24 := by
          simp only [mem_insert, mem_singleton] at hv
          omega
        rcases h3 with h3 | rfl | rfl | rfl | rfl
        · have h4 := ((lab_lt_eight hK h1 v h3.2).2 h3.1).1
          rcases mem_union.1 (hlow v h3.2 (by omega)) with h5 | h5
          · exact h5
          · have := hbig v h5
            omega
        · exact h9
        · exact h36
        · exact h12
        · exact h2
    have hw : ∀ n, 0 < n → n < 8 → (famPart hK).w n = 2 := fun n h3 h4 => by
      simp [Part.w, ((lab_lt_eight hK h1 n h3).2 h4).2]
    have hsum : ∑ v ∈ V, (famPart hK).w v = 18 := by
      have w9 : (famPart hK).w 9 = 1 := by simp [Part.w, fam_nxt hK i9, nx]
      have w36 : (famPart hK).w 36 = 1 := by simp [Part.w, fam_nxt hK i36, nx]
      have w12 : (famPart hK).w 12 = 1 := by simp [Part.w, fam_nxt hK i12, nx]
      have w24 : (famPart hK).w 24 = 1 := by simp [Part.w, fam_nxt hK i24, nx]
      rw [hVeq]
      simp [hw, w9, w36, w12, w24]
    have hi17 : i = 17 := by
      rw [hsum] at hcost
      simpa using hcost
    subst hi17
    rw [hπ]
    change Nat.gcd (a 17) (a 18) = 8
    rw [hi, hnext (by norm_num)]
    decide

end

end ErdosAdjacentGcdPermutations
