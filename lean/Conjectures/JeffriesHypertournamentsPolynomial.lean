import Conjectures.JeffriesHypertournaments

/-!
# Jeffries's hypertournament conjecture with polynomially many faces

Formalizes the bound `F = O_r(n^r)` of the written result in `results/jeffries-hypertournaments/`.
The dice games `wins`, the polynomial family, the switch polynomials and slot orders, and the
general score lemmas come from `Conjectures.JeffriesHypertournaments`. That module uses balanced
blocks of length `(q^r r!)^(r-1)`; here the blocks have length `q^r (r!)^(r-1)`, as in
Section 2 of `proof.md`.

Main statements:

* `exists_dice_exact_polynomial`: there is `C : ℕ → ℕ` such that for all `n ≥ 1` and `r ≥ 2` some
  positive `F ≤ C r * n^r` has the following property. For every family of rank functions there are
  `n` dice with `F` faces, distinct labels with one label per die in each block of `n`
  consecutive integers, and the exact score formula. `F` does not depend on the rank functions.
* `jeffries_conjecture_6_27_polynomial`: with such an `F`, every family of weak orders on the sets of
  `2` to `r` players is realized by the order of the win counts.
* `core_exact`: the exact score formula for the dice built from any `Block`.
* `short_balance`: the short block is balanced on every arithmetic progression of layers.

The sections on the layout, the transfers, the switches and the scores restate those of
`Conjectures.JeffriesHypertournaments` for an abstract balanced block (`Block`).

See `results/jeffries-hypertournaments/FORMALIZATION.md`.
-/

namespace JeffriesHypertournamentsPolynomial

open Finset Polynomial JeffriesHypertournaments

/-! ## Abstract balanced blocks -/

/-- A balanced block for the setup `P`: `len` consecutive local indices, each carrying a member of
the family, such that every family member `x` occurs at the index `idx x`, and such that the
block is balanced on every arithmetic progression `s0 + c0 * z`. -/
structure Block {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} (P : Setup n r K) where
  len : ℕ
  len_pos : 0 < len
  fam : ℕ → Fam r K
  idx : Fam r K → ℕ
  idx_lt : ∀ x, idx x < len
  fam_idx : ∀ x, fam (idx x) = x
  balance : ∀ (σ : Equiv.Perm (Fin r)) (A : Finset (Fin n)), A.card ≤ r → ∀ i ∈ A, ∀ k : ℕ,
    k ≤ r - A.card → k ≤ r - 2 → ∀ s0 c0 : ℕ,
    (A.card : ℤ) * ∑ z ∈ range len,
        (if isLast (famKey P σ (fam z)) A i then ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ z ∈ range len, ((s0 + c0 * z : ℕ) : ℤ) ^ k

/-- Order key at local index `z` of a block with slot permutation `σ`. -/
def Block.key {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K}
    (B : Block P) (σ : Equiv.Perm (Fin r)) (z : ℕ) : Fin n → ℕ :=
  famKey P σ (B.fam z)

theorem Block.key_inj {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ}
    {P : Setup n r K} (B : Block P) (σ : Equiv.Perm (Fin r)) (z : ℕ) :
    Function.Injective (B.key σ z) :=
  famKey_inj P σ _

/-! ## The layout of all layers and the balanced baseline -/

section Layout

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- The baseline order key of layer `h` (regions of length `N`, one per scale). -/
noncomputable def baseKey (N h : ℕ) : Fin n → ℕ :=
  if 1 ≤ h / N ∧ h % N < h / N * (CC r * B.len) then
    (if (h % N) % (h / N) = 0 then
      B.key (sigmaOf P (h / N) ((h % N) / (h / N) / B.len))
        ((h % N) / (h / N) % B.len)
    else B.key 1 ((h % N) / (h / N) % B.len))
  else B.key 1 ((h % N) % B.len)

theorem baseKey_inj (N h : ℕ) : Function.Injective (baseKey B N h) := by
  unfold baseKey
  split_ifs <;> exact B.key_inj _ _

/-- Decoding a designated layer. -/
theorem baseKey_desig (N l p z : ℕ) (hl : 1 ≤ l) (hz : z < B.len) (hp : p < CC r)
    (hN : l * (CC r * B.len) ≤ N) :
    baseKey B N (l * (z + B.len * p) + N * l)
      = B.key (sigmaOf P l p) z := by
  have hD := B.len_pos
  have hx : z + B.len * p < CC r * B.len := by
    have : B.len * (p + 1) ≤ B.len * CC r := Nat.mul_le_mul_left _ hp
    rw [Nat.mul_succ] at this
    rw [mul_comm (CC r)]; omega
  have hy : l * (z + B.len * p) < l * (CC r * B.len) :=
    Nat.mul_lt_mul_of_pos_left hx (by omega)
  have hNpos : 0 < N := by
    have : 0 < l * (CC r * B.len) := by
      apply Nat.mul_pos (by omega); apply Nat.mul_pos _ hD
      unfold CC; have := P.hr; positivity
    omega
  have h1 : (l * (z + B.len * p) + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (l * (z + B.len * p) + N * l) % N = l * (z + B.len * p) := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : l * (z + B.len * p) % l = 0 := Nat.mul_mod_right _ _
  have h4 : l * (z + B.len * p) / l = z + B.len * p := by
    rw [Nat.mul_div_cancel_left _ (by omega)]
  have h5 : (z + B.len * p) / B.len = p := by
    rw [Nat.add_mul_div_left _ _ hD, Nat.div_eq_of_lt hz, zero_add]
  have h6 : (z + B.len * p) % B.len = z := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz]
  unfold baseKey
  rw [h1, h2, ite_eq_left ⟨hl, hy⟩, ite_eq_left h3, h4, h5, h6]

/-- Decoding a non-designated layer of the designated region. -/
theorem baseKey_off (N l ρ x : ℕ) (hl : 1 ≤ l) (hρ : ρ < l) (hρ0 : ρ ≠ 0)
    (hx : x < CC r * B.len) (hN : l * (CC r * B.len) ≤ N) :
    baseKey B N (ρ + l * x + N * l) = B.key 1 (x % B.len) := by
  have hy : ρ + l * x < l * (CC r * B.len) := by
    have : l * (x + 1) ≤ l * (CC r * B.len) := Nat.mul_le_mul_left _ hx
    rw [Nat.mul_succ] at this; omega
  have hNpos : 0 < N := by omega
  have h1 : (ρ + l * x + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt (by omega), zero_add]
  have h2 : (ρ + l * x + N * l) % N = ρ + l * x := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  have h3 : (ρ + l * x) % l = ρ := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hρ]
  have h4 : (ρ + l * x) / l = x := by
    rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hρ, zero_add]
  unfold baseKey
  rw [h1, h2, ite_eq_left ⟨hl, hy⟩, ite_eq_right (by rw [h3]; exact hρ0), h4]

/-- Decoding a plain layer. -/
theorem baseKey_plain (N l y : ℕ) (hy : y < N)
    (hcond : ¬ (1 ≤ l ∧ y < l * (CC r * B.len))) :
    baseKey B N (y + N * l) = B.key 1 (y % B.len) := by
  have hNpos : 0 < N := by omega
  have h1 : (y + N * l) / N = l := by
    rw [Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hy, zero_add]
  have h2 : (y + N * l) % N = y := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
  unfold baseKey
  rw [h1, h2, ite_eq_right hcond]

/-- **The baseline is balanced**: for every `A` of size `2 ≤ t ≤ r`, `i ∈ A` and
`k ≤ r - t`, the weighted number of layers in which `i` is last among `A` is
`1/t` of the total weight. -/
theorem baseline_balance (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (CC r * B.len) ≤ N)
    (A : Finset (Fin n)) (hA2 : 2 ≤ A.card) (hA : A.card ≤ r) (i : Fin n) (hi : i ∈ A)
    (k : ℕ) (hk : k ≤ r - A.card) :
    (A.card : ℤ) * ∑ h ∈ range (N * (LL r + 1)),
        (if isLast (baseKey B N h) A i then (h : ℤ) ^ k else 0)
      = ∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ k := by
  have hD : 0 < B.len := B.len_pos
  set Φ : ℕ → ℤ := fun h =>
    (A.card : ℤ) * (if isLast (baseKey B N h) A i then (h : ℤ) ^ k else 0) - (h : ℤ) ^ k
    with hΦ
  have hblock : ∀ (σ : Equiv.Perm (Fin r)) (s0 c0 : ℕ),
      (∀ z < B.len, baseKey B N (s0 + c0 * z) = B.key σ z) →
      ∑ z ∈ range (B.len), Φ (s0 + c0 * z) = 0 := by
    intro σ s0 c0 hkey
    have hb := B.balance σ A hA i hi k hk (by omega) s0 c0
    simp only [hΦ, sum_sub_distrib, ← mul_sum]
    rw [sub_eq_zero]
    rw [← hb]
    congr 1
    refine sum_congr rfl fun z hz => ?_
    rw [hkey z (mem_range.1 hz), Block.key]
  have hplainblocks : ∀ (s0 M : ℕ), (∀ u < M, ∀ z < B.len,
      baseKey B N (s0 + B.len * u + 1 * z) = B.key 1 z) →
      ∑ y ∈ range (B.len * M), Φ (s0 + y) = 0 := by
    intro s0 M hk
    rw [sum_range_mul_split]
    refine sum_eq_zero fun u hu => ?_
    have := hblock 1 (s0 + B.len * u) 1 (hk u (mem_range.1 hu))
    rw [← this]
    refine sum_congr rfl fun z _ => ?_
    congr 1; ring
  suffices hsum : ∑ h ∈ range (N * (LL r + 1)), Φ h = 0 by
    simp only [hΦ, sum_sub_distrib, ← mul_sum] at hsum
    linarith
  rw [sum_range_mul_split]
  refine sum_eq_zero fun l hl => ?_
  have hlL : l ≤ LL r := Nat.lt_succ_iff.1 (mem_range.1 hl)
  obtain ⟨Q, hQ⟩ := hDN
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · -- the initial region: plain blocks only
    have := hplainblocks 0 Q (by
      intro u hu z hz
      have hy : B.len * u + 1 * z < N := by
        rw [hQ]; have : B.len * (u + 1) ≤ B.len * Q := Nat.mul_le_mul_left _ hu
        rw [Nat.mul_succ] at this; omega
      have := baseKey_plain B N 0 (B.len * u + 1 * z) hy (by omega)
      rw [mul_zero, add_zero] at this
      rw [zero_add, this, one_mul, add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
    rw [← hQ] at this
    simpa using this
  · -- region of scale `l`
    have hlCD : l * (CC r * B.len) ≤ N :=
      le_trans (Nat.mul_le_mul_right _ hlL) hNbig
    have hdivrest : B.len ∣ N - l * (CC r * B.len) := by
      refine Nat.dvd_sub (⟨Q, hQ⟩) ?_
      exact Dvd.intro (l * CC r) (by ring)
    obtain ⟨Q', hQ'⟩ := hdivrest
    have hsplit : N = l * (CC r * B.len) + B.len * Q' := by omega
    rw [show range N = range (l * (CC r * B.len) + B.len * Q') by rw [← hsplit],
      sum_range_add]
    have hrest : ∑ y ∈ range (B.len * Q'), Φ (l * (CC r * B.len) + y + N * l) = 0 := by
      have := hplainblocks (l * (CC r * B.len) + N * l) Q' (by
        intro u hu z hz
        have hy : l * (CC r * B.len) + B.len * u + 1 * z < N := by
          have : B.len * (u + 1) ≤ B.len * Q' := Nat.mul_le_mul_left _ hu
          rw [Nat.mul_succ] at this; omega
        have := baseKey_plain B N l (l * (CC r * B.len) + B.len * u + 1 * z) hy (by omega)
        rw [show l * (CC r * B.len) + N * l + B.len * u + 1 * z
            = l * (CC r * B.len) + B.len * u + 1 * z + N * l by ring, this]
        congr 1
        rw [show l * (CC r * B.len) + B.len * u + 1 * z = z + B.len * (l * CC r + u) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun y _ => ?_
      congr 1; ring
    rw [hrest, add_zero]
    -- designated region: residues `ρ` modulo `l`, then pair intervals
    rw [sum_range_mul_split (fun y => Φ (y + N * l)) l (CC r * B.len), sum_comm]
    refine sum_eq_zero fun ρ hρ => ?_
    have hρl : ρ < l := mem_range.1 hρ
    rw [mul_comm (CC r) (B.len), sum_range_mul_split]
    refine sum_eq_zero fun p hp => ?_
    have hpC : p < CC r := mem_range.1 hp
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have := hblock (sigmaOf P l p) (l * (B.len * p) + N * l) l (by
        intro z hz
        rw [show l * (B.len * p) + N * l + l * z = l * (z + B.len * p) + N * l by ring]
        exact baseKey_desig B N l p z hl1 hz hpC hlCD)
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring
    · have := hblock 1 (ρ + l * (B.len * p) + N * l) l (by
        intro z hz
        have hx : z + B.len * p < CC r * B.len := by
          have : B.len * (p + 1) ≤ B.len * CC r := Nat.mul_le_mul_left _ hpC
          rw [Nat.mul_succ] at this; rw [mul_comm (CC r)]; omega
        rw [show ρ + l * (B.len * p) + N * l + l * z = ρ + l * (z + B.len * p) + N * l by ring,
          baseKey_off B N l ρ (z + B.len * p) hl1 hρl hρ0 hx hlCD, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hz])
      rw [← this]
      refine sum_congr rfl fun z _ => ?_
      congr 1; ring

end Layout

/-! ## Transfers -/

section Transfer

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- Local index (inside the pair interval) of the switching layer for `U`. -/
noncomputable def zU (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) : ℕ :=
  B.idx (cS P S, piU S i j U)

theorem zU_lt (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) :
    zU B S i j U < B.len :=
  B.idx_lt _

/-- The layer of the switch for `(S, i, j, U)` at scale `l + 1`. -/
noncomputable def hOf (N : ℕ) (S : Finset (Fin n)) (i j : Fin n) (U : Finset (Fin n)) (l : ℕ) :
    ℕ :=
  (l + 1) * (zU B S i j U + B.len * pIdx r S i j) + N * (l + 1)

/-- **Local configuration at a switching layer.** -/
theorem switch_config (N : ℕ) (hNbig : LL r * (CC r * B.len) ≤ N)
    (S : Finset (Fin n)) (hS : S.card ≤ r) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j)
    (U : Finset (Fin n)) (hU : U ⊆ (S.erase i).erase j) (l : ℕ) (hl : l < LL r) :
    let κ := baseKey B N (hOf B N S i j U l)
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ κ v < κ j)) ∧
    (∀ v, v ≠ i → v ≠ j → (κ v < κ i ↔ v ∈ U)) ∧
    ((if κ i < κ j then (1 : ℤ) else -1) =
      lam r (l + 1) * (if epsE S i j U then 1 else -1)) := by
  intro κ
  have hU' : ∀ u ∈ U, u ∈ S ∧ u ≠ i ∧ u ≠ j := by
    intro u hu
    have := hU hu
    simp only [mem_erase] at this
    exact ⟨this.2.2, this.2.1, this.1⟩
  -- the key is the family key of `(cS S, piU)` with the scale's slot permutation
  have hkey : κ = famKey P (sigmaOf P (l + 1) (pIdx r S i j)) (cS P S, piU S i j U) := by
    have h1 := baseKey_desig B N (l + 1) (pIdx r S i j) (zU B S i j U) (by omega)
      (zU_lt B S i j U) (pIdx_lt hS hi hj)
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
    simp only [κ, hOf]
    rw [h1, Block.key, zU, B.fam_idx]
  set σ := sigmaOf P (l + 1) (pIdx r S i j) with hσ
  set π := piU (r := r) S i j U
  -- values on `S` are zero and the key there is `π (slot)`
  have hval0 : ∀ v ∈ S, (P.num (val r (cS P S) (P.ι v)) : ℕ) = 0 := by
    intro v hv; rw [(val_cS_eq_zero_iff P S hS v).2 hv, P.num_zero]
  have hvalpos : ∀ v ∉ S, 1 ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) := by
    intro v hv
    by_contra h0
    have h0' : (P.num (val r (cS P S) (P.ι v)) : ℕ) = (P.num 0 : ℕ) := by rw [P.num_zero]; omega
    exact hv ((val_cS_eq_zero_iff P S hS v).1 (P.num.injective (Fin.ext h0')))
  have hkS : ∀ v ∈ S, κ v = (π (slot P σ (cS P S) v) : ℕ) := by
    intro v hv; rw [hkey, famKey, hval0 v hv, zero_mul, zero_add]
  have hkout : ∀ v ∉ S, r ≤ κ v := by
    intro v hv
    rw [hkey, famKey]
    have := hvalpos v hv
    have : 1 * r ≤ (P.num (val r (cS P S) (P.ι v)) : ℕ) * r := Nat.mul_le_mul_right _ this
    simp only at this ⊢
    omega
  have hkSlt : ∀ v ∈ S, κ v < r := by
    intro v hv; rw [hkS v hv]; exact Fin.isLt _
  -- slots
  have hrki : rk S i < r := lt_of_lt_of_le (rk_lt hi) hS
  have hrkj : rk S j < r := lt_of_lt_of_le (rk_lt hj) hS
  have hrk : ∀ v ∈ S, rk S v < r := fun v hv => lt_of_lt_of_le (rk_lt hv) hS
  have hslot : ∀ v (hv : v ∈ S), slot P σ (cS P S) v = σ ⟨rk S v, hrk v hv⟩ := by
    intro v hv
    unfold slot
    rw [ite_eq_left ((val_cS_eq_zero_iff P S hS v).2 hv)]
    congr 1
    exact Fin.ext (baseSlot_cS P S hS v hv)
  have hpd := pIdx_div hS hi hj
  have hσfix : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → σ ⟨rk S v, hrk v hv⟩ = ⟨rk S v, hrk v hv⟩ := by
    intro v hv hvi hvj
    rw [hσ, sigmaOf]
    split_ifs
    · apply Equiv.swap_apply_of_ne_of_ne
      · intro h; apply hvi; apply rk_inj hv hi
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.1]
      · intro h; apply hvj; apply rk_inj hv hj
        have := congrArg Fin.val h; simp only at this; rw [this, hpd.2]
    · rfl
  have hlam : lam r (l + 1) = 1 ∨ lam r (l + 1) = -1 := by
    unfold lam; rcases sg_cases (r - 1) (l + 1) with h | h <;> rw [h] <;> simp
  have hσi : σ ⟨rk S i, hrki⟩ = (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_left]
    · rfl
  have hσj : σ ⟨rk S j, hrkj⟩ = (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) := by
    rw [hσ, sigmaOf]
    split_ifs
    · have e1 : (⟨pIdx r S i j / r % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S i, hrki⟩ := Fin.ext hpd.1
      have e2 : (⟨pIdx r S i j % r, Nat.mod_lt _ (by have := P.hr; omega)⟩ : Fin r)
          = ⟨rk S j, hrkj⟩ := Fin.ext hpd.2
      rw [e1, e2, Equiv.swap_apply_right]
    · rfl
  -- categories
  have hrkij : rk S i ≠ rk S j := fun h => hij (rk_inj hi hj h)
  have hnotU : ∀ v ∈ S, v ∉ U → ¬ ∃ u ∈ U, rk S u = rk S v := by
    rintro v hv hvU ⟨u, hu, h⟩
    exact hvU (rk_inj (hU' u hu).1 hv h ▸ hu)
  have hiU : i ∉ U := fun h => (hU' i h).2.1 rfl
  have hjU : j ∉ U := fun h => (hU' j h).2.2 rfl
  have catU : ∀ u (hu : u ∈ U), cat S i j U ⟨rk S u, hrk u (hU' u hu).1⟩ = 0 := by
    intro u hu; unfold cat; rw [ite_eq_left ⟨u, hu, rfl⟩]
  have cati : cat S i j U ⟨rk S i, hrki⟩ = if epsE S i j U then 1 else 2 := by
    unfold cat; rw [ite_eq_right (hnotU i hi hiU), ite_eq_left rfl]
  have catj : cat S i j U ⟨rk S j, hrkj⟩ = if epsE S i j U then 2 else 1 := by
    unfold cat; rw [ite_eq_right (hnotU j hj hjU), ite_eq_right (Ne.symm hrkij), ite_eq_left rfl]
  have catR : ∀ v (hv : v ∈ S), v ≠ i → v ≠ j → v ∉ U → cat S i j U ⟨rk S v, hrk v hv⟩ = 3 := by
    intro v hv hvi hvj hvU
    unfold cat
    rw [ite_eq_right (hnotU v hv hvU), ite_eq_right (fun h => hvi (rk_inj hv hi h)),
      ite_eq_right (fun h => hvj (rk_inj hv hj h))]
  have hπlt : ∀ a b : Fin r, cat S i j U a < cat S i j U b → (π a : ℕ) < π b := by
    intro a b h
    have := (rankPerm_lt_iff (catKey S i j U) (catKey_inj S i j U) a b).2
      (by unfold catKey; exact (lex_lt_iff a.isLt b.isLt).2 (Or.inl h))
    exact this
  have hcati12 : 1 ≤ cat S i j U ⟨rk S i, hrki⟩ ∧ cat S i j U ⟨rk S i, hrki⟩ ≤ 2 := by
    rw [cati]; split_ifs <;> omega
  have hcatj12 : 1 ≤ cat S i j U ⟨rk S j, hrkj⟩ ∧ cat S i j U ⟨rk S j, hrkj⟩ ≤ 2 := by
    rw [catj]; split_ifs <;> omega
  -- keys of `i` and `j` are `π` of the two pair slots, in some order
  have hki : κ i = (π (σ ⟨rk S i, hrki⟩) : ℕ) := by rw [hkS i hi, hslot i hi]
  have hkj : κ j = (π (σ ⟨rk S j, hrkj⟩) : ℕ) := by rw [hkS j hj, hslot j hj]
  have hki' : κ i = (π (if lam r (l + 1) = -1 then ⟨rk S j, hrkj⟩ else ⟨rk S i, hrki⟩) : ℕ) := by
    rw [hki, hσi]
  have hkj' : κ j = (π (if lam r (l + 1) = -1 then ⟨rk S i, hrki⟩ else ⟨rk S j, hrkj⟩) : ℕ) := by
    rw [hkj, hσj]
  have hpair : ∀ (v : Fin n), v ∈ S → v ≠ i → v ≠ j →
      ((κ v < κ i ↔ v ∈ U) ∧ (κ v < κ j ↔ v ∈ U)) := by
    intro v hv hvi hvj
    have hkv : κ v = (π ⟨rk S v, hrk v hv⟩ : ℕ) := by rw [hkS v hv, hslot v hv, hσfix v hv hvi hvj]
    have hci : ∀ c : Fin r, 1 ≤ cat S i j U c → cat S i j U c ≤ 2 →
        ((π ⟨rk S v, hrk v hv⟩ : ℕ) < π c ↔ v ∈ U) := by
      intro c hc1 hc2
      by_cases hvU : v ∈ U
      · simp only [hvU, iff_true]
        apply hπlt; rw [catU v hvU]; omega
      · simp only [hvU, iff_false, not_lt]
        apply le_of_lt; apply hπlt; rw [catR v hv hvi hvj hvU]; omega
    rw [hkv, hki', hkj']
    split_ifs
    · exact ⟨hci _ hcatj12.1 hcatj12.2, hci _ hcati12.1 hcati12.2⟩
    · exact ⟨hci _ hcati12.1 hcati12.2, hci _ hcatj12.1 hcatj12.2⟩
  have hout : ∀ v, v ∉ S → (¬ κ v < κ i) ∧ (¬ κ v < κ j) := by
    intro v hv
    have := hkout v hv
    have := hkSlt i hi
    have := hkSlt j hj
    constructor <;> omega
  refine ⟨?_, ?_, ?_⟩
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · rw [(hpair v hv hvi hvj).1, (hpair v hv hvi hvj).2]
    · simp [(hout v hv).1, (hout v hv).2]
  · intro v hvi hvj
    by_cases hv : v ∈ S
    · exact (hpair v hv hvi hvj).1
    · simp only [(hout v hv).1, false_iff]
      exact fun h => hv (hU' v h).1
  · -- orientation
    have hpi : (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ ↔ epsE S i j U := by
      constructor
      · intro h
        by_contra he
        have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          apply hπlt; rw [cati, catj]; simp [he]
        omega
      · intro he; apply hπlt; rw [cati, catj]; simp [he]
    have hπne : (π ⟨rk S i, hrki⟩ : ℕ) ≠ π ⟨rk S j, hrkj⟩ := by
      intro h
      exact hrkij (congrArg Fin.val (π.injective (Fin.ext h)))
    rw [hki', hkj']
    rcases hlam with hl1 | hl1
    · have c1 : ¬ ((1 : ℤ) = -1) := by norm_num
      rw [hl1]
      simp only [c1, ↓reduceIte]
      by_cases he : epsE S i j U
      · simp [hpi.2 he, he]
      · have : ¬ (π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩ := fun h => he (hpi.1 h)
        simp [this, he]
    · rw [hl1]
      simp only [↓reduceIte]
      by_cases he : epsE S i j U
      · have : ¬ (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have := hpi.2 he; omega
        simp [this, he]
      · have : (π ⟨rk S j, hrkj⟩ : ℕ) < π ⟨rk S i, hrki⟩ := by
          have h' : ¬ ((π ⟨rk S i, hrki⟩ : ℕ) < π ⟨rk S j, hrkj⟩) := fun h => he (hpi.1 h)
          omega
        simp [this, he]

end Transfer

/-! ## All switches together -/

section Switches

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

noncomputable def hOfT (N : ℕ) (x : Tup n) : ℕ := hOf B N x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2

theorem hOfT_spec (N : ℕ) (hNbig : LL r * (CC r * B.len) ≤ N)
    {ρ : Finset (Fin n) → Fin n → ℕ} {x : Tup n} (hx : x ∈ insts n r ρ) :
    hOfT B N x / N = x.2.2.2.2 + 1 ∧
      hOfT B N x % N / (x.2.2.2.2 + 1) / B.len = pIdx r x.1 x.2.1 x.2.2.1 ∧
      hOfT B N x % N / (x.2.2.2.2 + 1) % B.len = zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1 ∧
      hOfT B N x < N * (LL r + 1) := by
  rw [mem_insts] at hx
  obtain ⟨⟨_, hS⟩, hl, hi, hj, _, _⟩ := hx
  have := desig_decode (B.len) (CC r) N (x.2.2.2.2 + 1) (pIdx r x.1 x.2.1 x.2.2.1)
    (zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1) B.len_pos (by omega) (zU_lt B _ _ _ _)
    (pIdx_lt hS hi hj) (le_trans (Nat.mul_le_mul_right _ (by omega)) hNbig)
  refine ⟨this.1, this.2.1, this.2.2.1, lt_of_lt_of_le this.2.2.2 ?_⟩
  exact Nat.mul_le_mul_left _ (by omega)

theorem hOfT_inj (N : ℕ) (hNbig : LL r * (CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) : Set.InjOn (hOfT B N) ↑(insts n r ρ) := by
  intro x hx y hy hxy
  have hx' := mem_insts.1 hx
  have hy' := mem_insts.1 hy
  have sx := hOfT_spec B N hNbig hx
  have sy := hOfT_spec B N hNbig hy
  rw [hxy] at sx
  have hl : x.2.2.2.2 = y.2.2.2.2 := by have := sx.1.symm.trans sy.1; omega
  rw [hl] at sx
  have hp : pIdx r x.1 x.2.1 x.2.2.1 = pIdx r y.1 y.2.1 y.2.2.1 := sx.2.1.symm.trans sy.2.1
  have hz : zU B x.1 x.2.1 x.2.2.1 x.2.2.2.1 = zU B y.1 y.2.1 y.2.2.1 y.2.2.2.1 :=
    sx.2.2.1.symm.trans sy.2.2.1
  have hz' := congrArg B.fam hz
  rw [zU, zU, B.fam_idx, B.fam_idx] at hz'
  simp only [Prod.mk.injEq] at hz'
  have hS : x.1 = y.1 := cS_inj P hx'.1.2 hy'.1.2 hz'.1
  obtain ⟨S, i, j, U, l⟩ := x
  obtain ⟨S', i', j', U', l'⟩ := y
  simp only at hS hl hp hz' hx' hy'
  subst hS hl
  have hd := pIdx_div hx'.1.2 hx'.2.2.1 hx'.2.2.2.1
  have hd' := pIdx_div hy'.1.2 hy'.2.2.1 hy'.2.2.2.1
  rw [hp] at hd
  have hii : i = i' := rk_inj hx'.2.2.1 hy'.2.2.1 (hd.1.symm.trans hd'.1)
  have hjj : j = j' := rk_inj hx'.2.2.2.1 hy'.2.2.2.1 (hd.2.symm.trans hd'.2)
  subst hii hjj
  have hUU : U = U' := by
    ext v
    by_cases hv : v ∈ (S.erase i).erase j
    · rw [memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U hx'.2.2.2.2.2 v hv,
        memU_iff S hx'.1.2 i j hx'.2.2.1 hx'.2.2.2.1 U' hy'.2.2.2.2.2 v hv, hz'.2]
    · exact ⟨fun h => absurd (hx'.2.2.2.2.2 h) hv, fun h => absurd (hy'.2.2.2.2.2 h) hv⟩
  rw [hUU]

/-- The final order key of layer `h`: the baseline, with the two players of a switch
interchanged at every switching layer. -/
noncomputable def finalKey (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) : Fin n → ℕ := by
  classical
  exact if hh : ∃ x ∈ insts n r ρ, hOfT B N x = h then
    (fun v => baseKey B N h (Equiv.swap hh.choose.2.1 hh.choose.2.2.1 v))
  else baseKey B N h

theorem finalKey_inj (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ) :
    Function.Injective (finalKey B N ρ h) := by
  unfold finalKey
  split_ifs
  · exact (baseKey_inj B N h).comp (Equiv.injective _)
  · exact baseKey_inj B N h

theorem finalKey_of_mem (N : ℕ) (hNbig : LL r * (CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ) :
    finalKey B N ρ (hOfT B N x) = fun v => baseKey B N (hOfT B N x) (Equiv.swap x.2.1 x.2.2.1 v) := by
  classical
  have hh : ∃ y ∈ insts n r ρ, hOfT B N y = hOfT B N x := ⟨x, hx, rfl⟩
  have hc := hh.choose_spec
  have heq : hh.choose = x := hOfT_inj B N hNbig ρ hc.1 hx hc.2
  unfold finalKey
  rw [dite_eq_left hh]
  simp only [heq]

theorem finalKey_of_not (N : ℕ) (ρ : Finset (Fin n) → Fin n → ℕ) (h : ℕ)
    (hh : ¬ ∃ x ∈ insts n r ρ, hOfT B N x = h) : finalKey B N ρ h = baseKey B N h := by
  classical
  unfold finalKey
  rw [dite_eq_right hh]

end Switches

/-! ## The effect of all switches, and the final scores -/

section Scores

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ} {P : Setup n r K} (B : Block P)

/-- The contribution of one switch to the score of `w` in the game `T`. -/
noncomputable def Eterm (N : ℕ) (T : Finset (Fin n)) (w : Fin n) (S : Finset (Fin n)) (i j : Fin n)
    (U : Finset (Fin n)) (l : ℕ) : ℤ :=
  (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0) *
    epsZ S i j U *
    (lam r (l + 1) * ∏ v ∈ (T.erase i).erase j,
      (((l + 1 : ℕ) : ℤ) * ((zU B S i j U + B.len * pIdx r S i j + N : ℕ) : ℤ) +
        if v ∈ U then 1 else 0))

theorem delta_inst (N : ℕ) (hNbig : LL r * (CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (x : Tup n) (hx : x ∈ insts n r ρ)
    (T : Finset (Fin n)) (w : Fin n) (hw : w ∈ T) :
    (contrib (finalKey B N ρ (hOfT B N x)) (hOfT B N x) T w : ℤ)
        - contrib (baseKey B N (hOfT B N x)) (hOfT B N x) T w
      = Eterm B N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have hx' := mem_insts.1 hx
  obtain ⟨S, i, j, U, l⟩ := x
  simp only at hx' ⊢
  obtain ⟨⟨_, hS⟩, hl, hi, hj, hρ, hU⟩ := hx'
  have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hρ
  rw [finalKey_of_mem B N hNbig ρ _ hx]
  obtain ⟨hadj, hpre, hori⟩ := switch_config B N hNbig S hS i j hi hj hij U hU l hl
  set κ := baseKey B N (hOfT B N (S, i, j, U, l))
  have hκ : κ = baseKey B N (hOf B N S i j U l) := rfl
  rw [contrib_swap_diff κ (baseKey_inj B N _) i j hij (by rw [hκ]; exact hadj) _ T w hw]
  have hprod : ∏ v ∈ (T.erase i).erase j, (((hOfT B N (S, i, j, U, l) : ℕ) : ℤ) +
        if κ v < κ i then 1 else 0)
      = ∏ v ∈ (T.erase i).erase j,
        (((l + 1 : ℕ) : ℤ) * ((zU B S i j U + B.len * pIdx r S i j + N : ℕ) : ℤ) +
          if v ∈ U then 1 else 0) := by
    refine prod_congr rfl fun v hv => ?_
    have hvj := ne_of_mem_erase hv
    have hvi := ne_of_mem_erase (mem_of_mem_erase hv)
    congr 1
    · simp only [hOfT, hOf]; push_cast; ring
    · rw [hκ]; simp only [hpre v hvi hvj]
  rw [hprod, show (if κ i < κ j then (1 : ℤ) else -1) = lam r (l + 1) * epsZ S i j U from by
    rw [hκ]; exact hori]
  unfold Eterm
  by_cases hT : i ∈ T ∧ j ∈ T
  · rw [ite_eq_left hT, ite_eq_left hT]
    by_cases hwi : w = i
    · subst hwi; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right hij]; ring
    · rw [ite_eq_right hwi, ite_eq_right hwi]
      by_cases hwj : w = j
      · rw [ite_eq_left hwj, ite_eq_left hwj]; ring
      · rw [ite_eq_right hwj, ite_eq_right hwj]; ring
  · rw [ite_eq_right hT, ite_eq_right hT]; ring

/-- Summing the switches of one ordered pair over the scales and the prefix sets. -/
theorem sum_U_l (N : ℕ) (hr : 2 ≤ r) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (S : Finset (Fin n)) (i j : Fin n) (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    ∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        (if U ⊆ (S.erase i).erase j then Eterm B N T w S i j U l else 0)
      = if T = S then
          (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
        else 0 := by
  have hTc := (mem_filter.1 hT).2
  set g : ℤ := if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0
  have hl : ∀ U : Finset (Fin n), ∑ l ∈ range (LL r), Eterm B N T w S i j U l
      = g * epsZ S i j U * ∏ v ∈ (T.erase i).erase j, (if v ∈ U then (1 : ℤ) else 0) := by
    intro U
    unfold Eterm
    rw [← mul_sum]
    by_cases hT' : i ∈ T ∧ j ∈ T
    · congr 1
      have hB : ((T.erase i).erase j).card < r - 1 := by
        rw [card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, hT'.2⟩), card_erase_of_mem hT'.1]
        omega
      exact sum_lam_prod (r - 1) _ hB _ _
    · simp only [g, ite_eq_right hT', zero_mul]
  simp_rw [sum_cond, hl]
  rw [← sum_filter, show (univ.filter fun U : Finset (Fin n) => U ⊆ (S.erase i).erase j)
      = ((S.erase i).erase j).powerset by ext U; simp]
  simp_rw [mul_assoc]
  rw [← mul_sum]
  simp_rw [epsZ_eq]
  rw [incl_excl]
  by_cases hT' : i ∈ T ∧ j ∈ T
  · have : ((T.erase i).erase j = (S.erase i).erase j) ↔ T = S := by
      constructor
      · intro h
        ext v
        by_cases hvi : v = i
        · subst hvi; simp [hi, hT'.1]
        · by_cases hvj : v = j
          · subst hvj; simp [hj, hT'.2]
          · have := congrArg (v ∈ ·) h
            simpa [hvi, hvj] using this
      · rintro rfl; rfl
    by_cases hTS : T = S
    · rw [ite_eq_left (this.2 hTS), ite_eq_left hTS, mul_one]
    · rw [ite_eq_right (fun h => hTS (this.1 h)), ite_eq_right hTS, mul_zero]
  · simp only [g, ite_eq_right hT', zero_mul, ite_self]

/-- **Net effect of all switches** on the score of `w` in the game `T`. -/
theorem sum_Eterm (N : ℕ) (hr : 2 ≤ r) (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n))
    (hT : T ∈ games n r) (w : Fin n) :
    ∑ x ∈ insts n r ρ, Eterm B N T w x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2
      = ∑ i ∈ T, ∑ j ∈ T, (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) := by
  unfold insts
  rw [sum_filter]
  simp only [sum_product]
  have hstep : ∀ S ∈ games n r, ∀ i j : Fin n,
      (∑ U : Finset (Fin n), ∑ l ∈ range (LL r),
        if (i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i ∧ U ⊆ (S.erase i).erase j) then
          Eterm B N T w S i j U l else 0)
      = if i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i then
          (if T = S then
            (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0)) else 0)
          else 0) else 0 := by
    intro S hS i j
    by_cases hc : i ∈ S ∧ j ∈ S ∧ ρ S j < ρ S i
    · rw [ite_eq_left hc]
      have hij : i ≠ j := by rintro rfl; exact lt_irrefl _ hc.2.2
      rw [← sum_U_l B N hr T hT w S i j hc.1 hc.2.1 hij]
      refine sum_congr rfl fun U _ => sum_congr rfl fun l _ => ?_
      by_cases hU : U ⊆ (S.erase i).erase j
      · rw [ite_eq_left ⟨hc.1, hc.2.1, hc.2.2, hU⟩, ite_eq_left hU]
      · rw [ite_eq_right (fun h => hU h.2.2.2), ite_eq_right hU]
    · rw [ite_eq_right hc]
      refine sum_eq_zero fun U _ => sum_eq_zero fun l _ => ?_
      rw [ite_eq_right (fun h => hc ⟨h.1, h.2.1, h.2.2.1⟩)]
  rw [sum_congr rfl (fun S hS => sum_congr rfl (fun i _ => sum_congr rfl
    (fun j _ => hstep S hS i j)))]
  rw [sum_eq_single T]
  · simp only [ite_true]
    have e1 : ∀ i j : Fin n, (if i ∈ T ∧ j ∈ T ∧ ρ T j < ρ T i then
        (if i ∈ T ∧ j ∈ T then ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0)
        else 0) = if i ∈ T then (if j ∈ T then (if ρ T j < ρ T i then
          ((if w = i then 1 else 0) - (if w = j then 1 else 0) : ℤ) else 0) else 0) else 0 := by
      intro i j
      by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
    simp_rw [e1, sum_cond]
    rw [sum_ite_mem, univ_inter]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_ite_mem, univ_inter]
  · intro S _ hST
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    simp [Ne.symm hST]
  · intro h; exact absurd hT h

theorem score_final_eq (N : ℕ) (hr : 2 ≤ r) (hNbig : LL r * (CC r * B.len) ≤ N)
    (ρ : Finset (Fin n) → Fin n → ℕ) (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n)
    (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (finalKey B N ρ h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ) + delta ρ T w := by
  rw [← sub_eq_iff_eq_add', ← sum_sub_distrib]
  rw [← sum_subset (s₁ := (insts n r ρ).image (hOfT B N))]
  · rw [sum_image (hOfT_inj B N hNbig ρ)]
    rw [sum_congr rfl (fun x hx => delta_inst B N hNbig ρ x hx T w hw)]
    exact sum_Eterm B N hr ρ T hT w
  · intro h hh
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hh
    exact mem_range.2 (hOfT_spec B N hNbig hx).2.2.2
  · intro h _ hnot
    rw [finalKey_of_not B N ρ h (fun ⟨x, hx, hxh⟩ => hnot (mem_image.2 ⟨x, hx, hxh⟩)), sub_self]

/-- Expansion of the baseline score: it depends on `w ∈ T` only through `|T|`. -/
theorem base_expand (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (CC r * B.len) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w : Fin n) (hw : w ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1) := by
  have hTc := (mem_filter.1 hT).2
  have e1 : ∀ h, (contrib (baseKey B N h) h T w : ℤ)
      = ∑ t ∈ (T.erase w).powerset,
          (if isLast (baseKey B N h) (insert w t) w then (h : ℤ) ^ ((T.erase w).card - t.card)
            else 0) := by
    intro h
    unfold contrib
    push_cast
    rw [show (∏ v ∈ T.erase w, ((h : ℤ) + if baseKey B N h v < baseKey B N h w then 1 else 0))
        = ∏ v ∈ T.erase w, ((if baseKey B N h v < baseKey B N h w then (1 : ℤ) else 0) + (h : ℤ))
        from prod_congr rfl (fun v _ => add_comm _ _), prod_add]
    refine sum_congr rfl fun t ht => ?_
    have htw := mem_powerset.1 ht
    rw [prod_boole, prod_const, card_sdiff_of_subset htw]
    have hiff : (∀ v ∈ t, baseKey B N h v < baseKey B N h w) ↔
        isLast (baseKey B N h) (insert w t) w := by
      unfold isLast
      constructor
      · intro hh v hv hvw
        rcases mem_insert.1 hv with rfl | hv'
        · exact absurd rfl hvw
        · exact hh v hv'
      · intro hh v hv
        exact hh v (mem_insert_of_mem hv) (ne_of_mem_erase (htw hv))
    by_cases hl : isLast (baseKey B N h) (insert w t) w
    · rw [ite_eq_left (hiff.2 hl), ite_eq_left hl, one_mul]
    · rw [ite_eq_right (fun h' => hl (hiff.1 h')), ite_eq_right hl, zero_mul]
  rw [sum_congr rfl (fun h _ => e1 h), sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have htw := mem_powerset.1 ht
  have hwt : w ∉ t := fun h => (mem_erase.1 (htw h)).1 rfl
  have hcardA : (insert w t).card = t.card + 1 := card_insert_of_notMem hwt
  have hct : t.card ≤ (T.erase w).card := card_le_card htw
  have hTe : (T.erase w).card = T.card - 1 := card_erase_of_mem hw
  apply Int.eq_ediv_of_mul_eq_right (by positivity)
  rcases Nat.eq_zero_or_pos t.card with h0 | hpos
  · rw [card_eq_zero.1 h0]
    simp only [card_empty, Nat.cast_zero, zero_add, one_mul, Nat.sub_zero]
    refine sum_congr rfl fun h _ => ?_
    have : isLast (baseKey B N h) (insert w ∅) w := by
      intro v hv hvw; simp at hv; exact absurd hv hvw
    rw [ite_eq_left this]
  · have hb := baseline_balance B N hr hDN hNbig (insert w t) (by omega) (by omega) w
      (mem_insert_self w t) ((T.erase w).card - t.card) (by omega)
    rw [hcardA] at hb
    push_cast at hb
    exact hb

theorem base_sym (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (CC r * B.len) ≤ N) (T : Finset (Fin n)) (hT : T ∈ games n r)
    (w w' : Fin n) (hw : w ∈ T) (hw' : w' ∈ T) :
    ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w : ℤ)
      = ∑ h ∈ range (N * (LL r + 1)), (contrib (baseKey B N h) h T w' : ℤ) := by
  rw [base_expand B N hr hDN hNbig T hT w hw, base_expand B N hr hDN hNbig T hT w' hw']
  have hc : (T.erase w).card = (T.erase w').card := by
    rw [card_erase_of_mem hw, card_erase_of_mem hw']
  set W : ℕ → ℤ := fun u => (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - u)) /
    (u + 1) with hW
  have e1 : ∀ t ∈ (T.erase w).powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w).card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => rfl
  have e2 : ∀ t ∈ (T.erase w').powerset,
      (∑ h ∈ range (N * (LL r + 1)), (h : ℤ) ^ ((T.erase w').card - t.card)) / (t.card + 1)
        = W t.card := fun t _ => by rw [hW, hc]
  rw [sum_congr rfl e1, sum_congr rfl e2, sum_powerset_apply_card, sum_powerset_apply_card, hc]

/-- **Core theorem** for a fixed field: the exact win counts of the constructed dice. -/
theorem core_exact (N : ℕ) (hr : 2 ≤ r) (hDN : B.len ∣ N)
    (hNbig : LL r * (CC r * B.len) ≤ N) (ρ : Finset (Fin n) → Fin n → ℕ)
    (T : Finset (Fin n)) (hT : T ∈ games n r) (w : Fin n) (hw : w ∈ T) :
    (wins (fun v (a : Fin (N * (LL r + 1))) => labN (finalKey B N ρ) v a) T w : ℤ) * T.card
      = ((N * (LL r + 1) : ℕ) : ℤ) ^ T.card
        + T.card * (((T.filter (fun j => ρ T j < ρ T w)).card : ℤ)
          - (T.filter (fun i => ρ T w < ρ T i)).card) := by
  set F := N * (LL r + 1)
  set lab : Fin n → Fin F → ℕ := fun v a => labN (finalKey B N ρ) v a
  set b := ∑ h ∈ range F, (contrib (baseKey B N h) h T w : ℤ)
  have hwin : ∀ w' ∈ T, (wins lab T w' : ℤ) = b + delta ρ T w' := by
    intro w' hw'
    rw [wins_eq_sum (finalKey B N ρ) T w' hw']
    push_cast
    rw [score_final_eq B N hr hNbig ρ T hT w' hw', base_sym B N hr hDN hNbig T hT w' w hw' hw]
  have hsum := sum_wins lab (fun v a w b h => (labN_inj _ (finalKey_inj B N ρ) v w a b h).1) T
    ⟨w, hw⟩
  have hsumZ : ∑ w' ∈ T, (wins lab T w' : ℤ) = (F : ℤ) ^ T.card := by exact_mod_cast hsum
  rw [sum_congr rfl hwin, sum_add_distrib, sum_delta, add_zero, sum_const, nsmul_eq_mul] at hsumZ
  rw [hwin w hw, ← delta_eq ρ T w hw, ← hsumZ]
  ring

end Scores
/-! ## The short block -/

section Short

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n r : ℕ}

/-- The players of a setup with `n + r` points: the last `r` points are auxiliary. -/
def players (Q : Setup (n + r) r K) : Setup n r K where
  ι v := Q.ι (Fin.castAdd r v)
  ι_inj := Q.ι_inj.comp (Fin.castAdd_injective n r)
  ι_ne _ := Q.ι_ne _
  num := Q.num
  num_zero := Q.num_zero
  hr := Q.hr

/-- The values of the polynomial with coefficient vector `c` at the `r` auxiliary points. -/
def auxVal (Q : Setup (n + r) r K) (c : Fin r → K) : Fin r → K :=
  fun j => val r c (Q.ι (Fin.natAdd n j))

theorem auxVal_bijective (Q : Setup (n + r) r K) : Function.Bijective (auxVal Q) := by
  classical
  refine Finite.surjective_iff_bijective.1 fun w => ?_
  let A : Finset (Fin (n + r)) := univ.map (Fin.natAddEmb n)
  have hA : A.card ≤ r := by simp [A]
  obtain ⟨c, hc⟩ := Φ_surj Q A hA
    (fun v => Fin.addCases (fun _ => 0) (fun j => w j) v.1)
  refine ⟨c, funext fun j => ?_⟩
  have h := congrFun hc ⟨Fin.natAdd n j, by simp [A]⟩
  simpa [Φ, auxVal] using h

/-- Coefficient vectors are numbered by the base-`q` integer whose digits are the numbers of the
values at the auxiliary points. -/
noncomputable def coeffIdx (Q : Setup (n + r) r K) : (Fin r → K) ≃ Fin (Fintype.card K ^ r) :=
  ((Equiv.ofBijective _ (auxVal_bijective Q)).trans (Equiv.arrowCongr (Equiv.refl _) Q.num)).trans
    finFunctionFinEquiv

theorem coeffIdx_val (Q : Setup (n + r) r K) (c : Fin r → K) :
    (coeffIdx Q c : ℕ)
      = ∑ j : Fin r, (Q.num (val r c (Q.ι (Fin.natAdd n j))) : ℕ) * Fintype.card K ^ (j : ℕ) := by
  simp [coeffIdx, auxVal]

theorem card_perm_fin (r : ℕ) : Fintype.card (Equiv.Perm (Fin r)) = r.factorial := by
  simp [Fintype.card_perm]

/-- A numbering of the permutations of the `r` slots. -/
noncomputable def permIdx (r : ℕ) : Equiv.Perm (Fin r) ≃ Fin r.factorial :=
  Fintype.equivFinOfCardEq (card_perm_fin r)

/-- The permutation at index `e`: its number is the digit-sum class of `e`. -/
noncomputable def permAt (r e : ℕ) : Equiv.Perm (Fin r) :=
  (permIdx r).symm ⟨cls r.factorial (r - 1) e, cls_lt r.factorial_pos _ _⟩

/-- Fixed polynomial: Prouhet's classes replace the indicator that `i` is last by the share of
`i` in the maximum. -/
theorem sum_perm (P : Setup n r K) (σ : Equiv.Perm (Fin r)) (c : Fin r → K) (A : Finset (Fin n))
    (i : Fin n) (hi : i ∈ A) (k : ℕ) (hk : k < r - 1) (s d : ℕ) :
    ∑ e ∈ range (r.factorial ^ (r - 1)),
        (if isLast (famKey P σ (c, permAt r e)) A i then ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = G P A ⟨i, hi⟩ (Φ P A c) *
          ∑ e ∈ range (r.factorial ^ (r - 1)), ((s + d * e : ℕ) : ℚ) ^ k := by
  set m := r.factorial with hm
  have hm0 : 0 < m := r.factorial_pos
  set R := range (m ^ (r - 1))
  set T := ∑ e ∈ R, ((s + d * e : ℕ) : ℚ) ^ k
  let clsF : ℕ → Fin m := fun z => ⟨cls m (r - 1) z, cls_lt hm0 _ _⟩
  -- the weights of every class have vanishing sums against the power
  have hwt : ∀ a : Fin m, ∑ e ∈ R, (wt m (r - 1) a e : ℚ) * ((s + d * e : ℕ) : ℚ) ^ k = 0 := by
    intro a
    have hexp : ∀ e : ℕ, (wt m (r - 1) a e : ℚ) * ((s + d * e : ℕ) : ℚ) ^ k
        = ∑ j ∈ range (k + 1), ((d : ℚ) ^ j * (s : ℚ) ^ (k - j) * (k.choose j : ℚ)) *
            ((wt m (r - 1) a e * (e : ℤ) ^ j : ℤ) : ℚ) := by
      intro e
      push_cast
      rw [add_comm (s : ℚ), add_pow, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      ring
    simp_rw [hexp]
    rw [sum_comm]
    refine sum_eq_zero fun j hj => ?_
    rw [← mul_sum, ← Int.cast_sum,
      prouhet hm0 (r - 1) j a (by have := mem_range.1 hj; omega) a.isLt]
    simp
  have hclass : ∀ a : Fin m, (m : ℚ) * ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k = T := by
    intro a
    have h := hwt a
    simp only [wt, Int.cast_sub, Int.cast_one, sub_mul, one_mul, sum_sub_distrib] at h
    rw [sub_eq_zero] at h
    rw [mul_sum, sum_filter]
    refine Eq.trans (sum_congr rfl fun e _ => ?_) h
    by_cases hz : cls m (r - 1) e = a
    · have : clsF e = a := Fin.ext hz
      simp [this, hz]
    · have : ¬ clsF e = a := fun h' => hz (congrArg Fin.val h')
      simp [this, hz]
  have hfib : ∑ e ∈ R,
        (if isLast (famKey P σ (c, permAt r e)) A i then ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = ∑ a : Fin m, if isLast (famKey P σ (c, (permIdx r).symm a)) A i then
          ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k else 0 := by
    rw [← sum_fiberwise R clsF]
    refine sum_congr rfl fun a _ => ?_
    have hk' : ∀ e ∈ R.filter (fun e => clsF e = a), permAt r e = (permIdx r).symm a := by
      intro e he
      rw [← (mem_filter.1 he).2]; rfl
    by_cases hl : isLast (famKey P σ (c, (permIdx r).symm a)) A i
    · rw [ite_eq_left hl]
      exact sum_congr rfl fun e he => by rw [hk' e he, ite_eq_left hl]
    · rw [ite_eq_right hl]
      exact sum_eq_zero fun e he => by rw [hk' e he, ite_eq_right hl]
  have hmQ : (m : ℚ) ≠ 0 := by exact_mod_cast hm0.ne'
  apply mul_left_cancel₀ hmQ
  have hcount : (m : ℚ) * G P A ⟨i, hi⟩ (Φ P A c) = _ := (count_perm P σ c A i hi).symm
  rw [hfib, mul_sum, ← mul_assoc, hcount]
  have : ∀ a : Fin m, (m : ℚ) * (if isLast (famKey P σ (c, (permIdx r).symm a)) A i then
        ∑ e ∈ R with clsF e = a, ((s + d * e : ℕ) : ℚ) ^ k else 0)
      = (if isLast (famKey P σ (c, (permIdx r).symm a)) A i then 1 else 0) * T := by
    intro a
    split_ifs
    · rw [hclass a, one_mul]
    · simp
  rw [sum_congr rfl (fun a _ => this a), ← sum_mul,
    Equiv.sum_comp (permIdx r).symm
      (fun π => if isLast (famKey P σ (c, π)) A i then (1 : ℚ) else 0), sum_boole]

/-- The share of the maximum is equivariant under exchanging two players. -/
theorem G_swap (P : Setup n r K) (A : Finset (Fin n)) (i i' : A) (w : A → K) :
    G P A i (fun v => w (Equiv.swap i i' v)) = G P A i' w := by
  unfold G
  simp only [Equiv.swap_apply_left]
  have hc : (∀ v : A, (P.num (w (Equiv.swap i i' v)) : ℕ) ≤ P.num (w i')) ↔
      ∀ v : A, (P.num (w v) : ℕ) ≤ P.num (w i') :=
    (Equiv.swap i i').forall_congr_right (q := fun v => (P.num (w v) : ℕ) ≤ P.num (w i'))
  have hcard : (univ.filter (fun v : A => w (Equiv.swap i i' v) = w i')).card
      = (univ.filter (fun v : A => w v = w i')).card := by
    refine card_nbij' (Equiv.swap i i') (Equiv.swap i i') ?_ ?_ ?_ ?_
    · intro v hv; simpa using hv
    · intro v hv; simpa using hv
    · intro v _; simp
    · intro v _; simp
  simp only [hc, hcard]

/-- The factor belonging to one choice in the expansion of a power of
`a + ∑ j, u j * (digit j)`: the constant `a`, or the term of one digit. -/
def factor (Q : Setup (n + r) r K) (a : ℚ) (u : Fin r → ℚ) (y : Fin (n + r) → K) :
    Option (Fin r) → ℚ
  | none => a
  | some j => u j * ((Q.num (y (Fin.natAdd n j)) : ℕ) : ℚ)

/-- For one monomial in at most `r - |A|` digits, all members of `A` have the same weighted share
of the maximum: the values on `A` and at the auxiliary points of the monomial are independent
and uniform. -/
theorem monomial_symm (Q : Setup (n + r) r K) (A : Finset (Fin n)) (i i' : A) (k : ℕ)
    (hk : A.card + k ≤ r) (a : ℚ) (u : Fin r → ℚ) (p : Fin k → Option (Fin r)) :
    ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t)
      = ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t) := by
  classical
  let pt : Option (Fin r) → Fin (n + r) := fun o => o.elim (Fin.castAdd r i.1) (Fin.natAdd n)
  let D : Finset (Fin (n + r)) := A.map (Fin.castAddEmb r) ∪ univ.image (fun t => pt (p t))
  have hD : D.card ≤ r := by
    refine (card_union_le _ _).trans ?_
    rw [card_map]
    have : (univ.image (fun t => pt (p t))).card ≤ k := card_image_le.trans (by simp)
    omega
  have hAD : ∀ v ∈ A, Fin.castAdd r v ∈ D := fun v hv =>
    mem_union_left _ (mem_map.2 ⟨v, hv, rfl⟩)
  have hpD : ∀ t, pt (p t) ∈ D := fun t => mem_union_right _ (mem_image.2 ⟨t, mem_univ _, rfl⟩)
  -- extension of a function on `D` by zero
  let W : (D → K) → Fin (n + r) → K := fun w x => if h : x ∈ D then w ⟨x, h⟩ else 0
  have hW : ∀ c, ∀ x ∈ D, W (Φ Q D c) x = val r c (Q.ι x) := by
    intro c x hx; simp [W, hx, Φ]
  let H : A → (D → K) → ℚ := fun a' w =>
    G (players Q) A a' (fun v => W w (Fin.castAdd r v)) * ∏ t, factor Q a u (W w) (p t)
  have hH : ∀ a' : A, ∀ c, G (players Q) A a' (Φ (players Q) A c) *
        ∏ t, factor Q a u (fun x => val r c (Q.ι x)) (p t) = H a' (Φ Q D c) := by
    intro a' c
    simp only [H]
    congr 1
    · congr 1
      funext v
      rw [hW c _ (hAD v v.2)]; rfl
    · refine prod_congr rfl fun t _ => ?_
      have := hpD t
      rcases hpt : p t with _ | j
      · rfl
      · rw [hpt] at this
        have hj : Fin.natAdd n j ∈ D := this
        simp only [factor]
        rw [hW c _ hj]
  simp_rw [hH]
  rw [sum_uniform Q D hD (H i), sum_uniform Q D hD (H i')]
  congr 1
  let e : D := ⟨Fin.castAdd r i.1, hAD _ i.2⟩
  let e' : D := ⟨Fin.castAdd r i'.1, hAD _ i'.2⟩
  rw [← Equiv.sum_comp (Equiv.arrowCongr (Equiv.swap e e') (Equiv.refl K)) (H i)]
  refine sum_congr rfl fun w _ => ?_
  have hWs : ∀ x : D, W ((Equiv.arrowCongr (Equiv.swap e e') (Equiv.refl K)) w) x
      = W w (Equiv.swap e e' x) := by
    intro x; simp [W, Equiv.arrowCongr]
  simp only [H]
  congr 1
  · rw [← G_swap (players Q) A i i']
    congr 1
    funext v
    rw [hWs ⟨Fin.castAdd r v, hAD v v.2⟩]
    congr 1
    by_cases h1 : v = i
    · subst h1
      rw [Equiv.swap_apply_left, Equiv.swap_apply_left]
    · by_cases h2 : v = i'
      · subst h2
        rw [Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h
          exact h1 (Subtype.ext (Fin.castAdd_injective n r (congrArg Subtype.val h)))
        · intro h
          exact h2 (Subtype.ext (Fin.castAdd_injective n r (congrArg Subtype.val h)))
  · refine prod_congr rfl fun t _ => ?_
    have := hpD t
    rcases hpt : p t with _ | j
    · rfl
    · rw [hpt] at this
      have hj : Fin.natAdd n j ∈ D := this
      simp only [factor]
      have hne : ∀ v : Fin n, Fin.natAdd n j ≠ Fin.castAdd r v := by
        intro v h
        have := congrArg Fin.val h
        simp only [Fin.val_natAdd, Fin.val_castAdd] at this
        omega
      rw [hWs ⟨Fin.natAdd n j, hj⟩, Equiv.swap_apply_of_ne_of_ne]
      · exact fun h => hne _ (congrArg Subtype.val h)
      · exact fun h => hne _ (congrArg Subtype.val h)

/-- Fixed digit part `e`: averaged over all polynomials, every member of `A` has the share
`1/|A|` of the maximum, also against the `k`-th powers of the layer indices, `|A| + k ≤ r`. -/
theorem sum_coeff (Q : Setup (n + r) r K) (A : Finset (Fin n)) (i : A) (k : ℕ)
    (hk : A.card + k ≤ r) (s d : ℕ) :
    (A.card : ℚ) * ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ c : Fin r → K, ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
  classical
  let u : Fin r → ℚ := fun j => (d : ℚ) * (Fintype.card K : ℚ) ^ (j : ℕ)
  have hpow : ∀ c : Fin r → K, ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ p : Fin k → Option (Fin r),
          ∏ t, factor Q s u (fun x => val r c (Q.ι x)) (p t) := by
    intro c
    have h1 : ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ)
        = ∑ o : Option (Fin r), factor Q s u (fun x => val r c (Q.ι x)) o := by
      rw [Fintype.sum_option, coeffIdx_val]
      push_cast
      rw [mul_sum]
      simp only [factor, u]
      congr 1
      refine sum_congr rfl fun j _ => ?_
      ring
    rw [h1, sum_pow', Fintype.piFinset_univ]
  have hsym : ∀ i' : A, ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
    intro i'
    simp_rw [hpow, mul_sum]
    rw [sum_comm, sum_comm (s := (univ : Finset (Fin r → K)))]
    exact sum_congr rfl fun p _ => monomial_symm Q A i' i k hk s u p
  have hall : (A.card : ℚ) * ∑ c : Fin r → K, G (players Q) A i (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k
      = ∑ i' : A, ∑ c : Fin r → K, G (players Q) A i' (Φ (players Q) A c) *
        ((s + d * (coeffIdx Q c : ℕ) : ℕ) : ℚ) ^ k := by
    rw [sum_congr rfl (fun i' _ => hsym i'), sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
  rw [hall, sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← sum_mul, sum_G_over_i (players Q) A ⟨i.1, i.2⟩, one_mul]

/-- Length of the short block. -/
def shortLen (r : ℕ) (K : Type*) [Fintype K] : ℕ :=
  Fintype.card K ^ r * r.factorial ^ (r - 1)

/-- The family member at local index `z = b + q^r e`. -/
noncomputable def shortFam (Q : Setup (n + r) r K) (z : ℕ) : Fam r K :=
  ((coeffIdx Q).symm ⟨z % Fintype.card K ^ r, Nat.mod_lt _ (pow_pos Fintype.card_pos _)⟩,
    permAt r (z / Fintype.card K ^ r))

theorem shortFam_add (Q : Setup (n + r) r K) (c : Fin r → K) (e : ℕ) :
    shortFam Q ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) = (c, permAt r e) := by
  have hb := (coeffIdx Q c).isLt
  unfold shortFam
  refine Prod.ext ?_ ?_
  · simp only
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp only [Nat.add_mul_mod_self_left]; exact Nat.mod_eq_of_lt hb)
  · simp only
    rw [Nat.add_mul_div_left _ _ (pow_pos Fintype.card_pos _), Nat.div_eq_of_lt hb, zero_add]

theorem permAt_permIdx (hr : 2 ≤ r) (π : Equiv.Perm (Fin r)) : permAt r (permIdx r π) = π := by
  unfold permAt
  rw [Equiv.symm_apply_eq]
  exact Fin.ext (cls_of_lt _ _ (by omega) (Fin.isLt _))

/-- A sum over the short block as a double sum over the digit part and the polynomials. -/
theorem sum_short {M : Type*} [AddCommMonoid M] (Q : Setup (n + r) r K) (f : ℕ → M) :
    ∑ z ∈ range (shortLen r K), f z
      = ∑ e ∈ range (r.factorial ^ (r - 1)), ∑ c : Fin r → K,
          f ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) := by
  rw [shortLen, sum_range_mul_split]
  refine sum_congr rfl fun e _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun b => f (b + Fintype.card K ^ r * e)),
    ← Equiv.sum_comp (coeffIdx Q)]

/-- **Balance of the short block.** -/
theorem short_balance (Q : Setup (n + r) r K) (hr : 2 ≤ r) (σ : Equiv.Perm (Fin r))
    (A : Finset (Fin n)) (hA : A.card ≤ r) (i : Fin n) (hi : i ∈ A) (k : ℕ)
    (hk : k ≤ r - A.card) (hk2 : k ≤ r - 2) (s0 c0 : ℕ) :
    (A.card : ℤ) * ∑ z ∈ range (shortLen r K),
        (if isLast (famKey (players Q) σ (shortFam Q z)) A i then
          ((s0 + c0 * z : ℕ) : ℤ) ^ k else 0)
      = ∑ z ∈ range (shortLen r K), ((s0 + c0 * z : ℕ) : ℤ) ^ k := by
  have hQ : (A.card : ℚ) * ∑ z ∈ range (shortLen r K),
        (if isLast (famKey (players Q) σ (shortFam Q z)) A i then
          ((s0 + c0 * z : ℕ) : ℚ) ^ k else 0)
      = ∑ z ∈ range (shortLen r K), ((s0 + c0 * z : ℕ) : ℚ) ^ k := by
    rw [sum_short Q, sum_short Q]
    simp_rw [shortFam_add]
    have e1 : ∀ b e : ℕ, s0 + c0 * (b + Fintype.card K ^ r * e)
        = (s0 + c0 * b) + (c0 * Fintype.card K ^ r) * e := fun b e => by ring
    have e2 : ∀ b e : ℕ, s0 + c0 * (b + Fintype.card K ^ r * e)
        = (s0 + c0 * Fintype.card K ^ r * e) + c0 * b := fun b e => by ring
    rw [sum_comm]
    have h1 : ∀ c : Fin r → K, ∑ e ∈ range (r.factorial ^ (r - 1)),
          (if isLast (famKey (players Q) σ (c, permAt r e)) A i then
            ((s0 + c0 * ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) : ℕ) : ℚ) ^ k else 0)
        = ∑ e ∈ range (r.factorial ^ (r - 1)),
            G (players Q) A ⟨i, hi⟩ (Φ (players Q) A c) *
              ((s0 + c0 * ((coeffIdx Q c : ℕ) + Fintype.card K ^ r * e) : ℕ) : ℚ) ^ k := by
      intro c
      simp_rw [e1]
      rw [sum_perm (players Q) σ c A i hi k (by omega), mul_sum]
    rw [sum_congr rfl (fun c _ => h1 c), sum_comm, mul_sum]
    refine sum_congr rfl fun e _ => ?_
    simp_rw [e2]
    exact sum_coeff Q A ⟨i, hi⟩ k (by omega) _ _
  exact_mod_cast hQ

/-- The short block: `q^r (r!)^(r-1)` layers for a field with `q` elements. -/
noncomputable def shortBlock (Q : Setup (n + r) r K) (hr : 2 ≤ r) : Block (players Q) where
  len := shortLen r K
  len_pos := Nat.mul_pos (pow_pos Fintype.card_pos _) (pow_pos r.factorial_pos _)
  fam := shortFam Q
  idx x := (coeffIdx Q x.1 : ℕ) + Fintype.card K ^ r * (permIdx r x.2 : ℕ)
  idx_lt x := by
    have h1 := (coeffIdx Q x.1).isLt
    have h2 : (permIdx r x.2 : ℕ) + 1 ≤ r.factorial ^ (r - 1) :=
      le_trans (permIdx r x.2).isLt (Nat.le_self_pow (by omega) _)
    have h3 := Nat.mul_le_mul_left (Fintype.card K ^ r) h2
    rw [Nat.mul_succ] at h3
    unfold shortLen
    omega
  fam_idx x := by rw [shortFam_add, permAt_permIdx hr]
  balance := short_balance Q hr

end Short

/-! ## The face count -/

section Main

/-- The constant `C(r)` in the bound `F ≤ C(r) n^r`. -/
def constC (r : ℕ) : ℕ :=
  LL r * CC r * ((2 * (r + 1)) ^ r * r.factorial ^ (r - 1)) * (LL r + 1)

/-- The number of faces: `(L + 1) L r^2` short blocks over the field with
`2^(⌊log₂ (n + r)⌋ + 1)` elements. -/
def faces (n r : ℕ) : ℕ :=
  LL r * CC r * ((2 ^ (Nat.log 2 (n + r) + 1)) ^ r * r.factorial ^ (r - 1)) * (LL r + 1)

theorem faces_pos (n r : ℕ) (hr : 2 ≤ r) : 0 < faces n r := by
  have h1 : 0 < LL r := by
    have : 2 ^ 1 ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    unfold LL; omega
  have h2 : 0 < CC r := by unfold CC; positivity
  unfold faces
  positivity

theorem faces_le (n r : ℕ) (hn : 1 ≤ n) : faces n r ≤ constC r * n ^ r := by
  have hq : 2 ^ (Nat.log 2 (n + r) + 1) ≤ 2 * (r + 1) * n := by
    have := Nat.pow_log_le_self 2 (x := n + r) (by omega)
    rw [pow_succ]
    nlinarith [Nat.mul_le_mul_left r hn]
  have h := Nat.pow_le_pow_left hq r
  calc faces n r ≤ LL r * CC r * ((2 * (r + 1) * n) ^ r * r.factorial ^ (r - 1)) * (LL r + 1) := by
        unfold faces; gcongr
    _ = constC r * n ^ r := by unfold constC; rw [mul_pow]; ring

/-- **Exact scores with polynomially many faces.** There is a function `C` such that for all
`n ≥ 1` and `r ≥ 2` some positive `F ≤ C(r) n^r` works for every family of rank functions `ρ S`:
there are `n` dice with `F` faces each, face `a` of every die labelled from the block
`n*a+1, …, n*a+n`, all labels distinct, such that in every game `S` of `2` to `r` players the
number of winning tuples of `i ∈ S` is
`F^s/s + #{j ∈ S : j ranked below i} - #{j ∈ S : j ranked above i}`, `s = |S|`. -/
theorem exists_dice_exact_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ ρ : Finset (Fin n) → Fin n → ℕ, ∃ lab : Fin n → Fin F → ℕ,
        (∀ v (a : Fin F), n * (a : ℕ) + 1 ≤ lab v a ∧ lab v a ≤ n * (a : ℕ) + n) ∧
        (∀ v (a : Fin F) w b, lab v a = lab w b → v = w ∧ a = b) ∧
        ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S,
          (wins lab S i : ℤ) * S.card
            = (F : ℤ) ^ S.card
              + S.card * (((S.filter (fun j => ρ S j < ρ S i)).card : ℤ)
                - (S.filter (fun j => ρ S i < ρ S j)).card) := by
  refine ⟨constC, fun n r hn hr => ⟨faces n r, faces_pos n r hr, faces_le n r hn, fun ρ => ?_⟩⟩
  set B := shortBlock (fieldSetup (n + r) r (by omega)) hr
  set N := LL r * CC r * B.len
  have hF : faces n r = N * (LL r + 1) := by
    simp only [faces, N, B, shortBlock, shortLen]
    rw [card_gf _ (by omega)]
  have hDN : B.len ∣ N := Dvd.intro_left _ rfl
  have hNbig : LL r * (CC r * B.len) ≤ N := by rw [← mul_assoc]
  rw [hF]
  refine ⟨fun v a => labN (finalKey B N ρ) v a, ?_, ?_, ?_⟩
  · intro v a
    have := pos_lt (finalKey B N ρ a) v
    simp only [labN]
    omega
  · intro v a w b h
    have := labN_inj _ (finalKey_inj B N ρ) v w a b h
    exact ⟨this.1, Fin.ext this.2⟩
  · intro S h2 hr' i hi
    exact core_exact B N hr hDN hNbig ρ S (mem_filter.2 ⟨mem_univ _, h2, hr'⟩) i hi

/-- **Jeffries's Conjecture 6.27 for all sizes `2..r`, with polynomially many faces.** There is a
function `C` such that for all `n ≥ 1` and `r ≥ 2` some positive `F ≤ C(r) n^r` works for every
prescription of a weak order (`R S i j` says that `i` ranks at most as high as `j`) on each set
`S` of `2..r` players: there are `n` dice with `F` faces each and pairwise distinct positive
integer labels such that `wins S i ≤ wins S j ↔ R S i j` for all `i j ∈ S`. -/
theorem jeffries_conjecture_6_27_polynomial :
    ∃ C : ℕ → ℕ, ∀ n r : ℕ, 1 ≤ n → 2 ≤ r → ∃ F : ℕ, 0 < F ∧ F ≤ C r * n ^ r ∧
      ∀ R : Finset (Fin n) → Fin n → Fin n → Prop,
        (∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r →
          (∀ i ∈ S, ∀ j ∈ S, R S i j ∨ R S j i) ∧
          (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, R S i j → R S j k → R S i k)) →
        ∃ lab : Fin n → Fin F → ℕ,
          (∀ v a, 0 < lab v a) ∧
          (∀ v a w b, lab v a = lab w b → v = w ∧ a = b) ∧
          ∀ S : Finset (Fin n), 2 ≤ S.card → S.card ≤ r → ∀ i ∈ S, ∀ j ∈ S,
            (wins lab S i ≤ wins lab S j ↔ R S i j) := by
  classical
  obtain ⟨C, hC⟩ := exists_dice_exact_polynomial
  refine ⟨C, fun n r hn hr => ?_⟩
  obtain ⟨F, hF, hFC, hdice⟩ := hC n r hn hr
  refine ⟨F, hF, hFC, fun R hR => ?_⟩
  -- the rank of `i` in `S` is the number of members ranked at most as high
  set ρ : Finset (Fin n) → Fin n → ℕ := fun S i => (S.filter (fun k => R S k i)).card with hρ
  obtain ⟨lab, hbd, hinj, hform⟩ := hdice ρ
  refine ⟨lab, fun v a => by have := (hbd v a).1; omega, hinj, fun S h2 hr' i hi j hj => ?_⟩
  have hs : (0 : ℤ) < S.card := by exact_mod_cast (show 0 < S.card by omega)
  have hord : wins lab S j < wins lab S i ↔ ρ S j < ρ S i := by
    rw [← shift_lt_iff S (ρ S) j i hj, ← Int.ofNat_lt, ← mul_lt_mul_iff_left₀ hs,
      hform S h2 hr' i hi, hform S h2 hr' j hj, add_lt_add_iff_left, mul_lt_mul_iff_right₀ hs]
  obtain ⟨htot, htr⟩ := hR S h2 hr'
  rw [← not_lt, hord]
  constructor
  · intro h
    by_contra hab
    refine h (card_lt_card ((ssubset_iff_of_subset fun k hk => ?_).2 ⟨i, ?_, ?_⟩))
    · simp only [mem_filter] at hk ⊢
      exact ⟨hk.1, htr k hk.1 j hj i hi hk.2 ((htot i hi j hj).resolve_left hab)⟩
    · simp only [mem_filter]; exact ⟨hi, (htot i hi i hi).elim id id⟩
    · simp only [mem_filter, not_and]; exact fun _ => hab
  · intro hab
    refine not_lt.2 (card_le_card fun k hk => ?_)
    simp only [mem_filter] at hk ⊢
    exact ⟨hk.1, htr k hk.1 i hi j hj hk.2 hab⟩

end Main

end JeffriesHypertournamentsPolynomial
