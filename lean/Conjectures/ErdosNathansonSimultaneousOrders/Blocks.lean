import Conjectures.ErdosNathansonSimultaneousOrders.Reservoir

/-!
# Disjoint representations in the random set before enforcing the Sidon condition

The candidate tuples are split into `⌈2 (log z) ^ 3⌉` blocks supported on disjoint intervals,
so that the blocks are independent.
-/

namespace ErdosNathansonSimultaneousOrders

open MeasureTheory Filter Finset
open scoped ENNReal

/-- The `k`-th candidate of the progression of the `i`-th free entry in block `b`. -/
def bkEntry (q n Z δ b : ℕ) (r : ℕ) (i k : ℕ) : ℕ :=
  Z + (b * (n + 1) + i + 1) * δ + (r + q - (Z + (b * (n + 1) + i + 1) * δ) % q) % q + q * k

/-- The candidate tuple of block `b` with free indices `k`; the last entry is forced by the sum. -/
def bkTuple {n : ℕ} (q z δ b : ℕ) (r : Fin (n + 1) → ℕ) {h : ℕ} (k : Fin n → Fin h) :
    Fin (n + 1) → ℕ :=
  Fin.snoc (fun i : Fin n => bkEntry q n (z / (n + 1)) δ b (r i.castSucc) i (k i))
    (z - ∑ i : Fin n, bkEntry q n (z / (n + 1)) δ b (r i.castSucc) i (k i))

lemma bkEntry_bounds {q n Z δ b r i k h : ℕ} (hq : 0 < q) (hk : k < h) (hh : q * h ≤ δ) :
    Z + (b * (n + 1) + i + 1) * δ ≤ bkEntry q n Z δ b r i k ∧
      bkEntry q n Z δ b r i k < Z + (b * (n + 1) + i + 1) * δ + δ := by
  unfold bkEntry
  have h1 := Nat.mod_lt (r + q - (Z + (b * (n + 1) + i + 1) * δ) % q) hq
  have h2 : q * (k + 1) ≤ q * h := Nat.mul_le_mul_left q hk
  rw [Nat.mul_add, Nat.mul_one] at h2
  omega

lemma bkEntry_mod {q n Z δ b r i k : ℕ} (hq : 0 < q) : bkEntry q n Z δ b r i k % q = r % q := by
  unfold bkEntry
  rw [Nat.add_mul_mod_self_left]
  set a := Z + (b * (n + 1) + i + 1) * δ
  have h1 := Nat.mod_lt a hq
  rw [Nat.add_mod_mod]
  have h2 : a + (r + q - a % q) = r + q * (a / q + 1) := by
    have := Nat.mod_add_div a q
    rw [Nat.mul_add, Nat.mul_one]
    omega
  rw [h2, Nat.add_mul_mod_self_left]

/-- The size conditions making the block construction work. -/
structure BlockOK (q n z δ L h : ℕ) : Prop where
  hq : 0 < q
  hn : 3 ≤ n
  hh : q * h ≤ δ
  hδ : n + 1 < δ
  hL : 8 * (n + 1) ^ 3 * L * δ ≤ z
  hz : 4 * (n + 1) ≤ z

section Blocks

variable {q n z δ L h : ℕ} (ok : BlockOK q n z δ L h) (r : Fin (n + 1) → ℕ)
include ok

lemma bk_facts {b : ℕ} (hb : b < L) (k : Fin n → Fin h) :
    (∀ i : Fin n, z / (n + 1) + (b * (n + 1) + i + 1) * δ ≤ bkTuple q z δ b r k i.castSucc ∧
      bkTuple q z δ b r k i.castSucc < z / (n + 1) + (b * (n + 1) + i + 1) * δ + δ) ∧
    ∑ i, bkTuple q z δ b r k i = z ∧
    bkTuple q z δ b r k (Fin.last n) + (∑ i : Fin n, (b * (n + 1) + i + 1)) * δ
      ≤ z / (n + 1) + z % (n + 1) ∧
    z / (n + 1) + z % (n + 1) <
      bkTuple q z δ b r k (Fin.last n) + (∑ i : Fin n, (b * (n + 1) + i + 1) + n) * δ ∧
    (∀ i, z ≤ 2 * (n + 1) * bkTuple q z δ b r k i ∧
      (n + 1) * bkTuple q z δ b r k i ≤ 2 * z) := by
  set Z := z / (n + 1) with hZ
  set σ := ∑ i : Fin n, (b * (n + 1) + i + 1) with hσ
  set a : Fin n → ℕ := fun i => bkEntry q n Z δ b (r i.castSucc) i (k i) with ha
  have hab : ∀ i : Fin n, Z + (b * (n + 1) + i + 1) * δ ≤ a i ∧
      a i < Z + (b * (n + 1) + i + 1) * δ + δ :=
    fun i => bkEntry_bounds ok.hq (k i).2 ok.hh
  have hc : ∀ i : Fin n, bkTuple q z δ b r k i.castSucc = a i := fun i => by
    simp [bkTuple, ha, hZ]
  have hl : bkTuple q z δ b r k (Fin.last n) = z - ∑ i, a i := by simp [bkTuple, ha, hZ]
  have hS1 : n * Z + σ * δ ≤ ∑ i, a i := by
    have := sum_le_sum (s := univ) fun i _ => (hab i).1
    simpa [sum_add_distrib, ← sum_mul, hσ] using this
  have hS2 : ∑ i, a i + n ≤ n * Z + σ * δ + n * δ := by
    have := sum_le_sum (s := univ) fun i _ => Nat.succ_le_of_lt (hab i).2
    simpa [Nat.succ_eq_add_one, sum_add_distrib, ← sum_mul, hσ, add_assoc] using this
  have hsmall : ∀ i : Fin n, b * (n + 1) + i + 2 ≤ L * (n + 1) := by
    intro i
    have h1 : (b + 1) * (n + 1) ≤ L * (n + 1) := Nat.mul_le_mul_right _ hb
    rw [Nat.add_mul, Nat.one_mul] at h1
    have := i.2
    omega
  have hσle : σ + n ≤ 2 * ((n + 1) * (n + 1) * L) := by
    have h1 : σ ≤ n * (L * (n + 1)) := by
      have := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
        (show b * (n + 1) + (i : ℕ) + 1 ≤ L * (n + 1) by have := hsmall i; omega)
      simpa [hσ] using this
    have h2 : n * (L * (n + 1)) ≤ (n + 1) * (n + 1) * L := by
      rw [show (n + 1) * (n + 1) * L = (n + 1) * (L * (n + 1)) by ring]
      exact Nat.mul_le_mul_right _ (Nat.le_succ n)
    have h3 : n ≤ (n + 1) * (n + 1) * L :=
      le_trans (by nlinarith) (Nat.le_mul_of_pos_right _ (by omega : 0 < L))
    omega
  have hbig : 4 * (n + 1) * ((σ + n) * δ) ≤ z := by
    refine le_trans ?_ ok.hL
    calc 4 * (n + 1) * ((σ + n) * δ)
        ≤ 4 * (n + 1) * ((2 * ((n + 1) * (n + 1) * L)) * δ) := by gcongr
      _ = 8 * (n + 1) ^ 3 * L * δ := by ring
  have hdm := Nat.div_add_mod z (n + 1)
  have hmod : z % (n + 1) < n + 1 := Nat.mod_lt z (Nat.succ_pos n)
  rw [← hZ] at hdm
  have hzz : (n + 1) * Z = n * Z + Z := by ring
  have h4 := ok.hz
  have hsub : 4 * ((σ + n) * δ) ≤ Z + 1 := by
    have h1 : (n + 1) * (4 * ((σ + n) * δ)) < (n + 1) * (Z + 1) := by
      calc (n + 1) * (4 * ((σ + n) * δ)) = 4 * (n + 1) * ((σ + n) * δ) := by ring
        _ ≤ z := hbig
        _ < (n + 1) * (Z + 1) := by
          rw [show (n + 1) * (Z + 1) = (n + 1) * Z + (n + 1) by ring]; omega
    exact (Nat.lt_of_mul_lt_mul_left h1).le
  have hZ4 : 4 ≤ Z := by
    rw [hZ, Nat.le_div_iff_mul_le (Nat.succ_pos n)]; omega
  have hZn : n + 1 ≤ z := by omega
  have hsplit : (σ + n) * δ = σ * δ + n * δ := by ring
  have hzdecomp : z = n * Z + Z + z % (n + 1) := by omega
  have hX : (σ + n) * δ ≤ Z := by omega
  have hSz : ∑ i, a i ≤ z := by omega
  have hlast1 : bkTuple q z δ b r k (Fin.last n) + σ * δ ≤ Z + z % (n + 1) := by
    rw [hl]; omega
  have hlast2 : Z + z % (n + 1) < bkTuple q z δ b r k (Fin.last n) + (σ + n) * δ := by
    have hn := ok.hn
    rw [hl]; omega
  refine ⟨fun i => by rw [hc]; exact hab i, ?_, hlast1, hlast2, fun i => ?_⟩
  · rw [Fin.sum_univ_castSucc, hl]
    simp only [hc]
    omega
  · induction i using Fin.lastCases with
    | last =>
      have hn := ok.hn
      have h1 : Z ≤ bkTuple q z δ b r k (Fin.last n) + (σ + n) * δ := by omega
      have h2 : bkTuple q z δ b r k (Fin.last n) ≤ Z + z % (n + 1) := by omega
      have h3 := ok.hz
      have hZbig : n + 1 ≤ Z + 1 := by
        have : n + 1 ≤ Z + 1 := by
          have : 4 ≤ Z + 1 := by omega
          have h5 : n * 1 ≤ σ * δ := by
            refine Nat.mul_le_mul ?_ (by have := ok.hδ; omega)
            have := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
              (show 1 ≤ b * (n + 1) + (i : ℕ) + 1 by omega)
            simpa [hσ] using this
          have h6 : n * δ ≤ σ * δ := Nat.mul_le_mul_right _ (by
            have := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
              (show 1 ≤ b * (n + 1) + (i : ℕ) + 1 by omega)
            simpa [hσ] using this)
          have h7 : n * (n + 2) ≤ n * δ := Nat.mul_le_mul_left _ ok.hδ
          have h8 : n + 2 ≤ n * (n + 2) := Nat.le_mul_of_pos_left _ (by omega)
          omega
        exact this
      set x := bkTuple q z δ b r k (Fin.last n)
      have h4x : 3 * Z ≤ 4 * x + 1 := by omega
      refine ⟨?_, ?_⟩
      · have : (n + 1) * (3 * Z) ≤ (n + 1) * (4 * x + 1) := Nat.mul_le_mul_left _ h4x
        have e1 : (n + 1) * (3 * Z) = 3 * ((n + 1) * Z) := by ring
        have e2 : (n + 1) * (4 * x + 1) = 4 * ((n + 1) * x) + (n + 1) := by ring
        have e3 : 2 * (n + 1) * x = 2 * ((n + 1) * x) := by ring
        have e4 : (n + 1) * 4 ≤ (n + 1) * Z := Nat.mul_le_mul_left _ hZ4
        have e5 : z % (n + 1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt z (Nat.succ_pos n))
        omega
      · have : (n + 1) * x ≤ (n + 1) * (Z + z % (n + 1)) := Nat.mul_le_mul_left _ h2
        rw [Nat.mul_add] at this
        have h5 : (n + 1) * (z % (n + 1)) ≤ (n + 1) * n := Nat.mul_le_mul_left _
          (Nat.le_of_lt_succ (Nat.mod_lt z (Nat.succ_pos n)))
        have h6 : (n + 1) * n ≤ z := by
          refine le_trans ?_ ok.hL
          have hδ := ok.hδ
          have hL1 : 1 ≤ L := by omega
          calc (n + 1) * n ≤ (n + 1) * δ := Nat.mul_le_mul_left _ (by omega)
            _ ≤ 8 * (n + 1) ^ 3 * L * δ := by
              refine Nat.mul_le_mul_right _ ?_
              calc n + 1 = 1 * (n + 1) ^ 1 * 1 := by ring
                _ ≤ 8 * (n + 1) ^ 3 * L := Nat.mul_le_mul
                  (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))) hL1
        omega
    | cast i =>
      rw [hc]
      obtain ⟨h1, h2⟩ := hab i
      have h3 : (b * (n + 1) + i + 2) * δ ≤ (L * (n + 1)) * δ :=
        Nat.mul_le_mul_right _ (hsmall i)
      have h4 : a i ≤ Z + (L * (n + 1)) * δ := by
        have e : (b * (n + 1) + i + 2) * δ = (b * (n + 1) + i + 1) * δ + δ := by ring
        exact h2.le.trans (by rw [add_assoc, ← e]; exact Nat.add_le_add_left h3 _)
      have h5 : (n + 1) * ((L * (n + 1)) * δ) ≤ z := by
        refine le_trans ?_ ok.hL
        rw [show (n + 1) * ((L * (n + 1)) * δ) = (n + 1) ^ 2 * L * δ by ring]
        refine Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ ?_)
        calc (n + 1) ^ 2 ≤ (n + 1) ^ 3 := Nat.pow_le_pow_right (by omega) (by omega)
          _ ≤ 8 * (n + 1) ^ 3 := by omega
      have h6 : (n + 1) * a i ≤ (n + 1) * Z + z := by
        refine (Nat.mul_le_mul_left _ h4).trans ?_
        rw [Nat.mul_add]; omega
      refine ⟨?_, by omega⟩
      have h7 : (n + 1) * Z ≤ (n + 1) * a i := Nat.mul_le_mul_left _ (by omega)
      have e : 2 * (n + 1) * a i = 2 * ((n + 1) * a i) := by ring
      have h8 := ok.hz
      have h9 : (n + 1) * 1 ≤ (n + 1) * Z := Nat.mul_le_mul_left _ (by omega)
      have e5 : z % (n + 1) ≤ n := Nat.le_of_lt_succ (Nat.mod_lt z (Nat.succ_pos n))
      omega

/-- Entries at different positions or from different blocks are different. -/
lemma bk_distinct {b b' : ℕ} (hb : b < L) (hb' : b' < L) (k k' : Fin n → Fin h) (i j : Fin (n + 1))
    (he : bkTuple q z δ b r k i = bkTuple q z δ b' r k' j) : b = b' ∧ i = j := by
  have F := bk_facts ok r hb k
  have F' := bk_facts ok r hb' k'
  have hmod : z % (n + 1) < n + 1 := Nat.mod_lt z (Nat.succ_pos n)
  have hδ := ok.hδ
  have hn := ok.hn
  have key : ∀ (c c' : ℕ) (hc : c < L) (hc' : c' < L) (k k' : Fin n → Fin h) (i : Fin n),
      bkTuple q z δ c r k i.castSucc ≠ bkTuple q z δ c' r k' (Fin.last n) := by
    intro c c' hc hc' k k' i h
    have G := bk_facts ok r hc k
    have G' := bk_facts ok r hc' k'
    have h1 := (G.1 i).1
    have h2 := G'.2.2.1
    have h3 : 1 * δ ≤ (b * 0 + (c * (n + 1) + i + 1)) * δ :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : 1 * δ ≤ (∑ i : Fin n, (c' * (n + 1) + i + 1)) * δ := by
      refine Nat.mul_le_mul_right _ ?_
      have := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ =>
        (show 1 ≤ c' * (n + 1) + (i : ℕ) + 1 by omega)
      simp at this
      omega
    simp only [Nat.mul_zero, Nat.zero_add, Nat.one_mul] at h3 h4
    omega
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | cast j => exact (key b' b hb' hb k' k j he.symm).elim
    | last =>
      refine ⟨?_, rfl⟩
      have gap : ∀ (c c' : ℕ) (hc : c < L) (hc' : c' < L) (k k' : Fin n → Fin h), c < c' →
          bkTuple q z δ c' r k' (Fin.last n) < bkTuple q z δ c r k (Fin.last n) := by
        intro c c' hc hc' k k' hcc
        have G := bk_facts ok r hc k
        have G' := bk_facts ok r hc' k'
        have h1 := G.2.2.2.1
        have h2 := G'.2.2.1
        have h3 : (∑ i : Fin n, (c * (n + 1) + i + 1) + n) * δ ≤
            (∑ i : Fin n, (c' * (n + 1) + i + 1)) * δ := by
          refine Nat.mul_le_mul_right _ ?_
          have h4 : ∀ i : Fin n, c * (n + 1) + i + 1 + 1 ≤ c' * (n + 1) + i + 1 := by
            intro i
            have : (c + 1) * (n + 1) ≤ c' * (n + 1) := Nat.mul_le_mul_right _ hcc
            rw [Nat.add_mul, Nat.one_mul] at this
            omega
          have := sum_le_sum (s := (univ : Finset (Fin n))) fun i _ => h4 i
          rw [sum_add_distrib] at this
          simpa using this
        omega
      rcases lt_trichotomy b b' with h1 | h1 | h1
      · exact absurd he (gap b b' hb hb' k k' h1).ne'
      · exact h1
      · exact absurd he (gap b' b hb' hb k' k h1).ne
  | cast i =>
    induction j using Fin.lastCases with
    | last => exact (key b b' hb hb' k k' i he).elim
    | cast j =>
      have h1 := F.1 i
      have h2 := F'.1 j
      rw [he] at h1
      have hidx : b * (n + 1) + i + 1 = b' * (n + 1) + j + 1 := by
        have aux : ∀ s t : ℕ, z / (n + 1) + s * δ < z / (n + 1) + t * δ + δ → s ≤ t := by
          intro s t h
          have : s * δ < (t + 1) * δ := by rw [Nat.add_mul, Nat.one_mul]; omega
          exact Nat.lt_succ_iff.1 (Nat.lt_of_mul_lt_mul_right this)
        exact le_antisymm (aux _ _ (by omega)) (aux _ _ (by omega))
      have hi := i.2
      have hj := j.2
      have hbb : b = b' := by
        have e : ∀ c (i : ℕ), i < n → (c * (n + 1) + i) / (n + 1) = c := by
          intro c i hi
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.succ_pos n),
            Nat.div_eq_of_lt (by omega), Nat.zero_add]
        rw [← e b i hi, ← e b' j hj]
        congr 1; omega
      subst hbb
      exact ⟨rfl, by congr 1; exact Fin.ext (by omega)⟩

lemma bk_injective {b : ℕ} (hb : b < L) (k : Fin n → Fin h) :
    Function.Injective (bkTuple q z δ b r k) :=
  fun i j he => (bk_distinct ok r hb hb k k i j he).2

lemma bk_isRep {R : Set ℕ} (hr : z ≡ ∑ i, r i [MOD q]) {b : ℕ} (hb : b < L)
    (k : Fin n → Fin h) (hR : ∀ i, bkTuple q z δ b r k i ∈ R) :
    IsRep R q r z (bkTuple q z δ b r k) := by
  have F := bk_facts ok r hb k
  have hfirst : ∀ i : Fin n, bkTuple q z δ b r k i.castSucc % q = r i.castSucc % q := fun i => by
    simp only [bkTuple, Fin.snoc_castSucc]
    exact bkEntry_mod ok.hq
  refine ⟨bk_injective ok r hb k, hR, fun i => ?_, F.2.1⟩
  induction i using Fin.lastCases with
  | cast i => exact hfirst i
  | last =>
    have h1 : ∑ i, bkTuple q z δ b r k i ≡ ∑ i, r i [MOD q] := by rw [F.2.1]; exact hr
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (f := r)] at h1
    have h2 : ∑ i : Fin n, bkTuple q z δ b r k i.castSucc ≡ ∑ i : Fin n, r i.castSucc [MOD q] :=
      by
        unfold Nat.ModEq
        rw [sum_nat_mod, sum_nat_mod univ q fun i : Fin n => r i.castSucc]
        exact congrArg (· % q) (sum_congr rfl fun i _ => hfirst i)
    exact Nat.ModEq.add_left_cancel h2 h1

/-- Number of second tuples agreeing with a given one on the positions `U`. -/
lemma bk_agree_card {b : ℕ} (hb : b < L) (k : Fin n → Fin h) (U : Finset (Fin (n + 1)))
    (hU : U ≠ univ) :
    ((univ : Finset (Fin n → Fin h)).filter fun k' =>
      ∀ i ∈ U, bkTuple q z δ b r k' i = bkTuple q z δ b r k i).card ≤ h ^ (n - U.card) := by
  classical
  have hh0 : 0 < h := by
    have hn := ok.hn
    exact Nat.pos_of_ne_zero fun h0 => by
      subst h0; exact (k ⟨0, by omega⟩).elim0
  have hentry : ∀ (k' : Fin n → Fin h) (i : Fin n),
      bkTuple q z δ b r k' i.castSucc = bkTuple q z δ b r k i.castSucc → k' i = k i := by
    intro k' i he
    simp only [bkTuple, Fin.snoc_castSucc, bkEntry] at he
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left ok.hq (Nat.add_left_cancel he))
  -- a set of free coordinates which determines the tuple
  have key : ∀ W : Finset (Fin n), W.card ≤ n - U.card →
      (∀ k₁ k₂ : Fin n → Fin h,
        (∀ i ∈ U, bkTuple q z δ b r k₁ i = bkTuple q z δ b r k i) →
        (∀ i ∈ U, bkTuple q z δ b r k₂ i = bkTuple q z δ b r k i) →
        (∀ i ∈ W, k₁ i = k₂ i) → k₁ = k₂) →
      ((univ : Finset (Fin n → Fin h)).filter fun k' =>
        ∀ i ∈ U, bkTuple q z δ b r k' i = bkTuple q z δ b r k i).card ≤ h ^ (n - U.card) := by
    intro W hW hdet
    refine le_trans ?_ (Nat.pow_le_pow_right hh0 hW)
    have : (univ : Finset (W → Fin h)).card = h ^ W.card := by
      rw [card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← this]
    refine card_le_card_of_injOn (fun k' (i : W) => k' i) (fun _ _ => mem_univ _) ?_
    intro k₁ h1 k₂ h2 he
    exact hdet k₁ k₂ (mem_filter.1 h1).2 (mem_filter.1 h2).2
      (fun i hi => congrFun he ⟨i, hi⟩)
  set V : Finset (Fin n) := univ.filter fun i => i.castSucc ∈ U with hV
  have hVU : V.map Fin.castSuccEmb = U.erase (Fin.last n) := by
    ext j
    induction j using Fin.lastCases with
    | last => simp [Fin.castSucc_ne_last]
    | cast j => simp [hV, Fin.castSucc_ne_last]
  have hVc : V.card = (U.erase (Fin.last n)).card := by rw [← hVU, card_map]
  by_cases hlast : Fin.last n ∈ U
  · have hUc : U.card = V.card + 1 := by rw [hVc, card_erase_add_one hlast]
    have hVne : V ≠ univ := by
      intro hv
      refine hU (eq_univ_iff_forall.2 fun j => ?_)
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast j =>
        have : j ∈ V := hv ▸ mem_univ _
        exact (mem_filter.1 this).2
    obtain ⟨j0, hj0⟩ : ∃ j0, j0 ∉ V := by
      by_contra hc
      push Not at hc
      exact hVne (eq_univ_iff_forall.2 hc)
    refine key (univ \ insert j0 V) ?_ ?_
    · rw [card_univ_sdiff, card_insert_of_notMem hj0, Fintype.card_fin]
      omega
    intro k₁ k₂ h1 h2 hW
    have hoff : ∀ i, i ≠ j0 → k₁ i = k₂ i := by
      intro i hi
      by_cases hiV : i ∈ V
      · have hiU := (mem_filter.1 hiV).2
        rw [hentry k₁ i (h1 _ hiU), hentry k₂ i (h2 _ hiU)]
      · exact hW i (by simp [hi, hiV])
    have hsum : ∀ k' : Fin n → Fin h,
        (∀ i ∈ U, bkTuple q z δ b r k' i = bkTuple q z δ b r k i) →
        ∑ i : Fin n, bkTuple q z δ b r k' i.castSucc =
          ∑ i : Fin n, bkTuple q z δ b r k i.castSucc := by
      intro k' hk'
      have e1 := (bk_facts ok r hb k').2.1
      have e2 := (bk_facts ok r hb k).2.1
      rw [Fin.sum_univ_castSucc] at e1 e2
      have := hk' _ hlast
      omega
    have e := (hsum k₁ h1).trans (hsum k₂ h2).symm
    rw [← add_sum_erase _ _ (mem_univ j0), ← add_sum_erase _ _ (mem_univ j0)] at e
    have hrest : ∑ i ∈ univ.erase j0, bkTuple q z δ b r k₁ i.castSucc =
        ∑ i ∈ univ.erase j0, bkTuple q z δ b r k₂ i.castSucc := by
      refine sum_congr rfl fun i hi => ?_
      simp only [bkTuple, Fin.snoc_castSucc, hoff i (ne_of_mem_erase hi)]
    rw [hrest, add_left_inj] at e
    simp only [bkTuple, Fin.snoc_castSucc, bkEntry] at e
    funext i
    by_cases hi : i = j0
    · subst hi
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left ok.hq (Nat.add_left_cancel e))
    · exact hoff i hi
  · have hUc : U.card = V.card := by rw [hVc, erase_eq_of_notMem hlast]
    refine key (univ \ V) ?_ ?_
    · rw [card_univ_sdiff, Fintype.card_fin, hUc]
    intro k₁ k₂ h1 h2 hW
    funext i
    by_cases hiV : i ∈ V
    · have hiU := (mem_filter.1 hiV).2
      rw [hentry k₁ i (h1 _ hiU), hentry k₂ i (h2 _ hiU)]
    · exact hW i (by simp [hiV])

end Blocks

end ErdosNathansonSimultaneousOrders
