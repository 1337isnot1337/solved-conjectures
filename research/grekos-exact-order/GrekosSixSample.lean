import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-!
# Sampled identifiers for the upper guard at order six

Among at most ten distinct identifiers, one distinguishing bit per
unordered pair gives at most 45 probes. The table on the sampled
bits can therefore choose a missing position independently in each
incomplete row. An empty probe reads as false, including for identifiers
of length zero.
-/

namespace GrekosSix
open Finset

/-- A list of up to 45 probes and a table returning one of five slots. -/
abbrev Sample (b : ℕ) :=
  (Fin 45 → Option (Fin b)) × ((Fin 45 → Bool) → Fin 5)

variable {b d : ℕ} {R : Type*} [DecidableEq R]

def readBits (probe : Fin 45 → Option (Fin b)) (bits : Fin b → Bool) (i : Fin 45) : Bool :=
  (probe i).elim false bits

def pick (g : Sample b) (bits : Fin b → Bool) : Fin 5 :=
  g.2 (readBits g.1 bits)

/-- Assign a separate probe to each unordered pair of occurring rows. -/
theorem separating_probes (code : R → Fin b → Bool) (inj : Function.Injective code)
    (rows : Finset R) (few : rows.card ≤ 10) :
    ∃ probe : Fin 45 → Option (Fin b),
      Function.Injective (fun r : rows => readBits probe (code r)) := by
  let pairs := rows.powersetCard 2
  have bound : Fintype.card pairs ≤ Fintype.card (Fin 45) := by
    rw [Fintype.card_coe, Fintype.card_fin, show pairs = rows.powersetCard 2 from rfl,
      card_powersetCard]
    exact (Nat.choose_le_choose 2 few).trans (by decide)
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le bound
  have bit (P : pairs) : ∃ i, ∀ x ∈ P.val, ∀ y ∈ P.val, x ≠ y → code x i ≠ code y i := by
    obtain ⟨x, y, ne, eq⟩ := card_eq_two.mp (mem_powersetCard.mp P.property).2
    have diff : ∃ i, code x i ≠ code y i := by
      by_contra! h
      exact ne (inj (funext h))
    obtain ⟨i, h⟩ := diff
    refine ⟨i, ?_⟩
    simp only [eq, mem_insert, mem_singleton]
    grind
  choose pos good using bit
  let probe := Function.extend index (fun P => some (pos P)) (fun _ => none)
  refine ⟨probe, ?_⟩
  intro x y eq
  apply Subtype.ext
  by_contra ne
  let P : pairs := ⟨{x.val, y.val}, mem_powersetCard.mpr
    ⟨insert_subset x.property (singleton_subset_iff.mpr y.property), card_pair ne⟩⟩
  have ep : probe (index P) = some (pos P) := index.injective.extend_apply _ _ P
  have same := congrFun eq (index P)
  change readBits probe (code x.val) (index P) = readBits probe (code y.val) (index P) at same
  rw [readBits, readBits, ep] at same
  exact good P _ (mem_insert_self ..) _ (mem_insert_of_mem (mem_singleton_self _)) ne same

/-- Repetitions may be discarded when constructing the set of occupied slots. -/
theorem sample_avoids (code : R → Fin b → Bool) (inj : Function.Injective code)
    (occ : Finset (R × Fin 5)) (few : occ.card ≤ 10)
    (miss : ∀ r, ∃ i, (r,i) ∉ occ) :
    ∃ g : Sample b, ∀ p ∈ occ, pick g (code p.1) ≠ p.2 := by
  let rows := occ.image Prod.fst
  obtain ⟨probe, sep⟩ := separating_probes code inj rows (card_image_le.trans few)
  choose missing absent using miss
  let key (r : rows) := readBits probe (code r.val)
  let table := Function.extend key (fun r => missing r.val) (fun _ => 0)
  refine ⟨(probe, table), ?_⟩
  rintro ⟨r, i⟩ h
  let t : rows := ⟨r, mem_image_of_mem Prod.fst h⟩
  have prescribed : table (key t) = missing r := sep.extend_apply _ _ t
  change table (key t) ≠ i
  rw [prescribed]
  exact fun eq => absent r (eq.symm ▸ h)

/-- All samples fit with the stated polynomial dependence on the identifier length. -/
theorem sample_card (b : ℕ) : Fintype.card (Sample b) = (b+1)^45 * 5^(2^45) := by
  unfold Sample
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_option,
    Fintype.card_bool, Fintype.card_fin]

/-- Place all samples at positive positions, filling additional places arbitrarily. -/
theorem schedule_exists (room : (b+1)^45 * 5^(2^45) ≤ d) :
    ∃ schedule : ℕ → Sample b, ∀ g, ∃ j, 0 < j ∧ j ≤ d ∧ schedule j = g := by
  have bound : Fintype.card (Sample b) ≤ Fintype.card (Fin d) := by
    rw [sample_card, Fintype.card_fin]
    exact room
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le bound
  let index (g : Sample b) := (e g).val + 1
  have inj : Function.Injective index := by
    intro g h eq
    exact e.injective (Fin.ext (Nat.add_right_cancel eq))
  let fill : Sample b := (fun _ => none, fun _ => 0)
  exact ⟨Function.extend index id (fun _ => fill), fun g =>
    ⟨index g, Nat.succ_pos _, (e g).isLt, inj.extend_apply _ _ g⟩⟩

theorem schedule_avoids (code : R → Fin b → Bool) (inj : Function.Injective code)
    (schedule : ℕ → Sample b) (all : ∀ g, ∃ j, 0 < j ∧ j ≤ d ∧ schedule j = g)
    (occ : Finset (R × Fin 5)) (few : occ.card ≤ 10)
    (miss : ∀ r, ∃ i, (r,i) ∉ occ) :
    ∃ j, 0 < j ∧ j ≤ d ∧ ∀ p ∈ occ, pick (schedule j) (code p.1) ≠ p.2 := by
  obtain ⟨g, avoid⟩ := sample_avoids code inj occ few miss
  obtain ⟨j, pos, lim, eq⟩ := all g
  exact ⟨j, pos, lim, eq.symm ▸ avoid⟩

/-- Take b = 46t. The inequality t ≤ 2^t lets us pay for any fixed
multiple of t^45 and still encode a linear number of rows. -/
private theorem room_for_tables (C lower K : ℕ) :
    ∃ d b : ℕ, lower ≤ d ∧ C*(d+1) ≤ 2^b ∧ (b+1)^45 * K ≤ d := by
  let A := 47^45*K + lower
  let t := C*(A+1) + 1
  let q := t^45
  have pos : 0 < t := Nat.succ_pos _
  have qpos : 0 < q := Nat.pow_pos pos
  refine ⟨A*q, 46*t, (Nat.le_add_left lower _).trans (Nat.le_mul_of_pos_right A qpos), ?_, ?_⟩
  · calc
      C*(A*q+1) ≤ C*((A+1)*q) := by
        rw [Nat.succ_mul]
        exact Nat.mul_le_mul_left _ (Nat.add_le_add_left qpos _)
      _ ≤ t*q := by
        rw [← Nat.mul_assoc]
        exact Nat.mul_le_mul_right q (Nat.le_succ _)
      _ = t^46 := by rw [Nat.pow_succ, Nat.mul_comm]
      _ ≤ (2^t)^46 := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ = 2^(46*t) := by rw [← Nat.pow_mul, Nat.mul_comm]
  have step : 46*t+1 ≤ 47*t := by
    rw [Nat.succ_mul 46]
    exact Nat.add_le_add_left pos _
  calc
    (46*t+1)^45*K ≤ (47*t)^45*K := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left step _)
    _ = (47^45*K)*q := by rw [Nat.mul_pow, Nat.mul_right_comm]
    _ ≤ A*q := Nat.mul_le_mul_right _ (Nat.le_add_right ..)

/-- Arbitrarily large digit counts suffice for a linear bound on the
number of rows, including both the probes and the full table family. -/
theorem schedule_room (C lower : ℕ) :
    ∃ d b : ℕ, lower ≤ d ∧ C*(d+1) ≤ 2^b ∧ (b+1)^45 * 5^(2^45) ≤ d :=
  room_for_tables C lower _

/-- The code and schedule can be fixed before the occupied slots are known. -/
theorem selector_exists [Fintype R] (codes : Fintype.card R ≤ 2^b)
    (room : (b+1)^45 * 5^(2^45) ≤ d) :
    ∃ code : R → Fin b → Bool, Function.Injective code ∧ ∃ schedule : ℕ → Sample b,
      ∀ occ : Finset (R × Fin 5), occ.card ≤ 10 → (∀ r, ∃ i, (r,i) ∉ occ) →
      ∃ j, 0 < j ∧ j ≤ d ∧ ∀ p ∈ occ, pick (schedule j) (code p.1) ≠ p.2 := by
  have fit : Fintype.card R ≤ Fintype.card (Fin b → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact codes
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le fit
  obtain ⟨schedule, all⟩ := schedule_exists room
  exact ⟨code, code.injective, schedule, schedule_avoids code code.injective schedule all⟩

end GrekosSix
