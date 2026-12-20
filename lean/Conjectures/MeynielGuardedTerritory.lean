import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Tactic

/-!
# Guarded territories: two-turn capture by static greedy staging

Formalization of the main theorem of `results/meyniel-cop-number/PROOF.md`
("Integral and fractional bounds").

The cops-and-robber game is the usual visible alternating game on a simple graph `G`.
A team of cops indexed by a type `α` occupies positions `c : α → V`.  On a cop turn every
cop stays or moves to a neighbour; capture means that some cop occupies the robber's vertex.
Then the robber, seeing the new positions, stays or moves to a neighbour.  The robber is
confined to a territory `R` (in the source, by pre-existing guards that catch him on the
next cop turn if he leaves `R`); accordingly the robber's moves range over legal moves that
stay in `R`.

`CopsWin G R n c r` says: with the cops at `c`, the robber at `r` and the cops to move,
the cops can force capture within at most `n` cop turns.
-/

namespace MeynielGuardedTerritory

open Finset

variable {V : Type*}

/-- A legal single move of a cop or of the robber: stay, or move along an edge. -/
def Step (G : SimpleGraph V) (a b : V) : Prop := a = b ∨ G.Adj a b

/-- `CopsWin G R n c r`: cops at positions `c`, robber at `r`, cops to move.  The cops can
force capture (a cop on the robber's vertex right after a cop turn) within `n` cop turns,
whatever the robber does, where the robber's moves are legal moves staying in `R`. -/
def CopsWin (G : SimpleGraph V) (R : Finset V) {α : Type*} : ℕ → (α → V) → V → Prop
  | 0, _, _ => False
  | n + 1, c, r => ∃ c' : α → V, (∀ a, Step G (c a) (c' a)) ∧
      ((∃ a, c' a = r) ∨ ∀ r', r' ∈ R → Step G r r' → CopsWin G R n c' r')

theorem copsWin_succ {G : SimpleGraph V} {R : Finset V} {α : Type*} {n : ℕ} {c : α → V}
    {r : V} : CopsWin G R (n + 1) c r ↔ ∃ c' : α → V, (∀ a, Step G (c a) (c' a)) ∧
      ((∃ a, c' a = r) ∨ ∀ r', r' ∈ R → Step G r r' → CopsWin G R n c' r') := Iff.rfl

/-- Sanity check: the game is not trivial; with no cops the robber, staying put in `R`,
is never caught. -/
theorem not_copsWin_no_cops {G : SimpleGraph V} {R : Finset V} :
    ∀ (n : ℕ) (c : Fin 0 → V) (r : V), r ∈ R → ¬ CopsWin G R n c r
  | 0, _, _, _, h => h
  | n + 1, _, r, hr, h => by
    obtain ⟨c', _, hwin⟩ := copsWin_succ.1 h
    rcases hwin with ⟨a, _⟩ | hall
    · exact a.elim0
    · exact not_copsWin_no_cops n c' r hr (hall r hr (Or.inl rfl))

/-- Adding cops (who simply stay put) does not hurt. -/
theorem CopsWin.of_embedding {G : SimpleGraph V} {R : Finset V} {α β : Type*} (e : α ↪ β) :
    ∀ (n : ℕ) (c : α → V) (d : β → V) (r : V), (∀ a, d (e a) = c a) →
      CopsWin G R n c r → CopsWin G R n d r
  | 0, _, _, _, _, h => h.elim
  | n + 1, c, d, r, hdc, h => by
    classical
    obtain ⟨c', hmove, hwin⟩ := copsWin_succ.1 h
    let d' : β → V := fun b => if h : ∃ a, e a = b then c' h.choose else d b
    have hd' : ∀ a, d' (e a) = c' a := by
      intro a
      have h : ∃ a', e a' = e a := ⟨a, rfl⟩
      show (if h : ∃ a', e a' = e a then c' h.choose else d (e a)) = c' a
      rw [dite_eq_left h, e.injective h.choose_spec]
    refine copsWin_succ.2 ⟨d', ?_, ?_⟩
    · intro b
      by_cases h : ∃ a, e a = b
      · obtain ⟨a, rfl⟩ := h
        rw [hd', hdc]; exact hmove a
      · show Step G (d b) (if h : ∃ a, e a = b then c' h.choose else d b)
        rw [dite_eq_right h]; exact Or.inl rfl
    · rcases hwin with ⟨a, ha⟩ | hall
      · exact Or.inl ⟨e a, by rw [hd', ha]⟩
      · exact Or.inr fun r' hr' hst => CopsWin.of_embedding e n c' d' r' hd' (hall r' hr' hst)

/-- A winning team of any finite index type transfers to `Fin K` cops when `K` is at least
its size (given a vertex to park surplus cops on, or `K = 0`). -/
theorem exists_fin_team {G : SimpleGraph V} {R : Finset V} {α : Type*} [Fintype α] {K : ℕ}
    (hK : Fintype.card α ≤ K) (hV : Nonempty V ∨ K = 0)
    (h : ∃ c : α → V, ∀ r ∈ R, CopsWin G R 2 c r) :
    ∃ c : Fin K → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  classical
  obtain ⟨c, hc⟩ := h
  let d0 : Fin K → V := if h : Nonempty V then fun _ => h.some else
    fun b => (by have := b.2; have := hV.resolve_left h; omega : False).elim
  obtain ⟨e⟩ : Nonempty (α ↪ Fin K) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hK)
  refine ⟨fun b => if h : ∃ a, e a = b then c h.choose else d0 b, fun r hr => ?_⟩
  refine CopsWin.of_embedding e 2 c _ r (fun a => ?_) (hc r hr)
  have h : ∃ a', e a' = e a := ⟨a, rfl⟩
  show (if h : ∃ a', e a' = e a then c h.choose else d0 (e a)) = c a
  rw [dite_eq_left h, e.injective h.choose_spec]

/-- Reindexing a team along an equality of sizes. -/
theorem exists_fin_team_congr {G : SimpleGraph V} {R : Finset V} {K K' : ℕ} (hK : K = K')
    (h : ∃ c : Fin K → V, ∀ r ∈ R, CopsWin G R 2 c r) :
    ∃ c : Fin K' → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  subst hK; exact h

/-- Stage `z i` reaches `y` in at most two steps. -/
def Elig (G : SimpleGraph V) {ι : Type*} (z : ι → V) (i : ι) (y : V) : Prop :=
  ∃ m, Step G (z i) m ∧ Step G m y

theorem step_step_of_edist_le_two {G : SimpleGraph V} {u v : V} (h : G.edist u v ≤ 2) :
    ∃ m, Step G u m ∧ Step G m v := by
  have hne : G.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by decide) h
  obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_ne_top hne
  have hlen : p.length ≤ 2 := by rw [← hp] at h; exact_mod_cast h
  cases p with
  | nil => exact ⟨u, Or.inl rfl, Or.inl rfl⟩
  | cons h1 p =>
    cases p with
    | nil => exact ⟨_, Or.inr h1, Or.inl rfl⟩
    | cons h2 p =>
      cases p with
      | nil => exact ⟨_, Or.inr h1, Or.inr h2⟩
      | cons h3 p => simp at hlen

/-! ### The two-turn endgame -/

open Classical in
/-- Endgame: static cops on `S` control everything in `R \ U`; for every robber position
`v ∈ U`, the possible next positions in `U` are injectively assigned to mobile slots
(`k i` slots at stage `i`), each slot's stage reaching its target in two steps.  Then the
team `S ⊕ Σ i, Fin (k i)` captures within two cop turns. -/
theorem endgame (G : SimpleGraph V) (R : Finset V) {ι : Type*} [Fintype ι] (z : ι → V)
    (S U : Finset V) (k : ι → ℕ)
    (hctrl : ∀ x ∈ R, x ∉ U → ∃ s ∈ S, Step G s x)
    (hasg : ∀ v ∈ U, ∃ f : ↥(U.filter (fun y => Step G v y)) → (Σ i, Fin (k i)),
      Function.Injective f ∧ ∀ y, Elig G z (f y).1 y) :
    ∃ c : (↥S ⊕ Σ i, Fin (k i)) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  let mid : ι → V → V := fun i y => if h : Elig G z i y then h.choose else z i
  have hmid1 : ∀ i y, Step G (z i) (mid i y) := by
    intro i y
    by_cases h : Elig G z i y
    · simp only [mid, dite_eq_left h]; exact h.choose_spec.1
    · simp only [mid, dite_eq_right h]; exact Or.inl rfl
  have hmid2 : ∀ i y, Elig G z i y → Step G (mid i y) y := by
    intro i y h
    simp only [mid, dite_eq_left h]; exact h.choose_spec.2
  let c0 : (↥S ⊕ Σ i, Fin (k i)) → V := Sum.elim (fun s => s.1) (fun σ => z σ.1)
  refine ⟨c0, fun r0 hr0 => ?_⟩
  by_cases hcap : ∃ s ∈ S, Step G s r0
  · obtain ⟨s, hs, hsr⟩ := hcap
    refine copsWin_succ.2 ⟨fun a => if a = Sum.inl ⟨s, hs⟩ then r0 else c0 a, ?_,
      Or.inl ⟨Sum.inl ⟨s, hs⟩, by simp⟩⟩
    intro a
    by_cases ha : a = Sum.inl ⟨s, hs⟩
    · dsimp only; rw [ite_eq_left ha, ha]; exact hsr
    · dsimp only; rw [ite_eq_right ha]; exact Or.inl rfl
  · have hr0U : r0 ∈ U := by
      by_contra h; exact hcap (hctrl r0 hr0 h)
    obtain ⟨f, hfinj, hfel⟩ := hasg r0 hr0U
    let c1 : (↥S ⊕ Σ i, Fin (k i)) → V := Sum.elim (fun s => s.1)
      (fun σ => if h : ∃ y, f y = σ then mid σ.1 h.choose.1 else z σ.1)
    refine copsWin_succ.2 ⟨c1, ?_, Or.inr ?_⟩
    · rintro (s | σ)
      · exact Or.inl rfl
      · show Step G (z σ.1) (if h : ∃ y, f y = σ then mid σ.1 h.choose.1 else z σ.1)
        split_ifs with h
        · exact hmid1 _ _
        · exact Or.inl rfl
    · intro r1 hr1 hstep
      by_cases hr1U : r1 ∈ U
      · let y1 : ↥(U.filter (fun y => Step G r0 y)) := ⟨r1, Finset.mem_filter.2 ⟨hr1U, hstep⟩⟩
        refine copsWin_succ.2 ⟨fun a => if a = Sum.inr (f y1) then r1 else c1 a, ?_,
          Or.inl ⟨Sum.inr (f y1), by simp⟩⟩
        intro a
        by_cases ha : a = Sum.inr (f y1)
        · dsimp only; rw [ite_eq_left ha, ha]
          have hex : ∃ y, f y = f y1 := ⟨y1, rfl⟩
          have hc1 : c1 (Sum.inr (f y1)) = mid (f y1).1 hex.choose.1 := by
            show (if h : ∃ y, f y = f y1 then mid (f y1).1 h.choose.1 else z (f y1).1) = _
            rw [dite_eq_left hex]
          rw [hc1, hfinj hex.choose_spec]
          exact hmid2 _ _ (hfel y1)
        · dsimp only; rw [ite_eq_right ha]; exact Or.inl rfl
      · obtain ⟨s, hs, hsr⟩ := hctrl r1 hr1 hr1U
        refine copsWin_succ.2 ⟨fun a => if a = Sum.inl ⟨s, hs⟩ then r1 else c1 a, ?_,
          Or.inl ⟨Sum.inl ⟨s, hs⟩, by simp⟩⟩
        intro a
        by_cases ha : a = Sum.inl ⟨s, hs⟩
        · dsimp only; rw [ite_eq_left ha, ha]; exact hsr
        · dsimp only; rw [ite_eq_right ha]; exact Or.inl rfl

/-! ### Hall's theorem for slot assignment -/

open Classical in
theorem hall_slots {ι : Type*} [Fintype ι] (T : Finset V) (k : ι → ℕ) (P : ι → V → Prop)
    (h : ∀ A ⊆ T, A.card ≤ ∑ i ∈ univ.filter (fun i => ∃ y ∈ A, P i y), k i) :
    ∃ f : ↥T → (Σ i, Fin (k i)), Function.Injective f ∧ ∀ y, P (f y).1 y := by
  let t : ↥T → Finset (Σ i, Fin (k i)) := fun y => univ.filter (fun σ => P σ.1 y.1)
  suffices hH : ∀ A : Finset ↥T, A.card ≤ (A.biUnion t).card by
    obtain ⟨f, hf, hft⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hH
    exact ⟨f, hf, fun y => by simpa [t] using hft y⟩
  intro A
  have hbu : A.biUnion t = (univ.filter (fun i => ∃ y ∈ A.map (Function.Embedding.subtype _),
      P i y)).sigma (fun _ => univ) := by
    ext ⟨i, j⟩
    simp [t]
  rw [hbu, Finset.card_sigma]
  simp only [card_univ, Fintype.card_fin]
  have hsub : A.map (Function.Embedding.subtype _) ⊆ T := by
    intro x hx
    simp only [Finset.mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.2
  simpa using h _ hsub

/-! ### Integral greedy deletion -/

theorem sqrt_drop (n a b : ℕ) (hn : n = a + b) (ha : Nat.sqrt (2 * n) < a) :
    Nat.sqrt (2 * b) < Nat.sqrt (2 * n) := by
  rw [Nat.sqrt_lt]
  have h1 := Nat.lt_succ_sqrt (2 * n)
  set k := Nat.sqrt (2 * n)
  have h2 : k + 1 ≤ a := ha
  subst hn
  nlinarith

open Classical in
theorem greedy_int [DecidableEq V] (G : SimpleGraph V) {ι : Type*} [Fintype ι] (Rs : ι → Finset V) :
    ∀ U : Finset V, ∃ S U' : Finset V, U' ⊆ U ∧
      (∀ x ∈ U, x ∉ U' → ∃ s ∈ S, Step G s x) ∧
      (∀ v ∈ U', ∀ i, (U'.filter (fun x => x ∈ Rs i ∧ Step G v x)).card ≤
        Nat.sqrt (2 * (U'.filter (· ∈ Rs i)).card)) ∧
      S.card + ∑ i, Nat.sqrt (2 * (U'.filter (· ∈ Rs i)).card) ≤
        ∑ i, Nat.sqrt (2 * (U.filter (· ∈ Rs i)).card) := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hex : ∃ v ∈ U, ∃ i, Nat.sqrt (2 * (U.filter (· ∈ Rs i)).card) <
      (U.filter (fun x => x ∈ Rs i ∧ Step G v x)).card
  · obtain ⟨v, hv, i0, hi0⟩ := hex
    let U1 := U.filter (fun x => ¬ Step G v x)
    have hsub : U1 ⊂ U := Finset.filter_ssubset.2 ⟨v, hv, by simp [Step]⟩
    obtain ⟨S1, U', hU'U1, hctrl1, hload, hpot⟩ := ih U1 hsub
    refine ⟨insert v S1, U', hU'U1.trans (Finset.filter_subset _ _), ?_, hload, ?_⟩
    · intro x hx hxU'
      by_cases hvx : Step G v x
      · exact ⟨v, Finset.mem_insert_self _ _, hvx⟩
      · obtain ⟨s, hs, hsx⟩ := hctrl1 x (Finset.mem_filter.2 ⟨hx, hvx⟩) hxU'
        exact ⟨s, Finset.mem_insert_of_mem hs, hsx⟩
    · have hdrop : ∑ i, Nat.sqrt (2 * (U1.filter (· ∈ Rs i)).card) <
          ∑ i, Nat.sqrt (2 * (U.filter (· ∈ Rs i)).card) := by
        apply Finset.sum_lt_sum
        · intro i _
          apply Nat.sqrt_le_sqrt
          have : (U1.filter (· ∈ Rs i)).card ≤ (U.filter (· ∈ Rs i)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          omega
        · refine ⟨i0, Finset.mem_univ _, ?_⟩
          have hsplit : (U.filter (· ∈ Rs i0)).card =
              (U.filter (fun x => x ∈ Rs i0 ∧ Step G v x)).card +
                (U1.filter (· ∈ Rs i0)).card := by
            rw [← Finset.card_filter_add_card_filter_not (p := fun x => Step G v x)
              (s := U.filter (· ∈ Rs i0))]
            congr 2
            · ext x; simp only [Finset.mem_filter]; tauto
            · ext x; simp only [U1, Finset.mem_filter]; tauto
          exact sqrt_drop _ _ _ hsplit hi0
      have := Finset.card_insert_le v S1
      omega
  · push Not at hex
    exact ⟨∅, U, subset_refl _, fun x hx hxU => absurd hx hxU, fun v hv i => hex v hv i,
      by simp⟩

/-! ### Fractional greedy deletion -/

theorem ceil_sqrt_drop (m a b : ℝ) (hm : m = a + b) (hb : 0 ≤ b)
    (ha : (⌈Real.sqrt (2 * m)⌉₊ : ℝ) < a) :
    ⌈Real.sqrt (2 * b)⌉₊ < ⌈Real.sqrt (2 * m)⌉₊ := by
  set k := ⌈Real.sqrt (2 * m)⌉₊ with hkdef
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hapos : 0 < a := lt_of_le_of_lt hk0 ha
  have hmpos : 0 < m := by linarith
  have hsk : Real.sqrt (2 * m) ≤ k := Nat.le_ceil _
  have hsq : 2 * m ≤ (k : ℝ) ^ 2 := ((Real.sqrt_le_iff).1 hsk).2
  have hk1 : 1 ≤ k := by
    have : 0 < Real.sqrt (2 * m) := Real.sqrt_pos.2 (by linarith)
    have : (0 : ℝ) < k := lt_of_lt_of_le this hsk
    exact_mod_cast this
  have hle : ⌈Real.sqrt (2 * b)⌉₊ ≤ k - 1 := by
    rw [Nat.ceil_le, Nat.cast_sub hk1, Nat.cast_one, Real.sqrt_le_iff]
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    constructor
    · linarith
    · nlinarith
  omega

open Classical in
theorem greedy_frac (G : SimpleGraph V) {ι : Type*} [Fintype ι] (ω : ι → V → ℝ) :
    ∀ U : Finset V, (∀ x ∈ U, ∀ i, 0 ≤ ω i x) → ∃ S U' : Finset V, U' ⊆ U ∧
      (∀ x ∈ U, x ∉ U' → ∃ s ∈ S, Step G s x) ∧
      (∀ v ∈ U', ∀ i, ∑ x ∈ U'.filter (fun x => Step G v x), ω i x ≤
        (⌈Real.sqrt (2 * ∑ x ∈ U', ω i x)⌉₊ : ℝ)) ∧
      S.card + ∑ i, ⌈Real.sqrt (2 * ∑ x ∈ U', ω i x)⌉₊ ≤
        ∑ i, ⌈Real.sqrt (2 * ∑ x ∈ U, ω i x)⌉₊ := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  intro hω
  by_cases hex : ∃ v ∈ U, ∃ i, (⌈Real.sqrt (2 * ∑ x ∈ U, ω i x)⌉₊ : ℝ) <
      ∑ x ∈ U.filter (fun x => Step G v x), ω i x
  · obtain ⟨v, hv, i0, hi0⟩ := hex
    let U1 := U.filter (fun x => ¬ Step G v x)
    have hsub : U1 ⊂ U := Finset.filter_ssubset.2 ⟨v, hv, by simp [Step]⟩
    have hω1 : ∀ x ∈ U1, ∀ i, 0 ≤ ω i x := fun x hx => hω x (Finset.filter_subset _ _ hx)
    obtain ⟨S1, U', hU'U1, hctrl1, hload, hpot⟩ := ih U1 hsub hω1
    refine ⟨insert v S1, U', hU'U1.trans (Finset.filter_subset _ _), ?_, hload, ?_⟩
    · intro x hx hxU'
      by_cases hvx : Step G v x
      · exact ⟨v, Finset.mem_insert_self _ _, hvx⟩
      · obtain ⟨s, hs, hsx⟩ := hctrl1 x (Finset.mem_filter.2 ⟨hx, hvx⟩) hxU'
        exact ⟨s, Finset.mem_insert_of_mem hs, hsx⟩
    · have hdrop : ∑ i, ⌈Real.sqrt (2 * ∑ x ∈ U1, ω i x)⌉₊ <
          ∑ i, ⌈Real.sqrt (2 * ∑ x ∈ U, ω i x)⌉₊ := by
        apply Finset.sum_lt_sum
        · intro i _
          apply Nat.ceil_mono
          apply Real.sqrt_le_sqrt
          have : ∑ x ∈ U1, ω i x ≤ ∑ x ∈ U, ω i x :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun x hx _ => hω x hx i)
          linarith
        · refine ⟨i0, Finset.mem_univ _, ?_⟩
          have hsplit : ∑ x ∈ U, ω i0 x = ∑ x ∈ U.filter (fun x => Step G v x), ω i0 x +
              ∑ x ∈ U1, ω i0 x :=
            (Finset.sum_filter_add_sum_filter_not U (fun x => Step G v x) _).symm
          have hb : 0 ≤ ∑ x ∈ U1, ω i0 x := Finset.sum_nonneg (fun x hx => hω1 x hx i0)
          exact ceil_sqrt_drop _ _ _ hsplit hb hi0
      have := Finset.card_insert_le v S1
      omega
  · push Not at hex
    exact ⟨∅, U, subset_refl _, fun x hx hxU => absurd hx hxU, fun v hv i => hex v hv i,
      by simp⟩

/-! ### Main theorems -/

/-- **Integral guarded staging (two-turn capture).**  Let `G` be a finite simple graph, let
`Rs i` (`i` in a finite index type) be parts with stage vertices `z i` such that every vertex
of `Rs i` is within distance two of `z i` in `G`.  If the robber is confined to the territory
`R = ⋃ i, Rs i`, then `∑ i, ⌊√(2 |Rs i|)⌋` cops (`Nat.sqrt` is the floor square root) have
initial positions from which, wherever the robber starts in `R`, they capture him within two
cop turns.  (The parts need not be disjoint; see `capture_two_turns_of_partition`.) -/
theorem capture_two_turns [Fintype V] [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    [Fintype ι] (Rs : ι → Finset V) (z : ι → V)
    (hz : ∀ i, ∀ x ∈ Rs i, G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, Nat.sqrt (2 * (Rs i).card)) → V,
      ∀ r ∈ Finset.univ.biUnion Rs, CopsWin G (Finset.univ.biUnion Rs) 2 c r := by
  classical
  set R := Finset.univ.biUnion Rs with hRdef
  obtain ⟨S, U', hU'R, hctrl, hload, hpot⟩ := greedy_int G Rs R
  have hRi : ∀ i, R.filter (· ∈ Rs i) = Rs i := by
    intro i; ext x; simp only [Finset.mem_filter, hRdef, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨i, h⟩, h⟩⟩
  simp only [hRi] at hpot
  let k : ι → ℕ := fun i => Nat.sqrt (2 * (U'.filter (· ∈ Rs i)).card)
  have hteam : ∃ c : (↥S ⊕ Σ i, Fin (k i)) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
    refine endgame G R z S U' k hctrl ?_
    intro v hv
    have hH : ∀ A ⊆ U'.filter (fun y => Step G v y),
        A.card ≤ ∑ i ∈ univ.filter (fun i => ∃ y ∈ A, y ∈ Rs i), k i := by
      intro A hA
      set I := univ.filter (fun i => ∃ y ∈ A, y ∈ Rs i)
      have hcov : A ⊆ I.biUnion (fun i => A.filter (· ∈ Rs i)) := by
        intro y hy
        have hyR : y ∈ R := hU'R (Finset.mem_filter.1 (hA hy)).1
        rw [hRdef, Finset.mem_biUnion] at hyR
        obtain ⟨i, _, hi⟩ := hyR
        simp only [Finset.mem_biUnion, Finset.mem_filter, I, Finset.mem_univ, true_and]
        exact ⟨i, ⟨y, hy, hi⟩, hy, hi⟩
      calc A.card ≤ (I.biUnion (fun i => A.filter (· ∈ Rs i))).card := Finset.card_le_card hcov
        _ ≤ ∑ i ∈ I, (A.filter (· ∈ Rs i)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ I, k i := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (Finset.card_le_card ?_) (hload v hv i)
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          have := Finset.mem_filter.1 (hA hy.1)
          exact ⟨this.1, hy.2, this.2⟩
    obtain ⟨f, hf, hP⟩ := hall_slots (U'.filter (fun y => Step G v y)) k
      (fun i y => y ∈ Rs i) (by convert hH)
    exact ⟨f, hf, fun y => step_step_of_edist_le_two (hz _ _ (hP y))⟩
  refine exists_fin_team ?_ ?_ hteam
  · simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
    exact hpot
  · rcases isEmpty_or_nonempty V with hV | hV
    · right
      simp [Finset.eq_empty_of_isEmpty]
    · exact Or.inl hV

/-- The integral theorem in the exact form of the source: `R` is the disjoint union of the
parts `Rs i`.  (Disjointness is not needed for the proof.) -/
theorem capture_two_turns_of_partition [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {ι : Type*} [Fintype ι] (R : Finset V) (Rs : ι → Finset V) (z : ι → V)
    (hR : R = Finset.univ.biUnion Rs) (_hdisj : (Set.univ : Set ι).PairwiseDisjoint Rs)
    (hz : ∀ i, ∀ x ∈ Rs i, G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, Nat.sqrt (2 * (Rs i).card)) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  subst hR; exact capture_two_turns G Rs z hz

/-- **One common stage.**  If some vertex `z` is within distance two of every vertex of the
finite graph `G` (radius at most two), then `⌊√(2|V(G)|)⌋` cops capture the robber within two
cop turns (no territory restriction: `R = V(G)`). -/
theorem capture_two_turns_radius_two [Fintype V] [DecidableEq V] (G : SimpleGraph V) (z : V)
    (hz : ∀ x, G.edist z x ≤ 2) :
    ∃ c : Fin (Nat.sqrt (2 * Fintype.card V)) → V,
      ∀ r, CopsWin G Finset.univ 2 c r := by
  have h := capture_two_turns G (fun _ : Unit => (Finset.univ : Finset V)) (fun _ => z)
    (fun _ x _ => hz x)
  have hU : Finset.univ.biUnion (fun _ : Unit => (Finset.univ : Finset V)) = Finset.univ := by
    simp
  rw [hU] at h
  obtain ⟨c, hc⟩ := exists_fin_team_congr (K' := Nat.sqrt (2 * Fintype.card V)) (by simp) h
  exact ⟨c, fun r => hc r (Finset.mem_univ r)⟩

/-- **Fractional guarded staging (two-turn capture).**  Let the robber be confined to a
territory `R` of a finite simple graph `G`, and let every `x ∈ R` carry nonnegative weights
`ω i x` summing to `1`, supported on stages `z i` within distance two of `x`.  With stage
masses `M i = ∑ x ∈ R, ω i x`, a team of `∑ i, ⌈√(2 M i)⌉` cops captures within two cop
turns from suitable initial positions. -/
theorem capture_two_turns_fractional [Fintype V] (G : SimpleGraph V) {ι : Type*} [Fintype ι]
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, ⌈Real.sqrt (2 * ∑ x ∈ R, ω i x)⌉₊) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  classical
  obtain ⟨S, U', hU'R, hctrl, hload, hpot⟩ := greedy_frac G ω R hω0
  let k : ι → ℕ := fun i => ⌈Real.sqrt (2 * ∑ x ∈ U', ω i x)⌉₊
  have hteam : ∃ c : (↥S ⊕ Σ i, Fin (k i)) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
    refine endgame G R z S U' k hctrl ?_
    intro v hv
    set T := U'.filter (fun y => Step G v y)
    have hH : ∀ A ⊆ T, A.card ≤ ∑ i ∈ univ.filter (fun i => ∃ y ∈ A, 0 < ω i y), k i := by
      intro A hA
      set I := univ.filter (fun i => ∃ y ∈ A, 0 < ω i y)
      have hAR : ∀ y ∈ A, y ∈ R := fun y hy => hU'R (Finset.mem_filter.1 (hA hy)).1
      have key : (A.card : ℝ) ≤ ((∑ i ∈ I, k i : ℕ) : ℝ) := by
        calc (A.card : ℝ) = ∑ y ∈ A, ∑ i, ω i y := by
              rw [Finset.sum_congr rfl (fun y hy => hω1 y (hAR y hy))]; simp
          _ = ∑ i, ∑ y ∈ A, ω i y := Finset.sum_comm
          _ = ∑ i ∈ I, ∑ y ∈ A, ω i y := by
              symm
              apply Finset.sum_subset (Finset.subset_univ _)
              intro i _ hi
              apply Finset.sum_eq_zero
              intro y hy
              have h0 := hω0 y (hAR y hy) i
              have : ¬ 0 < ω i y := fun hpos => hi (by
                simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨y, hy, hpos⟩)
              linarith [not_lt.1 this]
          _ ≤ ∑ i ∈ I, ∑ y ∈ T, ω i y := by
              apply Finset.sum_le_sum
              intro i _
              exact Finset.sum_le_sum_of_subset_of_nonneg hA
                (fun y hy _ => hω0 y (hU'R (Finset.mem_filter.1 hy).1) i)
          _ ≤ ∑ i ∈ I, (k i : ℝ) := Finset.sum_le_sum (fun i _ => hload v hv i)
          _ = ((∑ i ∈ I, k i : ℕ) : ℝ) := by push_cast; rfl
      exact_mod_cast key
    obtain ⟨f, hf, hP⟩ := hall_slots T k (fun i y => 0 < ω i y) hH
    exact ⟨f, hf, fun y => step_step_of_edist_le_two
      (hωz _ (hU'R (Finset.mem_filter.1 y.2).1) _ (hP y))⟩
  refine exists_fin_team ?_ ?_ hteam
  · simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
    exact hpot
  · rcases isEmpty_or_nonempty V with hV | hV
    · right
      simp [Finset.eq_empty_of_isEmpty R]
    · exact Or.inl hV

end MeynielGuardedTerritory

