import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Set.Card

/-!
# The vertex coloring game on a finite simple graph

Positions are partial colorings `V → Option (Fin n)` with palette `Fin n`.
A move colors a blank vertex with a color absent from its colored neighbours.
Alice moves first from the empty board.  The play is won by Alice when every
vertex is colored and by Bob as soon as some blank vertex has no available color.

`AliceWinsIn G R t p` / `BobWinsIn G R t p` are the inductive winning-strategy
predicates for the game restricted to the vertex set `R` (moves only in `R`,
termination tested in `R`); `t = true` means Alice is to move.  The real game is
the case `R = Set.univ`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ZhuColoringGame

open Set

variable {V : Type*} {n : ℕ}

/-- A position of the coloring game with palette `Fin n`. -/
abbrev Pos (V : Type*) (n : ℕ) := V → Option (Fin n)

section Defs
variable (G : SimpleGraph V)

/-- Coloring the blank vertex `v` with `a` is legal. -/
def Legal (p : Pos V n) (v : V) (a : Fin n) : Prop :=
  p v = none ∧ ∀ w, G.Adj v w → p w ≠ some a

/-- Some blank vertex of `R` has no available color. -/
def BlockedIn (R : Set V) (p : Pos V n) : Prop :=
  ∃ v ∈ R, p v = none ∧ ∀ a : Fin n, ∃ w, G.Adj v w ∧ p w = some a

/-- Every vertex of `R` is colored. -/
def CompleteIn (R : Set V) (p : Pos V n) : Prop := ∀ v ∈ R, p v ≠ none

/-- Adjacent colored vertices have distinct colors. -/
def Proper (p : Pos V n) : Prop := ∀ v w a, G.Adj v w → p v = some a → p w ≠ some a

variable [DecidableEq V]

/-- The position after coloring `v` with `a`. -/
def play (p : Pos V n) (v : V) (a : Fin n) : Pos V n := Function.update p v (some a)

/-- Alice has a winning strategy in the game restricted to `R`; `true` = Alice to move. -/
inductive AliceWinsIn (R : Set V) : Bool → Pos V n → Prop
  | done {t : Bool} {p : Pos V n} : CompleteIn R p → AliceWinsIn R t p
  | alice {p : Pos V n} (v : V) (a : Fin n) : ¬ BlockedIn G R p → v ∈ R → Legal G p v a →
      AliceWinsIn R false (play p v a) → AliceWinsIn R true p
  | bob {p : Pos V n} : ¬ BlockedIn G R p →
      (∀ v ∈ R, ∀ a, Legal G p v a → AliceWinsIn R true (play p v a)) → AliceWinsIn R false p

/-- Bob has a winning strategy in the game restricted to `R`; `true` = Alice to move. -/
inductive BobWinsIn (R : Set V) : Bool → Pos V n → Prop
  | blocked {t : Bool} {p : Pos V n} : BlockedIn G R p → BobWinsIn R t p
  | bob {p : Pos V n} (v : V) (a : Fin n) : v ∈ R → Legal G p v a →
      BobWinsIn R true (play p v a) → BobWinsIn R false p
  | alice {p : Pos V n} : ¬ CompleteIn R p →
      (∀ v ∈ R, ∀ a, Legal G p v a → BobWinsIn R false (play p v a)) → BobWinsIn R true p

/-- Alice wins the coloring game on `G` with `n` colors (empty board, Alice first). -/
def AliceWins (n : ℕ) : Prop :=
  AliceWinsIn G Set.univ true (fun _ : V => (none : Option (Fin n)))

/-- Bob wins the coloring game on `G` with `n` colors (empty board, Alice first). -/
def BobWins (n : ℕ) : Prop :=
  BobWinsIn G Set.univ true (fun _ : V => (none : Option (Fin n)))

/-- The game chromatic number: the least palette size with which Alice wins. -/
noncomputable def gameChromaticNumber : ℕ := sInf {n : ℕ | AliceWins G n}

end Defs

variable {G : SimpleGraph V} [DecidableEq V]

@[simp] lemma play_self (p : Pos V n) (v : V) (a : Fin n) : play p v a v = some a := by
  simp [play]

lemma play_ne {p : Pos V n} {v w : V} (a : Fin n) (h : w ≠ v) : play p v a w = p w := by
  simp [play, h]

lemma play_apply (p : Pos V n) (v : V) (a : Fin n) (w : V) :
    play p v a w = if w = v then some a else p w := by
  by_cases h : w = v <;> simp [play, h]

lemma play_eq_none {p : Pos V n} {v w : V} {a : Fin n} :
    play p v a w = none ↔ w ≠ v ∧ p w = none := by
  by_cases h : w = v <;> simp [play_apply, h]

lemma play_eq_some {p : Pos V n} {v w : V} {a b : Fin n} :
    play p v a w = some b ↔ (w = v ∧ a = b) ∨ (w ≠ v ∧ p w = some b) := by
  by_cases h : w = v <;> simp [play_apply, h]

lemma Legal.ne {p : Pos V n} {v : V} {a : Fin n} (hl : Legal G p v a) {x : V} {b : Fin n}
    (hx : p x = some b) : x ≠ v := by
  rintro rfl; rw [hl.1] at hx; cases hx

lemma play_of_some {p : Pos V n} {v : V} {a : Fin n} (hl : Legal G p v a) {x : V} {b : Fin n}
    (hx : p x = some b) : play p v a x = some b := by
  rw [play_ne _ (hl.ne hx)]; exact hx

lemma play_keep {p : Pos V n} {v : V} {a : Fin n} (hv : p v = none) {x : V} {b : Fin n}
    (hx : p x = some b) : play p v a x = some b := by
  rw [play_ne _ (by rintro rfl; rw [hv] at hx; cases hx)]; exact hx

lemma play_ne_none {p : Pos V n} {v x : V} {a : Fin n} (hx : p x ≠ none) :
    play p v a x ≠ none := by
  by_cases h : x = v
  · subst h; simp
  · rw [play_ne _ h]; exact hx

lemma play_comm {p : Pos V n} {v w : V} {a b : Fin n} (h : v ≠ w) :
    play (play p v a) w b = play (play p w b) v a := by
  unfold play; exact Function.update_comm h _ _ _

lemma Legal.play_other {p : Pos V n} {x y : V} {a b : Fin n} (hx : Legal G p x a)
    (hy : Legal G p y b) (hxy : x ≠ y) (hadj : ¬ G.Adj y x ∨ a ≠ b) :
    Legal G (play p x a) y b := by
  refine ⟨by rw [play_ne _ (Ne.symm hxy)]; exact hy.1, fun w hw => ?_⟩
  by_cases hwx : w = x
  · subst hwx; rw [play_self]
    rcases hadj with h | h
    · exact absurd hw h
    · exact fun h' => h (Option.some.inj h')
  · rw [play_ne _ hwx]; exact hy.2 w hw

lemma Proper.play {p : Pos V n} (hp : Proper G p) {v : V} {a : Fin n} (h : Legal G p v a) :
    Proper G (play p v a) := by
  intro x y c hxy hx hy
  rw [play_eq_some] at hx hy
  rcases hx with ⟨rfl, rfl⟩ | ⟨hxv, hx⟩ <;> rcases hy with ⟨rfl, hc⟩ | ⟨hyv, hy⟩
  · exact G.irrefl hxy
  · exact h.2 y hxy hy
  · subst hc; exact h.2 x hxy.symm hx
  · exact hp x y c hxy hx hy

lemma BlockedIn.play {R : Set V} {p : Pos V n} (hb : BlockedIn G R p) {v : V} {a : Fin n}
    (h : Legal G p v a) : BlockedIn G R (play p v a) := by
  obtain ⟨u, hu, hun, hall⟩ := hb
  have huv : u ≠ v := by
    rintro rfl
    obtain ⟨w, hw, hwa⟩ := hall a
    exact h.2 w hw hwa
  refine ⟨u, hu, by rw [play_ne _ huv]; exact hun, fun c => ?_⟩
  obtain ⟨w, hw, hwc⟩ := hall c
  have hwv : w ≠ v := by rintro rfl; rw [h.1] at hwc; cases hwc
  exact ⟨w, hw, by rw [play_ne _ hwv]; exact hwc⟩

lemma not_blocked_of_play {R : Set V} {p : Pos V n} {v : V} {a : Fin n} (h : Legal G p v a)
    (hb : ¬ BlockedIn G R (play p v a)) : ¬ BlockedIn G R p := fun h' => hb (h'.play h)

/-! ### Blank counts -/

/-- Number of blank vertices of `S`. -/
noncomputable def blanks (S : Set V) (p : Pos V n) : ℕ := {v | v ∈ S ∧ p v = none}.ncard

lemma blanks_play_mem [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) : blanks S (play p v a) + 1 = blanks S p := by
  unfold blanks
  have : {w | w ∈ S ∧ play p v a w = none} = {w | w ∈ S ∧ p w = none} \ {v} := by
    ext w; simp only [play_eq_none, mem_ofPred_eq, mem_sdiff, mem_singleton_iff]; tauto
  rw [this]
  exact Set.ncard_sdiff_singleton_add_one ⟨hv, hb⟩ (Set.toFinite _)

lemma blanks_play_not_mem {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∉ S) :
    blanks S (play p v a) = blanks S p := by
  unfold blanks
  congr 1; ext w; simp only [play_eq_none, mem_ofPred_eq]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, fun h => hv (h ▸ h1), h3⟩

lemma blanks_play_lt [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) : blanks S (play p v a) < blanks S p := by
  have := blanks_play_mem (a := a) hv hb; omega

lemma exists_blank_of_blanks_ne_zero {S : Set V} {p : Pos V n} (h : blanks S p ≠ 0) :
    ∃ v ∈ S, p v = none := by
  obtain ⟨v, hv⟩ := Set.nonempty_of_ncard_ne_zero h
  exact ⟨v, hv.1, hv.2⟩

lemma blanks_eq_zero [Finite V] {S : Set V} {p : Pos V n} :
    blanks S p = 0 ↔ CompleteIn S p := by
  unfold blanks CompleteIn
  rw [Set.ncard_eq_zero (Set.toFinite _)]
  constructor
  · intro h v hv hn
    have : v ∈ ({v | v ∈ S ∧ p v = none} : Set V) := ⟨hv, hn⟩
    rw [h] at this; exact this
  · intro h; ext v; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    exact h v

lemma Even.blanks_play [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) (h : Even (blanks S p)) : ¬ Even (blanks S (play p v a)) := by
  have := blanks_play_mem (a := a) hv hb
  rw [← this] at h
  intro h'; exact Nat.not_even_one ((Nat.even_add.mp h).mp h')

lemma Odd.blanks_play [Finite V] {S : Set V} {p : Pos V n} {v : V} {a : Fin n} (hv : v ∈ S)
    (hb : p v = none) (h : ¬ Even (blanks S p)) : Even (blanks S (play p v a)) := by
  have := blanks_play_mem (a := a) hv hb
  rw [← this] at h
  by_contra h'
  exact h (by rcases Nat.not_even_iff_odd.mp h' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩)

/-! ### Exclusivity and determinacy -/

theorem AliceWinsIn.not_bobWinsIn {R : Set V} {t : Bool} {p : Pos V n}
    (ha : AliceWinsIn G R t p) (hb : BobWinsIn G R t p) : False := by
  induction ha with
  | done hc =>
    cases hb with
    | blocked h => obtain ⟨v, hv, hn, -⟩ := h; exact hc v hv hn
    | bob v a hv hl _ => exact hc v hv hl.1
    | alice hnc _ => exact hnc hc
  | alice v a hnb hv hl _ ih =>
    cases hb with
    | blocked h => exact hnb h
    | alice _ hall => exact ih (hall v hv a hl)
  | bob hnb _ ih =>
    cases hb with
    | blocked h => exact hnb h
    | bob v a hv hl h => exact ih v hv a hl h

lemma exists_legal_of_not_blocked {R : Set V} {p : Pos V n} (hnb : ¬ BlockedIn G R p)
    {v : V} (hv : v ∈ R) (hn : p v = none) : ∃ a, Legal G p v a := by
  by_contra h
  push Not at h
  apply hnb
  refine ⟨v, hv, hn, fun a => ?_⟩
  have := h a
  simp only [Legal, hn, true_and, not_forall, not_not] at this
  obtain ⟨w, hw, hwa⟩ := this
  exact ⟨w, hw, hwa⟩

/-- Finite coloring games are determined. -/
theorem bobWinsIn_of_not_aliceWinsIn [Finite V] (R : Set V) :
    ∀ (t : Bool) (p : Pos V n), ¬ AliceWinsIn G R t p → BobWinsIn G R t p := by
  suffices ∀ N, ∀ (t : Bool) (p : Pos V n), blanks R p = N →
      ¬ AliceWinsIn G R t p → BobWinsIn G R t p from fun t p => this _ t p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro t p hN hA
  by_cases hc : CompleteIn R p
  · exact absurd (AliceWinsIn.done hc) hA
  by_cases hbl : BlockedIn G R p
  · exact BobWinsIn.blocked hbl
  cases t with
  | true =>
    refine BobWinsIn.alice hc (fun v hv a hl => ih _ ?_ _ _ rfl ?_)
    · rw [← hN]; exact blanks_play_lt hv hl.1
    · exact fun h => hA (AliceWinsIn.alice v a hbl hv hl h)
  | false =>
    by_contra hB
    apply hA
    refine AliceWinsIn.bob hbl (fun v hv a hl => ?_)
    by_contra h'
    exact hB (BobWinsIn.bob v a hv hl (ih _ (by rw [← hN]; exact blanks_play_lt hv hl.1) _ _ rfl h'))

theorem bobWins_iff_not_aliceWins [Finite V] (n : ℕ) : BobWins G n ↔ ¬ AliceWins G n :=
  ⟨fun hb ha => ha.not_bobWinsIn hb, fun h => bobWinsIn_of_not_aliceWinsIn _ _ _ h⟩

/-! ### Locality -/

/-- `p` and `p'` agree on `R` and on all neighbours of blank vertices of `R`. -/
def Agree (G : SimpleGraph V) (R : Set V) (p p' : Pos V n) : Prop :=
  (∀ v ∈ R, p v = p' v) ∧ ∀ v ∈ R, p v = none → ∀ w, G.Adj v w → p w = p' w

lemma Agree.legal_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') {v : V} (hv : v ∈ R)
    (a : Fin n) : Legal G p v a ↔ Legal G p' v a := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(h.1 v hv) ▸ h1, fun w hw => ?_⟩
    rw [← h.2 v hv h1 w hw]; exact h2 w hw
  · rintro ⟨h1, h2⟩
    have h1' : p v = none := (h.1 v hv).trans h1
    refine ⟨h1', fun w hw => ?_⟩
    rw [h.2 v hv h1' w hw]; exact h2 w hw

lemma Agree.blocked_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') :
    BlockedIn G R p ↔ BlockedIn G R p' := by
  constructor
  · rintro ⟨v, hv, hn, hall⟩
    refine ⟨v, hv, (h.1 v hv) ▸ hn, fun a => ?_⟩
    obtain ⟨w, hw, hwa⟩ := hall a
    exact ⟨w, hw, (h.2 v hv hn w hw) ▸ hwa⟩
  · rintro ⟨v, hv, hn, hall⟩
    have hn' : p v = none := (h.1 v hv).trans hn
    refine ⟨v, hv, hn', fun a => ?_⟩
    obtain ⟨w, hw, hwa⟩ := hall a
    exact ⟨w, hw, (h.2 v hv hn' w hw).trans hwa⟩

lemma Agree.complete_iff {R : Set V} {p p' : Pos V n} (h : Agree G R p p') :
    CompleteIn R p ↔ CompleteIn R p' := by
  constructor
  · intro hc v hv; rw [← h.1 v hv]; exact hc v hv
  · intro hc v hv; rw [h.1 v hv]; exact hc v hv

lemma Agree.play₂ {R : Set V} {p p' : Pos V n} (h : Agree G R p p') {v : V} (a : Fin n) :
    Agree G R (play p v a) (play p' v a) := by
  constructor
  · intro w hw
    by_cases hwv : w = v
    · subst hwv; simp
    · rw [play_ne _ hwv, play_ne _ hwv]; exact h.1 w hw
  · intro w hw hn x hx
    rw [play_eq_none] at hn
    by_cases hxv : x = v
    · subst hxv; simp
    · rw [play_ne _ hxv, play_ne _ hxv]; exact h.2 w hw hn.2 x hx

lemma Agree.play_out {R : Set V} {p : Pos V n} {v : V} (hv : v ∉ R)
    (hnb : ∀ u ∈ R, p u = none → ¬ G.Adj u v) (a : Fin n) : Agree G R p (play p v a) := by
  constructor
  · intro w hw; rw [play_ne (v := v) _ (fun h : w = v => hv (h ▸ hw))]
  · intro w hw hn x hx
    rw [play_ne (v := v) _ (fun h : x = v => hnb w hw hn (h ▸ hx))]

theorem AliceWinsIn.agree {R : Set V} {t : Bool} {p : Pos V n} (ha : AliceWinsIn G R t p) :
    ∀ {p'}, Agree G R p p' → AliceWinsIn G R t p' := by
  induction ha with
  | done hc => intro p' h; exact AliceWinsIn.done (h.complete_iff.mp hc)
  | alice v a hnb hv hl _ ih =>
    intro p' h
    exact AliceWinsIn.alice v a (fun hb => hnb (h.blocked_iff.mpr hb)) hv
      ((h.legal_iff hv a).mp hl) (ih (h.play₂ a))
  | bob hnb _ ih =>
    intro p' h
    exact AliceWinsIn.bob (fun hb => hnb (h.blocked_iff.mpr hb))
      (fun v hv a hl => ih v hv a ((h.legal_iff hv a).mpr hl) (h.play₂ a))

theorem BobWinsIn.agree {R : Set V} {t : Bool} {p : Pos V n} (hb : BobWinsIn G R t p) :
    ∀ {p'}, Agree G R p p' → BobWinsIn G R t p' := by
  induction hb with
  | blocked hbl => intro p' h; exact BobWinsIn.blocked (h.blocked_iff.mp hbl)
  | bob v a hv hl _ ih =>
    intro p' h
    exact BobWinsIn.bob v a hv ((h.legal_iff hv a).mp hl) (ih (h.play₂ a))
  | alice hnc _ ih =>
    intro p' h
    exact BobWinsIn.alice (fun hc => hnc (h.complete_iff.mpr hc))
      (fun v hv a hl => ih v hv a ((h.legal_iff hv a).mpr hl) (h.play₂ a))

/-! ### Enlarging the region when everything else is colored -/

theorem AliceWinsIn.mono {R R' : Set V} {t : Bool} {p : Pos V n} (ha : AliceWinsIn G R t p)
    (hRR : R ⊆ R') (hout : ∀ v ∈ R', v ∉ R → p v ≠ none) : AliceWinsIn G R' t p := by
  induction ha with
  | @done t p hc =>
    exact AliceWinsIn.done (fun v hv => by by_cases h : v ∈ R; exacts [hc v h, hout v hv h])
  | @alice p v a hnb hv hl _ ih =>
    refine AliceWinsIn.alice v a ?_ (hRR hv) hl (ih ?_)
    · rintro ⟨u, hu, hun, hall⟩
      by_cases h : u ∈ R
      · exact hnb ⟨u, h, hun, hall⟩
      · exact hout u hu h hun
    · intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hv))]; exact hout w hw hwR
  | @bob p hnb _ ih =>
    refine AliceWinsIn.bob ?_ (fun v hv a hl => ?_)
    · rintro ⟨u, hu, hun, hall⟩
      by_cases h : u ∈ R
      · exact hnb ⟨u, h, hun, hall⟩
      · exact hout u hu h hun
    · have hvR : v ∈ R := by by_contra h; exact hout v hv h hl.1
      refine ih v hvR a hl ?_
      intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hvR))]; exact hout w hw hwR

theorem BobWinsIn.mono {R R' : Set V} {t : Bool} {p : Pos V n} (hb : BobWinsIn G R t p)
    (hRR : R ⊆ R') (hout : ∀ v ∈ R', v ∉ R → p v ≠ none) : BobWinsIn G R' t p := by
  induction hb with
  | @blocked t p hbl =>
    obtain ⟨u, hu, hun, hall⟩ := hbl
    exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
  | @bob p v a hv hl _ ih =>
    refine BobWinsIn.bob v a (hRR hv) hl (ih ?_)
    intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hv))]; exact hout w hw hwR
  | @alice p hnc _ ih =>
    refine BobWinsIn.alice (fun hc => hnc (fun v hv => hc v (hRR hv))) (fun v hv a hl => ?_)
    have hvR : v ∈ R := by by_contra h; exact hout v hv h hl.1
    refine ih v hvR a hl ?_
    intro w hw hwR; rw [play_ne (v := v) _ (fun h : w = v => hwR (h ▸ hvR))]; exact hout w hw hwR

/-! ### Invariant (strategy) lemmas -/

theorem aliceWinsIn_of_inv [Finite V] (R : Set V) (I : Pos V n → Prop)
    (hnb : ∀ p, I p → ¬ BlockedIn G R p)
    (hstep : ∀ p, I p → ∀ v ∈ R, ∀ a, Legal G p v a →
      CompleteIn R (play p v a) ∨ ∃ v' ∈ R, ∃ a', Legal G (play p v a) v' a' ∧
        I (play (play p v a) v' a')) :
    ∀ p, I p → AliceWinsIn G R false p := by
  suffices ∀ N, ∀ p, blanks R p = N → I p → AliceWinsIn G R false p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hI
  refine AliceWinsIn.bob (hnb p hI) (fun v hv a hl => ?_)
  rcases hstep p hI v hv a hl with hc | ⟨v', hv', a', hl', hI'⟩
  · exact AliceWinsIn.done hc
  · refine AliceWinsIn.alice v' a' (not_blocked_of_play hl' (hnb _ hI')) hv' hl'
      (ih _ ?_ _ rfl hI')
    rw [← hN]
    exact lt_trans (blanks_play_lt hv' hl'.1) (blanks_play_lt hv hl.1)

theorem bobWinsIn_of_inv [Finite V] (R : Set V) (J : Pos V n → Prop)
    (hnc : ∀ p, J p → ¬ CompleteIn R p)
    (hstep : ∀ p, J p → ∀ v ∈ R, ∀ a, Legal G p v a →
      BlockedIn G R (play p v a) ∨ ∃ v' ∈ R, ∃ a', Legal G (play p v a) v' a' ∧
        (BlockedIn G R (play (play p v a) v' a') ∨ J (play (play p v a) v' a'))) :
    ∀ p, J p → BobWinsIn G R true p := by
  suffices ∀ N, ∀ p, blanks R p = N → J p → BobWinsIn G R true p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hJ
  refine BobWinsIn.alice (hnc p hJ) (fun v hv a hl => ?_)
  rcases hstep p hJ v hv a hl with hb | ⟨v', hv', a', hl', hb' | hJ'⟩
  · exact BobWinsIn.blocked hb
  · exact BobWinsIn.bob v' a' hv' hl' (BobWinsIn.blocked hb')
  · refine BobWinsIn.bob v' a' hv' hl' (ih _ ?_ _ rfl hJ')
    rw [← hN]
    exact lt_trans (blanks_play_lt hv' hl'.1) (blanks_play_lt hv hl.1)

/-! ### Bob pairs moves outside a region -/

/-- No blank vertex of `R` is adjacent to a blank vertex of `E`. -/
def NoBlankEdge (G : SimpleGraph V) (R E : Set V) (p : Pos V n) : Prop :=
  ∀ u ∈ R, p u = none → ∀ w ∈ E, p w = none → ¬ G.Adj u w

lemma NoBlankEdge.play {R E : Set V} {p : Pos V n} (h : NoBlankEdge G R E p) (v : V) (a : Fin n) :
    NoBlankEdge G R E (play p v a) := by
  intro u hu hun w hw hwn
  rw [play_eq_none] at hun hwn
  exact h u hu hun.2 w hw hwn.2

theorem bobWinsIn_pair [Finite V] {R R' : Set V} (hRR : R ⊆ R') :
    ∀ p : Pos V n, NoBlankEdge G R (R' \ R) p →
      (BobWinsIn G R false p → Even (blanks (R' \ R) p) → BobWinsIn G R' false p) ∧
      (BobWinsIn G R true p → Even (blanks (R' \ R) p) → BobWinsIn G R' true p) ∧
      (BobWinsIn G R true p → ¬ Even (blanks (R' \ R) p) → BobWinsIn G R' false p) := by
  suffices ∀ N, ∀ p : Pos V n, blanks R' p = N → NoBlankEdge G R (R' \ R) p →
      (BobWinsIn G R false p → Even (blanks (R' \ R) p) → BobWinsIn G R' false p) ∧
      (BobWinsIn G R true p → Even (blanks (R' \ R) p) → BobWinsIn G R' true p) ∧
      (BobWinsIn G R true p → ¬ Even (blanks (R' \ R) p) → BobWinsIn G R' false p) from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hE
  have hlt : ∀ {v a}, v ∈ R' → p v = none → blanks R' (play p v a) < N := fun hv hn => by
    rw [← hN]; exact blanks_play_lt hv hn
  -- the three parts
  refine ⟨?_, ?_, ?_⟩
  · intro hb hev
    cases hb with
    | blocked hbl =>
      obtain ⟨u, hu, hun, hall⟩ := hbl
      exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
    | bob v a hv hl h =>
      refine BobWinsIn.bob v a (hRR hv) hl ?_
      refine ((ih _ (hlt (hRR hv) hl.1) _ rfl (hE.play v a)).2.1 h) ?_
      rwa [blanks_play_not_mem (fun h' => h'.2 hv)]
  · intro hb hev
    cases hb with
    | blocked hbl =>
      obtain ⟨u, hu, hun, hall⟩ := hbl
      exact BobWinsIn.blocked ⟨u, hRR hu, hun, hall⟩
    | alice hnc hall =>
      refine BobWinsIn.alice (fun hc => hnc (fun v hv => hc v (hRR hv))) (fun v hv a hl => ?_)
      by_cases hvR : v ∈ R
      · refine ((ih _ (hlt hv hl.1) _ rfl (hE.play v a)).1 (hall v hvR a hl)) ?_
        rwa [blanks_play_not_mem (fun h' => h'.2 hvR)]
      · have hag : Agree G R p (play p v a) :=
          Agree.play_out hvR (fun u hu hun huv => hE u hu hun v ⟨hv, hvR⟩ hl.1 huv) a
        refine ((ih _ (hlt hv hl.1) _ rfl (hE.play v a)).2.2
          (BobWinsIn.alice hnc hall |>.agree hag)) ?_
        exact Even.blanks_play ⟨hv, hvR⟩ hl.1 hev
  · intro hb hodd
    have hne : blanks (R' \ R) p ≠ 0 := fun h => hodd (h ▸ ⟨0, rfl⟩)
    obtain ⟨w, hw, hwn⟩ := exists_blank_of_blanks_ne_zero hne
    by_cases hbl : BlockedIn G R' p
    · exact BobWinsIn.blocked hbl
    obtain ⟨a, hl⟩ := exists_legal_of_not_blocked hbl hw.1 hwn
    refine BobWinsIn.bob w a hw.1 hl ?_
    have hag : Agree G R p (play p w a) :=
      Agree.play_out hw.2 (fun u hu hun huv => hE u hu hun w hw hwn huv) a
    refine ((ih _ (hlt hw.1 hwn) _ rfl (hE.play w a)).2.1 (hb.agree hag)) ?_
    exact Odd.blanks_play hw hwn hodd

/-! ### Alice answers in the same region -/

lemma AliceWinsIn.not_blocked_false {R : Set V} {p : Pos V n} (h : AliceWinsIn G R false p) :
    ¬ BlockedIn G R p := by
  cases h with
  | done hc => rintro ⟨v, hv, hn, -⟩; exact hc v hv hn
  | bob hnb _ => exact hnb

theorem aliceWinsIn_union [Finite V] {R₁ R₂ : Set V} (hdis : Disjoint R₁ R₂) :
    ∀ p : Pos V n, NoBlankEdge G R₁ R₂ p → AliceWinsIn G R₁ false p → AliceWinsIn G R₂ false p →
      Even (blanks R₁ p) → Even (blanks R₂ p) → AliceWinsIn G (R₁ ∪ R₂) false p := by
  suffices ∀ N, ∀ p : Pos V n, blanks (R₁ ∪ R₂) p = N → NoBlankEdge G R₁ R₂ p →
      AliceWinsIn G R₁ false p → AliceWinsIn G R₂ false p →
      Even (blanks R₁ p) → Even (blanks R₂ p) → AliceWinsIn G (R₁ ∪ R₂) false p from
    fun p => this _ p rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro p hN hE h1 h2 e1 e2
  have hnb : ¬ BlockedIn G (R₁ ∪ R₂) p := by
    rintro ⟨u, hu | hu, hun, hall⟩
    · exact h1.not_blocked_false ⟨u, hu, hun, hall⟩
    · exact h2.not_blocked_false ⟨u, hu, hun, hall⟩
  refine AliceWinsIn.bob hnb (fun v hv a hl => ?_)
  -- generic reply step, for the region containing v
  have key : ∀ {S T : Set V}, v ∈ S → AliceWinsIn G S false p → AliceWinsIn G T false p →
      Even (blanks S p) → Even (blanks T p) → (S = R₁ ∧ T = R₂ ∨ S = R₂ ∧ T = R₁) →
      AliceWinsIn G (R₁ ∪ R₂) true (play p v a) := by
    intro S T hvS hS hT eS eT hST
    have hdST : Disjoint S T := by
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [hdis, hdis.symm]
    have hvT : v ∉ T := fun hvT => Set.disjoint_left.mp hdST hvS hvT
    have hnoST : ∀ u ∈ T, p u = none → ¬ G.Adj u v := by
      intro u hu hun huv
      rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hE v hvS hl.1 u hu hun huv.symm
      · exact hE u hu hun v hvS hl.1 huv
    have hT' : AliceWinsIn G T false (play p v a) := hT.agree (Agree.play_out hvT hnoST a)
    have eT' : Even (blanks T (play p v a)) := by rwa [blanks_play_not_mem hvT]
    have oS : ¬ Even (blanks S (play p v a)) := Even.blanks_play hvS hl.1 eS
    cases hS with
    | done hc => exact absurd hl.1 (hc v hvS)
    | bob _ hall =>
      cases hall v hvS a hl with
      | done hc =>
        exfalso; apply oS
        rw [blanks_eq_zero.mpr hc]; exact ⟨0, rfl⟩
      | alice v' a' hnb' hv' hl' hS' =>
        have hv'T : v' ∉ T := fun hv'T => Set.disjoint_left.mp hdST hv' hv'T
        have hnoST' : ∀ u ∈ T, play p v a u = none → ¬ G.Adj u v' := by
          intro u hu hun huv
          have hv'n : p v' = none := (play_eq_none.mp hl'.1).2
          have hun' := (play_eq_none.mp hun).2
          rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hE v' hv' hv'n u hu hun' huv.symm
          · exact hE u hu hun' v' hv' hv'n huv
        have hT'' := hT'.agree (Agree.play_out hv'T hnoST' a')
        have eT'' : Even (blanks T (play (play p v a) v' a')) := by
          rwa [blanks_play_not_mem hv'T]
        have eS'' : Even (blanks S (play (play p v a) v' a')) := Odd.blanks_play hv' hl'.1 oS
        have hlt : blanks (R₁ ∪ R₂) (play (play p v a) v' a') < N := by
          have hv'U : v' ∈ R₁ ∪ R₂ := by
            rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            exacts [Or.inl hv', Or.inr hv']
          rw [← hN]
          exact lt_trans (blanks_play_lt hv'U hl'.1) (blanks_play_lt hv hl.1)
        refine AliceWinsIn.alice v' a' ?_ ?_ hl' ?_
        · intro hb
          obtain ⟨u, hu, hun, hall'⟩ := hb.play hl'
          rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rcases hu with hu | hu
            · exact hS'.not_blocked_false ⟨u, hu, hun, hall'⟩
            · exact hT''.not_blocked_false ⟨u, hu, hun, hall'⟩
          · rcases hu with hu | hu
            · exact hT''.not_blocked_false ⟨u, hu, hun, hall'⟩
            · exact hS'.not_blocked_false ⟨u, hu, hun, hall'⟩
        · rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [Or.inl hv', Or.inr hv']
        · rcases hST with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ih _ hlt _ rfl ((hE.play v a).play v' a') hS' hT'' eS'' eT''
          · exact ih _ hlt _ rfl ((hE.play v a).play v' a') hT'' hS' eT'' eS''
  rcases hv with hv | hv
  · exact key hv h1 h2 e1 e2 (Or.inl ⟨rfl, rfl⟩)
  · exact key hv h2 h1 e2 e1 (Or.inr ⟨rfl, rfl⟩)

/-! ### A won game yields a proper coloring -/

lemma colorable_of_complete {p : Pos V n} (hc : CompleteIn Set.univ p) (hp : Proper G p) :
    G.Colorable n := by
  refine ⟨SimpleGraph.Coloring.mk (fun v => (p v).get (Option.isSome_iff_ne_none.mpr
    (hc v trivial))) ?_⟩
  intro v w hvw heq
  apply hp v w ((p v).get (Option.isSome_iff_ne_none.mpr (hc v trivial))) hvw (by simp)
  rw [← Option.some_get (Option.isSome_iff_ne_none.mpr (hc w trivial)), ← heq, Option.some_get]

theorem AliceWinsIn.colorable {t : Bool} {p : Pos V n}
    (ha : AliceWinsIn G Set.univ t p) (hp : Proper G p) : G.Colorable n := by
  induction ha with
  | done hc => exact colorable_of_complete hc hp
  | alice v a _ _ hl _ ih => exact ih (hp.play hl)
  | @bob p hnb hall ih =>
    by_cases hc : CompleteIn Set.univ p
    · exact colorable_of_complete hc hp
    · simp only [CompleteIn, not_forall, not_not] at hc
      obtain ⟨v, -, hvn⟩ := hc
      obtain ⟨a, hl⟩ := exists_legal_of_not_blocked hnb trivial hvn
      exact ih v trivial a hl (hp.play hl)

/-! ### Parity via a fixed-point-free involution -/

theorem even_ncard_of_invol {W : Type*} (σ : W → W) (hσ : ∀ x, σ (σ x) = x) :
    ∀ (S : Set W), S.Finite → (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x) → Even S.ncard := by
  suffices ∀ N, ∀ (S : Set W), S.Finite → S.ncard = N → (∀ x ∈ S, σ x ∈ S ∧ σ x ≠ x) →
      Even N from fun S hS h => this _ S hS rfl h
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro S hS hN hinv
  rcases S.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · rw [Set.ncard_empty] at hN; subst hN; exact ⟨0, rfl⟩
  · have hsub : ({x, σ x} : Set W) ⊆ S := by
      intro y hy
      rcases hy with rfl | hy
      · exact hx
      · rw [Set.mem_singleton_iff] at hy; subst hy; exact (hinv x hx).1
    have h2 : ({x, σ x} : Set W).ncard = 2 := Set.ncard_pair (hinv x hx).2.symm
    have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hS
    rw [h2, hN] at hcard
    have := ih _ (by omega) (S \ {x, σ x}) (hS.sdiff) rfl (by
      intro y hy
      simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy ⊢
      refine ⟨⟨(hinv y hy.1).1, fun h => hy.2.2 ?_, fun h => hy.2.1 ?_⟩, (hinv y hy.1).2⟩
      · rw [← h, hσ]
      · rw [← hσ y, h, hσ])
    obtain ⟨r, hr⟩ := this
    exact ⟨r + 1, by omega⟩

lemma blanks_of_all_blank {S : Set V} {p : Pos V n} (h : ∀ v ∈ S, p v = none) :
    blanks S p = S.ncard := by
  unfold blanks; congr 1; ext v; simp only [Set.mem_ofPred_eq]
  exact ⟨fun h' => h'.1, fun h' => ⟨h', h v h'⟩⟩

/-! ### Available colors from few forbidden colors -/

open Classical in
/-- The colors present on neighbours of `v`. -/
noncomputable def forb (G : SimpleGraph V) (p : Pos V n) (v : V) : Finset (Fin n) :=
  Finset.univ.filter (fun a => ∃ w, G.Adj v w ∧ p w = some a)

lemma mem_forb {p : Pos V n} {v : V} {a : Fin n} :
    a ∈ forb G p v ↔ ∃ w, G.Adj v w ∧ p w = some a := by
  classical
  simp [forb]

lemma legal_iff_not_mem_forb {p : Pos V n} {v : V} {a : Fin n} (hv : p v = none) :
    Legal G p v a ↔ a ∉ forb G p v := by
  rw [mem_forb]; simp [Legal, hv]

lemma exists_not_mem_of_card_lt {s : Finset (Fin n)} (h : s.card < n) : ∃ a, a ∉ s := by
  by_contra hc
  push Not at hc
  have : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hc
  rw [this, Finset.card_univ, Fintype.card_fin] at h
  exact lt_irrefl _ h

lemma exists_legal_of_forb_card {p : Pos V n} {v : V} (hv : p v = none)
    (h : (forb G p v).card < n) : ∃ a, Legal G p v a := by
  obtain ⟨a, ha⟩ := exists_not_mem_of_card_lt h
  exact ⟨a, (legal_iff_not_mem_forb hv).mpr ha⟩

lemma forb_play_subset {p : Pos V n} {v x : V} {a : Fin n} :
    forb G (play p v a) x ⊆ insert a (forb G p x) := by
  intro c hc
  rw [mem_forb] at hc
  obtain ⟨w, hw, hwc⟩ := hc
  rw [play_eq_some] at hwc
  rcases hwc with ⟨-, rfl⟩ | ⟨-, hwc⟩
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (mem_forb.mpr ⟨w, hw, hwc⟩)

lemma forb_card_play_le {p : Pos V n} {v x : V} {a : Fin n} :
    (forb G (play p v a) x).card ≤ (forb G p x).card + 1 :=
  (Finset.card_le_card forb_play_subset).trans (Finset.card_insert_le _ _)

lemma forb_play_of_mem {p : Pos V n} {v x : V} {a : Fin n} (ha : a ∈ forb G p x) :
    forb G (play p v a) x ⊆ forb G p x := by
  intro c hc
  rcases Finset.mem_insert.mp (forb_play_subset hc) with rfl | h
  · exact ha
  · exact h

lemma forb_play_of_not_adj {p : Pos V n} {v x : V} {a : Fin n} (h : ¬ G.Adj x v) :
    forb G (play p v a) x ⊆ forb G p x := by
  intro c hc
  rw [mem_forb] at hc ⊢
  obtain ⟨w, hw, hwc⟩ := hc
  have hwv : w ≠ v := by rintro rfl; exact h hw
  exact ⟨w, hw, by rwa [play_ne _ hwv] at hwc⟩

end ZhuColoringGame
