import Conjectures.Erdos1194PerfectDifferences.SameLevelEnd
import Conjectures.Erdos1194PerfectDifferences.Count

/-!
# Erdős #1194: counting the free choices compatible with a digit pattern

For two distinct labels `n₁, n₂` of level `k` we bound the number of points `ω : Om q k`
for which the digit differences `dig ω n₁ i - dig ω n₂ i` follow a prescribed pattern on a
set of free slots and on some coordinates of the non-exceptional tests.

* A free slot of `n₁` is one coordinate of `ω`; the pattern fixes it (`slot_fiber`).
* For a test whose projections of `n₁, n₂` differ, the difference of the two stored squares
  is an injective affine function of the shift (`test_fiber`): prescribing `|J|` of its
  `m` coordinates leaves at most `q^{m - |J|}` shifts.
* `pattern_count` multiplies these bounds over disjoint coordinate groups
  (`card_forall_le`).
-/

set_option linter.unusedSectionVars false

open Finset Polynomial
open scoped Classical

namespace Erdos1194PerfectDifferences

section Groups

variable (q : ℕ)

/-- The coordinate of the free digit of label `n` at slot `c`. -/
noncomputable def gSlot (k n c : ℕ) : Finset (Idx q k) :=
  if h : n < (9 * q) ^ k ∧ c < hi k then {Sum.inr (⟨n, h.1⟩, ⟨c, h.2⟩)} else ∅

/-- The shift coordinates of letter `L`. -/
noncomputable def gTest (k L : ℕ) : Finset (Idx q k) :=
  if h : L < 3 then univ.image (fun j : Fin (rmax k) => Sum.inl (⟨L, h⟩, j)) else ∅

/-- The coordinate groups: `inl c` a free slot of `n`, `inr L` the shift of letter `L`. -/
noncomputable def grp (k n : ℕ) : ℕ ⊕ ℕ → Finset (Idx q k)
  | Sum.inl c => gSlot q k n c
  | Sum.inr L => gTest q k L

end Groups

section Fibers

variable {q : ℕ} [hqp : Fact q.Prime]

theorem free_congr {k : ℕ} {ω ω' : Om q k} {n c : ℕ}
    (h : ∀ (h : n < (9 * q) ^ k ∧ c < hi k),
      ω (Sum.inr (⟨n, h.1⟩, ⟨c, h.2⟩)) = ω' (Sum.inr (⟨n, h.1⟩, ⟨c, h.2⟩))) :
    free q ω n c = free q ω' n c := by
  unfold free; split_ifs with hh
  · rw [h hh]
  · rfl

theorem shift_congr {k : ℕ} {ω ω' : Om q k} {L : ℕ}
    (h : ∀ (hL : L < 3) (j : Fin (rmax k)), ω (Sum.inl (⟨L, hL⟩, j)) = ω' (Sum.inl (⟨L, hL⟩, j))) :
    shift q ω L = shift q ω' L := by
  funext j; unfold shift; split_ifs with hh
  · rw [h hh.1 ⟨j, hh.2⟩]
  · rfl

theorem mem_gSlot {k n c : ℕ} {x : Idx q k} (hx : x ∈ gSlot q k n c) :
    ∃ h : n < (9 * q) ^ k ∧ c < hi k, x = Sum.inr (⟨n, h.1⟩, ⟨c, h.2⟩) := by
  unfold gSlot at hx
  split_ifs at hx with h
  · exact ⟨h, mem_singleton.mp hx⟩
  · simp at hx

theorem mem_gTest {k L : ℕ} {x : Idx q k} (hx : x ∈ gTest q k L) :
    ∃ (hL : L < 3) (j : Fin (rmax k)), x = Sum.inl (⟨L, hL⟩, j) := by
  unfold gTest at hx
  split_ifs at hx with h
  · obtain ⟨j, -, rfl⟩ := mem_image.mp hx
    exact ⟨h, j, rfl⟩
  · simp at hx

theorem card_gSlot {k n c : ℕ} (h1 : n < (9 * q) ^ k) (h2 : c < hi k) :
    (gSlot q k n c).card = 1 := by
  unfold gSlot; rw [dite_eq_left ⟨h1, h2⟩]; rfl

theorem card_gTest {k L : ℕ} (hL : L < 3) : (gTest q k L).card = rmax k := by
  unfold gTest; rw [dite_eq_left hL, card_image_of_injective]
  · simp
  · intro a b h; simpa using h

/-- A free slot of `n₁` is determined by the pattern. -/
theorem slot_fiber {k n₁ n₂ c : ℕ} (hne : n₁ ≠ n₂) (τ : ℤ) (ω : Om q k) :
    (univ.filter (fun ω' => AgreeOff (gSlot q k n₁ c) ω ω' ∧
      (free q ω' n₁ c : ℤ) - free q ω' n₂ c = τ)).card ≤ 1 := by
  rw [card_le_one]
  intro a ha b hb
  simp only [mem_filter, mem_univ, true_and] at ha hb
  have h2 : free q a n₂ c = free q b n₂ c := by
    refine free_congr fun h => ?_
    have hx : (Sum.inr (⟨n₂, h.1⟩, ⟨c, h.2⟩) : Idx q k) ∉ gSlot q k n₁ c := by
      intro hm
      obtain ⟨_, he⟩ := mem_gSlot hm
      simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at he
      exact hne he.1.symm
    rw [← ha.1 _ hx, ← hb.1 _ hx]
  have h1 : free q a n₁ c = free q b n₁ c := by
    have := ha.2; have := hb.2; omega
  funext x
  by_cases hx : x ∈ gSlot q k n₁ c
  · obtain ⟨h, rfl⟩ := mem_gSlot hx
    unfold free at h1
    rw [dite_eq_left h, dite_eq_left h] at h1
    exact Fin.ext h1
  · rw [← ha.1 x hx, ← hb.1 x hx]

theorem tR_le_rmax {k L : ℕ} (hL : L < 3) : tR (act k L) ≤ rmax k := by
  unfold rmax; interval_cases L <;> omega

theorem two_ne_zero_fld (hq3 : 3 ≤ q) (i : ℕ) : (2 : Fld q i) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : Fld q i) = 0 := by exact_mod_cast h
  rw [CharP.cast_eq_zero_iff (Fld q i) q] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

/-- The stored difference of squares is an injective affine function of the shift. -/
theorem test_fiber (hq3 : 3 ≤ q) {k L : ℕ} (hL : L < 3) {n₁ n₂ : ℕ}
    (hδ : proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂))
    (J : Finset (Fin (tM (act k L)))) (τ : Fin (tM (act k L)) → ZMod q) (ω : Om q k) :
    (univ.filter (fun ω' => AgreeOff (gTest q k L) ω ω' ∧ ∀ o ∈ J,
      crd q (act k L) k (shift q ω' L) (lp q n₁) o -
        crd q (act k L) k (shift q ω' L) (lp q n₂) o = τ o)).card ≤
      q ^ (rmax k - tR (act k L) + (tM (act k L) - J.card)) := by
  set A := univ.filter (fun ω' => AgreeOff (gTest q k L) ω ω' ∧ ∀ o ∈ J,
      crd q (act k L) k (shift q ω' L) (lp q n₁) o -
        crd q (act k L) k (shift q ω' L) (lp q n₂) o = τ o) with hA_def
  have hR := tR_le_rmax (k := k) hL
  rcases A.eq_empty_or_nonempty with hA | ⟨a0, ha0⟩
  · rw [hA, card_empty]; exact Nat.zero_le _
  let Dv : Om q k → Fin (tM (act k L)) → ZMod q := fun a =>
    crd q (act k L) k (shift q a L) (lp q n₁) - crd q (act k L) k (shift q a L) (lp q n₂)
  let φ : Om q k → (Fin (rmax k - tR (act k L)) → Fin q) ×
      ({o : Fin (tM (act k L)) // o ∉ J} → ZMod q) :=
    fun a => (fun j => a (Sum.inl (⟨L, hL⟩, ⟨tR (act k L) + j, by omega⟩)),
      fun o => Dv a o.1 - Dv a0 o.1)
  have hcard : Fintype.card ((Fin (rmax k - tR (act k L)) → Fin q) ×
      ({o : Fin (tM (act k L)) // o ∉ J} → ZMod q))
      = q ^ (rmax k - tR (act k L) + (tM (act k L) - J.card)) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      ZMod.card, pow_add]
    congr 2
    rw [Fintype.card_subtype, show univ.filter (fun o => o ∉ J) = Jᶜ by ext; simp, card_compl,
      Fintype.card_fin]
  rw [← hcard, ← card_univ]
  refine card_le_card_of_injOn φ (fun _ _ => mem_coe.mpr (mem_univ _)) ?_
  intro a ha b hb hab
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, A] at ha hb
  have hab1 := congrArg Prod.fst hab
  have hab2 := congrArg Prod.snd hab
  simp only [φ] at hab1 hab2
  -- the two difference vectors agree
  have hD : Dv a = Dv b := by
    funext o
    by_cases ho : o ∈ J
    · simp only [Dv, Pi.sub_apply]; rw [ha.2 o ho, hb.2 o ho]
    · have := congrFun hab2 ⟨o, ho⟩
      simpa using this
  have hsq : sv q (act k L) k (shift q a L) (lp q n₁) ^ 2 -
      sv q (act k L) k (shift q a L) (lp q n₂) ^ 2 =
      sv q (act k L) k (shift q b L) (lp q n₁) ^ 2 -
        sv q (act k L) k (shift q b L) (lp q n₂) ^ 2 := by
    apply (bas q (act k L)).equivFun.injective
    rw [map_sub, map_sub]
    exact hD
  rw [sv_eq, sv_eq, sv_eq, sv_eq] at hsq
  have hδ' : ell (act k L) (lp q n₁) - ell (act k L) (lp q n₂) ≠ 0 := by
    intro h0
    apply hδ
    have : proj q (act k L) (lp q n₁ - lp q n₂) = 0 := by
      apply proj_eq_zero_of_ell; rw [map_sub]; exact h0
    unfold proj at this ⊢
    rw [sub_modByMonic, sub_eq_zero] at this
    exact this
  have htg : tg (act k L) k (shift q a L) = tg (act k L) k (shift q b L) := by
    have e : (ell (act k L) (lp q n₁) - ell (act k L) (lp q n₂)) *
        (2 * (tg (act k L) k (shift q a L) - tg (act k L) k (shift q b L))) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp e with e | e
    · exact absurd e hδ'
    · rcases mul_eq_zero.mp e with e | e
      · exact absurd e (two_ne_zero_fld hq3 (act k L))
      · exact sub_eq_zero.mp e
  have hvin : vinS q (act k L) k (shift q a L) = vinS q (act k L) k (shift q b L) :=
    (bas q (act k L)).equivFun.symm.injective htg
  funext x
  by_cases hx : x ∈ gTest q k L
  · obtain ⟨hL', j, rfl⟩ := mem_gTest hx
    by_cases hj : (j : ℕ) < tR (act k L)
    · have h1 := congrFun hvin ⟨j, by have := tR_lt_tM (act k L); omega⟩
      simp only [vinS, hj, ite_true] at h1
      unfold shift at h1
      rw [dite_eq_left ⟨hL', j.2⟩, dite_eq_left ⟨hL', j.2⟩] at h1
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (Fin.isLt _),
        Nat.mod_eq_of_lt (Fin.isLt _)] at h1
      exact Fin.ext h1
    · have := congrFun hab1 ⟨(j : ℕ) - tR (act k L), by have := j.2; omega⟩
      simp only at this
      have e : (⟨tR (act k L) + ((j : ℕ) - tR (act k L)), by omega⟩ : Fin (rmax k)) = j := by
        ext; simp; omega
      rw [e] at this
      exact this
  · rw [← ha.1 x hx, ← hb.1 x hx]

end Fibers

section PatternCount

theorem indep_of_dep {q : ℕ} [Fact q.Prime] {k : ℕ} {g : Finset (Idx q k)} {P : Om q k → Prop} (D : Idx q k → Prop)
    (hP : ∀ ω ω', (∀ x, D x → ω x = ω' x) → (P ω ↔ P ω')) (hg : ∀ x ∈ g, ¬ D x) :
    IndepOf g P := fun ω ω' h => hP ω ω' fun x hx => h x fun hm => hg x hm hx


/-- The events of the coordinate groups. -/
noncomputable def ev (q : ℕ) [Fact q.Prime] (k n₁ n₂ : ℕ) (tS : ℕ → ℤ)
    (J : ∀ L, Finset (Fin (tM (act k L)))) (tT : ∀ L, Fin (tM (act k L)) → ZMod q) :
    ℕ ⊕ ℕ → Om q k → Prop
  | Sum.inl c => fun ω => (free q ω n₁ c : ℤ) - free q ω n₂ c = tS c
  | Sum.inr L => fun ω => ∀ o ∈ J L,
      crd q (act k L) k (shift q ω L) (lp q n₁) o - crd q (act k L) k (shift q ω L) (lp q n₂) o
        = tT L o

variable {q : ℕ} [hqp : Fact q.Prime] (hq : 2 ^ Gq ≤ q)
include hq

/-- **The pattern count.**  If an event forces the differences of the free digits of `n₁, n₂`
on the slots `FS` and the differences of the stored squares on the coordinates `J L` of the
non-exceptional tests `L ∈ NE`, then it has at most
`|Om| · ∏_{L ∈ NE} q^{-(tR - (tM - |J L|))} · q^{-|FS|}` points. -/
theorem pattern_count {k : ℕ} {n₁ n₂ : ℕ} (h₁ : n₁ < (9 * q) ^ k) (hne : n₁ ≠ n₂)
    (FS : Finset ℕ) (hFS : ∀ c ∈ FS, c < hi k)
    (NE : Finset ℕ) (hNE : ∀ L ∈ NE, L < 3 ∧ proj q (act k L) (lp q n₁) ≠ proj q (act k L) (lp q n₂))
    (J : ∀ L, Finset (Fin (tM (act k L)))) (tS : ℕ → ℤ) (tT : ∀ L, Fin (tM (act k L)) → ZMod q)
    (E : Om q k → Prop) [DecidablePred E]
    (hE : ∀ ω, E ω → (∀ c ∈ FS, (free q ω n₁ c : ℤ) - free q ω n₂ c = tS c) ∧
      (∀ L ∈ NE, ∀ o ∈ J L, crd q (act k L) k (shift q ω L) (lp q n₁) o -
        crd q (act k L) k (shift q ω L) (lp q n₂) o = tT L o)) :
    (univ.filter E).card * (q ^ FS.card * ∏ _L ∈ NE, q ^ rmax k) ≤
      (∏ L ∈ NE, q ^ (rmax k - tR (act k L) + (tM (act k L) - (J L).card))) *
        Fintype.card (Om q k) := by
  have hq0 : NeZero q := ⟨by have := q_pos hq; omega⟩
  have hq3 := three_le_q hq
  set S : Finset (ℕ ⊕ ℕ) := FS.disjSum NE
  let c : ℕ ⊕ ℕ → ℕ := Sum.elim (fun _ => 1)
    (fun L => q ^ (rmax k - tR (act k L) + (tM (act k L) - (J L).card)))
  have main := card_forall_le (R := q) S (grp q k n₁) (ev q k n₁ n₂ tS J tT) (fun _ => True) c
    (fun s _ => indepOf_const _ True)
    (by
      intro s hs t ht hst
      rcases s with c₀ | L₀ <;> rcases t with c₁ | L₁
      · -- slot vs slot
        refine indep_of_dep (fun x => ∃ (h : c₁ < hi k), ∃ n : Fin ((9 * q) ^ k),
            ((n : ℕ) = n₁ ∨ (n : ℕ) = n₂) ∧ x = Sum.inr (n, ⟨c₁, h⟩)) ?_ ?_
        · intro ω ω' hD
          show (free q ω n₁ c₁ : ℤ) - free q ω n₂ c₁ = tS c₁ ↔
            (free q ω' n₁ c₁ : ℤ) - free q ω' n₂ c₁ = tS c₁
          rw [free_congr (fun h => hD _ ⟨h.2, ⟨n₁, h.1⟩, Or.inl rfl, rfl⟩),
            free_congr (fun h => hD _ ⟨h.2, ⟨n₂, h.1⟩, Or.inr rfl, rfl⟩)]
        · intro x hx ⟨h, n, _, hxe⟩
          obtain ⟨_, rfl⟩ := mem_gSlot hx
          simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxe
          exact hst (by rw [hxe.2])
      · -- slot group, test event
        refine indep_of_dep (fun x => ∃ j, x = Sum.inl j) ?_ ?_
        · intro ω ω' hD
          show (∀ o ∈ J L₁, _ = _) ↔ (∀ o ∈ J L₁, _ = _)
          rw [shift_congr (fun hL j => hD _ ⟨_, rfl⟩)]
        · intro x hx ⟨j, hj⟩
          obtain ⟨_, rfl⟩ := mem_gSlot hx
          cases hj
      · -- test group, slot event
        refine indep_of_dep (fun x => ∃ j, x = Sum.inr j) ?_ ?_
        · intro ω ω' hD
          show (free q ω n₁ c₁ : ℤ) - free q ω n₂ c₁ = tS c₁ ↔
            (free q ω' n₁ c₁ : ℤ) - free q ω' n₂ c₁ = tS c₁
          rw [free_congr (fun h => hD _ ⟨_, rfl⟩), free_congr (fun h => hD _ ⟨_, rfl⟩)]
        · intro x hx ⟨j, hj⟩
          obtain ⟨_, _, rfl⟩ := mem_gTest hx
          cases hj
      · -- test vs test
        refine indep_of_dep (fun x => ∃ (hL : L₁ < 3) (j : Fin (rmax k)),
            x = Sum.inl (⟨L₁, hL⟩, j)) ?_ ?_
        · intro ω ω' hD
          show (∀ o ∈ J L₁, _ = _) ↔ (∀ o ∈ J L₁, _ = _)
          rw [shift_congr (fun hL j => hD _ ⟨hL, j, rfl⟩)]
        · intro x hx ⟨hL, j, hxe⟩
          obtain ⟨_, j', rfl⟩ := mem_gTest hx
          simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.mk.injEq] at hxe
          exact hst (by rw [hxe.1]))
    (by
      intro s hs ω
      rcases s with c₀ | L₀
      · have := slot_fiber (q := q) (k := k) (c := c₀) hne (tS c₀) ω
        convert this using 3
        all_goals rfl
      · have hL := hNE L₀ (by simpa [S] using hs)
        have := test_fiber hq3 hL.1 hL.2 (J L₀) (tT L₀) ω
        convert this using 3
        all_goals rfl)
  -- simplify the product formula
  have hsub : univ.filter E ⊆ univ.filter (fun ω => (∀ s ∈ S, ev q k n₁ n₂ tS J tT s ω) ∧ True) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, and_true] at hω ⊢
    obtain ⟨hs, ht⟩ := hE ω hω
    intro s hsS
    rcases s with c₀ | L₀
    · exact hs c₀ (by simpa [S] using hsS)
    · exact ht L₀ (by simpa [S] using hsS)
  have hprod1 : ∏ s ∈ S, q ^ (grp q k n₁ s).card = q ^ FS.card * ∏ L ∈ NE, q ^ rmax k := by
    rw [prod_disjSum]
    congr 1
    · rw [prod_congr rfl (fun c₀ hc₀ => by
        show q ^ (gSlot q k n₁ c₀).card = q ^ 1
        rw [card_gSlot h₁ (hFS c₀ hc₀)])]
      simp
    · exact prod_congr rfl (fun L hL => by
        show q ^ (gTest q k L).card = q ^ rmax k
        rw [card_gTest (hNE L hL).1])
  have hprod2 : ∏ s ∈ S, c s = ∏ L ∈ NE, q ^ (rmax k - tR (act k L) + (tM (act k L) - (J L).card)) := by
    rw [prod_disjSum]; simp [c]
  rw [hprod1, hprod2] at main
  have hQ : (univ.filter (fun _ : Om q k => True)).card = Fintype.card (Om q k) := by
    rw [filter_true, card_univ]
  rw [hQ] at main
  exact le_trans (Nat.mul_le_mul_right _ (card_le_card hsub)) main

end PatternCount

end Erdos1194PerfectDifferences
