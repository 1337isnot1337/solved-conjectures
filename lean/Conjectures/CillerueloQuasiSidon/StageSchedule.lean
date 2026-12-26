import Conjectures.CillerueloQuasiSidon.StageSeq
import Conjectures.CillerueloQuasiSidon.StageCrs
import Conjectures.CillerueloQuasiSidon.StageGeneration
import Conjectures.CillerueloQuasiSidon.StagePlaneChange
import Conjectures.CillerueloQuasiSidon.StageLineReady
import Conjectures.CillerueloQuasiSidon.StageTwoLabel
import Mathlib.Tactic

/-!
# The goal from a schedule of generations

A `StageSeq` is infinite, while a construction by generations supplies finitely many stages at a
time. `GenerationSchedule` is the interface between the two: a predicate `Good e` on stages (the
state from which generation `e` starts) such that from every good stage a finite path of stages of
quality `e` leads to a stage which is good for generation `e + 1`. `goal_of_schedule` proves the
goal from it. No `GenerationSchedule` is constructed.

`GenerationSchedule.ofPaths` builds a schedule from composable paths (`Stage.Path`). Of the existing
constructions, the waiting chain (`ReadyStage.exists_path`) and the insertion with its change of
plane (`exists_plane_path_from`) continue a given stage. The latter ends in a `LineStart` stage, which
unchanged stages continue, not in a `ReadyStage`.
The path theorem for two labels chooses its own first stage, planes, codes and moduli.
-/

open Finset
open scoped Classical

namespace CillerueloQuasiSidon

namespace Stage

/-- A boundary of quality `e` between two consecutive stages: a relation between their marks on
which the sum of the values is injective and which discards at most a proportion `1 / (e + 1)` of
the pairs of an old level of the second half and a new level. -/
def Step (e : ℕ) (s t : Stage) : Prop :=
  t.h = s.h + s.W ∧ (∀ k < 3, s.rad k = t.rad k) ∧ ∃ R : s.Mk → t.Mk → Prop,
    (∀ μ ν, R μ ν → s.Valid μ ∧ t.Valid ν) ∧
    (∀ μ ν μ' ν', R μ ν → R μ' ν' → s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') ∧
    ∀ a b, a < s.W → b < t.W → s.W ≤ 2 * a →
      ((((s.marks a ×ˢ t.marks b).filter fun p => ¬ R p.1 p.2).card : ℝ) ≤
        1 / (e + 1) * (s.marks a).card * (t.marks b).card)

/-- A stage of quality `e`: volume constant at most `C`, width at least `max 1 e`, and at most a
proportion `1 / (e + 1)` of discarded pairs inside the stage. -/
def Fine (C : ℝ) (e : ℕ) (t : Stage) : Prop :=
  t.Cv ≤ C ∧ 1 ≤ t.W ∧ e ≤ t.W ∧ t.frac ≤ 1 / (e + 1)

/-- The relation `Stage.Crs` with injectivity gives a boundary of every quality. -/
lemma step_of_crs {s t : Stage} (e : ℕ) (hh : t.h = s.h + s.W)
    (hrad : ∀ k < 3, s.rad k = t.rad k)
    (hinj : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') : Step e s t :=
  ⟨hh, hrad, Stage.Crs s t, fun _ _ h => Stage.crs_valid h,
    fun μ ν μ' ν' h h' he => hinj μ μ' ν ν' h h' he,
    fun _ _ ha hb h2 => Stage.card_not_crs_le s t _ (by positivity) ha hb h2⟩

/-- A boundary of higher quality is a boundary of lower quality. -/
lemma Step.mono {e e' : ℕ} {s t : Stage} (he : e ≤ e') (h : Step e' s t) : Step e s t := by
  obtain ⟨hh, hrad, R, hv, hi, hb⟩ := h
  refine ⟨hh, hrad, R, hv, hi, fun a b ha hb' h2 => (hb a b ha hb' h2).trans ?_⟩
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ he)

/-- A boundary of quality `e` without any condition on the radices. A boundary into a stage whose
lowest positions are a merge of the lowest positions of the older stage (the consolidation at the
end of a generation) is of this kind only; `Step` also records that the first three radices agree,
which a transport by `Stage.swap02` needs. -/
def Step0 (e : ℕ) (s t : Stage) : Prop :=
  t.h = s.h + s.W ∧ ∃ R : s.Mk → t.Mk → Prop,
    (∀ μ ν, R μ ν → s.Valid μ ∧ t.Valid ν) ∧
    (∀ μ ν μ' ν', R μ ν → R μ' ν' → s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') ∧
    ∀ a b, a < s.W → b < t.W → s.W ≤ 2 * a →
      ((((s.marks a ×ˢ t.marks b).filter fun p => ¬ R p.1 p.2).card : ℝ) ≤
        1 / (e + 1) * (s.marks a).card * (t.marks b).card)

lemma Step.toStep0 {e : ℕ} {s t : Stage} (h : Step e s t) : Step0 e s t :=
  ⟨h.1, h.2.2⟩

/-- The relation `Stage.Crs` with injectivity gives a boundary of every quality, with no condition
on the radices. -/
lemma step0_of_crs {s t : Stage} (e : ℕ) (hh : t.h = s.h + s.W)
    (hinj : ∀ (μ μ' : s.Mk) (ν ν' : t.Mk), Stage.Crs s t μ ν → Stage.Crs s t μ' ν' →
      s.val μ + t.val ν = s.val μ' + t.val ν' → μ = μ' ∧ ν = ν') : Step0 e s t :=
  ⟨hh, Stage.Crs s t, fun _ _ h => Stage.crs_valid h,
    fun μ ν μ' ν' h h' he => hinj μ μ' ν ν' h h' he,
    fun _ _ ha hb h2 => Stage.card_not_crs_le s t _ (by positivity) ha hb h2⟩

lemma Fine.mono {C C' : ℝ} {e e' : ℕ} {t : Stage} (hC : C ≤ C') (he : e ≤ e') (h : Fine C e' t) :
    Fine C' e t :=
  ⟨h.1.trans hC, h.2.1, he.trans h.2.2.1, h.2.2.2.trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ he))⟩

/-- One stage of a path: a boundary of quality `e` into a stage of quality `e`. -/
def Link (C : ℝ) (e : ℕ) (s t : Stage) : Prop := Step e s t ∧ Fine C e t

/-- One stage of a path whose boundary has no condition on the radices. -/
def Link0 (C : ℝ) (e : ℕ) (s t : Stage) : Prop := Step0 e s t ∧ Fine C e t

lemma Link.toLink0 {C : ℝ} {e : ℕ} {s t : Stage} (h : Link C e s t) : Link0 C e s t :=
  ⟨h.1.toStep0, h.2⟩

/-- A nonempty path of stages of quality `e` leading from `s` to `t`. Paths compose by
`Relation.TransGen.trans`. -/
abbrev Path (C : ℝ) (e : ℕ) : Stage → Stage → Prop := Relation.TransGen (Link C e)

lemma Path.mono {C C' : ℝ} {e e' : ℕ} {s t : Stage} (hC : C ≤ C') (he : e ≤ e')
    (h : Path C e' s t) : Path C' e s t :=
  Relation.TransGen.mono (fun _ _ h => ⟨h.1.mono he, h.2.mono hC he⟩) _ _ h

/-- A nonempty path of stages of quality `e` leading from `s` to `t`, whose boundaries carry no
condition on the radices. Paths compose by `Relation.TransGen.trans`. -/
abbrev Path0 (C : ℝ) (e : ℕ) : Stage → Stage → Prop := Relation.TransGen (Link0 C e)

lemma Path.toPath0 {C : ℝ} {e : ℕ} {s t : Stage} (h : Path C e s t) : Path0 C e s t :=
  Relation.TransGen.mono (fun _ _ h => h.toLink0) _ _ h

/-- A path as a list of stages, with `Step0` boundaries. -/
lemma Path0.exists_list {C : ℝ} {e : ℕ} {s t : Stage} (h : Path0 C e s t) :
    ∃ (l : List Stage) (hl : l ≠ []), List.IsChain (Step0 e) (s :: l) ∧ (∀ x ∈ l, Fine C e x) ∧
      l.getLast hl = t := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    exact ⟨[t], List.cons_ne_nil _ _, by simpa using h.1, by simpa using h.2, rfl⟩
  | head h _ ih =>
    obtain ⟨l, hl, hc, hf, hg⟩ := ih
    exact ⟨_ :: l, List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨h.1, hc⟩,
      List.forall_mem_cons.2 ⟨h.2, hf⟩, (List.getLast_cons hl).trans hg⟩

/-- A path as a list of stages. -/
lemma Path.exists_list {C : ℝ} {e : ℕ} {s t : Stage} (h : Path C e s t) :
    ∃ (l : List Stage) (hl : l ≠ []), List.IsChain (Step e) (s :: l) ∧ (∀ x ∈ l, Fine C e x) ∧
      l.getLast hl = t := by
  induction h using Relation.TransGen.head_induction_on with
  | single h =>
    exact ⟨[t], List.cons_ne_nil _ _, by simpa using h.1, by simpa using h.2, rfl⟩
  | head h _ ih =>
    obtain ⟨l, hl, hc, hf, hg⟩ := ih
    exact ⟨_ :: l, List.cons_ne_nil _ _, List.isChain_cons_cons.2 ⟨h.1, hc⟩,
      List.forall_mem_cons.2 ⟨h.2, hf⟩, (List.getLast_cons hl).trans hg⟩

end Stage

/-- A schedule of generations with volume constant at most `C`. -/
structure GenerationSchedule (C : ℝ) where
  /-- the stages from which generation `e` can start -/
  Good : ℕ → Stage → Prop
  start : ∃ s, Good 0 s
  step : ∀ e s, Good e s → ∃ (l : List Stage) (hl : l ≠ []),
    List.IsChain (Stage.Step0 e) (s :: l) ∧ (∀ t ∈ l, Stage.Fine C e t) ∧
      Good (e + 1) (l.getLast hl)

/-- A schedule from paths: it suffices that from every good stage of generation `e` a path leads
to a good stage of generation `e + 1`. -/
noncomputable def GenerationSchedule.ofPaths {C : ℝ} (Good : ℕ → Stage → Prop)
    (start : ∃ s, Good 0 s)
    (step : ∀ e s, Good e s → ∃ t, Stage.Path0 C e s t ∧ Good (e + 1) t) :
    GenerationSchedule C where
  Good := Good
  start := start
  step e s h := by
    obtain ⟨t, hp, hg⟩ := step e s h
    obtain ⟨l, hl, hc, hf, rfl⟩ := hp.exists_list
    exact ⟨l, hl, hc, hf, hg⟩

namespace GenerationSchedule

variable {C : ℝ} (G : GenerationSchedule C)

/-- A position in the sequence: the current stage and the rest of the path of its generation. -/
private structure Node where
  e : ℕ
  cur : Stage
  rest : List Stage
  chain : List.IsChain (Stage.Step0 e) (cur :: rest)
  fine : ∀ t ∈ cur :: rest, Stage.Fine C e t
  good : G.Good (e + 1) ((cur :: rest).getLast (List.cons_ne_nil _ _))

/-- The first stage of the path of generation `e` from a good stage, entered from that stage. -/
private lemma exists_enter (e : ℕ) (s : Stage) (h : G.Good e s) :
    ∃ n : G.Node, n.e = e ∧ Stage.Step0 e s n.cur := by
  obtain ⟨l, hl, hc, hf, hg⟩ := G.step e s h
  match l, hl, hc, hf, hg with
  | t :: l, _, hc, hf, hg =>
    rw [List.isChain_cons_cons] at hc
    exact ⟨⟨e, t, l, hc.2, hf, hg⟩, rfl, hc.1⟩

private lemma exists_next (n : G.Node) :
    ∃ m : G.Node, Stage.Step0 m.e n.cur m.cur ∧ n.e ≤ m.e ∧
      (∀ r rs, n.rest = r :: rs → m.e = n.e ∧ m.rest = rs) ∧
      (n.rest = [] → m.e = n.e + 1) := by
  obtain ⟨e, cur, rest, chain, fine, good⟩ := n
  cases rest with
  | nil =>
    obtain ⟨m, he, hs⟩ := G.exists_enter (e + 1) cur good
    refine ⟨m, he ▸ hs, show e ≤ m.e by omega, fun r rs h => ?_, fun _ => he⟩
    exact absurd h (List.cons_ne_nil r rs).symm
  | cons r rs =>
    rw [List.isChain_cons_cons] at chain
    refine ⟨⟨e, r, rs, chain.2, fun t ht => fine t (List.mem_cons_of_mem _ ht),
      (List.getLast_cons (List.cons_ne_nil r rs)) ▸ good⟩, chain.1, le_rfl, ?_,
      fun h => absurd h (List.cons_ne_nil r rs)⟩
    intro r' rs' h
    exact ⟨rfl, (List.cons.inj h).2⟩

private noncomputable def next (n : G.Node) : G.Node := (G.exists_next n).choose

private noncomputable def first : G.Node :=
  (G.exists_enter 0 _ G.start.choose_spec).choose

private noncomputable def node (s : ℕ) : G.Node := G.next^[s] G.first

private lemma node_succ (s : ℕ) : G.node (s + 1) = G.next (G.node s) :=
  Function.iterate_succ_apply' _ _ _

private lemma step_node (s : ℕ) :
    Stage.Step0 (G.node (s + 1)).e (G.node s).cur (G.node (s + 1)).cur := by
  rw [node_succ]
  exact (G.exists_next (G.node s)).choose_spec.1

private lemma e_mono : Monotone fun s => (G.node s).e :=
  monotone_nat_of_le_succ fun s => by
    change (G.node s).e ≤ (G.node (s + 1)).e
    rw [node_succ]
    exact (G.exists_next (G.node s)).choose_spec.2.1

/-- A generation ends after finitely many stages. -/
private lemma exists_e_succ (s : ℕ) : ∃ s', (G.node s).e + 1 ≤ (G.node s').e := by
  induction hr : (G.node s).rest generalizing s with
  | nil =>
    refine ⟨s + 1, le_of_eq ?_⟩
    rw [node_succ]
    exact ((G.exists_next (G.node s)).choose_spec.2.2.2 hr).symm
  | cons r rs ih =>
    have h := (G.exists_next (G.node s)).choose_spec.2.2.1 r rs hr
    have h1 : (G.node (s + 1)).e = (G.node s).e := by rw [node_succ]; exact h.1
    have h2 : (G.node (s + 1)).rest = rs := by rw [node_succ]; exact h.2
    obtain ⟨s', hs'⟩ := ih (s + 1) h2
    exact ⟨s', h1 ▸ hs'⟩

private lemma e_unbounded (E : ℕ) : ∃ s₀, ∀ s, s₀ ≤ s → E ≤ (G.node s).e := by
  suffices ∃ s₀, E ≤ (G.node s₀).e by
    obtain ⟨s₀, h⟩ := this
    exact ⟨s₀, fun s hs => h.trans (G.e_mono hs)⟩
  induction E with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ E ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨s', hs'⟩ := G.exists_e_succ s
    exact ⟨s', by omega⟩

private lemma fine_node (s : ℕ) : Stage.Fine C (G.node s).e (G.node s).cur :=
  (G.node s).fine _ (List.mem_cons_self ..)

/-- The sequence of stages of a schedule. -/
noncomputable def toStageSeq : StageSeq where
  St s := (G.node s).cur
  Cv := C
  Crs s := (G.step_node s).2.choose
  hh s := (G.step_node s).1
  hW s := (G.fine_node s).2.1
  hCv s := (G.fine_node s).1
  crs_valid s := (G.step_node s).2.choose_spec.1
  crs_inj s := (G.step_node s).2.choose_spec.2.1
  wide J := by
    obtain ⟨s₀, h⟩ := G.e_unbounded J
    exact ⟨s₀, fun s hs => (h s hs).trans (G.fine_node s).2.2.1⟩
  small ε hε := by
    obtain ⟨E, hE⟩ := exists_nat_one_div_lt hε
    obtain ⟨s₀, h⟩ := G.e_unbounded E
    refine ⟨s₀, fun s hs => (G.fine_node s).2.2.2.trans (le_trans ?_ hE.le)⟩
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (h s hs))
  crs_bad ε hε := by
    obtain ⟨E, hE⟩ := exists_nat_one_div_lt hε
    obtain ⟨s₀, h⟩ := G.e_unbounded E
    refine ⟨s₀, fun s hs a b ha hb h2 => ?_⟩
    refine ((G.step_node s).2.choose_spec.2.2 a b ha hb h2).trans ?_
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_trans ?_ hE.le)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
    refine one_div_le_one_div_of_le (by positivity) ?_
    exact_mod_cast Nat.succ_le_succ ((h s hs).trans (G.e_mono s.le_succ))

end GenerationSchedule

/-- **The goal from a schedule of generations.** -/
theorem goal_of_schedule {C : ℝ} (G : GenerationSchedule C) : Goal := goal_of_stageSeq G.toStageSeq

/-- **Waiting from a given stage**: from a ready stage at a large level, a path of any positive
number `N` of unchanged stages leads to a ready stage. The planes, codes, moduli and labels are
those of the given stage. -/
theorem ReadyStage.exists_path {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} {W : ℕ} {ε : ℝ} {n K j e H : ℕ}
    (hp : p.Prime) (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hPp : P.Prime)
    (hdet : haveI := Fact.mk hPp; ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hex : ∀ h, H ≤ h → ∀ s, ∃ st : Stage, st.h = h ∧ ReadyStage p P M Z d W ε n K s st)
    (hW : 1 ≤ W) (heW : e ≤ W) (he : 1 / (n : ℝ) + 2 * ε ≤ 1 / (e + 1))
    {s : Stage} (hs : ReadyStage p P M Z d W ε n K j s) (hH : H ≤ s.h) {N : ℕ} (hN : 0 < N) :
    ∃ t : Stage, ReadyStage p P M Z d W ε n K (j + N) t ∧ t.h = s.h + N * W ∧
      Stage.Path (64 * K) e s t := by
  have one : ∀ (j : ℕ) (s : Stage), ReadyStage p P M Z d W ε n K j s → H ≤ s.h →
      ∃ t : Stage, ReadyStage p P M Z d W ε n K (j + 1) t ∧ t.h = s.h + W ∧
        Stage.Link (64 * K) e s t := by
    intro j s hs hH
    obtain ⟨t, hh, ht⟩ := hex (s.h + W) (by omega) (j + 1)
    obtain ⟨tW, -, tC, tf⟩ := ht.basic
    refine ⟨t, ht, hh, Stage.step_of_crs e (by rw [hh, hs.basic.1])
      (fun k _ => by rw [hs.layout.hrad, ht.layout.hrad])
      fun μ μ' ν ν' hc hc' hsum => hs.crs_inj hp hp3 h3n hPp hdet ht.toClassStage hh hc hc' hsum, ?_⟩
    exact ⟨tC.le, by omega, by omega, tf ▸ he⟩
  induction N, hN using Nat.le_induction with
  | base =>
    obtain ⟨t, ht, hh, hl⟩ := one j s hs hH
    exact ⟨t, ht, by rw [hh, show Nat.succ 0 = 1 from rfl, one_mul], .single hl⟩
  | succ N _ ih =>
    obtain ⟨t, ht, hh, hpath⟩ := ih
    obtain ⟨u, hu, huh, hl⟩ := one (j + N) t ht (by omega)
    exact ⟨u, hu, by rw [huh, hh]; ring, hpath.tail hl⟩

/-- **The boundary into the older stage of an insertion**: the older stage `s` has its data for the
steps of `r`, and `r` is an `InsertionTarget` whose steps are not divisible by the steps of `s`. -/
theorem ClassStage.crs_inj_target {p P M Z : ℕ} {d : ℕ → ℤ × ℤ} [Fact p.Prime] [Fact P.Prime]
    {W : ℕ} {ε : ℝ} {n K j : ℕ} (hp3 : 3 ≤ p) (h3n : 3 * n ≤ p) (hj : j % 3 = 1)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0) {s r : Stage}
    (hs : ClassStage p P M Z d W ε n K j s) (ho : OlderData d W n j r.step s)
    (hr : InsertionTarget p P M Z d n s.step r) (hrW : r.W = W) (hrn : r.n = n)
    (hh : r.h = s.h + W)
    (hgap : 4 * s.X0 < r.X0)
    {μ μ' : s.Mk} {ν ν' : r.Mk} (hc : Stage.Crs s r μ ν) (hc' : Stage.Crs s r μ' ν')
    (hsum : s.val μ + r.val ν = s.val μ' + r.val ν') : μ = μ' ∧ ν = ν' := by
  classical
  obtain ⟨m, wordE, idxE, levE, τ, hlev, hidx, hdist, hcomp, hτr, hτsep, off1⟩ := ho
  have eP : s.P = P := hs.layout.hP
  have eM : s.M = M := hs.layout.hM
  have eW : s.W = W := hs.basic.1
  have en : s.n = n := hs.basic.2.1
  have hcl : cls n j = n := by unfold cls; rw [hj, one_mul]
  have hstep := hs.layout.hstepP
  rw [en] at hstep
  have hsX := hs.layout.hX
  have hrX : r.X0 = 2 ^ (s.h + W) / (32 * p * P) := by rw [hr.hX, hh]
  have hD : 0 < 32 * p * P := by
    have := (Fact.out : P.Prime).pos
    have := (Fact.out : p.Prime).pos
    positivity
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl => by
    have := (hr.hstep l hl).1
    omega
  have hs' : LayoutCore p s.P s.M d n s := by
    rw [eP, eM, ← hcl]
    exact hs.layout.toLayoutCore
  have hr' : LayoutCore p s.P s.M d (2 * n) r := by
    rw [eP, eM]
    exact hr.core
  have hdet' : ∀ (q : ℕ) [Fact q.Prime], q = P → ∀ i < p, ∀ j < p, i ≠ j →
      det2 (dirZ q d i) (dirZ q d j) ≠ 0 := by
    intro q _ e
    subst e
    exact hdet
  have hdz : ∀ u ∈ diffSet (diffSet ({0} : Finset ℤ)), u = 0 := by
    intro u hu
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hu
    simpa using hu
  refine Stage.crs_inj_of s r p n (2 * n) hp3 d 1 (fun _ => 0) (fun _ => {0})
    (simpleRad p s.P) 2 (fun _ _ => 0) (fun _ _ => 0) hs'.older
    (hr'.younger (by rw [hr'.hU, hs'.hU]))
    (fun _ _ _ _ _ _ _ _ _ _ _ k h1 h2 => by omega) (by rw [eW, hrW]) (by rw [hrn, en])
    (by rw [en]; omega) (by rw [en]; omega) (by
      rw [en, Set.disjoint_left]
      intro x h1 h2
      rw [Set.mem_Ico] at h1 h2
      omega) (hdet' _ eP)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ m wordE idxE levE τ (by rw [eW]; exact hlev) hidx
    hdist (by rw [eW]; exact hcomp) (by rw [en]; exact hτr) ?_ ?_ ?_ hc hc' hsum
  · rw [en]
    exact fun l hl => by simpa using hrpos l hl
  · rw [en]
    intro i hi l hl
    rw [ZMod.isUnit_iff_coprime, one_mul]
    exact (Nat.Prime.coprime_iff_not_dvd (hstep i hi).1).2 (hr.havoid i hi l hl)
  · rw [en]
    intro i _ l _ x hx hne
    exact absurd (by rw [hdz x hx]; simp) hne
  · rw [en]
    intro l hl
    rw [one_mul]
    exact le_trans (by omega) (hr.hstep l hl).1
  · rw [en]
    intro l hl u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩
  · exact fun _ _ => by simp
  · intro μ ν av bv hav hμ hbv hν
    have q := s.mem_marks.1 hμ
    have q' := r.mem_marks.1 hν
    have hi : μ.1.1 < n := en ▸ q.1
    have hl : ν.1.1 < n := hrn ▸ q'.1
    refine below_arith s.U₂ s.Aq r.Aq (32 * p * P) s.h W s.X0 r.X0 av μ.2.1 (s.step μ.1.1)
      μ.2.2.1 (s.shift μ.1.1 μ.2.1) (r.step ν.1.1) ν.2.2.1 (r.shift ν.1.1 ν.2.1)
      (le_of_eq (by rw [hs'.hU, eP]; ring)) s.hAq_le ?_ ?_
      (by omega) (eW ▸ hav) q.2.2.1.2 (hstep _ hi).2.2 q.2.2.2.1 ?_ (hr.hstep _ hl).2
      q'.2.2.2.1 ?_
    · have := r.hAq_ge
      rwa [hh, hr'.hU, ← hs'.hU] at this
    · rw [hrX]
      exact Nat.div_mul_le_self _ _
    · rw [← sq]
      exact hs.layout.hshift _ (en.symm ▸ hi) _
    · rw [← sq]
      exact hr.hshift _ hl _
  · rw [en]
    intro i hi l hl k hk k' hk' hne hobs
    exact hτsep i hi l hl k hk k' hk' hne hobs
  · rw [en]
    intro i hi l hl k hk z
    have := off1 i hi l hl k hk z
    rwa [show cls n (j + 1) = 2 * n by unfold cls; rw [show (j + 1) % 3 = 2 by omega]] at this
  · rw [en]
    intro l hl σ hσ i hi w x z
    obtain rfl : σ = 0 := by
      have := hr.core.hS
      omega
    exact hr.younger l (hrn ▸ hl) (n + i) (by omega) (by omega) w x z

/-- **The insertion and change of plane from a given ready stage.** With the planes and codes
`P, M, Z, d` of the given stage there is a second plane with prime `P'` such that from every ready
stage at a large level a path of stages leads to a stage of width `W'` in the plane `P'` which can
be continued (`LineStart`), and then through any number `N` of unchanged stages. -/
theorem exists_plane_path_from (e W W' : ℕ) (hW3 : 3 ≤ W) (hW3' : 3 ≤ W') (heW : e ≤ W)
    (heW' : e ≤ W') (ε : ℝ) (hε : 0 < ε) (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (n K : ℕ)
    (hn : 2 ≤ n) (h3n : 3 * n ≤ p) (hK : p ≤ K * n) (hWn : 448 * n * n ≤ 2 ^ W)
    (hn4' : n ≤ 4 ^ W') (he : 1 / (n : ℝ) + 1 / n + 2 * ε ≤ 1 / (e + 1))
    (Hs Nd : ℕ) (hHs : 1 ≤ Hs) (hpNd : p ≤ Nd)
    (P M Z : ℕ) [Fact P.Prime] (d : ℕ → ℤ × ℤ)
    (hdet : ∀ i < p, ∀ j < p, i ≠ j → det2 (dirZ P d i) (dirZ P d j) ≠ 0)
    (hC : ClassData p P M Z d W ε n K) :
    ∃ (P' M' Z' : ℕ) (d' : ℕ → ℤ × ℤ) (_ : P'.Prime), P < P' ∧
      SecPlane P' M' Z' d' W' ε Hs Nd ∧ ∃ H : ℕ, ∀ j s,
      ReadyStage p P M Z d W ε n K j s → H ≤ s.h → ∀ N : ℕ, ∃ u : Stage,
        Stage.Path (512 * K) e s u ∧ LineStart p P' M' Z' P d' d W' ε n K (1 + N) u ∧
          s.h + N * W' < u.h := by
  have : Fact p.Prime := ⟨hp⟩
  have hPp : P.Prime := Fact.out
  have hn4 : n ≤ 4 ^ W := by
    have h1 : n ≤ 2 ^ W := by
      have : n ≤ 448 * n * n := by nlinarith
      omega
    exact le_trans h1 (Nat.pow_le_pow_left (by norm_num) W)
  have hD : 0 < 32 * p * P := by
    have := hPp.pos
    have := hp.pos
    positivity
  have hfr : 1 / (n : ℝ) + 2 * ε ≤ 1 / (e + 1) := by
    have : (0 : ℝ) ≤ 1 / n := by positivity
    linarith
  obtain ⟨H₁, hready⟩ := exists_readyStage_of hC hW3 h3n hn4
  obtain ⟨P', M', Z', d', hP', hPP, ⟨hdet', hC', hSec⟩, H₂, hgen⟩ := exists_plane_generation W W'
    hW3 hW3' ε hε p hp hp3 n K hn h3n hK hWn hn4' Hs Nd hHs hpNd P M Z d hdet hC
  have : Fact P'.Prime := ⟨hP'⟩
  obtain ⟨H₃, hline⟩ := exists_lineReady (L := P) (dL := d) hC' hW3' hp3 h3n hK hn4' hdet
  obtain ⟨g, hold⟩ := exists_olderStage hC h3n
  obtain ⟨h₁, hb⟩ := boundary_hyps_large W n p P hW3 hD
  refine ⟨P', M', Z', d', hP', hPP, hSec, H₁ + H₂ + H₃ + g + h₁, fun j s hs hH N => ?_⟩
  -- waiting up to a stage of class `0`
  obtain ⟨q, hq, qh, hpath⟩ := hs.exists_path (e := e) hp hp3 h3n hPp hdet hready (by omega) heW
    hfr (by omega : H₁ ≤ s.h) (by omega : 0 < 3 - j % 3)
  have hqh : s.h ≤ q.h := by omega
  obtain ⟨b1, b2, b3, b4⟩ := hb (q.h + W) (by omega)
  set X := 2 ^ (q.h + W) / (32 * p * P) with hX
  obtain ⟨cstep, -⟩ := stepFun_spec b1
  have eh : q.h + W + W - W = q.h + W := by omega
  obtain ⟨r, s₁, t, -, ⟨r_h, r_W, r_n, -, -, r_Cv, r_frac, rt⟩, ⟨sh, sW, -, -, -, sC, sf⟩,
    ⟨th, tW, -, -, -, tC, tf, tline⟩, -, hrr, hrs, -, hts, hst, -, -, -⟩ :=
    hgen (q.h + W + W) (by omega) (stepFun n X)
      (fun l hl => ⟨(cstep l hl).1, by rw [eh, ← hX]; exact (cstep l hl).2.1⟩)
  -- the older stage of the insertion
  have rX : r.X0 = 2 ^ (q.h + W + W) / (32 * p * P) := by rw [rt.hX, r_h]
  have hrlo : ∀ l < n, 2 ^ (q.h + W + W) / (32 * p * P) ≤ r.step l := fun l hl =>
    rX ▸ (rt.hstep l hl).1
  have hrhi : ∀ l < n, r.step l ≤ 4 * (2 ^ (q.h + W + W) / (32 * p * P)) := fun l hl =>
    rX ▸ (rt.hstep l hl).2
  have hmul : X * 2 ^ W ≤ 2 ^ (q.h + W + W) / (32 * p * P) := by
    rw [hX]; exact X0_mul_le _ _ W hD
  have hXX : X ≤ 2 ^ (q.h + W + W) / (32 * p * P) :=
    le_trans (Nat.le_mul_of_pos_right _ (by positivity)) hmul
  have hXpos : 0 < X := by
    rcases Nat.eq_zero_or_pos X with h | h
    · rw [h] at b4; omega
    · exact h
  have hrpos : ∀ l < n, 0 < r.step l := fun l hl =>
    lt_of_lt_of_le hXpos (le_trans hXX (hrlo l hl))
  have hdz : ∀ x ∈ diffSet (diffSet ({0} : Finset ℤ)), x = 0 := by
    intro x hx
    rw [diffSet_singleton_zero, diffSet_singleton_zero] at hx
    simpa using hx
  obtain ⟨shift, m, wordE, idxE, levE, τ, hsh, hlev, hidx, hdist, hcomp, hτr, hτsep⟩ :=
    exists_shifts_tau W n n X X (X * X + 1) 1 (4 ^ (q.h + W) / (16 * p ^ 2 * P ^ 2) + 1)
      (stepFun n X) r.step (fun _ => {0}) (Nat.succ_pos _) le_rfl hn4
      (fun i hi l hl => by
        rw [one_mul, ZMod.isUnit_iff_coprime]
        exact (Nat.Prime.coprime_iff_not_dvd (cstep i hi).1).2 (rt.havoid i hi l hl))
      (fun i _ l _ x hx hne => absurd (by rw [hdz x hx]; simp) hne)
      (fun l hl => ⟨by rw [one_mul]; exact hrpos l hl, by
        rw [one_mul]; have := hrhi l hl; omega⟩)
      (fun l hl => by rw [one_mul]; exact le_trans hXX (hrlo l hl))
      (fun l hl x hx => by
        rw [Finset.mem_singleton] at hx
        subst hx
        exact ⟨le_rfl, by have := hrpos l hl; push_cast; omega⟩)
      (fun l hl => by
        rw [diffSet_singleton_zero, Finset.card_singleton, one_mul]
        have := le_trans hmul (hrlo l hl)
        calc 4 * X * 1 * 2 ^ W = 4 * (X * 2 ^ W) := by ring
          _ ≤ 10 * r.step l := Nat.mul_le_mul (by norm_num) this)
  obtain ⟨v, vh, hv, hvo, vX, vstep, -, -⟩ := hold (q.h + W) (by omega) (j + (3 - j % 3) + 1)
    r.step shift m wordE idxE levE τ
    (fun i hi w => by
      have := hsh i hi w
      rw [← hX, sq]
      omega) hlev hidx hdist hcomp hτr hτsep
  rw [← hX] at vX vstep
  obtain ⟨vW, vn, vC, vf⟩ := hv.basic
  have hqv : Stage.Step e q v := Stage.step_of_crs e (by rw [vh, hq.basic.1])
    (fun k _ => by rw [hq.layout.hrad, hv.layout.hrad])
    fun μ μ' ν ν' hc hc' hsum => hq.crs_inj hp hp3 h3n hPp hdet hv vh hc hc' hsum
  have hvr : Stage.Step e v r := Stage.step_of_crs e (by rw [r_h, vh, vW])
    (fun k _ => by rw [hv.layout.hrad, rt.core.hrad])
    fun μ μ' ν ν' hc hc' hsum => hv.crs_inj_target hp3 h3n (by omega) hdet hvo (vstep ▸ rt) r_W
      r_n (by rw [r_h, vh]) (by rw [vX, rX]; exact b3) hc hc' hsum
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hle : (64 : ℝ) * K ≤ 512 * K := by linarith
  have rW1 : 1 ≤ r.W := by omega
  have hpt : Stage.Path (512 * K) e s t := by
    refine (((((hpath.mono hle le_rfl).tail ⟨hqv, ?_⟩).tail ⟨hvr, ?_⟩).tail
      ⟨Stage.step_of_crs e (by omega) hrr hrs, ?_⟩).tail ⟨Stage.step_of_crs e (by omega) hts hst, ?_⟩)
    · exact ⟨vC.le.trans hle, by omega, by omega, vf ▸ hfr⟩
    · exact ⟨r_Cv.le.trans hle, rW1, by omega, r_frac ▸ hfr⟩
    · exact ⟨sC.le, by omega, by omega, sf ▸ he⟩
    · exact ⟨tC.le, by omega, by omega, tf ▸ he⟩
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨t, hpt, tline, by omega⟩
  · obtain ⟨u, hu, uh, hchain⟩ := tline.exists_chain hp3 h3n hdet' hdet hline (by omega) hN
      (Stage.Link (512 * K) e) fun x y hh hrad hinj yW yC yf =>
        ⟨Stage.step_of_crs e hh hrad hinj, yC.le, by omega, by omega, yf ▸ he⟩
    exact ⟨u, hpt.trans hchain, hu, by omega⟩

/-- The two-label boundaries of `exists_two_label_boundaries` as a path of three stages. -/
theorem exists_two_label_path (e W : ℕ) (hW3 : 3 ≤ W) (heW : e ≤ W) (ε : ℝ) (hε : 0 < ε) (p : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (n n' n₃ L K K' K₃ : ℕ) [Fact L.Prime] (hn : 2 ≤ n)
    (hn' : 2 ≤ n') (hn₃ : 2 ≤ n₃) (hn₃n : n₃ ≤ n + 1) (h4n : 4 * n ≤ p) (hK : p ≤ K * n)
    (hn4 : n + 1 ≤ 4 ^ W) (hL : 2 * n + 2 * n' + n₃ ≤ L) (hK' : 4 * L ≤ K' * n')
    (hK₃ : L ≤ K₃ * n₃) (he : 1 / (n : ℝ) + 1 / n + 2 * ε ≤ 1 / (e + 1))
    (he' : 1 / (n : ℝ) + 1 / n' + 2 * ε ≤ 1 / (e + 1))
    (he₃ : 1 / (n₃ : ℝ) + 1 / n₃ + 2 * ε ≤ 1 / (e + 1)) :
    ∃ H : ℕ, ∀ h, H ≤ h → ∃ s t u : Stage, s.h = h ∧
      List.IsChain (Stage.Step e) [s, t, u] ∧
      ∀ x ∈ [s, t, u], Stage.Fine (max (512 * K) (max (64 * K * K') (512 * K₃))) e x := by
  obtain ⟨H, hH⟩ := exists_two_label_boundaries W hW3 ε hε p hp hp3 n n' n₃ L K K' K₃ hn hn' hn₃
    hn₃n h4n hK hn4 hL hK' hK₃
  refine ⟨H, fun h₀ h => ?_⟩
  obtain ⟨s, t, u, ⟨sh, sW, -, -, sC, sf⟩, ⟨th, tW, -, -, tC, tf⟩, ⟨uh, uW, -, -, uC, uf⟩,
    hrst, hst, -, hrtu, htu, -⟩ := hH h₀ h
  refine ⟨s, t, u, sh, ?_, ?_⟩
  · simp only [List.isChain_cons_cons, List.IsChain.singleton, and_true]
    exact ⟨Stage.step_of_crs e (by omega) hrst hst, Stage.step_of_crs e (by omega) hrtu htu⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨⟨sC.le.trans (le_max_left _ _), by omega, by omega, sf ▸ he⟩,
      ⟨tC.le.trans ((le_max_left _ _).trans (le_max_right _ _)), by omega, by omega, tf ▸ he'⟩,
      ⟨uC.le.trans ((le_max_right _ _).trans (le_max_right _ _)), by omega, by omega, uf ▸ he₃⟩⟩

end CillerueloQuasiSidon
