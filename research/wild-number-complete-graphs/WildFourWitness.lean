import WildFourReduction
import WildFourSaturation
import WildFourRainbow

/-!
# From a rainbow five-set to one of the six search families

Each presentation uses the actual vertex and colour labels. In particular
the proof takes account of the distinguished positions in the saturated
cases. Equivalence under permutations, concrete local tests and finite
enumeration are separate from this argument.
-/
namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C] (F : Factorization V C)
    {E U W : Finset V} {f : Family} {p a q : V} {n : ℕ}

/-- In a saturated presentation the first five vertices form a rainbow
set W. Vertex q lies on both doubled colours of the six-set preceding a. -/
def Layout (E W U : Finset V) (a : V) (f : Family) : Prop :=
  if f.sat then
    Disjoint E W ∧ W.card = 5 ∧ (∀ c, (F.ends W c).card = 0 ∨ (F.ends W c).card = 2) ∧
      ∃ q ∈ E, q ≠ a ∧ U.erase a = insert q W ∧
        (∀ c ∈ F.doubles (U.erase a), q ∈ F.ends (U.erase a) c) ∧
        (F.doubles (U.erase q)).card = if f = .S0 then 2 else 3
  else W = ∅

/-- Vertex a is the seventh vertex of the presentation. -/
structure Presentation (E W U : Finset V) (a : V) (J : Judge C) (f : Family) : Prop where
  size : U.card = 7
  clean : F.NoTriple U
  doubles : (F.doubles U).card = f.n
  flags : (E ∩ U).card = f.flags
  tested : F.BaseTest E J U
  faces : ∀ x ∈ U, 2 ≤ (F.doubles (U.erase x)).card
  layout : F.Layout E W U a f
  last : a ∈ U
  exceptional : a ∈ E ↔ f = .P ∨ f = .S0
  core : F.Core (U.erase a)
  proper : Function.Injective (F.star E (U.erase a) a).spoke
  available : ∀ i : U.erase a, i.val ∉ F.ends (U.erase a) ((F.star E (U.erase a) a).spoke i)
  avoids : F.hits (F.star E (U.erase a) a) = 0
  missing : F.carries (F.star E (U.erase a) a) + f.n = 8

/-- The extension brings in two missing colours for six doubles,
and one for seven doubles. None of the old doubles may be touched. -/
theorem extension (E : Finset V) (hc : Fintype.card C = 15)
    (b : F.Base p U n) (ha : a ∈ U) (core : F.Core (U.erase a)) :
    F.hits (F.star E (U.erase a) a) = 0 ∧ F.carries (F.star E (U.erase a) a) + n = 8 := by
  constructor
  · apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro c hm
    obtain ⟨hd, hu⟩ := mem_filter.mp hm
    have h4 := (mem_filter.mp hd).2
    have count := F.insert_count (notMem_erase a U) c
    rw [insert_erase ha, h4, ite_eq_left ((F.mem_used E (notMem_erase a U) c).mp hu)] at count
    have := b.2.2.1 c
    omega
  · have face := F.relation core.2.1
    rw [core.1, core.2.2, hc] at face
    have miss := F.missing_insert E (notMem_erase a U)
    rw [insert_erase ha] at miss
    have := F.missing_card hc b
    omega

/-- Any ordered search covering this presentation has a successful branch. -/
def Survives (E W U : Finset V) (a : V) (J : Judge C) (f : Family) : Prop :=
  ∀ P : Search (Star U C), F.Covers E W a J f P →
    ∀ _ : LinearOrder (Star U C), P.Ordered → P.Success 0 ∅

/-- A presentation and a guarantee valid for every covering search. -/
def Witness (E : Finset V) (J : Judge C) : Prop :=
  ∃ W U a f, F.Presentation E W U a J f ∧ F.Survives E W U a J f

variable [Fintype V]

private theorem finish (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) (ex : F.Extra E W f)
    (hp : p ∈ E) (b : F.Base p U f.n) (count : (E ∩ U).card = f.flags)
    (r : F.StarRules E W U a f) (lay : F.Layout E W U a f) (ha : a ∈ U)
    (flag : a ∈ E ↔ f = .P ∨ f = .S0) (core : F.Core (U.erase a)) :
    F.Witness E J := by
  obtain ⟨old, miss⟩ := F.extension E hc b ha core
  refine ⟨W, U, a, f, ⟨b.2.1, b.2.2.1, b.2.2.2.1, count, F.base_local he J h U, ?_,
    lay, ha, flag, core, F.spoke_inj E (notMem_erase a U), F.spoke_free E (notMem_erase a U),
    old, miss⟩, ?_⟩
  · intro x hx
    have size : (U.erase x).card = 6 := by rw [card_erase_of_mem hx, b.2.1]
    have clean : F.NoTriple (U.erase x) := by
      intro c
      have hc' := F.insert_count (notMem_erase x U) c
      rw [insert_erase hx] at hc'
      have := b.2.2.1 c
      split at hc' <;> omega
    have bound := F.relation clean
    rw [size, hc] at bound
    have := h.six _ size (fun sub => b.1 (mem_of_mem_erase (sub hp)))
    omega
  · intro P cov ord ordered
    obtain ⟨_, good⟩ := F.feasible hv hc he J h ex b count r P cov
    exact P.complete_of_feasible ordered good

private theorem ordinary (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (hf : f = .O6 ∨ f = .O7) (ex : F.Extra E ∅ f)
    (hp : p ∈ E) (b : F.Base p U f.n) (out : Disjoint E U) : F.Witness E J := by
  obtain ⟨a, ha, core⟩ := b.2.2.2.2
  have clear : a ∉ E := disjoint_right.mp out ha
  have count : (E ∩ U).card = f.flags := by
    rw [disjoint_iff_inter_eq_empty.mp out, card_empty]
    rcases hf with rfl | rfl <;> rfl
  have rules : F.StarRules E ∅ U a f := by
    rcases hf with rfl | rfl <;> constructor <;> simp [Family.sat]
  refine F.finish hv hc he J h ex hp b count rules ?_ ha ?_ core
  · rcases hf with rfl | rfl <;> rfl
  · rcases hf with rfl | rfl <;> simp [clear]

/-- First try an ordinary six-double seven-set. If none exists the O7
search can apply the stronger ordinary frame test. -/
private theorem from_core (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) {T : Finset V}
    (hT : Disjoint E T) (core : F.Core T) : F.Witness E J := by
  have ex6 : F.Extra E ∅ .O6 := by constructor <;> simp [Family.sat]
  by_cases six : ∃ U p, p ∈ E ∧ Disjoint E U ∧ F.Base p U 6
  · obtain ⟨U, p, hp, out, b⟩ := six
    exact F.ordinary hv hc he J h (.inl rfl) ex6 hp b out
  rcases F.anchor_three hc he hT core with
      ⟨U, p, n, hp, out, b, hn⟩ | ⟨U, p, a, hp, both, b, old, allowed⟩
  · rcases hn with rfl | rfl
    · exact (six ⟨U,p,hp,out,b⟩).elim
    have ex7 : F.Extra E ∅ .O7 := by
      refine ⟨by simp [Family.sat], ?_, by simp⟩
      intro _ A dis size clean hd
      have avoids := disjoint_left.mp dis hp
      exact six ⟨A, p, hp, dis, F.six_base hc avoids size clean hd
        (fun S sub h6 => h.six _ h6 (fun le => avoids (sub (le hp))))⟩
    exact F.ordinary hv hc he J h (.inr rfl) ex7 hp b out
  · have exP : F.Extra E ∅ .P := by constructor <;> simp [Family.sat]
    have rules : F.StarRules E ∅ U a .P :=
      ⟨empty_subset _, fun _ => allowed, by simp, by simp [Family.sat]⟩
    obtain ⟨ea,ha⟩ := mem_inter.mp (show a ∈ E ∩ U by simp [both])
    exact F.finish hv hc he J h exP hp b (by rw [both, card_singleton]; rfl)
      rules rfl ha (by simp [ea]) old

omit [Fintype V] in
private theorem sat_layout (hW : Disjoint E W) (h5 : W.card = 5)
    (simple : ∀ c, (F.ends W c).card = 0 ∨ (F.ends W c).card = 2)
    (sat : F.Saturated E W) (hq : q ∈ E) (ha : a ∉ W) (ne : a ≠ q)
    (hf : f.sat = true) (flag : a ∈ E ↔ f = .S0) :
    F.Layout E W (insert a (insert q W)) a f := by
  have out := disjoint_left.mp hW hq
  rw [Layout, ite_eq_left hf]
  refine ⟨hW,h5,simple,q,hq,ne.symm,erase_insert (by simp [ne,ha]),?_,?_⟩
  · rw [erase_insert (by simp [ne, ha])]
    intro c hc
    have hd := (mem_filter.mp hc).2
    rw [F.insert_count out] at hd
    have := simple c
    have hc' : F.mate c q ∈ W := by split at hd <;> omega
    exact mem_filter.mpr ⟨mem_insert_self .., mem_insert_of_mem hc'⟩
  · rw [erase_insert_of_ne ne, erase_insert out]
    by_cases h : f = .S0
    · rw [ite_eq_left h]
      exact (sat.core a (flag.mpr h)).2.2
    · rw [ite_eq_right h]
      exact (sat.ordinary a ha (mt flag.mp h)).2

private theorem sat_finish (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J)
    (hW : Disjoint E W) (h5 : W.card = 5)
    (simple : ∀ c, (F.ends W c).card = 0 ∨ (F.ends W c).card = 2)
    (sat : F.Saturated E W) (hq : q ∈ E) (ha : a ∉ W) (ne : a ≠ q)
    (hf : f.sat = true) (flag : a ∈ E ↔ f = .S0) (ex : F.Extra E W f)
    (hp : p ∈ E.erase q) (b : F.Base p (insert a (insert q W)) f.n)
    (old : f = .S0 → ∀ x ∉ insert a (insert q W), x ∉ E →
      F.Types (F.star E (insert q W) x)) : F.Witness E J := by
  have out : a ∉ insert q W := by simp [ne, ha]
  have count : (E ∩ insert a (insert q W)).card = f.flags := by
    have eq : E ∩ insert q W = {q} := by
      rw [inter_insert_of_mem hq, disjoint_iff_inter_eq_empty.mp hW]
      simp
    by_cases ea : a ∈ E
    · rw [inter_insert_of_mem ea, eq, card_pair ne, flag.mp ea]
      rfl
    · rw [inter_insert_of_notMem ea, eq, card_singleton]
      have not0 := mt flag.mpr ea
      cases f <;> first | rfl | contradiction
  have rules : F.StarRules E W (insert a (insert q W)) a f := by
    refine ⟨fun _ hx => mem_insert_of_mem (mem_insert_of_mem hx), ?_, ?_, fun _ => sat.rank⟩
    · rintro rfl
      contradiction
    · rw [erase_insert out]
      exact old
  refine F.finish hv hc he J h ex (mem_of_mem_erase hp) b count rules
    (F.sat_layout hW h5 simple sat hq ha ne hf flag) (mem_insert_self ..) ?_ ?_
  · have notP : f ≠ .P := by rintro rfl; contradiction
    simp [notP, flag]
  · rw [erase_insert out]
    exact sat.core q hq

private theorem from_saturation (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) (hW : Disjoint E W) (h5 : W.card = 5)
    (simple : ∀ c, (F.ends W c).card = 0 ∨ (F.ends W c).card = 2)
    (sat : F.Saturated E W) : F.Witness E J := by
  have noCore : ∀ T, Disjoint E T → ¬ F.Core T :=
    fun T dis core => sat.none ⟨T,dis,core⟩
  have ex6 : F.Extra E W .S6 := ⟨fun _ => noCore, by simp, by simp⟩
  have use6 {q a p : V} (hq : q ∈ E) (ha : a ∉ W) (ea : a ∉ E)
      (hp : p ∈ E.erase q) (b : F.Base p (insert a (insert q W)) 6) : F.Witness E J :=
    F.sat_finish hv hc he J h hW h5 simple sat hq ha (fun e => ea (e ▸ hq)) rfl
      (by simp [ea]) ex6 hp b (by simp)
  rcases F.six_saturated hc he h.six hW h5 sat with ⟨q,hq,a,ha,ea,p,hp,b⟩ | exclusion
  · exact use6 hq ha ea hp b
  obtain ⟨q,hq⟩ := card_pos.mp (show 0 < E.card by omega)
  rcases F.saturated_anchor hc he hW sat hq with
      ⟨a,ha,ea,_,p,hp,n,b,hn⟩ | ⟨a,ha,p,hp,b,old⟩
  · rcases hn with rfl | rfl
    · exact use6 hq ha ea hp b
    have ex7 : F.Extra E W .S7 := ⟨fun _ => noCore, by simp, fun _ => exclusion⟩
    exact F.sat_finish hv hc he J h hW h5 simple sat hq ha (fun e => ea (e ▸ hq)) rfl
      (by simp [ea]) ex7 hp b (by simp)
  · obtain ⟨ne,ea⟩ := mem_erase.mp ha
    have ex0 : F.Extra E W .S0 := ⟨fun _ => noCore, by simp, by simp⟩
    exact F.sat_finish hv hc he J h hW h5 simple sat hq (disjoint_left.mp hW ea) ne rfl
      (by simp [ea]) ex0 hp b (fun _ => old)

/-- An ordinary core leads to O6, O7 or P. Otherwise saturation
leads to S0, S6 or S7, using the same chosen rainbow five-set. -/
theorem branch (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (h : F.Local E J) : F.Witness E J := by
  obtain ⟨W,hW,h5,simple⟩ := F.rainbow_triple hv he
  rcases F.core_or_saturation hv hc he h.six hW h5 simple with ⟨T,hT,core⟩ | sat
  · exact F.from_core hv hc he J h hT core
  · exact F.from_saturation hv hc he J h hW h5 simple sat

/-- Computational hypothesis. For each presentation, exhibit an ordered
covering search with no successful branch. -/
def Excluded (E : Finset V) (J : Judge C) : Prop :=
  ∀ W U a f, F.Presentation E W U a J f →
    ∃ P : Search (Star U C), F.Covers E W a J f P ∧
      ∃ _ : LinearOrder (Star U C), P.Ordered ∧ ¬ P.Success 0 ∅

/-- Conditional reduction. Excluding all presentations forces a six-set
using at least fourteen colours and omitting an exception, or a labelled
seven-frame that fails the supplied local test. -/
theorem local_obstruction (hv : Fintype.card V = 16) (hc : Fintype.card C = 15)
    (he : E.card = 3) (J : Judge C) (none : F.Excluded E J) :
    (∃ T : Finset V, T.card = 6 ∧ ¬ E ⊆ T ∧ (F.missing T).card < 2) ∨
    (∃ g : Fin 7 ↪ V, ¬ J (fun i j => F.paint (g i) (g j)) (fun i => decide (g i ∈ E))) := by
  classical
  by_contra fail
  have h : F.Local E J := by
    constructor
    · intro T h6 out
      exact le_of_not_gt fun small => fail (.inl ⟨T,h6,out,small⟩)
    · intro g
      exact by_contra fun miss => fail (.inr ⟨g,miss⟩)
  obtain ⟨W,U,a,f,present,survive⟩ := F.branch hv hc he J h
  obtain ⟨P,cov,ord,ordered,stop⟩ := none W U a f present
  exact stop (survive P cov ord ordered)

end WildFour.Factorization
