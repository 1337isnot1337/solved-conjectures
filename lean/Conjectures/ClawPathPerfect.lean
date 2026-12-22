import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.List.Chain
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.ByContra

/-!
# A claw-free graph with chromatic number four and path span three

Use the 52 edges of the subcubic graph from #1005 as vertices.
Every deletion has an explicit three-colouring. At each branch the
two diamonds propagate equality of the boundary colours. For paths we
argue directly in the line graph using the first and last positions
of a segment separated from the rest by a two-vertex cut.
-/

namespace Prove2MeClawPathPerfect

def Induces {V : Type} {k : ℕ} (G : SimpleGraph V) (pattern : Fin k → Fin k → Prop) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, G.Adj (f i) (f j) ↔ pattern i j

noncomputable def pathSpan {V : Type} (G : SimpleGraph V) : ℕ∞ := by
  classical
  exact sSup {q : ℕ∞ | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧
    q = (G.induce (p.support.toFinset : Set V)).chromaticNumber}

def claw (i j : Fin 4) : Prop :=
  (i = 0 ∧ j ≠ 0) ∨ (j = 0 ∧ i ≠ 0)

end Prove2MeClawPathPerfect

namespace Prove2MeClawPathPerfect
open SimpleGraph Finset

abbrev V := Fin 52

-- Host edges 0..3. Each following block of 16 starts with its two
-- boundary edges, followed by two seven-edge channels.
def ends : V → ℕ × ℕ :=
  ![(0, 4), (1, 4), (1, 2), (2, 3),
    (0, 5), (2, 6), (5, 7), (6, 8),
    (7, 9), (7, 10), (8, 9), (8, 10),
    (9, 10), (5, 11), (6, 12), (11, 13),
    (11, 14), (12, 13), (12, 14), (13, 14),
    (0, 15), (3, 16), (15, 17), (16, 18),
    (17, 19), (17, 20), (18, 19), (18, 20),
    (19, 20), (15, 21), (16, 22), (21, 23),
    (21, 24), (22, 23), (22, 24), (23, 24),
    (1, 25), (3, 26), (25, 27), (26, 28),
    (27, 29), (27, 30), (28, 29), (28, 30),
    (29, 30), (25, 31), (26, 32), (31, 33),
    (31, 34), (32, 33), (32, 34), (33, 34)]

private def meets (x : V) (a : ℕ) := (ends x).1 = a ∨ (ends x).2 = a

private def line (x y : V) : Prop :=
  x ≠ y ∧ (meets y (ends x).1 ∨ meets y (ends x).2)

private instance (x y : V) : Decidable (line x y) := by
  unfold line meets
  infer_instance

def graph : SimpleGraph V where
  Adj := line
  symm := by
    constructor
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with (e | e) | (e | e)
    · exact Or.inl (Or.inl e.symm)
    · exact Or.inr (Or.inl e.symm)
    · exact Or.inl (Or.inr e.symm)
    · exact Or.inr (Or.inr e.symm)
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance (x y : V) : Decidable (graph.Adj x y) := inferInstanceAs (Decidable (line x y))

private theorem through {x y : V} {a : ℕ} (hne : x ≠ y) (hx : meets x a) (hy : meets y a) :
    graph.Adj x y := by
  refine ⟨hne, ?_⟩
  rcases hx with hx | hx
  · exact Or.inl (hx.symm ▸ hy)
  · exact Or.inr (hx.symm ▸ hy)

theorem no_claw : ¬ Induces graph claw := by
  rintro ⟨f, h⟩
  have each (i : Fin 4) (hi : i ≠ 0) : meets (f i) (ends (f 0)).1 ∨ meets (f i) (ends (f 0)).2 :=
    ((h 0 i).mpr (Or.inl ⟨rfl, hi⟩)).2
  have diff (i j : Fin 4) (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
      {a : ℕ} (h1 : meets (f i) a) (h2 : meets (f j) a) : False := by
    rcases (h i j).mp (through (f.injective.ne hij) h1 h2) with hh | hh
    · exact hi hh.1
    · exact hj hh.1
  have ab {z} := @diff 1 2 (by decide) (by decide) (by decide) z
  have ac {z} := @diff 1 3 (by decide) (by decide) (by decide) z
  have bc {z} := @diff 2 3 (by decide) (by decide) (by decide) z
  rcases each 1 (by decide) with a | a <;>
    rcases each 2 (by decide) with b | b <;>
    rcases each 3 (by decide) with c | c <;>
    first | exact ab a b | exact ac a c | exact bc b c

-- Row z gives the colours after deleting vertex z, two bits per vertex.
private def rows : V → ℕ :=
  ![5869200713143041074309717428752, 10549851976979432432876751750432, 5869200713143041074309714479620,
    5869200713143041074309714479620, 10550083235988465042272530092132, 10550083235988465042272511656292,
    10550083235988465042272530088292, 10550083235988465042272511656292, 10550083235988465042272524190052,
    10550083235988465042272530088292, 10550083235988465042272513573220, 10550083235988465042272507478372,
    10550083235988465042272507478372, 10550083235988465042115370721636, 10550083235988465041813380833636,
    10550083235988465042018733957476, 10550083235988465042115370721636, 10550083235988465041844787781988,
    10550083235988465041744929792356, 10550083235988465041744929792356, 5869200713143120251241542257220,
    5869200713143041069911667968580, 5869200713143120234748867840580, 5869200713143041069911667968580,
    5869200713143094902000963881540, 5869200713143120234748867840580, 5869200713143049303054736755268,
    5869200713143023125881902664260, 5869200713143023125881902664260, 5869200712468125894701274958404,
    5869200711171089202018572110404, 5869200712053074153042810047044, 5869200712468125894701274958404,
    5869200711305981018057573206596, 5869200710877094218343826131524, 5869200710877094218343826131524,
    10549906373918948608319968314660, 10550083235988465042272511657252, 10549906373918948608319968314660,
    10550082952646476070093798835492, 10549850838889110061292255249700, 10549901613773533875717592909092,
    10550191755970241386719522391332, 10550082952646476070093798835492, 10549850838889110061292255249700,
    2971700018655580612875501765924, 5864765890465514315314755077412, 2061814089780826110824645461284,
    2893709796180601655556856939812, 7647399547036461911169493959972, 5864765890465514315314755077412,
    2893709796180601655556856939812]

private def paint (z x : V) : Fin 3 := ⟨((rows z >>> (2 * x.val)) % 4) % 3, Nat.mod_lt _ (by decide)⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
private theorem paint_ok : ∀ x y : V, graph.Adj x y →
    ∀ z : V, x ≠ z → y ≠ z → paint z x ≠ paint z y := by decide +kernel

def v (i : Fin 3) (j : Fin 16) : V := ⟨4 + 16 * i.val + j.val, by omega⟩

private def triple (a b c : Fin 3) : Prop := a ≠ b ∧ a ≠ c ∧ b ≠ c

private instance (a b c : Fin 3) : Decidable (triple a b c) := by unfold triple; infer_instance

private theorem diamond : ∀ x y a b c d e : Fin 3,
    triple x a b → triple y c d → triple a c e → triple b d e → x = y := by decide +kernel

private theorem third : ∀ x y a b : Fin 3, triple x a b → triple y a b → x = y := by
  decide +kernel

private theorem tri (c : graph.Coloring (Fin 3)) (a b d : V)
    (e : graph.Adj a b ∧ graph.Adj a d ∧ graph.Adj b d) : triple (c a) (c b) (c d) :=
  ⟨c.valid e.1, c.valid e.2.1, c.valid e.2.2⟩

private theorem branch (c : graph.Coloring (Fin 3)) (i : Fin 3) : c (v i 0) = c (v i 1) := by
  have d1 : c (v i 2) = c (v i 3) :=
    diamond _ _ _ _ _ _ _ (tri c _ (v i 4) (v i 5) (by fin_cases i <;> decide +kernel))
      (tri c _ (v i 6) (v i 7) (by fin_cases i <;> decide +kernel))
      (tri c _ _ (v i 8) (by fin_cases i <;> decide +kernel))
      (tri c _ _ _ (by fin_cases i <;> decide +kernel))
  have d2 : c (v i 9) = c (v i 10) :=
    diamond _ _ _ _ _ _ _ (tri c _ (v i 11) (v i 12) (by fin_cases i <;> decide +kernel))
      (tri c _ (v i 13) (v i 14) (by fin_cases i <;> decide +kernel))
      (tri c _ _ (v i 15) (by fin_cases i <;> decide +kernel))
      (tri c _ _ _ (by fin_cases i <;> decide +kernel))
  apply third _ _ _ _ (tri c _ (v i 2) (v i 9) (by fin_cases i <;> decide +kernel))
  rw [d1, d2]
  exact tri c _ _ _ (by fin_cases i <;> decide +kernel)

theorem not_three : ¬ graph.Colorable 3 := by
  rintro ⟨c⟩
  have eq : c 0 = c 1 := by
    refine diamond _ _ _ _ _ _ (c 3) (tri c 0 (v 0 0) (v 1 0) (by decide +kernel))
      (tri c 1 2 (v 2 0) (by decide +kernel)) ?_ ?_
    · rw [branch c 0]
      exact tri c _ _ 3 (by decide +kernel)
    · rw [branch c 1, branch c 2]
      exact tri c _ _ _ (by decide +kernel)
  exact c.valid (by decide +kernel : graph.Adj 0 1) eq

private def four (x : V) : Fin 4 := if x = 0 then 3 else (paint 0 x).castSucc

theorem chrom : graph.chromaticNumber = 4 := by
  have good : graph.Colorable 4 := by
    refine ⟨Coloring.mk four ?_⟩
    intro x y h he
    unfold four at he
    split_ifs at he with a b b
    · exact h.ne (a.trans b.symm)
    · exact (ne_of_lt (Fin.castSucc_lt_last (paint 0 y))) he.symm
    · exact (ne_of_lt (Fin.castSucc_lt_last (paint 0 x))) he
    · exact paint_ok x y h 0 a b (Fin.castSucc_injective _ he)
  change graph.chromaticNumber = ((4 : ℕ) : ℕ∞)
  refine le_antisymm good.chromaticNumber_le ?_
  rw [le_chromaticNumber_iff_colorable]
  intro k hk
  by_contra! small
  exact not_three (hk.mono (by omega))

/-- Positions in a spanning path, with the two labelled ends. -/
private structure Route where
  pos : V → ℕ
  inj : Function.Injective pos
  start : V
  finish : V
  left : ∀ x, x ≠ start → ∃ y, graph.Adj x y ∧ pos x = pos y + 1
  right : ∀ x, x ≠ finish → ∃ y, graph.Adj x y ∧ pos y = pos x + 1

private def Next (p : Route) (x y : V) :=
  graph.Adj x y ∧ (p.pos x = p.pos y + 1 ∨ p.pos y = p.pos x + 1)

private theorem flip_next {p : Route} {x y : V} (h : Next p x y) : Next p y x :=
  ⟨h.1.symm, h.2.symm⟩

private def UniqueSide (p : Route) (w : V) (A : V → Prop) :=
  ∃ a, A a ∧ Next p w a ∧ ∀ b, A b → Next p w b → b = a

/-- In a simple path traversing a nonempty region between two outside
ends, if there are only two possible boundary vertices then each uses
exactly one path edge to the region. -/
private theorem cut (p : Route) (A : V → Prop) (w u : V)
    (ne : ∃ a, A a) (first : ¬ A p.start) (last : ¬ A p.finish)
    (out : ∀ x y, A x → graph.Adj x y → ¬ A y → y = w ∨ y = u) :
    UniqueSide p w A := by
  classical
  let s := univ.filter A
  have non : s.Nonempty := by
    obtain ⟨a, ha⟩ := ne
    exact ⟨a, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  obtain ⟨a, ha, lo⟩ := exists_min_image s p.pos non
  obtain ⟨b, hb, hi⟩ := exists_max_image s p.pos non
  have aa := (mem_filter.mp ha).2
  have ab := (mem_filter.mp hb).2
  obtain ⟨x, ax, ex⟩ := p.left a (fun e => first (e ▸ aa))
  obtain ⟨y, by', ey⟩ := p.right b (fun e => last (e ▸ ab))
  have low : ∀ z, A z → p.pos a ≤ p.pos z := fun z hz => lo z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have high : ∀ z, A z → p.pos z ≤ p.pos b := fun z hz => hi z (mem_filter.mpr ⟨mem_univ _, hz⟩)
  have ox := out a x aa ax (fun h => by have := low x h; omega)
  have oy := out b y ab by' (fun h => by have := high y h; omega)
  have hxy : x ≠ y := by intro e; have := low b ab; rw [e] at ex; omega
  have hw : w = x ∨ w = y := by grind
  rcases hw with rfl | rfl
  · refine ⟨a, aa, ⟨ax.symm, Or.inr ex⟩, ?_⟩
    intro z hz adj
    apply p.inj
    have := low z hz
    rcases adj.2 with h | h <;> omega
  · refine ⟨b, ab, ⟨by'.symm, Or.inl ey⟩, ?_⟩
    intro z hz adj
    apply p.inj
    have := high z hz
    rcases adj.2 with h | h <;> omega

private theorem opposite {p : Route} {w : V} {A : V → Prop} (h : UniqueSide p w A)
    (hs : p.start ≠ w) (ht : p.finish ≠ w) : UniqueSide p w (fun x => ¬ A x) := by
  obtain ⟨a, ha, na, one⟩ := h
  obtain ⟨x, ex, hx⟩ := p.left w hs.symm
  obtain ⟨y, ey, hy⟩ := p.right w ht.symm
  have nx : Next p w x := ⟨ex, Or.inl hx⟩
  have ny : Next p w y := ⟨ey, Or.inr hy⟩
  have hxy : x ≠ y := by intro eq; rw [eq] at hx; omega
  have both (z) (hz : Next p w z) : z = x ∨ z = y := by
    rcases hz.2 with e | e
    · exact Or.inl (p.inj (by omega))
    · exact Or.inr (p.inj (by omega))
  rcases both _ na with rfl | rfl
  · exact ⟨y, fun h => hxy (one _ h ny).symm, ny,
      fun z hz nz => (both z nz).resolve_left (fun e => hz (e.symm ▸ ha))⟩
  · exact ⟨x, fun h => hxy (one _ h nx), nx,
      fun z hz nz => (both z nz).resolve_right (fun e => hz (e.symm ▸ ha))⟩

/-- Three vertices cannot each use exactly one edge inside their triangle. -/
private theorem parity (p : Route) (x y z : V) (ne : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : UniqueSide p x (fun a => a = y ∨ a = z))
    (hy : UniqueSide p y (fun a => a = x ∨ a = z))
    (hz : UniqueSide p z (fun a => a = x ∨ a = y)) : False := by
  obtain ⟨a, ha, na, ua⟩ := hx
  obtain ⟨b, hb, nb, ub⟩ := hy
  obtain ⟨c, hc, nc, uc⟩ := hz
  have ia := flip_next na
  have ib := flip_next nb
  have ic := flip_next nc
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    subst a <;> subst b <;> subst c <;> grind

private theorem restrict_side {p : Route} {w : V} {A B : V → Prop}
    (h : UniqueSide p w A) (sub : ∀ a, B a → A a)
    (cover : ∀ a, graph.Adj w a → A a → B a) : UniqueSide p w B := by
  obtain ⟨a, ha, na, one⟩ := h
  exact ⟨a, cover a na.1 ha, na, fun b hb nb => one b (sub _ hb) nb⟩

private abbrev band (i : Fin 3) (lo hi : ℕ) (x : V) :=
  4 + 16 * i.val + lo ≤ x.val ∧ x.val < 4 + 16 * i.val + hi

private theorem pick : ∀ x y : V, ∃ i : Fin 3, ¬ band i 0 16 x ∧ ¬ band i 0 16 y := by
  decide +kernel

private theorem bound0 : ∀ (i : Fin 3) (x y : V), band i 2 16 x → graph.Adj x y →
    ¬ band i 2 16 y → y = v i 0 ∨ y = v i 1 := by decide +kernel

private theorem bound1 : ∀ (i : Fin 3) (x y : V), band i 4 9 x → graph.Adj x y →
    ¬ band i 4 9 y → y = v i 2 ∨ y = v i 3 := by decide +kernel

private theorem bound2 : ∀ (i : Fin 3) (x y : V), band i 11 16 x → graph.Adj x y →
    ¬ band i 11 16 y → y = v i 9 ∨ y = v i 10 := by decide +kernel

private theorem side0 : ∀ (i : Fin 3) (x : V), graph.Adj (v i 0) x →
    band i 2 16 x → x = v i 2 ∨ x = v i 9 := by decide +kernel

private theorem side1 : ∀ (i : Fin 3) (x : V), graph.Adj (v i 2) x →
    ¬ band i 4 9 x → x = v i 0 ∨ x = v i 9 := by decide +kernel

private theorem side2 : ∀ (i : Fin 3) (x : V), graph.Adj (v i 9) x →
    ¬ band i 11 16 x → x = v i 0 ∨ x = v i 2 := by decide +kernel

private theorem blocked (p : Route) : False := by
  obtain ⟨i, first, last⟩ := pick p.start p.finish
  unfold band at first last
  have m := cut p (band i 2 16) (v i 0) (v i 1) ⟨v i 2, by fin_cases i <;> decide⟩
    (by unfold band; omega) (by unfold band; omega) (bound0 i)
  have a := cut p (band i 4 9) (v i 2) (v i 3) ⟨v i 4, by fin_cases i <;> decide⟩
    (by unfold band; omega) (by unfold band; omega) (bound1 i)
  have b := cut p (band i 11 16) (v i 9) (v i 10) ⟨v i 11, by fin_cases i <;> decide⟩
    (by unfold band; omega) (by unfold band; omega) (bound2 i)
  have hs (x) (h : ¬ (4 + 16 * i.val + 0 ≤ (x : V).val ∧ x.val < 4 + 16 * i.val + 16)) (j) :
      x ≠ v i j := by
    intro e
    subst x
    simp only [v] at h
    omega
  refine parity p (v i 0) (v i 2) (v i 9) (by fin_cases i <;> decide)
    (by fin_cases i <;> decide) (by fin_cases i <;> decide)
    (restrict_side m ?_ (side0 i))
    (restrict_side (opposite a (hs _ first _) (hs _ last _)) ?_ (side1 i))
    (restrict_side (opposite b (hs _ first _) (hs _ last _)) ?_ (side2 i))
  all_goals rintro _ (rfl | rfl) <;> fin_cases i <;> decide

theorem misses {u w : V} (p : graph.Walk u w) (hp : p.IsPath) : ∃ z, z ∉ p.support := by
  by_contra! all
  have ex (x : V) := Walk.mem_support_iff_exists_getVert.mp (all x)
  choose pos hpos hle using ex
  have inv (i : ℕ) (hi : i ≤ p.length) : pos (p.getVert i) = i :=
    hp.getVert_injOn (hle _) hi (hpos _)
  refine blocked ⟨pos, ?_, u, w, ?_, ?_⟩
  · intro x y h
    exact (hpos x).symm.trans ((congrArg p.getVert h).trans (hpos y))
  · intro x hx
    have nz : pos x ≠ 0 := by
      intro h
      exact hx ((hpos x).symm.trans (by rw [h, Walk.getVert_zero]))
    have le := hle x
    have e := p.adj_getVert_succ (i := pos x - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega), hpos] at e
    exact ⟨_, e.symm, by rw [inv _ (by omega)]; omega⟩
  · intro x hx
    have lt : pos x < p.length := lt_of_le_of_ne (hle x) (by
      intro h
      exact hx ((hpos x).symm.trans (by rw [h, Walk.getVert_length])))
    have e := p.adj_getVert_succ lt
    rw [hpos] at e
    exact ⟨_, e, inv _ lt⟩

private theorem less {z : V} {S : Set V} (hz : z ∉ S) :
    (graph.induce S).chromaticNumber ≤ (3 : ℕ) := by
  apply Colorable.chromaticNumber_le
  refine ⟨Coloring.mk (fun a => paint z a.val) ?_⟩
  intro a b h
  exact paint_ok _ _ h z (fun e => hz (e ▸ a.property)) (fun e => hz (e ▸ b.property))

theorem span : pathSpan graph = 3 := by
  change pathSpan graph = ((3 : ℕ) : ℕ∞)
  unfold pathSpan
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨a,b,p,hp,rfl⟩
    obtain ⟨z, hz⟩ := misses p hp
    exact less (z := z) (by simpa only [Finset.mem_coe, List.mem_toFinset] using hz)
  · let p : graph.Walk 0 20 :=
      .cons (by decide +kernel : graph.Adj 0 4) (.cons (by decide +kernel : graph.Adj 4 20) .nil)
    have hs : p.support = [0,4,20] := rfl
    have hp : p.IsPath := by rw [Walk.isPath_def, hs]; decide
    refine le_sSup_of_le (Set.mem_ofPred_eq.mpr ⟨_, _, p, hp, rfl⟩) ?_
    let f : Fin 3 → V := ![0,4,20]
    refine le_chromaticNumber_of_pairwise_adj (ι := Fin 3) (by simp)
      (fun i => ⟨f i, ?_⟩) ?_
    · simp only [Finset.mem_coe, List.mem_toFinset, hs]
      fin_cases i <;> decide
    · intro i j h
      change graph.Adj (f i) (f j)
      exact (show ∀ i j : Fin 3, i ≠ j → graph.Adj (f i) (f j) by decide +kernel) i j h

theorem claw_counterexample :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)), (¬ Induces G claw) ∧
      G.chromaticNumber = 4 ∧ pathSpan G = 3 :=
  ⟨52, graph, no_claw, chrom, span⟩

end Prove2MeClawPathPerfect
