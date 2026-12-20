import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Berge–Fulkerson: parity repair by alternating switch forests

Formalization of the forest criterion in `results/berge-fulkerson/PROOF.md`.

A finite loopless cubic multigraph `G` is given by a finite edge type `E` and an endpoint map
`ends : E → Sym2 V` with no diagonal values. Its doubled graph has edge type `E × Fin 2`, so
the two copies of each edge are distinguishable. Four pairwise disjoint perfect matchings
`P 0, …, P 3` of the doubled graph leave the residual 2-factor `R` (the copies in no `P i`);
its residual cycles are the connected components of `R` (`ResCycle`). A `Switch` is a closed
alternating circuit using one residual copy from each of at least two distinct residual cycles
and coloured copies of one `P color` joining their endpoints cyclically.

Main result: `berge_fulkerson_of_switch_forest`. If the switches pairwise share no residual
copy and no coloured copy, their incidence graph with the residual cycles is acyclic, and each
connected component of it contains an even number of odd residual cycles, then `G` has a
Berge–Fulkerson cover (six perfect matchings of `G` covering every edge exactly twice).

The proof follows the source: performing a switch keeps all four colour classes perfect
matchings; by induction over the set of performed switches (the forest hypothesis guarantees
that a new switch meets distinct current residual cycles, and deleting one edge of a cycle
leaves its endpoints connected), the final residual components are exactly the unions of the
original cycles of the incidence components, hence have even size; an even 2-regular
multigraph splits into two perfect matchings; projecting the six matchings of the doubled
graph gives the cover. Cycle structure is handled through connectivity and parity (handshake)
arguments rather than explicit cycle enumerations.

Only the direction "six matchings of the doubled graph give a cover" of the equivalence stated
in PROOF.md is proved (`bergeFulkerson_of_six`); the converse is not needed and not formalized.

Not formalized: the rectangle-case remarks and the minimum-cost T-join certificate, the
colour-repair parity system, the worked two-triangle example, the companion notes
(`PORT-MATCHING.md`, `PENTAD-DEFECTS.md`, `SYMPLECTIC-FLOW.md`, `CYCLE-COMPLETION.md`,
`UNIVERSAL-BOUNDARY.md`, `SWITCH-FOREST-OPTIMIZATION.md`), and the NP-completeness of extending
two prescribed matchings (`PRESCRIBED-PAIR.md`) with the fixed-parameter construction reviewed in
`PRESCRIBED-PAIR-AUDIT.md`. The unrestricted Berge–Fulkerson conjecture is not claimed.
-/

set_option linter.unusedSectionVars false

namespace BergeFulkersonForest

open Finset Relation

section Generic

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [DecidableEq F] (en : F → Sym2 V)

/-- Number of edges of `A` incident with `v` (edges are loopless, so this is the degree). -/
def deg (A : Finset F) (v : V) : ℕ := (A.filter fun d => v ∈ en d).card

/-- Adjacency through an edge of `A`. -/
def EAdj (A : Finset F) (x y : V) : Prop := ∃ d ∈ A, en d = s(x, y)

/-- Connectivity in the multigraph with edge set `A`. -/
def Conn (A : Finset F) : V → V → Prop := ReflTransGen (EAdj en A)

variable {en}

lemma eAdj_symm {A : Finset F} {x y : V} (h : EAdj en A x y) : EAdj en A y x := by
  obtain ⟨d, hd, he⟩ := h
  exact ⟨d, hd, by rw [he, Sym2.eq_swap]⟩

lemma conn_symm {A : Finset F} {x y : V} (h : Conn en A x y) : Conn en A y x := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hst ih => exact ReflTransGen.head (eAdj_symm hst) ih

lemma conn_trans {A : Finset F} {x y z : V} (h : Conn en A x y) (h' : Conn en A y z) :
    Conn en A x z := ReflTransGen.trans h h'

lemma conn_of_adj {A : Finset F} {d : F} (hd : d ∈ A) {x y : V} (he : en d = s(x, y)) :
    Conn en A x y := ReflTransGen.single ⟨d, hd, he⟩

lemma conn_mono {A B : Finset F} (hAB : A ⊆ B) {x y : V} (h : Conn en A x y) :
    Conn en B x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hst ih =>
    obtain ⟨d, hd, he⟩ := hst
    exact ReflTransGen.tail ih ⟨d, hAB hd, he⟩

open Classical in
/-- A walk can be restricted to the edges whose endpoints are reachable from its start. -/
lemma conn_restrict {A : Finset F} {x y : V} (h : Conn en A x y) :
    Conn en (A.filter fun d => ∀ z ∈ en d, Conn en A x z) x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail b c hxb hst ih =>
    obtain ⟨d, hd, he⟩ := hst
    refine ReflTransGen.tail ih ⟨d, ?_, he⟩
    rw [mem_filter]
    refine ⟨hd, fun z hz => ?_⟩
    rw [he, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact hxb
    · exact ReflTransGen.tail hxb ⟨d, hd, he⟩

lemma card_filter_mem_sym2 (C : Finset V) {x y : V} (hxy : x ≠ y) (hC : x ∈ C ↔ y ∈ C) :
    Even (C.filter fun v => v ∈ s(x, y)).card := by
  by_cases hx : x ∈ C
  · have : (C.filter fun v => v ∈ s(x, y)) = {x, y} := by
      ext v; simp only [mem_filter, Sym2.mem_iff, mem_insert, mem_singleton]
      constructor
      · exact fun h => h.2
      · rintro (rfl | rfl)
        · exact ⟨hx, Or.inl rfl⟩
        · exact ⟨hC.1 hx, Or.inr rfl⟩
    rw [this, card_pair hxy]; exact even_two
  · have : (C.filter fun v => v ∈ s(x, y)) = ∅ := by
      ext v; simp only [mem_filter, Sym2.mem_iff, notMem_empty, iff_false, not_and]
      rintro hv (rfl | rfl)
      · exact hx hv
      · exact hx (hC.2 hv)
    rw [this]; exact ⟨0, rfl⟩

/-- Handshake lemma inside a vertex set closed under the edges of `A`. -/
lemma even_sum_deg (hl : ∀ d, ¬ (en d).IsDiag) (A : Finset F) (C : Finset V)
    (hC : ∀ d ∈ A, ∀ x y, en d = s(x, y) → (x ∈ C ↔ y ∈ C)) :
    Even (∑ v ∈ C, deg en A v) := by
  have h1 : ∑ v ∈ C, deg en A v = ∑ d ∈ A, (C.filter fun v => v ∈ en d).card := by
    unfold deg
    simp only [card_eq_sum_ones, sum_filter]
    exact sum_comm
  rw [h1]
  refine Finset.even_sum _ fun d hd => ?_
  obtain ⟨⟨x, y⟩, hed⟩ := Quot.exists_rep (en d)
  have hxy : x ≠ y := by
    intro h; apply hl d; rw [← hed, h]; exact Sym2.mk_isDiag_iff.2 rfl
  rw [← hed]
  exact card_filter_mem_sym2 C hxy (hC d hd x y hed.symm)

end Generic

section Generic2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {F : Type*} [DecidableEq F] {en : F → Sym2 V}

lemma deg_mono {A B : Finset F} (h : A ⊆ B) (v : V) : deg en A v ≤ deg en B v :=
  card_le_card (filter_subset_filter _ h)

lemma odd_deg_symmDiff (S T : Finset F) (x : V) :
    Odd (deg en (symmDiff S T) x) ↔ (Odd (deg en S x) ↔ ¬ Odd (deg en T x)) := by
  unfold deg
  have hf : (symmDiff S T).filter (fun d => x ∈ en d) =
      symmDiff (S.filter fun d => x ∈ en d) (T.filter fun d => x ∈ en d) := by
    ext d; simp only [mem_filter, mem_symmDiff]; tauto
  rw [hf]
  set s := S.filter fun d => x ∈ en d
  set t := T.filter fun d => x ∈ en d
  have h1 : #(symmDiff s t) = #(s \ t) + #(t \ s) := by
    rw [Finset.symmDiff_def, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := card_sdiff_add_card_inter s t
  have h3 := card_sdiff_add_card_inter t s
  rw [inter_comm] at h3
  simp only [Nat.odd_iff]
  omega

lemma deg_singleton (d : F) (x : V) : deg en {d} x = if x ∈ en d then 1 else 0 := by
  unfold deg; rw [filter_singleton]; split_ifs <;> simp

/-- Removing one edge from a multigraph in which every degree is two does not disconnect
its endpoints. -/
lemma conn_erase_of_deg_two (hl : ∀ d, ¬ (en d).IsDiag) {B : Finset F}
    (h2 : ∀ v, deg en B v = 2) {d : F} (hd : d ∈ B) {x y : V} (he : en d = s(x, y)) :
    Conn en (B.erase d) x y := by
  classical
  by_contra hn
  set C := univ.filter (Conn en (B.erase d) x) with hCdef
  have hxC : x ∈ C := mem_filter.2 ⟨mem_univ _, ReflTransGen.refl⟩
  have hyC : y ∉ C := by simpa [C] using hn
  have hclosed : ∀ d' ∈ B.erase d, ∀ u w, en d' = s(u, w) → (u ∈ C ↔ w ∈ C) := by
    intro d' hd' u w he'
    simp only [C, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ReflTransGen.tail h ⟨d', hd', he'⟩
    · intro h; exact ReflTransGen.tail h ⟨d', hd', by rw [he', Sym2.eq_swap]⟩
  have hev := even_sum_deg hl (B.erase d) C hclosed
  have hdeg : ∀ v ∈ C, deg en (B.erase d) v + (if v = x then 1 else 0) = 2 := by
    intro v hv
    have : deg en (B.erase d) v + (if v ∈ en d then 1 else 0) = deg en B v := by
      unfold deg
      rw [filter_erase]
      split_ifs with hm
      · rw [card_erase_of_mem (mem_filter.2 ⟨hd, hm⟩)]
        have : 0 < #(B.filter fun d => v ∈ en d) := card_pos.2 ⟨d, mem_filter.2 ⟨hd, hm⟩⟩
        omega
      · rw [erase_eq_of_notMem (by simp [hm])]; rfl
    rw [← h2 v, ← this]
    congr 1
    have hvy : v ≠ y := by rintro rfl; exact hyC hv
    rw [he]
    simp only [Sym2.mem_iff]
    by_cases hvx : v = x <;> simp [hvx, hvy]
  have hsum : ∑ v ∈ C, deg en (B.erase d) v + 1 = 2 * #C := by
    have := sum_congr rfl hdeg
    rw [sum_add_distrib, sum_ite_eq' C x (fun _ => 1)] at this
    simp only [hxC, ite_true] at this
    rw [this]; simp [mul_comm]
  obtain ⟨r, hr⟩ := hev
  omega

/-- A walk between `u` and `w` yields an edge set whose odd-degree vertices are `u` and `w`
(or none when `u = w`). -/
lemma exists_join_of_conn (hl : ∀ d, ¬ (en d).IsDiag) {A : Finset F} {u w : V}
    (h : Conn en A u w) :
    ∃ T ⊆ A, ∀ x, Odd (deg en T x) ↔ ¬ (x = u ↔ x = w) := by
  induction h with
  | refl => exact ⟨∅, empty_subset _, fun x => by simp [deg]⟩
  | @tail y z _ hst ih =>
    obtain ⟨T, hT, hTo⟩ := ih
    obtain ⟨d, hd, he⟩ := hst
    refine ⟨symmDiff T {d}, ?_, fun x => ?_⟩
    · intro e he'
      rcases mem_symmDiff.1 he' with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hT h1
      · rw [mem_singleton] at h1; rw [h1]; exact hd
    · have hyz : y ≠ z := by
        intro h; apply hl d; rw [he, h]; exact Sym2.mk_isDiag_iff.2 rfl
      rw [odd_deg_symmDiff, hTo, deg_singleton, he]
      simp only [Sym2.mem_iff]
      by_cases h1 : x = u <;> by_cases h2 : x = y <;> by_cases h3 : x = z <;>
        simp_all

open Classical in
/-- A multigraph in which every degree is two and every connected component has an even
number of vertices splits into two perfect matchings. -/
lemma exists_half_of_deg_two (hl : ∀ d, ¬ (en d).IsDiag) {H : Finset F}
    (h2 : ∀ v, deg en H v = 2)
    (heven : ∀ v, Even (univ.filter (Conn en H v)).card) :
    ∃ A ⊆ H, ∀ v, deg en A v = 1 := by
  classical
  have hle : ∀ A ⊆ H, ∀ v, deg en A v ≤ 2 := fun A hA v => (deg_mono hA v).trans (h2 v).le
  let f : Finset F → ℕ := fun A => #(univ.filter fun v => ¬ Odd (deg en A v))
  obtain ⟨A, hAH, hmin⟩ := Finset.exists_min_image H.powerset f ⟨∅, empty_mem_powerset _⟩
  rw [mem_powerset] at hAH
  by_cases hall : ∀ v, Odd (deg en A v)
  · refine ⟨A, hAH, fun v => ?_⟩
    have h1 := hall v
    have h2' := hle A hAH v
    rw [Nat.odd_iff] at h1
    omega
  exfalso
  simp only [not_forall] at hall
  obtain ⟨u, hu⟩ := hall
  set C := univ.filter (Conn en H u)
  have hclosed : ∀ d ∈ A, ∀ x y, en d = s(x, y) → (x ∈ C ↔ y ∈ C) := by
    intro d hd x y he
    simp only [C, mem_filter, mem_univ, true_and]
    constructor
    · intro h; exact ReflTransGen.tail h ⟨d, hAH hd, he⟩
    · intro h; exact ReflTransGen.tail h ⟨d, hAH hd, by rw [he, Sym2.eq_swap]⟩
  have hodd := (even_sum_iff_even_card_odd (s := C) (deg en A)).1 (even_sum_deg hl A C hclosed)
  have hsplit := card_filter_add_card_filter_not (s := C) (fun v => Odd (deg en A v))
  have hCe : Even #C := heven u
  have hbad : Even #(C.filter fun v => ¬ Odd (deg en A v)) := by
    have hodd' : Even #(C.filter fun v => Odd (deg en A v)) := by convert hodd
    obtain ⟨a, ha⟩ := hodd'; obtain ⟨b, hb⟩ := hCe
    exact ⟨b - a, by omega⟩
  have huC : u ∈ C.filter fun v => ¬ Odd (deg en A v) := by
    simp only [C, mem_filter, mem_univ, true_and]; exact ⟨ReflTransGen.refl, hu⟩
  have hgt : 1 < #(C.filter fun v => ¬ Odd (deg en A v)) := by
    have := card_pos.2 ⟨u, huC⟩
    obtain ⟨b, hb⟩ := hbad
    omega
  obtain ⟨w, hwC, hwu⟩ := exists_mem_ne hgt u
  simp only [C, mem_filter, mem_univ, true_and] at hwC
  obtain ⟨T, hTH, hTo⟩ := exists_join_of_conn hl hwC.1
  have hsub : symmDiff A T ⊆ H := fun e he => by
    rcases mem_symmDiff.1 he with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact hAH h1
    · exact hTH h1
  have hlt : f (symmDiff A T) < f A := by
    apply card_lt_card
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨u, by simpa using hu, ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_not]
      rw [odd_deg_symmDiff, hTo]
      simp [hu, hwu.symm]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [odd_deg_symmDiff, hTo] at hx
      by_cases h1 : x = u
      · subst h1; exact hu
      by_cases h3 : x = w
      · subst h3; exact hwC.2
      simp_all
  exact absurd (hmin _ (mem_powerset.2 hsub)) (not_le.2 hlt)

end Generic2

/-! ## The objects of the theorem -/

section Defs

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- A perfect matching of the multigraph with edge type `F` and endpoint map `en`: every vertex
lies on exactly one edge of `M`. -/
def IsPerfectMatching {F : Type*} (en : F → Sym2 V) (M : Finset F) : Prop :=
  ∀ v : V, (M.filter fun e => v ∈ en e).card = 1

/-- The doubled multigraph: every edge `e` of `G` has the two distinguishable copies
`(e, 0)` and `(e, 1)` with the same endpoints. -/
def doubled (ends : E → Sym2 V) : E × Fin 2 → Sym2 V := fun d => ends d.1

/-- A Berge–Fulkerson cover: six perfect matchings of `G` covering every edge exactly twice. -/
def HasBergeFulkersonCover (ends : E → Sym2 V) : Prop :=
  ∃ M : Fin 6 → Finset E, (∀ t, IsPerfectMatching ends (M t)) ∧
    ∀ e, (Finset.univ.filter fun t => e ∈ M t).card = 2

/-- A copy is residual if it lies in none of the four supplied matchings. -/
def IsResidual (P : Fin 4 → Finset (E × Fin 2)) (d : E × Fin 2) : Prop := ∀ i, d ∉ P i

/-- Two vertices joined by a residual copy. -/
def ResAdj (ends : E → Sym2 V) (P : Fin 4 → Finset (E × Fin 2)) (x y : V) : Prop :=
  ∃ d : E × Fin 2, IsResidual P d ∧ ends d.1 = s(x, y)

/-- The residual cycles: the connected components of the residual 2-factor `R`
(`Quot` of a relation is the quotient by the equivalence relation it generates). -/
abbrev ResCycle (ends : E → Sym2 V) (P : Fin 4 → Finset (E × Fin 2)) : Type _ :=
  Quot (ResAdj ends P)

/-- The length (number of vertices, equivalently of edges) of a residual cycle. -/
noncomputable def cycleLength (ends : E → Sym2 V) (P : Fin 4 → Finset (E × Fin 2))
    (c : ResCycle ends P) : ℕ :=
  Nat.card {v : V // Quot.mk (ResAdj ends P) v = c}

/-- An alternating switch: a closed alternating circuit
`a 0, b 0, a 1, b 1, …, a (k-1), b (k-1), a 0` in the residue `R` and the matching `P color`.
Its residual copies `r j` join `a j` and `b j`, one from each of `k ≥ 2` pairwise distinct
residual cycles, and its coloured copies `p j ∈ P color` join `b j` to `a (j+1)` cyclically. -/
structure Switch (ends : E → Sym2 V) (P : Fin 4 → Finset (E × Fin 2)) where
  color : Fin 4
  k : ℕ
  two_le : 2 ≤ k
  a : Fin k → V
  b : Fin k → V
  r : Fin k → E × Fin 2
  p : Fin k → E × Fin 2
  r_residual : ∀ j, IsResidual P (r j)
  r_ends : ∀ j, ends (r j).1 = s(a j, b j)
  p_mem : ∀ j, p j ∈ P color
  p_ends : ∀ j, ends (p j).1 = s(b j, a (finRotate k j))
  distinct_cycles : ∀ j j', j ≠ j' →
    (Quot.mk (ResAdj ends P) (a j) : ResCycle ends P) ≠ Quot.mk (ResAdj ends P) (a j')

variable {ends : E → Sym2 V} {P : Fin 4 → Finset (E × Fin 2)}

/-- The residual copies of a switch. -/
def Switch.rEdges (J : Switch ends P) : Finset (E × Fin 2) := Finset.univ.image J.r

/-- The coloured copies of a switch. -/
def Switch.pEdges (J : Switch ends P) : Finset (E × Fin 2) := Finset.univ.image J.p

/-- The residual cycles met by a switch. -/
def Switch.Uses (J : Switch ends P) (c : ResCycle ends P) : Prop :=
  ∃ j, Quot.mk (ResAdj ends P) (J.a j) = c

variable (ends P) in
/-- The bipartite incidence graph between residual cycles and the chosen switches. -/
def incidenceGraph {ι : Type*} (sw : ι → Switch ends P) : SimpleGraph (ResCycle ends P ⊕ ι) where
  Adj x y := match x, y with
    | Sum.inl c, Sum.inr J => (sw J).Uses c
    | Sum.inr J, Sum.inl c => (sw J).Uses c
    | _, _ => False
  symm := ⟨by rintro (c | J) (c' | J') h <;> simp_all⟩
  loopless := ⟨by rintro (c | J) h <;> simp_all⟩

end Defs

/-! ## The switching argument -/

section Proof

variable {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable {ends : E → Sym2 V} {P : Fin 4 → Finset (E × Fin 2)}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "D" => E × Fin 2

/-- The residual cycle of a vertex. -/
abbrev cyc (ends : E → Sym2 V) (P : Fin 4 → Finset (E × Fin 2)) (v : V) : ResCycle ends P :=
  Quot.mk _ v

lemma mem_rEdges {J : Switch ends P} {d : D} : d ∈ J.rEdges ↔ ∃ j, J.r j = d := by
  simp [Switch.rEdges]

lemma mem_pEdges {J : Switch ends P} {d : D} : d ∈ J.pEdges ↔ ∃ j, J.p j = d := by
  simp [Switch.pEdges]

lemma residual_of_mem_rEdges {J : Switch ends P} {d : D} (h : d ∈ J.rEdges) :
    IsResidual P d := by
  obtain ⟨j, rfl⟩ := mem_rEdges.1 h; exact J.r_residual j

lemma mem_P_of_mem_pEdges {J : Switch ends P} {d : D} (h : d ∈ J.pEdges) : d ∈ P J.color := by
  obtain ⟨j, rfl⟩ := mem_pEdges.1 h; exact J.p_mem j

lemma color_unique (hdisj : Pairwise fun i j => Disjoint (P i) (P j)) {d : D} {i i' : Fin 4}
    (h : d ∈ P i) (h' : d ∈ P i') : i = i' := by
  by_contra hne
  exact Finset.disjoint_left.1 (hdisj hne) h h'

lemma pm_unique {F : Type*} {en : F → Sym2 V} {M : Finset F} (hM : IsPerfectMatching en M)
    {v : V} {d d' : F} (hd : d ∈ M) (hd' : d' ∈ M) (hv : v ∈ en d) (hv' : v ∈ en d') :
    d = d' := by
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hM v)
  have h1 : d ∈ M.filter fun e => v ∈ en e := mem_filter.2 ⟨hd, hv⟩
  have h2 : d' ∈ M.filter fun e => v ∈ en e := mem_filter.2 ⟨hd', hv'⟩
  rw [hq, mem_singleton] at h1 h2
  rw [h1, h2]

lemma cyc_eq_of_mem_r (J : Switch ends P) (j : Fin J.k) {v : V} (hv : v ∈ ends (J.r j).1) :
    cyc ends P v = cyc ends P (J.a j) := by
  rw [J.r_ends j, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · rfl
  · exact (Quot.sound ⟨J.r j, J.r_residual j, J.r_ends j⟩).symm

lemma uses_of_mem_r (J : Switch ends P) (j : Fin J.k) {v : V} (hv : v ∈ ends (J.r j).1) :
    J.Uses (cyc ends P v) := ⟨j, (cyc_eq_of_mem_r J j hv).symm⟩

lemma uses_of_mem_p (J : Switch ends P) (j : Fin J.k) {v : V} (hv : v ∈ ends (J.p j).1) :
    J.Uses (cyc ends P v) := by
  rw [J.p_ends j, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact uses_of_mem_r J j (by rw [J.r_ends j]; exact Sym2.mem_mk_right _ _)
  · exact ⟨_, rfl⟩

/-- The original colour of a copy (`none` for residual copies). -/
noncomputable def oldCol (P : Fin 4 → Finset (E × Fin 2)) (d : E × Fin 2) : Option (Fin 4) := by
  classical exact if h : ∃ i, d ∈ P i then some h.choose else none

lemma oldCol_eq_some (hdisj : Pairwise fun i j => Disjoint (P i) (P j)) {d : D} {i : Fin 4} :
    oldCol P d = some i ↔ d ∈ P i := by
  unfold oldCol
  split_ifs with h
  · rw [Option.some.injEq]
    constructor
    · rintro rfl; exact h.choose_spec
    · intro hi; exact color_unique hdisj h.choose_spec hi
  · simp only [false_iff]
    exact fun hi => h ⟨i, hi⟩

lemma oldCol_eq_none {d : D} : oldCol P d = none ↔ IsResidual P d := by
  unfold oldCol
  split_ifs with h
  · simp only [false_iff]
    obtain ⟨i, hi⟩ := h
    exact fun hr => hr i hi
  · simp only [true_iff]
    exact fun i hi => h ⟨i, hi⟩

variable (sw : ι → Switch ends P)

/-- The colour of a copy after performing all switches of `S`
(`none` means residual). -/
noncomputable def newCol (S : Finset ι) (d : E × Fin 2) : Option (Fin 4) := by
  classical exact
    if h : ∃ J ∈ S, d ∈ (sw J).rEdges then some (sw h.choose).color
    else if ∃ J ∈ S, d ∈ (sw J).pEdges then none else oldCol P d

variable {sw}

lemma newCol_eq_some (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    {S : Finset ι} {d : D} {i : Fin 4} :
    newCol sw S d = some i ↔ (∃ J ∈ S, d ∈ (sw J).rEdges ∧ (sw J).color = i) ∨
      (d ∈ P i ∧ ∀ J ∈ S, d ∉ (sw J).pEdges) := by
  unfold newCol
  split_ifs with h hp
  · rw [Option.some.injEq]
    have hres := residual_of_mem_rEdges h.choose_spec.2
    constructor
    · intro hc; exact Or.inl ⟨_, h.choose_spec.1, h.choose_spec.2, hc⟩
    · rintro (⟨J, hJ, hd, rfl⟩ | ⟨hi, -⟩)
      · by_contra hne
        have hJ' : h.choose ≠ J := fun h' => hne (by rw [h'])
        exact Finset.disjoint_left.1 (hRd hJ') h.choose_spec.2 hd
      · exact absurd hi (hres i)
  · simp only [false_iff]
    rintro (⟨J, hJ, hd, -⟩ | ⟨-, hn⟩)
    · exact h ⟨J, hJ, hd⟩
    · obtain ⟨J, hJ, hd⟩ := hp; exact hn J hJ hd
  · rw [oldCol_eq_some hdisj]
    constructor
    · intro hi
      refine Or.inr ⟨hi, fun J hJ hd => hp ⟨J, hJ, hd⟩⟩
    · rintro (⟨J, hJ, hd, -⟩ | ⟨hi, -⟩)
      · exact absurd ⟨J, hJ, hd⟩ h
      · exact hi

lemma newCol_eq_none {S : Finset ι} {d : D} :
    newCol sw S d = none ↔ (IsResidual P d ∧ ∀ J ∈ S, d ∉ (sw J).rEdges) ∨
      ∃ J ∈ S, d ∈ (sw J).pEdges := by
  unfold newCol
  split_ifs with h hp
  · simp only [false_iff]
    have hres := residual_of_mem_rEdges h.choose_spec.2
    rintro (⟨-, hn⟩ | ⟨J, hJ, hd⟩)
    · exact hn _ h.choose_spec.1 h.choose_spec.2
    · exact hres _ (mem_P_of_mem_pEdges hd)
  · simp only [true_iff]; exact Or.inr hp
  · rw [oldCol_eq_none]
    constructor
    · intro hr; exact Or.inl ⟨hr, fun J hJ hd => h ⟨J, hJ, hd⟩⟩
    · rintro (⟨hr, -⟩ | hq)
      · exact hr
      · exact absurd hq hp

/-- The colour classes after performing the switches of `S`. -/
noncomputable def newP (sw : ι → Switch ends P) (S : Finset ι) (i : Fin 4) : Finset D :=
  univ.filter fun d => newCol sw S d = some i

/-- The residue after performing the switches of `S`. -/
noncomputable def newH (sw : ι → Switch ends P) (S : Finset ι) : Finset D :=
  univ.filter fun d => newCol sw S d = none

lemma mem_newH {S : Finset ι} {d : D} : d ∈ newH sw S ↔ newCol sw S d = none := by
  simp [newH]

/-- The colour-`i` copy at an endpoint of a residual copy of a colour-`i` switch is one of
the switch's coloured copies. -/
lemma pm_copy_mem_pEdges (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (J : Switch ends P) (j : Fin J.k) {v : V} (hv : v ∈ ends (J.r j).1) {q : D}
    (hq : q ∈ P J.color) (hqv : v ∈ ends q.1) : q ∈ J.pEdges := by
  rw [J.r_ends j, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · set j' := (finRotate J.k).symm j
    have h1 : J.a j ∈ ends (J.p j').1 := by
      rw [J.p_ends j']; simp only [j', Equiv.apply_symm_apply]; exact Sym2.mem_mk_right _ _
    rw [pm_unique (hP J.color) hq (J.p_mem j') hqv h1]
    exact mem_pEdges.2 ⟨j', rfl⟩
  · have h1 : J.b j ∈ ends (J.p j).1 := by rw [J.p_ends j]; exact Sym2.mem_mk_left _ _
    rw [pm_unique (hP J.color) hq (J.p_mem j) hqv h1]
    exact mem_pEdges.2 ⟨j, rfl⟩

/-- After any set of switches, the four colour classes are still perfect matchings. -/
lemma newP_pm (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (S : Finset ι) (i : Fin 4) : IsPerfectMatching (doubled ends) (newP sw S i) := by
  intro v
  obtain ⟨q, hq⟩ := Finset.card_eq_one.1 (hP i v)
  have hqmem : q ∈ (P i).filter fun e => v ∈ doubled ends e := by
    rw [hq]; exact mem_singleton_self q
  have hqP : q ∈ P i := (mem_filter.1 hqmem).1
  have hqv : v ∈ ends q.1 := (mem_filter.1 hqmem).2
  have hqu : ∀ d ∈ P i, v ∈ ends d.1 → d = q := fun d hd hdv =>
    pm_unique (hP i) hd hqP hdv hqv
  rw [Finset.card_eq_one]
  by_cases hex : ∃ J ∈ S, ∃ j, (sw J).color = i ∧ v ∈ ends ((sw J).r j).1
  · obtain ⟨J, hJ, j, hc, hv⟩ := hex
    refine ⟨(sw J).r j, ?_⟩
    ext d
    rw [mem_filter, newP, mem_filter, mem_singleton]
    simp only [mem_univ, true_and, doubled]
    constructor
    · rintro ⟨hd, hdv⟩
      rcases (newCol_eq_some hdisj hRd).1 hd with ⟨J', hJ', hdr, hc'⟩ | ⟨hdi, hdp⟩
      · obtain ⟨j', rfl⟩ := mem_rEdges.1 hdr
        have hqJ := pm_copy_mem_pEdges hP (sw J) j hv (hc ▸ hqP) hqv
        have hqJ' := pm_copy_mem_pEdges hP (sw J') j' hdv (hc' ▸ hqP) hqv
        have hJJ : J' = J := by
          by_contra hne
          exact Finset.disjoint_left.1 (hPd hne) hqJ' hqJ
        subst hJJ
        have hjj : j' = j := by
          by_contra hne
          apply (sw J').distinct_cycles j' j hne
          exact (cyc_eq_of_mem_r _ _ hdv).symm.trans (cyc_eq_of_mem_r _ _ hv)
        rw [hjj]
      · exfalso
        rw [hqu d hdi hdv] at hdp
        exact hdp J hJ (pm_copy_mem_pEdges hP (sw J) j hv (hc ▸ hqP) hqv)
    · rintro rfl
      exact ⟨(newCol_eq_some hdisj hRd).2 (Or.inl ⟨J, hJ, mem_rEdges.2 ⟨j, rfl⟩, hc⟩), hv⟩
  · refine ⟨q, ?_⟩
    ext d
    rw [mem_filter, newP, mem_filter, mem_singleton]
    simp only [mem_univ, true_and, doubled]
    constructor
    · rintro ⟨hd, hdv⟩
      rcases (newCol_eq_some hdisj hRd).1 hd with ⟨J', hJ', hdr, hc'⟩ | ⟨hdi, -⟩
      · obtain ⟨j', rfl⟩ := mem_rEdges.1 hdr
        exact absurd ⟨J', hJ', j', hc', hdv⟩ hex
      · exact hqu d hdi hdv
    · rintro rfl
      refine ⟨(newCol_eq_some hdisj hRd).2 (Or.inr ⟨hqP, fun J hJ hqJ => ?_⟩), hqv⟩
      obtain ⟨j, rfl⟩ := mem_pEdges.1 hqJ
      have hc : (sw J).color = i := color_unique hdisj ((sw J).p_mem j) hqP
      have hv' := hqv
      rw [(sw J).p_ends j, Sym2.mem_iff] at hv'
      rcases hv' with rfl | rfl
      · exact hex ⟨J, hJ, j, hc, by rw [(sw J).r_ends j]; exact Sym2.mem_mk_right _ _⟩
      · exact hex ⟨J, hJ, _, hc, by rw [(sw J).r_ends]; exact Sym2.mem_mk_left _ _⟩

/-- After any set of switches the residue is a 2-factor. -/
lemma deg_newH (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (S : Finset ι) (v : V) : deg (doubled ends) (newH sw S) v = 2 := by
  have htot : (univ.filter fun d : D => v ∈ doubled ends d).card = 6 := by
    have : (univ.filter fun d : D => v ∈ doubled ends d) =
        (univ.filter fun e => v ∈ ends e) ×ˢ (univ : Finset (Fin 2)) := by
      ext ⟨e, c⟩; simp only [mem_filter, mem_univ, true_and, mem_product, and_true]; rfl
    rw [this, card_product, hcubic v]; rfl
  rw [card_eq_sum_card_fiberwise (f := newCol sw S) (t := univ)
    (fun _ _ => mem_coe.2 (mem_univ _))] at htot
  rw [Fintype.sum_option] at htot
  have hsome : ∀ i, #{d ∈ univ.filter (fun d : D => v ∈ doubled ends d) |
      newCol sw S d = some i} = 1 := by
    intro i
    rw [← newP_pm hP hdisj hRd hPd S i v]
    congr 1; ext d; simp [newP]; tauto
  have hnone : #{d ∈ univ.filter (fun d : D => v ∈ doubled ends d) | newCol sw S d = none} =
      deg (doubled ends) (newH sw S) v := by
    unfold deg newH; congr 1; ext d; simp; tauto
  simp only [hsome, hnone, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at htot
  omega

lemma mem_newH_of_residual {S : Finset ι} {d : D} (hr : IsResidual P d)
    (hS : ∀ J ∈ S, d ∉ (sw J).rEdges) : d ∈ newH sw S :=
  mem_newH.2 (newCol_eq_none.2 (Or.inl ⟨hr, hS⟩))

lemma mem_newH_of_pEdges {S : Finset ι} {J : ι} (hJ : J ∈ S) {d : D}
    (hd : d ∈ (sw J).pEdges) : d ∈ newH sw S :=
  mem_newH.2 (newCol_eq_none.2 (Or.inr ⟨J, hJ, hd⟩))

lemma mem_newH_insert {S : Finset ι} {J : ι} {d : D} (hd : d ∈ newH sw S)
    (hdJ : d ∉ (sw J).rEdges) : d ∈ newH sw (insert J S) := by
  rcases newCol_eq_none.1 (mem_newH.1 hd) with ⟨hr, hS⟩ | ⟨J', hJ', hd'⟩
  · refine mem_newH_of_residual hr fun J' hJ' => ?_
    rcases mem_insert.1 hJ' with rfl | h
    · exact hdJ
    · exact hS J' h
  · exact mem_newH_of_pEdges (mem_insert_of_mem hJ') hd'

lemma r_mem_newH (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    {S : Finset ι} {J : ι} (hJ : J ∉ S) (j : Fin (sw J).k) : (sw J).r j ∈ newH sw S := by
  refine mem_newH_of_residual ((sw J).r_residual j) fun J' hJ' hd => ?_
  have hne : J ≠ J' := fun h => hJ (h ▸ hJ')
  exact Finset.disjoint_left.1 (hRd hne) (mem_rEdges.2 ⟨j, rfl⟩) hd

variable (sw) in
/-- Two residual cycles linked through switches of `S` in the incidence graph. -/
def LinkS (S : Finset ι) : ResCycle ends P → ResCycle ends P → Prop :=
  ReflTransGen fun c c' => ∃ J ∈ S, (sw J).Uses c ∧ (sw J).Uses c'

/-- Vertices connected in the current residue lie in linked original cycles. -/
lemma conn_imp_link (S : Finset ι) {x y : V} (h : Conn (doubled ends) (newH sw S) x y) :
    LinkS sw S (cyc ends P x) (cyc ends P y) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail y z _ hst ih =>
    obtain ⟨d, hd, he⟩ := hst
    have he' : ends d.1 = s(y, z) := he
    rcases newCol_eq_none.1 (mem_newH.1 hd) with ⟨hr, -⟩ | ⟨J, hJ, hdp⟩
    · have : cyc ends P y = cyc ends P z := Quot.sound ⟨d, hr, he'⟩
      rw [← this]; exact ih
    · obtain ⟨j, rfl⟩ := mem_pEdges.1 hdp
      refine ih.tail ⟨J, hJ, uses_of_mem_p _ j ?_, uses_of_mem_p _ j ?_⟩
      · rw [he']; exact Sym2.mem_mk_left _ _
      · rw [he']; exact Sym2.mem_mk_right _ _

lemma incidence_adj_iff {c : ResCycle ends P} {J : ι} :
    (incidenceGraph ends P sw).Adj (Sum.inl c) (Sum.inr J) ↔ (sw J).Uses c := Iff.rfl

/-- The forest hypothesis: cycles linked without the switch `J` are never two distinct cycles
used by `J`. -/
lemma eq_of_link_of_forest (hforest : (incidenceGraph ends P sw).IsAcyclic) {S : Finset ι}
    {J : ι} (hJ : J ∉ S) {c c' : ResCycle ends P} (h : LinkS sw S c c')
    (hc : (sw J).Uses c) (hc' : (sw J).Uses c') : c = c' := by
  by_contra hne
  set G := incidenceGraph ends P sw
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.1 hforest
    (incidence_adj_iff.2 hc : G.Adj (Sum.inl c) (Sum.inr J))
  rw [SimpleGraph.isBridge_iff] at hbr
  apply hbr
  set G' := G.deleteEdges {s(Sum.inl c, Sum.inr J)}
  have key : ∀ c₁ c₂, LinkS sw S c₁ c₂ → G'.Reachable (Sum.inl c₁) (Sum.inl c₂) := by
    intro c₁ c₂ h12
    induction h12 with
    | refl => exact SimpleGraph.Reachable.refl _
    | @tail b e _ hst ih =>
      obtain ⟨J', hJ', hb, he⟩ := hst
      have hJJ : J' ≠ J := fun h => hJ (h ▸ hJ')
      have a1 : G'.Adj (Sum.inl b) (Sum.inr J') := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨hb, ?_⟩
        simp [hJJ]
      have a2 : G'.Adj (Sum.inr J') (Sum.inl e) := by
        rw [SimpleGraph.deleteEdges_adj]
        refine ⟨he, ?_⟩
        simp [hJJ]
      exact ih.trans (a1.reachable.trans a2.reachable)
  have a3 : G'.Adj (Sum.inl c') (Sum.inr J) := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨hc', ?_⟩
    simp [Ne.symm hne]
  exact (key c c' h).trans a3.reachable

lemma not_conn_of_forest (hforest : (incidenceGraph ends P sw).IsAcyclic) {S : Finset ι}
    {J : ι} (hJ : J ∉ S) {j j' : Fin (sw J).k} (hjj : j ≠ j') :
    ¬ Conn (doubled ends) (newH sw S) ((sw J).a j) ((sw J).a j') := by
  intro h
  exact (sw J).distinct_cycles j j' hjj
    (eq_of_link_of_forest hforest hJ (conn_imp_link S h) ⟨j, rfl⟩ ⟨j', rfl⟩)

/-- Splicing: after performing a new switch `J`, the two ends of each of its residual copies
are still connected, through the rest of their (current) residual cycle. -/
lemma conn_a_b (hl : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic) {S : Finset ι} {J : ι} (hJ : J ∉ S)
    (j : Fin (sw J).k) :
    Conn (doubled ends) (newH sw (insert J S)) ((sw J).a j) ((sw J).b j) := by
  classical
  have hl' : ∀ d : D, ¬ (doubled ends d).IsDiag := fun d => hl d.1
  have hr := r_mem_newH hRd hJ j
  have h1 := conn_erase_of_deg_two hl' (deg_newH hcubic hP hdisj hRd hPd S) hr
    ((sw J).r_ends j)
  refine conn_mono ?_ (conn_restrict h1)
  intro d hd
  rw [mem_filter] at hd
  obtain ⟨hd1, hd2⟩ := hd
  rw [mem_erase] at hd1
  refine mem_newH_insert hd1.2 fun hdJ => ?_
  obtain ⟨j'', rfl⟩ := mem_rEdges.1 hdJ
  have hne : j ≠ j'' := fun h => hd1.1 (by rw [h])
  apply not_conn_of_forest hforest hJ hne
  have := hd2 ((sw J).a j'') (by
    show _ ∈ ends _
    rw [(sw J).r_ends]; exact Sym2.mem_mk_left _ _)
  exact conn_mono (erase_subset _ _) this

lemma conn_insert_of_conn (hl : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic) {S : Finset ι} {J : ι} (hJ : J ∉ S)
    {x y : V} (h : Conn (doubled ends) (newH sw S) x y) :
    Conn (doubled ends) (newH sw (insert J S)) x y := by
  induction h with
  | refl => exact ReflTransGen.refl
  | @tail y z _ hst ih =>
    obtain ⟨d, hd, he⟩ := hst
    by_cases hdJ : d ∈ (sw J).rEdges
    · obtain ⟨j, rfl⟩ := mem_rEdges.1 hdJ
      have he' : s(y, z) = s((sw J).a j, (sw J).b j) := he.symm.trans ((sw J).r_ends j)
      have key := conn_a_b hl hcubic hP hdisj hRd hPd hforest hJ j
      rcases Sym2.eq_iff.1 he' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih.trans key
      · exact ih.trans (conn_symm key)
    · exact ih.tail ⟨d, mem_newH_insert hd hdJ, he⟩

lemma finRotate_val {k n : ℕ} (h : n + 1 < k) :
    ((finRotate k ⟨n, by omega⟩ : Fin k) : ℕ) = n + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [coe_finRotate_of_ne_last]
  intro h'
  rw [Fin.ext_iff, Fin.val_last] at h'
  simp only at h'
  omega

/-- After performing a new switch `J`, all cycles used by `J` are joined. -/
lemma conn_switch (hl : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic) {S : Finset ι} {J : ι} (hJ : J ∉ S)
    (j j' : Fin (sw J).k) :
    Conn (doubled ends) (newH sw (insert J S)) ((sw J).a j) ((sw J).a j') := by
  have hk := (sw J).two_le
  have step : ∀ n (h : n + 1 < (sw J).k), Conn (doubled ends) (newH sw (insert J S))
      ((sw J).a ⟨n, by omega⟩) ((sw J).a ⟨n + 1, h⟩) := by
    intro n h
    refine (conn_a_b hl hcubic hP hdisj hRd hPd hforest hJ _).trans ?_
    have hp := mem_newH_of_pEdges (sw := sw) (mem_insert_self J S)
      (mem_pEdges.2 ⟨⟨n, by omega⟩, rfl⟩)
    have hrot : finRotate (sw J).k ⟨n, by omega⟩ = ⟨n + 1, h⟩ := Fin.ext (finRotate_val h)
    refine conn_of_adj hp ?_
    show ends _ = _
    rw [(sw J).p_ends, hrot]
  have from0 : ∀ n (h : n < (sw J).k), Conn (doubled ends) (newH sw (insert J S))
      ((sw J).a ⟨0, by omega⟩) ((sw J).a ⟨n, h⟩) := by
    intro n
    induction n with
    | zero => intro _; exact ReflTransGen.refl
    | succ n ih => intro h; exact (ih (by omega)).trans (step n h)
  exact (conn_symm (from0 j.1 j.2)).trans (from0 j'.1 j'.2)

lemma conn_empty_of_cyc_eq {w w' : V} (h : cyc ends P w = cyc ends P w') :
    Conn (doubled ends) (newH sw ∅) w w' := by
  have := Quot.eqvGen_exact h
  clear h
  induction this with
  | rel x y hxy =>
    obtain ⟨d, hr, he⟩ := hxy
    exact conn_of_adj (mem_newH_of_residual hr (by simp)) he
  | refl => exact ReflTransGen.refl
  | symm x y _ ih => exact conn_symm ih
  | trans x y z _ _ ih1 ih2 => exact ih1.trans ih2

/-- The splicing induction: after performing any set `S` of switches, vertices of linked
original cycles are connected in the current residue. -/
lemma conn_of_link (hl : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic) (S : Finset ι) :
    ∀ w w', LinkS sw S (cyc ends P w) (cyc ends P w') →
      Conn (doubled ends) (newH sw S) w w' := by
  induction S using Finset.induction_on with
  | empty =>
    have h0 : ∀ c c', LinkS sw ∅ c c' → c = c' := by
      intro c c' h
      induction h with
      | refl => rfl
      | tail _ hst _ =>
        obtain ⟨J, hJ, -⟩ := hst
        simp at hJ
    intro w w' h
    exact conn_empty_of_cyc_eq (h0 _ _ h)
  | @insert J S hJ ih =>
    have hQrefl : ∀ w w', cyc ends P w = cyc ends P w' →
        Conn (doubled ends) (newH sw (insert J S)) w w' := by
      intro w w' h
      refine conn_insert_of_conn hl hcubic hP hdisj hRd hPd hforest hJ (ih w w' ?_)
      rw [h]; exact ReflTransGen.refl
    have hQ : ∀ c c', LinkS sw (insert J S) c c' → ∀ w w', cyc ends P w = c →
        cyc ends P w' = c' → Conn (doubled ends) (newH sw (insert J S)) w w' := by
      intro c c' h
      induction h with
      | refl => intro w w' hw hw'; exact hQrefl w w' (hw.trans hw'.symm)
      | @tail b e _ hst ihb =>
        intro w w' hw hw'
        obtain ⟨u, hu⟩ := Quot.exists_rep b
        refine (ihb w u hw hu).trans ?_
        obtain ⟨J', hJ', hb, he⟩ := hst
        rcases mem_insert.1 hJ' with rfl | hJS
        · obtain ⟨j1, hj1⟩ := hb
          obtain ⟨j2, hj2⟩ := he
          refine (hQrefl u _ (hu.trans hj1.symm)).trans ?_
          refine (conn_switch hl hcubic hP hdisj hRd hPd hforest hJ j1 j2).trans ?_
          exact hQrefl _ w' (hj2.trans hw'.symm)
        · refine conn_insert_of_conn hl hcubic hP hdisj hRd hPd hforest hJ (ih u w' ?_)
          rw [hw']
          refine ReflTransGen.single ⟨J', hJS, ?_, he⟩
          rw [show cyc ends P u = b from hu]; exact hb
    intro w w' h
    exact hQ _ _ h w w' rfl rfl

open Classical in
/-- After all switches, every connected component of the residue has an even number of
vertices: it is the union of the original cycles of one incidence component. -/
lemma even_components (hl : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic)
    (hpar : ∀ K : (incidenceGraph ends P sw).ConnectedComponent,
      Even (Nat.card {c : ResCycle ends P // Odd (cycleLength ends P c) ∧
        (incidenceGraph ends P sw).connectedComponentMk (Sum.inl c) = K})) (v : V) :
    Even (univ.filter (Conn (doubled ends) (newH sw univ) v)).card := by
  let _ : Fintype (ResCycle ends P) := Fintype.ofFinite _
  set G := incidenceGraph ends P sw
  have hk : ∀ J, 0 < (sw J).k := fun J => by have := (sw J).two_le; omega
  let rep : ResCycle ends P ⊕ ι → ResCycle ends P :=
    Sum.elim id fun J => cyc ends P ((sw J).a ⟨0, hk J⟩)
  have hwalk : ∀ x y, G.Walk x y → LinkS sw univ (rep x) (rep y) := by
    intro x y p
    induction p with
    | nil => exact ReflTransGen.refl
    | @cons x y z hadj _ ih =>
      refine ReflTransGen.trans ?_ ih
      rcases x with c | J <;> rcases y with c' | J'
      · exact absurd hadj id
      · exact ReflTransGen.single ⟨J', mem_univ _, hadj, ⟨⟨0, hk J'⟩, rfl⟩⟩
      · exact ReflTransGen.single ⟨J, mem_univ _, ⟨⟨0, hk J⟩, rfl⟩, hadj⟩
      · exact absurd hadj id
  have hlink : ∀ c c', LinkS sw univ c c' ↔ G.Reachable (Sum.inl c) (Sum.inl c') := by
    intro c c'
    constructor
    · intro h
      induction h with
      | refl => exact SimpleGraph.Reachable.refl _
      | tail _ hst ih =>
        obtain ⟨J, -, hb, he⟩ := hst
        exact ih.trans ((incidence_adj_iff.2 hb).reachable.trans
          (show G.Adj (Sum.inr J) (Sum.inl _) from he).reachable)
    · rintro ⟨p⟩
      exact hwalk _ _ p
  set K := G.connectedComponentMk (Sum.inl (cyc ends P v))
  have hset : univ.filter (Conn (doubled ends) (newH sw univ) v) =
      univ.filter (fun w => G.connectedComponentMk (Sum.inl (cyc ends P w)) = K) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, K, SimpleGraph.ConnectedComponent.eq]
    constructor
    · intro h
      exact ((hlink _ _).1 (conn_imp_link univ h)).symm
    · intro h
      exact conn_of_link hl hcubic hP hdisj hRd hPd hforest univ v w ((hlink _ _).2 h.symm)
  set T := univ.filter fun c : ResCycle ends P => G.connectedComponentMk (Sum.inl c) = K
  rw [hset, card_eq_sum_card_fiberwise (f := cyc ends P) (t := T)
    (fun w hw => by simpa [T] using (mem_filter.1 hw).2)]
  rw [even_sum_iff_even_card_odd]
  have hfib : ∀ c ∈ T, #{w ∈ univ.filter (fun w => G.connectedComponentMk
      (Sum.inl (cyc ends P w)) = K) | cyc ends P w = c} = cycleLength ends P c := by
    intro c hc
    rw [cycleLength, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext w
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro h
    rw [h]
    exact (mem_filter.1 hc).2
  rw [filter_congr (fun c hc => by rw [hfib c hc])]
  convert hpar K using 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, filter_filter]
  congr 1
  ext c
  simp only [mem_filter, mem_univ, true_and]
  tauto

end Proof

/-! ## Main theorem -/

/-- The inclusion `Fin 4 → Fin 6`. -/
def emb4 (i : Fin 4) : Fin 6 := ⟨i.val, by omega⟩

/-- From six edge-disjoint perfect matchings of the doubled graph covering every copy, given as
a colouring of the copies by `Fin 6` in which every colour class is a perfect matching, obtain a
Berge–Fulkerson cover of `G`. -/
lemma bergeFulkerson_of_six {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V) (fc : E × Fin 2 → Fin 6)
    (hfc : ∀ t, IsPerfectMatching (doubled ends) (univ.filter fun d => fc d = t)) :
    HasBergeFulkersonCover ends := by
  refine ⟨fun t => univ.filter fun e => ∃ c, fc (e, c) = t, fun t v => ?_, fun e => ?_⟩
  · obtain ⟨d0, hd0⟩ := Finset.card_eq_one.1 (hfc t v)
    have hd0m : d0 ∈ (univ.filter fun d => fc d = t).filter fun d => v ∈ doubled ends d := by
      rw [hd0]; exact mem_singleton_self _
    simp only [mem_filter, mem_univ, true_and] at hd0m
    rw [Finset.card_eq_one]
    refine ⟨d0.1, ?_⟩
    ext e
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨⟨c, hc⟩, hv⟩
      have : (e, c) ∈ (univ.filter fun d => fc d = t).filter fun d => v ∈ doubled ends d := by
        simp only [mem_filter, mem_univ, true_and]; exact ⟨hc, hv⟩
      rw [hd0, mem_singleton] at this
      rw [← this]
    · rintro rfl
      exact ⟨⟨d0.2, hd0m.1⟩, hd0m.2⟩
  · have hne : fc (e, 0) ≠ fc (e, 1) := by
      intro h
      obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep (ends e)
      have hx : x ∈ ends e := by rw [← hxy]; exact Sym2.mem_mk_left _ _
      have := pm_unique (hfc (fc (e, 0))) (d := (e, 0)) (d' := (e, 1))
        (by simp) (by simp [h]) hx hx
      simp at this
    have : (univ.filter fun t => e ∈ univ.filter fun e => ∃ c, fc (e, c) = t) =
        {fc (e, 0), fc (e, 1)} := by
      ext t
      simp only [mem_filter, mem_univ, true_and, Fin.exists_fin_two, mem_insert, mem_singleton]
      tauto
    rw [this, card_pair hne]

/-- **Forest criterion (README / PROOF.md of `results/berge-fulkerson`).**
Let `G` be a finite loopless cubic multigraph (edges `E`, endpoint map `ends`). Suppose four
pairwise edge-disjoint perfect matchings `P 0, …, P 3` of the doubled graph (edge copies
`E × Fin 2`) are given, and a family `sw` of alternating switches that pairwise share no
residual copy and no coloured copy. If the incidence graph between residual cycles and switches
is a forest and each of its connected components contains an even number of odd residual
cycles, then `G` has a Berge–Fulkerson cover. -/
theorem berge_fulkerson_of_switch_forest {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] (ends : E → Sym2 V)
    (hloopless : ∀ e, ¬ (ends e).IsDiag)
    (hcubic : ∀ v, (univ.filter fun e => v ∈ ends e).card = 3)
    (P : Fin 4 → Finset (E × Fin 2))
    (hP : ∀ i, IsPerfectMatching (doubled ends) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    {ι : Type*} (sw : ι → Switch ends P)
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph ends P sw).IsAcyclic)
    (hparity : ∀ K : (incidenceGraph ends P sw).ConnectedComponent,
      Even (Nat.card {c : ResCycle ends P // Odd (cycleLength ends P c) ∧
        (incidenceGraph ends P sw).connectedComponentMk (Sum.inl c) = K})) :
    HasBergeFulkersonCover ends := by
  classical
  -- the family of switches is finite, since distinct switches use disjoint residual copies
  have hk : ∀ J, 0 < (sw J).k := fun J => by have := (sw J).two_le; omega
  have : Finite ι := by
    refine Finite.of_injective (fun J => (sw J).r ⟨0, hk J⟩) fun J J' h => ?_
    by_contra hne
    exact Finset.disjoint_left.1 (hRd hne) (mem_rEdges.2 ⟨_, rfl⟩)
      (mem_rEdges.2 ⟨_, (h : (sw J).r _ = (sw J').r _).symm⟩)
  let _ : Fintype ι := Fintype.ofFinite ι
  have hl' : ∀ d : E × Fin 2, ¬ (doubled ends d).IsDiag := fun d => hloopless d.1
  set H := newH sw univ
  have h2 := deg_newH hcubic hP hdisj hRd hPd univ
  obtain ⟨A, hAH, hA⟩ := exists_half_of_deg_two hl' h2
    (even_components hloopless hcubic hP hdisj hRd hPd hforest hparity)
  have hB : ∀ v, deg (doubled ends) (H \ A) v = 1 := by
    intro v
    have : (H \ A).filter (fun d => v ∈ doubled ends d) =
        H.filter (fun d => v ∈ doubled ends d) \ A.filter (fun d => v ∈ doubled ends d) := by
      ext d; simp only [mem_filter, mem_sdiff]; tauto
    unfold deg
    rw [this, card_sdiff_of_subset (filter_subset_filter _ hAH)]
    have h2v := h2 v; have hAv := hA v
    unfold deg at h2v hAv
    omega
  have hAnone : ∀ d ∈ A, newCol sw univ d = none := fun d hd => mem_newH.1 (hAH hd)
  let fc : E × Fin 2 → Fin 6 := fun d =>
    match newCol sw univ d with
    | some i => emb4 i
    | none => if d ∈ A then 4 else 5
  refine bergeFulkerson_of_six ends fc fun t => ?_
  by_cases ht : t.val < 4
  · have hX : (univ.filter fun d => fc d = t) = newP sw univ ⟨t.val, ht⟩ := by
      ext d
      simp only [newP, mem_filter, mem_univ, true_and, fc]
      cases newCol sw univ d with
      | none =>
        simp only [reduceCtorEq, iff_false]
        split_ifs <;> intro h <;> rw [← h] at ht <;> simp at ht
      | some i =>
        simp only [Option.some.injEq, Fin.ext_iff, emb4]
    rw [hX]; exact newP_pm hP hdisj hRd hPd univ _
  · have ht' : t = 4 ∨ t = 5 := by omega
    rcases ht' with rfl | rfl
    · have hX : (univ.filter fun d => fc d = 4) = A := by
        ext d
        simp only [mem_filter, mem_univ, true_and, fc]
        constructor
        · intro h
          cases hc : newCol sw univ d with
          | none =>
            rw [hc] at h
            by_cases hdA : d ∈ A
            · exact hdA
            · simp [hdA] at h
          | some i =>
            rw [hc] at h
            have := congrArg Fin.val h
            simp only [emb4] at this
            omega
        · intro hd
          rw [hAnone d hd]; simp [hd]
      rw [hX]; exact hA
    · have hX : (univ.filter fun d => fc d = 5) = H \ A := by
        ext d
        simp only [mem_filter, mem_univ, true_and, fc, mem_sdiff, H, mem_newH]
        constructor
        · intro h
          cases hc : newCol sw univ d with
          | none =>
            rw [hc] at h
            by_cases hdA : d ∈ A
            · simp [hdA] at h
            · exact ⟨rfl, hdA⟩
          | some i =>
            rw [hc] at h
            have := congrArg Fin.val h
            simp only [emb4] at this
            omega
        · rintro ⟨hc, hdA⟩
          rw [hc]; simp [hdA]
      rw [hX]; exact hB

/-- The vertices `a 0, b 0, …, a (k-1), b (k-1)` of a switch are pairwise distinct, so the
alternating circuit of a switch is automatically simple (as the source requires). -/
theorem Switch.circuit_simple {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {ends : E → Sym2 V} {P : Fin 4 → Finset (E × Fin 2)}
    (hloopless : ∀ e, ¬ (ends e).IsDiag) (J : Switch ends P) :
    Function.Injective J.a ∧ Function.Injective J.b ∧ ∀ j j', J.a j ≠ J.b j' := by
  have hab : ∀ j, J.a j ≠ J.b j := fun j h => by
    apply hloopless (J.r j).1; rw [J.r_ends j, h]; exact Sym2.mk_isDiag_iff.2 rfl
  have hcb : ∀ j, cyc ends P (J.b j) = cyc ends P (J.a j) := fun j =>
    cyc_eq_of_mem_r J j (by rw [J.r_ends j]; exact Sym2.mem_mk_right _ _)
  have hinj : ∀ j j', cyc ends P (J.a j) = cyc ends P (J.a j') → j = j' := fun j j' h => by
    by_contra hne; exact J.distinct_cycles j j' hne h
  refine ⟨fun j j' h => hinj j j' (by rw [h]), fun j j' h => hinj j j' ?_, fun j j' h => ?_⟩
  · rw [← hcb j, ← hcb j', h]
  · have := hinj j j' (by rw [h, hcb j'])
    subst this; exact hab j h

/-- The forest criterion for a cubic `SimpleGraph` (its edges are the elements of
`G.edgeSet`, each doubled into two distinguishable copies). -/
theorem berge_fulkerson_of_switch_forest_simpleGraph {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcubic : ∀ v, G.degree v = 3)
    (P : Fin 4 → Finset (G.edgeSet × Fin 2))
    (hP : ∀ i, IsPerfectMatching (doubled fun e : G.edgeSet => (e : Sym2 V)) (P i))
    (hdisj : Pairwise fun i j => Disjoint (P i) (P j))
    {ι : Type*} (sw : ι → Switch (fun e : G.edgeSet => (e : Sym2 V)) P)
    (hRd : Pairwise fun J J' => Disjoint (sw J).rEdges (sw J').rEdges)
    (hPd : Pairwise fun J J' => Disjoint (sw J).pEdges (sw J').pEdges)
    (hforest : (incidenceGraph _ P sw).IsAcyclic)
    (hparity : ∀ K : (incidenceGraph _ P sw).ConnectedComponent,
      Even (Nat.card {c : ResCycle (fun e : G.edgeSet => (e : Sym2 V)) P //
        Odd (cycleLength _ P c) ∧ (incidenceGraph _ P sw).connectedComponentMk (Sum.inl c) = K})) :
    HasBergeFulkersonCover fun e : G.edgeSet => (e : Sym2 V) := by
  refine berge_fulkerson_of_switch_forest _ (fun e => G.not_isDiag_of_mem_edgeSet e.2) (fun v => ?_)
    P hP hdisj sw hRd hPd hforest hparity
  rw [← hcubic v, ← G.card_incidenceSet_eq_degree, ← Fintype.card_subtype]
  exact Fintype.card_congr
    { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e => ⟨⟨e.1, e.2.1⟩, e.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }


end BergeFulkersonForest
