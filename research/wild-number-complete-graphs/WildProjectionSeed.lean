import WildProjectionDefs
import Mathlib.Data.Fin.VecNotation

/-!
# Local choices for a transversal seed

Choose the prescribed pair along a regular edge. For the last point
the two exceptional contacts and the three possible closing colours
forbid at most five of the six ordinary points.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {a b z : V} {S T : Finset V}

omit [DecidableEq V] in
theorem select_regular_pair (good : V → V → Prop) (sp : 0 < S.card) (tp : 0 < T.card)
    (left : ∀ x ∈ S, ∃ p, ∀ y ∈ T, y ≠ p → good x y)
    (right : ∀ y ∈ T, ∃ p, ∀ x ∈ S, x ≠ p → good x y)
    (ok : 2 ≤ S.card ∨ 2 ≤ T.card ∨ ∀ x ∈ S, ∀ y ∈ T, good x y) :
    ∃ x ∈ S, ∃ y ∈ T, good x y := by
  obtain ⟨x, hx⟩ := card_pos.mp sp
  obtain ⟨y, hy⟩ := card_pos.mp tp
  rcases ok with s|t|all
  · obtain ⟨p, hp⟩ := right y hy
    obtain ⟨w, hw, ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p} : Finset V).card < S.card by rw [card_singleton]; omega)
    exact ⟨w, hw, y, hy, hp w hw (fun he => ne (mem_singleton.mpr he))⟩
  · obtain ⟨p, hp⟩ := left x hx
    obtain ⟨w, hw, ne⟩ := exists_mem_notMem_of_card_lt_card
      (show ({p} : Finset V).card < T.card by rw [card_singleton]; omega)
    exact ⟨x, hx, w, hw, hp w hw (fun he => ne (mem_singleton.mpr he))⟩
  · exact ⟨x, hx, y, hy, all x hx y hy⟩

theorem extend_regular_pair (F : Factorization V C) (good : V → V → Prop)
    (size : S.card = 6) (az : a ∉ S) (bz : b ∉ S) (root : z ∉ S)
    (left : ∃ p, ∀ d ∈ S, d ≠ p → good a d)
    (right : ∃ p, ∀ d ∈ S, d ≠ p → good b d) :
    ∃ d ∈ S, good a d ∧ good b d ∧ F.CleanThree z a b d := by
  obtain ⟨p, hp⟩ := left
  obtain ⟨q, hq⟩ := right
  let R : Finset V :=
    {F.mate (F.colour z a) b, F.mate (F.colour z b) a, F.mate (F.colour a b) z}
  have lim : R.card ≤ 3 := card_le_three
  have lt : (insert p (insert q R)).card < S.card := by
    have := card_insert_le q R
    have := card_insert_le p (insert q R)
    omega
  obtain ⟨d, hd, avoid⟩ := exists_mem_notMem_of_card_lt_card lt
  simp only [R, mem_insert, mem_singleton, not_or] at avoid
  obtain ⟨np, nq, n1, n2, n3⟩ := avoid
  have ad : a ≠ d := fun eq => az (eq.symm ▸ hd)
  have bd : b ≠ d := fun eq => bz (eq.symm ▸ hd)
  have zd : z ≠ d := fun eq => root (eq.symm ▸ hd)
  exact ⟨d, hd, hp d hd np, hq d hd nq,
    fun h => n1 ((F.edge _ _ _ bd).mp h.symm).symm,
    fun h => n2 ((F.edge _ _ _ ad).mp h.symm).symm,
    fun h => n3 ((F.edge _ _ _ zd).mp h).symm⟩

end WildFour.Factorization

/-!
# Deleting ordinary vertices and checking the losses

The inequalities give the nonnegativity tests used before subtracting
from a profile. No crossing edge is removed twice when the edge joining
the two deleted vertices has a different colour.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z x y : V} {S T : Finset V} {c : C} {n : ℕ}

theorem internal_loss (hx : x ∈ S) (count : (F.ends S c).card = 2*n)
    {p : Prop} [Decidable p] (hit : F.mate c x ∈ S ↔ p) :
    (if p then 1 else 0) ≤ n ∧
    (F.ends (S.erase x) c).card = 2*(n - (if p then 1 else 0)) := by
  rw [F.ends_erase hx] at count
  by_cases hp : p
  · rw [ite_eq_left (hit.mpr hp)] at count
    rw [ite_eq_left hp]
    omega
  · rw [ite_eq_right (fun h => hp (hit.mp h))] at count
    rw [ite_eq_right hp]
    omega

theorem crossing_loss (hx : x ∈ S) (hy : y ∈ T) (xy : x ≠ y) (off : F.colour x y ≠ c)
    (count : (F.between S T c).card = n)
    {p q : Prop} [Decidable p] [Decidable q]
    (px : F.mate c x ∈ T ↔ p) (qy : F.mate c y ∈ S ↔ q) :
    (if p then 1 else 0) + (if q then 1 else 0) ≤ n ∧
    (F.between (S.erase x) (T.erase y) c).card =
      n - ((if p then 1 else 0) + (if q then 1 else 0)) := by
  have del := F.between_erase hx hy c
  have ne : F.mate c x ≠ y := fun he => off ((F.edge _ _ _ xy).mpr he)
  simp only [count, ne, ite_false, px, qy] at del
  omega

theorem singleton_kept (ne : x ≠ F.mate c z) (count : (if F.mate c z ∈ S then 1 else 0) = n) :
    (if F.mate c z ∈ S.erase x then 1 else 0) = n := by
  simpa [mem_erase, ne.symm] using count

end WildFour.Factorization

/-! # Exact matching profiles after removing an ordinary transversal -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {L : ProjProfiles}
variable {a : Fin 3 → V} {s : ProjSigs}

private theorem removed_entry (h : F.ThreeHomes z M E) (pm : F.ProjMatches z M E L)
    (seed : F.ProjSeed z M E a s) (c i j : Fin 3) :
    projRemoved s c i j ≤ (L c).edges i j ∧
    (F.between (projErase M a i) (projErase M a j) (E c)).card =
      if i = j then 2*((L c).edges i j - projRemoved s c i j)
      else (L c).edges i j - projRemoved s c i j := by
  have hit (u v : Fin 3) : F.mate (E c) (a u) ∈ M v ↔ s u c = v := by
    have mem := (mem_erase.mp (seed.partner u c)).2
    exact ⟨fun hv => h.unique mem hv, fun eq => eq ▸ mem⟩
  have counts := pm.stubs i c j
  unfold projStubs at counts
  unfold projRemoved
  by_cases eq : i = j
  · subst j
    rw [ite_eq_left rfl] at counts
    simp only [ite_true]
    exact internal_loss (F := F) (c := E c) (n := (L c).edges i i)
      (seed.mem i) counts (hit i i)
  · rw [ite_eq_right eq] at counts
    simp only [eq, ite_false]
    have ne : a i ≠ a j := fun he => eq (h.unique (he ▸ seed.mem i) (seed.mem j))
    have off : F.colour (a i) (a j) ≠ E c := fun hc =>
      seed.edges i j c ((F.edge _ _ _ ne).mp hc)
    exact crossing_loss (seed.mem i) (seed.mem j) ne off counts (hit i j) (hit j i)

/-- All nine entries per colour agree with the actual restricted matching,
and all pair removals are bounded by the original pair counts. -/
theorem ProjSeed.residual (seed : F.ProjSeed z M E a s) (h : F.ThreeHomes z M E)
    (pm : F.ProjMatches z M E L) :
    projEnough L s ∧ F.ProjMatches z (projErase M a) E (projDrop L s) := by
  refine ⟨fun c i j => (removed_entry h pm seed c i j).1, ?_⟩
  intro c
  have r (i j : Fin 3) := (removed_entry h pm seed c i j).2
  exact ⟨r 0 0, r 1 1, r 2 2, r 0 1, r 0 2, r 1 2,
    singleton_kept (seed.ordinary 0 c).symm (pm c).a,
    singleton_kept (seed.ordinary 1 c).symm (pm c).b,
    singleton_kept (seed.ordinary 2 c).symm (pm c).d⟩

end WildFour.Factorization

/-!
# Candidate sets from prescribed incidences

The special point cannot contribute when the prescribed colour is the
home exception or when the target is the same team. In the remaining
cases at most one endpoint is lost. Every retained endpoint realizes
one of the permutations allowed by the three incidence counts.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

def projPool (z : V) (M : Fin 3 → Finset V) (E : Fin 3 → C) (i : Fin 3)
    (u : Fin 3 × Fin 3) : Finset V :=
  (F.between (M i) (M u.2) (E u.1)).erase (F.mate (E i) z)

def projFree (E : Fin 3 → C) (x y : V) : Prop := ∀ c, F.mate (E c) x ≠ y

variable {F} {z x y : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {L : ProjProfiles}
variable {i : Fin 3} {u v : Fin 3 × Fin 3}

omit [DecidableEq V] in
theorem projFree.symm (xy : F.projFree E x y) : F.projFree E y x := by
  intro c hc
  exact xy c ((congrArg (F.mate (E c)) hc).symm.trans (F.invol _ _))

theorem projPool_mem (hx : x ∈ F.projPool z M E i u) :
    x ∈ (M i).erase (F.mate (E i) z) ∧ F.mate (E u.1) x ∈ M u.2 := by
  obtain ⟨ne, mem⟩ := mem_erase.mp hx
  obtain ⟨hi, ht⟩ := mem_filter.mp mem
  exact ⟨mem_erase.mpr ⟨ne,hi⟩, ht⟩

namespace ThreeHomes

variable (h : F.ThreeHomes z M E)
include h

theorem ordinary_ne (hx : x ∈ (M i).erase (F.mate (E i) z)) (j : Fin 3) :
    F.mate (E j) z ≠ x := by
  intro he
  have ji := (h.home_iff j i).mp (he.symm ▸ (mem_erase.mp hx).2)
  exact (mem_erase.mp hx).1 (ji ▸ he.symm)

theorem ordinary_partner (hx : x ∈ (M i).erase (F.mate (E i) z)) (j : Fin 3) :
    F.mate (E j) x ≠ z :=
  fun he => h.ordinary_ne hx j ((congrArg (F.mate (E j)) he).symm.trans (F.invol _ _))

theorem pool_size (pm : F.ProjMatches z M E L) (i : Fin 3) (u : Fin 3 × Fin 3) :
    projLower L i u ≤ (F.projPool z M E i u).card := by
  unfold projLower projPool
  rw [← pm.stubs]
  by_cases hm : F.mate (E i) z ∈ F.between (M i) (M u.2) (E u.1)
  · have ht := (mem_filter.mp hm).2
    have ne : i ≠ u.1 := by
      intro eq
      rw [eq, F.invol] at ht
      exact h.root u.2 ht
    have nt : i ≠ u.2 := by
      intro eq
      have one : F.oddMate z (E i) (F.mate (E i) z) ∈ M i := by
        simp only [oddMate, F.invol, ite_true]
        exact h.home i
      have two : F.oddMate z (E u.1) (F.mate (E i) z) ∈ M i := by
        unfold oddMate
        split
        · exact h.home i
        · exact eq.symm ▸ ht
      exact ne ((h.target i _ (h.home i) i).unique one two)
    rw [ite_eq_left (And.intro ne nt), card_erase_of_mem hm]
  · rw [erase_eq_of_notMem hm]
    exact Nat.sub_le _ _

theorem signature (pm : F.ProjMatches z M E L) (hx : x ∈ (M i).erase (F.mate (E i) z)) :
    ∃ p : ProjSig, projPossible L i p ∧ ∀ j, F.mate (E j) x ∈ M (p j) := by
  choose p mem using fun j => h.locate (h.ordinary_partner hx j)
  refine ⟨p, ⟨?_, ?_⟩, mem⟩
  · have hits (j : Fin 3) : F.oddMate z (E j) x ∈ M (p j) := by
      rw [oddMate, ite_eq_right (h.ordinary_partner hx j)]
      exact mem j
    intro j k eq
    exact (h.target i x (mem_erase.mp hx).2 (p k)).unique (eq ▸ hits j) (hits k)
  · intro j
    rw [← pm.stubs]
    exact card_pos.mpr ⟨x,mem_filter.mpr ⟨(mem_erase.mp hx).2,mem j⟩⟩

theorem forbidden (hx : x ∈ (M i).erase (F.mate (E i) z)) (t : Fin 3) :
    ∃ p, ∀ y ∈ M t, y ≠ p → F.projFree E x y := by
  obtain ⟨k,_,unique⟩ := h.target i x (mem_erase.mp hx).2 t
  refine ⟨F.mate (E k) x, ?_⟩
  intro y hy ne j he
  have hj : F.oddMate z (E j) x ∈ M t := by
    rw [oddMate, ite_eq_right (h.ordinary_partner hx j), he]
    exact hy
  exact ne ((unique j hj) ▸ he.symm)

theorem choose_anchors (pm : F.ProjMatches z M E L) (anc : projAnchors L u v) :
    ∃ x ∈ F.projPool z M E 0 u, ∃ y ∈ F.projPool z M E 1 v, F.projFree E x y := by
  have cs := h.pool_size pm 0 u
  have ct := h.pool_size pm 1 v
  refine select_regular_pair (F.projFree E) (anc.1.trans_le cs) (anc.2.1.trans_le ct) ?_ ?_ ?_
  · intro x hx
    obtain ⟨p,hp⟩ := h.forbidden (projPool_mem hx).1 1
    exact ⟨p, fun y hy => hp y (mem_erase.mp (projPool_mem hy).1).2⟩
  · intro y hy
    obtain ⟨p,hp⟩ := h.forbidden (projPool_mem hy).1 0
    exact ⟨p, fun x hx ne => (hp x (mem_erase.mp (projPool_mem hx).1).2 ne).symm⟩
  · rcases anc.2.2 with big|big|all
    · exact .inl (big.trans cs)
    · exact .inr (.inl (big.trans ct))
    refine .inr (.inr ?_)
    intro x hx y hy c he
    obtain ⟨ax,tx⟩ := projPool_mem hx
    obtain ⟨ay,ty⟩ := projPool_mem hy
    obtain ⟨p,pp,hp⟩ := h.signature pm ax
    obtain ⟨q,qp,hq⟩ := h.signature pm ay
    have back : F.mate (E c) y = x := by rw [← he, F.invol]
    exact all p q pp qp (h.unique (hp _) tx) (h.unique (hq _) ty) c
      (h.unique (he ▸ hp c) (mem_erase.mp ay).2)
      (h.unique (back ▸ hq c) (mem_erase.mp ax).2)

end ThreeHomes
end WildFour.Factorization

/-!
# The seed supplied by a pair of incidence prescriptions

Here teams 0 and 1 carry the prescribed incidences. The six ordinary
points of team 2 supply the last point. The signatures and post-deletion
profiles in the conclusion use the same selected vertices.
-/

namespace WildFour.Factorization.ThreeHomes
open Finset

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z x y : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {L : ProjProfiles}
variable {u v : Fin 3 × Fin 3}

private theorem third (h : F.ThreeHomes z M E)
    (hx : x ∈ (M 0).erase (F.mate (E 0) z)) (hy : y ∈ (M 1).erase (F.mate (E 1) z)) :
    ∃ d ∈ (M 2).erase (F.mate (E 2) z),
      F.projFree E x d ∧ F.projFree E y d ∧ F.CleanThree z x y d := by
  refine extend_regular_pair F (F.projFree E) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [card_erase_of_mem (h.home 2), h.size 2]
  · exact fun hd => disjoint_left.mp h.teams.ad (mem_erase.mp hx).2 (mem_erase.mp hd).2
  · exact fun hd => disjoint_left.mp h.teams.bd (mem_erase.mp hy).2 (mem_erase.mp hd).2
  · exact fun hd => h.root 2 (mem_erase.mp hd).2
  · obtain ⟨p, hp⟩ := h.forbidden hx 2
    exact ⟨p, fun d hd => hp d (mem_erase.mp hd).2⟩
  · obtain ⟨p, hp⟩ := h.forbidden hy 2
    exact ⟨p, fun d hd => hp d (mem_erase.mp hd).2⟩

theorem seed (h : F.ThreeHomes z M E) (pm : F.ProjMatches z M E L)
    (anc : projAnchors L u v) :
    ∃ a s, F.ProjSeed z M E a s ∧ (∀ i, projPossible L i (s i)) ∧
      s 0 u.1 = u.2 ∧ s 1 v.1 = v.2 ∧ projEnough L s ∧
      F.ProjMatches z (projErase M a) E (projDrop L s) := by
  obtain ⟨x,hx,y,hy,xy⟩ := h.choose_anchors pm anc
  obtain ⟨ox, tx⟩ := projPool_mem hx
  obtain ⟨oy, ty⟩ := projPool_mem hy
  obtain ⟨d,od,xd,yd,clean⟩ := h.third ox oy
  let a : Fin 3 → V := fun i => if i = 0 then x else if i = 1 then y else d
  have tri (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have ordinary (i : Fin 3) : a i ∈ (M i).erase (F.mate (E i) z) := by
    rcases tri i with rfl|rfl|rfl
    · exact ox
    · exact oy
    · exact od
  have free (i k j : Fin 3) : F.mate (E j) (a i) ≠ a k := by
    rcases tri i with rfl|rfl|rfl <;> rcases tri k with rfl|rfl|rfl
    · exact F.ne _ _
    · exact xy j
    · exact xd j
    · exact xy.symm j
    · exact F.ne _ _
    · exact yd j
    · exact xd.symm j
    · exact yd.symm j
    · exact F.ne _ _
  choose s ps targets using fun i => h.signature pm (ordinary i)
  have valid : F.ProjSeed z M E a s :=
    ⟨fun i => (mem_erase.mp (ordinary i)).2, clean, fun i => (ps i).1,
      fun i j => mem_erase.mpr ⟨free i _ j,targets i j⟩,
      fun i j => h.ordinary_ne (ordinary i) j, free⟩
  exact ⟨a,s,valid,ps,h.unique (targets 0 u.1) tx,h.unique (targets 1 v.1) ty,
    valid.residual h pm⟩

end WildFour.Factorization.ThreeHomes

/-! ## Transport of the seed under simultaneous relabelling -/

namespace WildFour.Factorization
open Finset

def projRotate (s : ProjSigs) (p : Equiv.Perm (Fin 3)) : ProjSigs :=
  fun i j => p.symm (s (p i) (p j))

variable {V C : Type*} [DecidableEq V] {F : Factorization V C}
variable {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V} {s : ProjSigs}

private theorem ProjSeed.opposite (seed : F.ProjSeed z M E a s)
    (i j k : Fin 3) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    F.colour z (a i) ≠ F.colour (a j) (a k) := by
  have order : (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨
      (i=1 ∧ j=0 ∧ k=2) ∨ (i=1 ∧ j=2 ∧ k=0) ∨
      (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by omega
  rcases order with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|
    ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact seed.clean.1
  · exact fun he => seed.clean.1 (he.trans (F.symm _ _))
  · exact seed.clean.2.1
  · exact fun he => seed.clean.2.1 (he.trans (F.symm _ _))
  · exact seed.clean.2.2
  · exact fun he => seed.clean.2.2 (he.trans (F.symm _ _))

theorem ProjSeed.permute (seed : F.ProjSeed z M E a s) (p : Equiv.Perm (Fin 3)) :
    F.ProjSeed z (M ∘ p) (E ∘ p) (a ∘ p) (projRotate s p) := by
  have ab : p 0 ≠ p 1 := p.injective.ne (by decide)
  have ad : p 0 ≠ p 2 := p.injective.ne (by decide)
  have bd : p 1 ≠ p 2 := p.injective.ne (by decide)
  refine ⟨fun i => seed.mem (p i),
    ⟨seed.opposite _ _ _ ab ad bd, seed.opposite _ _ _ ab.symm bd ad,
      seed.opposite _ _ _ ad.symm bd.symm ab⟩,
    fun i => p.symm.injective.comp ((seed.perms (p i)).comp p.injective),
    ?_, fun i j => seed.ordinary (p i) (p j), fun i k j => seed.edges (p i) (p k) (p j)⟩
  intro i j
  simp only [projRotate, Function.comp_apply, Equiv.apply_symm_apply]
  exact seed.partner (p i) (p j)

end WildFour.Factorization

/-!
# The direct price bound for a transversal of ordinary points

The three exceptional colours have no incidences with the seed edges
or the three edges joining the seed to the root. Thus the latter six
edges give cancelling contributions to the sum of the regular prices.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] {F : Factorization V C} {z : V}
    {M : Fin 3 → Finset V} {E : Fin 3 → C} {a : Fin 3 → V} {s : ProjSigs}
    {T : ProjProfiles}

private theorem exceptional_zero (t : ThreeTeams z (M 0) (M 1) (M 2))
    (seed : F.ProjSeed z M E a s) (j : Fin 3) :
    F.rootWeight z (a 0) (a 1) (a 2) (E j) = 0 ∧
    F.edgeWeight (a 0) (a 1) (a 2) (E j) = 0 := by
  have miss (i : Fin 3) (hz : z ∉ M i) : F.colour z (a i) ≠ E j :=
    fun eq => seed.ordinary i j ((F.edge (E j) z (a i) (fun h => hz (h.symm ▸ seed.mem i))).mp eq)
  have edge (i k : Fin 3) (dis : Disjoint (M i) (M k)) : F.colour (a i) (a k) ≠ E j :=
    fun eq => seed.edges i k j ((F.edge (E j) (a i) (a k) (fun h =>
      disjoint_left.mp dis (h ▸ seed.mem i) (seed.mem k))).mp eq)
  simp [rootWeight, edgeWeight, threeHit, miss 0 t.rootA, miss 1 t.rootB, miss 2 t.rootD,
    edge 0 1 t.ab, edge 0 2 t.ad, edge 1 2 t.bd]

attribute [local irreducible] ThreeProfile.price

/-- If the unconditional price leaves room for 1008 unlabelled
partitions, no choice of a first-team layout is needed. -/
theorem ThreeHomes.direct [Fintype C] (h : F.ThreeHomes z M E)
    (seed : F.ProjSeed z M E a s) (m : F.ProjMatches z (projErase M a) E T)
    (cost : (T 0).price + (T 1).price + (T 2).price + 18*15759360 + 512*1008 ≤ 373248000) :
    F.ManySeven z 1008 := by
  have t := h.teams
  have ne (i j : Fin 3) (dis : Disjoint (M i) (M j)) : E i ≠ E j :=
    fun eq => disjoint_left.mp dis (eq ▸ h.home i) (h.home j)
  have n01 := ne 0 1 t.ab
  have n02 := ne 0 2 t.ad
  have n12 := ne 1 2 t.bd
  let exceptional (p : Fin 3 → ℕ) (c : C) :=
    (if c = E 0 then p 0 else 0) + (if c = E 1 then p 1 else 0) +
    (if c = E 2 then p 2 else 0)
  have one (p : Fin 3 → ℕ) (j : Fin 3) : exceptional p (E j) = p j := by
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    all_goals simp [exceptional, n01, n02, n12, n01.symm, n02.symm, n12.symm]
  have total (p : Fin 3 → ℕ) : ∑ c, exceptional p c = p 0 + p 1 + p 2 := by
    simp [exceptional,sum_add_distrib]
  have price (c : C) : ∃ L : ThreeProfile,
      F.ProfileMatches z ((M 0).erase (a 0)) ((M 1).erase (a 1)) ((M 2).erase (a 2)) c L ∧
      L.price + F.rootWeight z (a 0) (a 1) (a 2) c * 15759360 +
        exceptional (fun _ => 15759360) c =
        (1 + F.edgeWeight (a 0) (a 1) (a 2) c) * 15759360 +
          exceptional (fun j => (T j).price) c := by
    by_cases outside : ∃ j, c = E j
    · obtain ⟨j,rfl⟩ := outside
      obtain ⟨root,edge⟩ := exceptional_zero t seed j
      refine ⟨T j,m j,?_⟩
      rw [one (fun _ => 15759360) j, one (fun i => (T i).price) j, root, edge]
      omega
    have away (j : Fin 3) : c ≠ E j := fun eq => outside ⟨j,eq⟩
    simpa [exceptional,away] using regular_profile t (seed.mem 0) (seed.mem 1) (seed.mem 2)
      seed.clean (h.reg c (away 0) (away 1) (away 2))
  choose L valid eq using price
  have sum := sum_congr (rfl : (univ : Finset C) = univ) (fun c _ => eq c)
  simp only [sum_add_distrib] at sum
  rw [← sum_mul, ← sum_mul, total (fun _ => 15759360), total (fun i => (T i).price)] at sum
  have once (x y : V) : ∑ c, F.threeHit x y c = 1 := by simp [threeHit]
  simp only [rootWeight,edgeWeight,sum_add_distrib,once,sum_const,card_univ,
    t.num_colours F,nsmul_eq_mul,mul_one] at sum
  have paid : F.ThreePaid z ((M 0).erase (a 0)) ((M 1).erase (a 1)) ((M 2).erase (a 2)) 1008 :=
    ⟨L,by omega,valid⟩
  obtain ⟨W,sz,ok⟩ := paid.seed_wins t (seed.mem 0) (seed.mem 1) (seed.mem 2)
  exact ⟨W,sz,fun P hp => (ok P hp).1⟩

end WildFour.Factorization

/-!
# Enumerating the signatures of an ordinary transversal

Each signature is a permutation of the three partner teams. Retain the
permutations supported by the profile before forming triples. The first
two positions must also satisfy their prescribed anchor incidences.
-/

namespace WildFour.Factorization

def projOrders : List ProjSig :=
  [![0,1,2], ![0,2,1], ![1,0,2], ![1,2,0], ![2,0,1], ![2,1,0]]

private def allThree (p : Fin 3 → Bool) : Bool := p 0 && p 1 && p 2

private theorem allThree_true {p : Fin 3 → Bool} :
    allThree p = true ↔ ∀ i, p i = true := by
  simp only [allThree, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨h₀,h₁⟩,h₂⟩ i
    rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl
    · exact h₀
    · exact h₁
    · exact h₂
  · exact fun h => ⟨⟨h 0, h 1⟩, h 2⟩

private theorem triple_eq {α : Type*} (f : Fin 3 → α) : ![f 0, f 1, f 2] = f := by
  funext i
  rcases (show ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 by decide) i with rfl | rfl | rfl <;> rfl

private theorem order_mem {p : ProjSig} (inj : Function.Injective p) : p ∈ projOrders := by
  have h : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c → ![a,b,c] ∈ projOrders := by decide
  rw [← triple_eq p]
  exact h _ _ _ (inj.ne (by decide)) (inj.ne (by decide)) (inj.ne (by decide))

private def supported (L : ProjProfiles) (i : Fin 3) (p : ProjSig) : Bool :=
  allThree fun j => decide (0 < projStubs L i j (p j))

private def fixedOrders (L : ProjProfiles) (i : Fin 3) (u : Fin 3 × Fin 3) : List ProjSig :=
  projOrders.filter fun p => (p u.1 == u.2) && supported L i p

variable {L : ProjProfiles} {u v : Fin 3 × Fin 3} {s : ProjSigs}

private theorem mem_fixed {i : Fin 3} {p : ProjSig}
    (pos : projPossible L i p) (eq : p u.1 = u.2) : p ∈ fixedOrders L i u := by
  refine List.mem_filter.mpr ⟨order_mem pos.1, ?_⟩
  simp only [Bool.and_eq_true, beq_iff_eq, supported, allThree_true, decide_eq_true_eq]
  exact ⟨eq, pos.2⟩

/-- When both lower bounds are one, test for reciprocal contacts in
all pairs of supported anchored signatures. -/
def projAnchorOK (L : ProjProfiles) (u v : Fin 3 × Fin 3) : Bool :=
  decide (0 < projLower L 0 u) && decide (0 < projLower L 1 v) &&
    (decide (2 ≤ projLower L 0 u) || decide (2 ≤ projLower L 1 v) ||
      (fixedOrders L 0 u).all fun x => (fixedOrders L 1 v).all fun y =>
        allThree fun j => decide (x j = 1 → y j ≠ 0))

theorem projAnchors_of_ok (ok : projAnchorOK L u v = true) : projAnchors L u v := by
  simp only [projAnchorOK, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true,
    allThree_true, decide_eq_true_eq] at ok
  refine ⟨ok.1.1, ok.1.2, ?_⟩
  rcases ok.2 with (hu|hv)|h
  · exact Or.inl hu
  · exact Or.inr (Or.inl hv)
  exact Or.inr (Or.inr fun x y px py ex ey =>
    h x (mem_fixed px ex) y (mem_fixed py ey))

private def enoughEdges (L : ProjProfiles) (s : ProjSigs) : Bool :=
  allThree fun c => allThree fun i => allThree fun j =>
    decide (projRemoved s c i j ≤ (L c).edges i j)

/-- The leftmost signature varies slowest in the lexicographic traversal. -/
def projSelections (L : ProjProfiles) (u v : Fin 3 × Fin 3) : List ProjSigs :=
  let xs := fixedOrders L 0 u
  let ys := fixedOrders L 1 v
  let zs := projOrders.filter (supported L 2)
  (xs.flatMap fun x => ys.flatMap fun y => zs.map fun z => ![x,y,z]).filter (enoughEdges L)

theorem mem_projSelections (pos : ∀ i, projPossible L i (s i))
    (eq0 : s 0 u.1 = u.2) (eq1 : s 1 v.1 = v.2) (enough : projEnough L s) :
    s ∈ projSelections L u v := by
  refine List.mem_filter.mpr ⟨?_, ?_⟩
  · refine List.mem_flatMap.mpr ⟨s 0, mem_fixed (pos 0) eq0, ?_⟩
    refine List.mem_flatMap.mpr ⟨s 1, mem_fixed (pos 1) eq1, ?_⟩
    refine List.mem_map.mpr ⟨s 2, List.mem_filter.mpr ⟨order_mem (pos 2).1, ?_⟩, triple_eq s⟩
    simp only [supported, allThree_true, decide_eq_true_eq]
    exact (pos 2).2
  · simp only [enoughEdges, allThree_true, decide_eq_true_eq]
    exact enough

end WildFour.Factorization
