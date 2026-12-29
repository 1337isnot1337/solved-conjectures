import WildProjectionDefs
import Mathlib.Data.Fin.VecNotation
import WildProjectionCertificate
import WildProjectionSeed
import WildProjectionRoles
import WildProjectionWords
import WildProjectionCount
import WildProjectionBudget

/-! # Three different homes and the remaining cases -/

namespace WildFour.Factorization
open Finset
open scoped Classical
variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
    {z : V} {A B D : Finset V}

omit [Fintype C] in
private theorem weaken8451 (h : F.ManySeven z 8451) : F.ManySeven z 1008 := by
  obtain ⟨L,sz,good⟩ := h
  exact ⟨L,le_trans (by decide) sz,good⟩

private theorem rotate_cap
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3) :
    (univ.filter (fun c => ¬ F.RegularThree z B D A c)).card ≤ 3 := by
  apply le_trans _ cap
  apply card_le_card
  intro c hc
  exact mem_filter.mpr ⟨mem_univ _,fun r => (mem_filter.mp hc).2 r.rotate⟩

/-- If every team has a nonregular colour of its own, the cap of three
forces one such colour per team. Otherwise use the two-home theorem. -/
theorem ThreeTeams.by_homes (t : ThreeTeams z A B D)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3)
    (distinct : ∀ E, F.ThreeHomes z ![A,B,D] E → F.ManySeven z 1008) :
    F.ManySeven z 1008 := by
  by_cases ra : ∀ c, F.mate c z ∈ A → F.RegularThree z A B D c
  · exact weaken8451 (t.rotate.many18 (fun c hc => (ra c hc).rotate) (rotate_cap cap))
  by_cases rb : ∀ c, F.mate c z ∈ B → F.RegularThree z A B D c
  · exact weaken8451 (t.rotate.rotate.many18 (fun c hc => (rb c hc).rotate.rotate)
      (rotate_cap (rotate_cap cap)))
  by_cases rd : ∀ c, F.mate c z ∈ D → F.RegularThree z A B D c
  · exact weaken8451 (t.many18 rd cap)
  simp only [not_forall] at ra rb rd
  obtain ⟨e,ea,ne⟩ := ra
  obtain ⟨f,fb,nf⟩ := rb
  obtain ⟨g,gd,ng⟩ := rd
  refine distinct ![e,f,g] ⟨t,?_,?_⟩
  · intro j
    obtain rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    · exact ea
    · exact fb
    · exact gd
  · change ∀ c, c ≠ e → c ≠ f → c ≠ g → F.RegularThree z A B D c
    intro c ce cf cg
    by_contra bad
    have ef : e ≠ f := fun eq => disjoint_left.mp t.ab (eq ▸ ea) fb
    have eg : e ≠ g := fun eq => disjoint_left.mp t.ad (eq ▸ ea) gd
    have fg : f ≠ g := fun eq => disjoint_left.mp t.bd (eq ▸ fb) gd
    have sub : ({c,e,f,g} : Finset C) ⊆ univ.filter (fun i => ¬ F.RegularThree z A B D i) := by
      intro i hi
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl <;> assumption
    have l := (card_le_card sub).trans cap
    rw [card_insert_of_notMem (by simp [ce,cf,cg]),
      card_insert_of_notMem (by simp [ef,eg]), card_pair fg] at l
    omega

end WildFour.Factorization

/-!
# At least eighteen regular colours on three teams of seven

The two-home argument supplies 8451 partitions when all three exceptions
avoid one home. Here the remaining case uses a clean seed and, where
necessary, the uniform bound on the sum over selected layouts.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

variable {V C : Type*} [DecidableEq V] [Fintype C] {F : Factorization V C}
    {z : V} {M : Fin 3 → Finset V} {E : Fin 3 → C}
    {A B D : Finset V}

private theorem ThreeHomes.on_layouts (h : F.ThreeHomes z M E)
    {a : Fin 3 → V} {s : ProjSigs} {T : ProjProfiles}
    (seed : F.ProjSeed z M E a s)
    (m : F.ProjMatches z (projErase M a) E T)
    (ready : projReady T s) : F.ManySeven z 1008 := by
  obtain ⟨ix,q,hr,sorted⟩ := h.sorted_roles seed
  have fit := hr.fits h seed m
  obtain ⟨W,H,K,inj,hp,hd,total⟩ := ready q fit sorted
  exact h.from_budget seed ix inj total (h.regular_bound seed hr W H K hp hd)
    (fun i _ j => h.exceptional seed m hr fit i j)

private theorem ThreeHomes.by_plan (h : F.ThreeHomes z M E)
    {L : ProjProfiles} (m : F.ProjMatches z M E L) (plan : ProjPlan L) :
    F.ManySeven z 1008 := by
  obtain ⟨u,v,anchors,branches⟩ := plan
  obtain ⟨a,s,seed,pos,fu,fv,enough,res⟩ := h.seed m anchors
  obtain ⟨p,ok⟩ := branches s (mem_projSelections pos fu fv enough)
  rcases ok with direct|cond
  · exact (h.permute p).direct (seed.permute p) (res.permute p) direct
  · exact (h.permute p).on_layouts (seed.permute p) (res.permute p) cond

/-- One designated colour per home suffices. They need not actually be irregular. -/
theorem ThreeHomes.many (h : F.ThreeHomes z M E) : F.ManySeven z 1008 := by
  obtain ⟨L,valid,m⟩ := h.profiles
  obtain ⟨p,plan⟩ := projCertified valid
  exact (h.permute p).by_plan (m.permute p) plan

/-- At most three exceptional colours, with no condition on their homes. -/
theorem ThreeTeams.many_projection (t : ThreeTeams z A B D)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3) :
    F.ManySeven z 1008 :=
  t.by_homes cap (fun _ h => h.many)

theorem ThreeTeams.fourteen_projection [Fintype V] (t : ThreeTeams z A B D)
    (cap : (univ.filter (fun c => ¬ F.RegularThree z A B D c)).card ≤ 3) :
    F.Winning14 z ∧ F.FullWinning14 := by
  have odd := (t.many_projection cap).winning (by decide)
  exact ⟨odd, odd.restore⟩

end WildFour.Factorization
