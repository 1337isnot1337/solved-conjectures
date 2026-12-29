import GPModuleMiddle
import GPModuleLift
import GPModuleHigh
import GPModuleThree

/-!
# A traceable graph outside a module

Let A and B partition the vertices. Suppose all vertices in B have
identical neighbourhoods in A, and A has a Hamilton path. Every score
from the capacity of B plus two through the maximum is realized. If B
also has a Hamilton path, the whole spectrum is an interval.
-/

/-! ## A module with no external neighbours -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {A B : Finset V}
    {z : V} {t : ℕ}

omit [Fintype V] in
/-- An isolated sink is compatible with every selection. -/
private theorem no_contacts (out : z ∉ A) (none : ∀ a ∈ A, ¬ U a z) :
    sinkScore U D A z = scoreOn D A := by
  refine le_antisymm (sinkScore_le U D out) ?_
  have eq : sideWithSink U D A z = restricted D A := by
    funext x y
    exact propext ⟨fun h => h.resolve_right fun e => none x e.1 e.2.2, Or.inl⟩
  obtain ⟨S,sub,g,size⟩ := scoreOn_max D A
  rw [← size]
  apply sinkScore_bound _ _ _ _ _ sub
  rw [eq]
  have ends {u v : V} {n : ℕ} (ne : u ≠ v) (w : Walk (restricted D A) n u v) :
      u ≠ z ∧ v ≠ z := by
    cases n with
    | zero => exact (ne w).elim
    | succ n =>
      obtain ⟨_,_,last⟩ := Two.last_arc w
      obtain ⟨_,first,_⟩ := w
      exact ⟨ne_of_mem_of_not_mem first.2.1 out, ne_of_mem_of_not_mem last.2.2 out⟩
  rintro u hu v hv w hw uv vw uw ⟨i,j,p,q,short⟩
  obtain ⟨uz,vz⟩ := ends uv p
  exact g u ((mem_insert.mp hu).resolve_left uz) v ((mem_insert.mp hv).resolve_left vz)
    w ((mem_insert.mp hw).resolve_left (ends vw q).2) uv vw uw ⟨i,j,p,q,short⟩

/-- Keep an optimal orientation on the module and realize the remaining
score on the traceable part. -/
theorem module_separate_upper (cut : ModuleCut U A B) (hz : z ∈ B)
    (none : ∀ a ∈ A, ¬ U a z) (path : HasPath U A)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ F, Orients U F ∧ score F = t := by
  obtain ⟨E,e,eq⟩ := module_capacity cut.sym cut.loopless B
  have bound := capacity_sum e A B
  rw [cut.cover] at bound
  obtain ⟨D,o,size⟩ := module_induced cut.sym cut.loopless path (t - cap U B)
    (by omega) (by omega)
  obtain ⟨F,f,num⟩ := module_glue cut hz o e
  rw [no_contacts (disjoint_right.mp cut.dis hz) none] at num
  exact ⟨F,f,by omega⟩

omit [DecidableEq V] in
private theorem realize_part (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (o : Orients U D) (path : HasPath U A) (lo : scoreOn D A ≤ t) (hi : t ≤ cap U A) :
    ∃ E, Orients U E ∧ scoreOn E A = t := by
  by_cases big : 2 ≤ t
  · exact module_induced sym loopless path t big hi
  obtain ⟨S,sub,size⟩ := exists_subset_card_eq (hi.trans (capacity_le_card U A))
  have g : General (restricted D A) S := by
    intro x hx y hy z hz xy yz xz
    exact (big (size ▸ (one_lt_card.mpr ⟨x,hx,y,hy,xy⟩))).elim
  exact ⟨D,o,le_antisymm lo (size.symm.trans_le (scoreOn_bound D A S sub g))⟩

/-- With no contacts and both parts traceable the spectra add. -/
theorem module_separate_interval (cut : ModuleCut U A B) (hz : z ∈ B)
    (none : ∀ a ∈ A, ¬ U a z) (path : HasPath U A) (other : HasPath U B) : Interval U := by
  intro D E o e t lo hi
  have into (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) (ab : U a b) : D a b :=
    (none a ha ((cut.hom a ha b hb z hz).mp ab)).elim
  have out := disjoint_right.mp cut.dis hz
  rw [module_score cut hz o into,no_contacts out none] at lo
  obtain ⟨S,g,size⟩ := score_max E
  have bound := capacity_sum e A B
  rw [cut.cover] at bound
  have top := cap_upper U E e univ S (subset_univ _) g
  have inside (X : Finset V) : scoreOn D X ≤ cap U X := by
    obtain ⟨F,f,piece,_⟩ := add_source cut.sym o o X
    obtain ⟨T,sub,gen,num⟩ := piece.realize
    exact num.symm.trans_le (cap_upper U F f X T sub gen)
  have l := inside A
  have r := inside B
  let i := min (cap U A) (t - scoreOn D B)
  obtain ⟨D',o',left⟩ := realize_part cut.sym cut.loopless o path
    (t := i) (by unfold i; omega) (min_le_left ..)
  obtain ⟨E',e',right⟩ := realize_part cut.sym cut.loopless o other
    (t := t-i) (by unfold i; omega) (by unfold i; omega)
  obtain ⟨F,f,num⟩ := module_glue cut hz o' e'
  rw [no_contacts out none,left,right] at num
  exact ⟨F,f,by unfold i at num; omega⟩

end GPInterval.Rank.Pair.Top

namespace GPInterval.Rank
open Finset Pair.Top

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {A B : Finset V} {z : V}

/-- In the nontraceable case, neither endpoint of the left path can
see B. Choose the first contact in the interior of the left path. -/
private theorem first_contact (cut : ModuleCut U A B) (hz : z ∈ B)
    (path : HasPath U A) (other : HasPath U B) (nt : ¬ HasPath U univ)
    (touch : ∃ a ∈ A, U a z) (big : 2 ≤ B.card) :
    ∃ r s L R w f h, ModuleOrder U A B r s L R w f h := by
  classical
  obtain ⟨r,left⟩ := path
  obtain ⟨s,right⟩ := other
  obtain ⟨a,ha,az⟩ := touch
  have pos := card_pos.mpr (show A.Nonempty from ⟨a,ha⟩)
  obtain ⟨L,hL,rL⟩ := left.onto 0 pos
  obtain ⟨R,hR,rR⟩ := left.onto (A.card-1) (by omega)
  obtain ⟨f,hf,sf⟩ := right.onto 0 (by omega)
  obtain ⟨h,hh,sh⟩ := right.onto (B.card-1) (by omega)
  obtain ⟨w,mem,best⟩ :=
    exists_min_image (A.filter fun x => U x z) r ⟨a,mem_filter.mpr ⟨ha,az⟩⟩
  obtain ⟨hw,wz⟩ := mem_filter.mp mem
  have missL (b : V) (hb : b ∈ B) (lb : U L b) : False :=
    nt (module_endpoint cut ⟨s,right⟩ left hL hb rL lb)
  have missR (b : V) (hb : b ∈ B) (rb : U R b) : False :=
    nt (module_endpoint cut ⟨s,right⟩ (Pair.turn_segment cut.sym left) hR hb
      (by omega) rb)
  have lw : r L ≠ r w := fun eq => missL z hz ((left.inj _ hL _ hw eq).symm ▸ wz)
  have wr : r w ≠ r R := fun eq => missR z hz ((left.inj _ hw _ hR eq) ▸ wz)
  have := left.lt w hw
  exact ⟨r,s,L,R,w,f,h,cut,left,right,nt,hL,hR,hw,hf,hh,rL,by omega,sf,by omega,big,
    fun b hb => (cut.hom w hw z hz b hb).mp wz,
    fun x hx b hb xb => best x (mem_filter.mpr ⟨hx,(cut.hom x hx b hb z hz).mp xb⟩),
    ⟨by omega,by omega⟩,missL,missR⟩

/-- The upper interval requires no path within the module. -/
theorem module_upper_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (bn : B.Nonempty) (t : ℕ)
    (lo : cap U B + 2 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have cut : ModuleCut U A B := ⟨sym,loopless,cover,dis,hom⟩
  obtain ⟨z,hz⟩ := bn
  by_cases touch : ∃ a ∈ A, U a z
  · exact module_high cut hz touch path t lo hi
  exact module_separate_upper cut hz (fun a ha az => touch ⟨a,ha,az⟩) path lo hi

/-- When both sides have Hamilton paths and there is a crossing edge,
every score from three through the maximum occurs. -/
theorem traceable_module_band (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (other : HasPath U B) (touch : ∃ a ∈ A, ∃ b ∈ B, U a b)
    (t : ℕ) (lo : 3 ≤ t) (hi : t ≤ cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have cut : ModuleCut U A B := ⟨sym,loopless,cover,dis,hom⟩
  obtain ⟨a,ha,z,hz,az⟩ := touch
  have hit : ∃ x ∈ A, U x z := ⟨a,ha,az⟩
  by_cases high : cap U B + 2 ≤ t
  · exact module_high cut hz hit path t high hi
  by_cases span : HasPath U univ
  · have size := hi.trans (Pair.capacity_le_card U univ)
    rw [card_univ] at size
    exact (traceable_spectrum U sym loopless span (by omega) t).mpr ⟨by omega,hi⟩
  by_cases eq : t = 3
  · obtain ⟨_,_,_,_,_,_,_,ord⟩ := first_contact cut hz path other span hit
      (by have := Pair.capacity_le_card U B; omega)
    rw [eq]
    exact module_three ord
  obtain ⟨D,o,size⟩ := module_middle cut hz hit path other span (t-2) (by omega) (by omega)
  exact ⟨D,o,by omega⟩

/-- An arbitrary module and its complement, both traceable, give the
interval property whether or not they are adjacent. -/
theorem traceable_module_interval (U : Arcs V) (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (A B : Finset V) (cover : A ∪ B = univ)
    (dis : Disjoint A B) (hom : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ B, U a b ↔ U a c)
    (path : HasPath U A) (other : HasPath U B) : Interval U := by
  by_cases touch : ∃ a ∈ A, ∃ b ∈ B, U a b
  · intro D E o e t lo hi
    obtain ⟨S,g,size⟩ := score_max E
    by_cases small : t ≤ 2
    · obtain ⟨T,_,card⟩ := exists_subset_card_eq (hi.trans_eq size.symm)
      have gen : General D T := by
        intro u hu v hv w hw uv vw uw
        exact ((card.trans_le small).not_gt
          (two_lt_card_iff.mpr ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩)).elim
      exact ⟨D,o,le_antisymm lo (card.symm.trans_le (score_bound D _ gen))⟩
    exact traceable_module_band U sym loopless A B cover dis hom path other touch t
      (by omega) ((hi.trans_eq size.symm).trans (cap_upper U E e univ S (subset_univ _) g))
  rcases B.eq_empty_or_nonempty with rfl | ⟨z,hz⟩
  · rw [union_empty] at cover
    exact traceable_interval U sym loopless (cover ▸ path)
  exact module_separate_interval ⟨sym,loopless,cover,dis,hom⟩ hz
    (fun a ha az => touch ⟨a,ha,z,hz,az⟩) path other

end GPInterval.Rank
