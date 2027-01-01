import HookEarly

/-!
# Regular forms for a list of degrees

The invariant of HookBuild counts absent degrees with multiplicity.
Truncate the gap set once, at an upper bound for the whole list.
-/

namespace HookAudit.Forms
open Gaps Finset MvPolynomial

def hits (G : Finset ℕ) (ds : List ℕ) := (ds.filter (fun j => j ∈ G)).length

theorem hits_append (G : Finset ℕ) (ds es : List ℕ) :
    hits G (ds ++ es) = hits G ds + hits G es := by
  simp [hits]

theorem hits_last (G : Finset ℕ) (ds : List ℕ) (d : ℕ) :
    hits G (ds ++ [d]) = hits G ds + if d ∈ G then 1 else 0 := by
  rw [hits_append]
  by_cases h : d ∈ G <;> simp [hits,h]

variable {ι : Type} [Fintype ι] {w : ι → ℕ} {k d : ℕ}
  {ds : List ℕ} {fs : List (Poly ι)} {x : Poly ι}

def Enough (w : ι → ℕ) (k : ℕ) (ds : List ℕ) :=
  ∀ G : Finset ℕ, Closed G → (∀ j ∈ G, j ≤ k) →
    hits G ds ≤ (univ.filter fun i => w i ∈ G).card

def KeepsList (w : ι → ℕ) (k : ℕ) (ds : List ℕ) (fs : List (Poly ι)) :=
  ∀ (P : Ideal (Poly ι)) [P.IsPrime], (∀ z ∈ fs, z ∈ P) →
    ∃ zs : List (Poly ι), (∀ z ∈ zs, z ∈ pool fs) ∧
      (∀ z ∈ zs, z ∈ P) ∧ LocalFree P zs ∧
      ds.length + (lost P).card ≤ zs.length + hits (absent w P k) ds

private theorem first_step : KeepsList w k [] [] := by
  intro P hp sub
  obtain ⟨zs,hz,all,ok,b⟩ := initial (w := w) P sub
  have z : absent w P 0 = ∅ := by
    ext a
    simp only [notMem_empty,iff_false]
    intro ha
    have h := ((mem_absent w P).mp ha).1
    have eq : a = 0 := by omega
    exact (absent_closed w P 0).zero (eq ▸ ha)
  rw [z] at b
  exact ⟨zs,hz,all,ok,by simpa [hits] using b⟩

private theorem next_step (low : d ≤ k) (h : KeepsList w k ds fs)
    (hx : Avoids (pool fs) (space w d) x) :
    KeepsList w k (ds ++ [d]) (fs ++ [x]) := by
  classical
  intro P hp sub
  obtain ⟨zs,hz,all,ok,b⟩ := h P (fun z m => sub z (List.mem_append_left _ m))
  have sub' (z) (m : z ∈ zs) : z ∈ pool (fs ++ [x]) := by
    exact mem_pool.mpr ((mem_pool.mp (hz z m)).imp_right (List.mem_append_left _))
  by_cases miss : missing w P d
  · refine ⟨zs,sub',all,ok,?_⟩
    rw [hits_last,ite_eq_left ((mem_absent w P).mpr ⟨low,miss⟩),
      List.length_append,List.length_singleton]
    omega
  refine ⟨zs ++ [x],?_,?_,.snoc ok (near_of_visible hx miss zs hz),?_⟩
  · intro z m
    rcases List.mem_append.mp m with a|a
    · exact sub' _ a
    exact mem_pool.mpr (Or.inr (List.mem_append_right _ a))
  · intro z m
    rcases List.mem_append.mp m with a|a
    · exact all _ a
    exact sub _ (List.mem_append_right _ a)
  rw [hits_last,List.length_append,List.length_append,List.length_singleton,
    List.length_singleton]
  omega

private theorem enough_step (low : d ≤ k) (c : Enough w k (ds ++ [d]))
    (used : System w ds fs) (h : KeepsList w k ds fs)
    (hx : Avoids (pool fs) (space w d) x) :
    RegularMod (Ideal.ofList fs) x := by
  classical
  by_contra no
  obtain ⟨P,a,m⟩ := obstruction no
  obtain ⟨hp,y,hy⟩ := ann_iff.mp a
  have sub (z) (hz : z ∈ fs) : z ∈ P := by
    exact (hy z).mpr (Ideal.mul_mem_right _ _ (Ideal.subset_span hz))
  obtain ⟨zs,_,all,ok,b⟩ := h P sub
  have lim := length_bound used.free a ok all
  have miss : missing w P d :=
    hx _ (fun _ hz => mem_pool.mpr (Or.inr hz)) P a m
  have bound := c _ (absent_closed w P k) (fun _ e => ((mem_absent w P).mp e).1)
  have incl : (univ.filter fun i => w i ∈ absent w P k) ⊆ lost P := by
    intro i mi
    have hi := ((mem_absent w P).mp (mem_filter.mp mi).2).2
    exact (lost_iff P).mpr (hi _ (isWeightedHomogeneous_X ℚ w i))
  rw [hits_last,ite_eq_left ((mem_absent w P).mpr ⟨low,miss⟩)] at bound
  have := bound.trans (card_le_card incl)
  rw [used.len] at lim
  omega

theorem build_list (low : ∀ d ∈ ds, d ≤ k) (c : Enough w k ds) :
    ∃ fs, System w ds fs := by
  suffices ∃ fs, System w ds fs ∧ KeepsList w k ds fs by
    obtain ⟨fs,h,_⟩ := this
    exact ⟨fs,h⟩
  induction ds using List.reverseRecOn with
  | nil => exact ⟨[],.nil,first_step⟩
  | append_singleton ds d ih =>
    have hd := low d (by simp)
    have small : Enough w k ds := by
      intro G sem bound
      have h := c G sem bound
      rw [hits_last] at h
      omega
    obtain ⟨fs,used,h⟩ := ih (fun j m => low _ (List.mem_append_left _ m)) small
    obtain ⟨x,hom,hx⟩ := choose (pool fs) (space w d)
    exact ⟨_,.snoc used hom (enough_step hd c used h hx),next_step hd h hx⟩

end HookAudit.Forms
