import HookDegrees
import HookChoice

/-!
# Regular forms of prescribed degrees

At a prime containing the chosen forms, keep a local sequence beginning
with all the variables in the prime. Append each chosen form whose
degree admits some polynomial outside the prime. The construction uses
only a finite pool for avoidance, even though the invariant is required
at every prime.
-/

namespace HookAudit.Forms
open MvPolynomial Finset Gaps Formula

variable {ι : Type} {w : ι → ℕ}

inductive System (w : ι → ℕ) : List ℕ → List (Poly ι) → Prop
  | nil : System w [] []
  | snoc {ds fs d f} (built : System w ds fs) (hom : f ∈ space w d)
      (reg : RegularMod (Ideal.ofList fs) f) : System w (ds ++ [d]) (fs ++ [f])

theorem System.free {ds fs} (h : System w ds fs) : Free fs := by
  induction h with
  | nil => exact .nil
  | snoc _ _ reg ih => exact .snoc ih reg

theorem System.len {ds fs} (h : System w ds fs) : fs.length = ds.length := by
  induction h with
  | nil => rfl
  | snoc _ _ _ ih => simp [ih]

variable [Fintype ι] {r k : ℕ} {fs : List (Poly ι)} {x : Poly ι}

open Classical in
noncomputable def pool (fs : List (Poly ι)) := univ.image X ∪ fs.toFinset

theorem mem_pool {y : Poly ι} : y ∈ pool fs ↔ (∃ i, X i = y) ∨ y ∈ fs := by
  classical
  simp [pool]

def Keeps (w : ι → ℕ) (r : ℕ) (fs : List (Poly ι)) :=
  ∀ (P : Ideal (Poly ι)) [P.IsPrime], (∀ z ∈ fs, z ∈ P) →
    ∃ zs : List (Poly ι), (∀ z ∈ zs, z ∈ pool fs) ∧
      (∀ z ∈ zs, z ∈ P) ∧ LocalFree P zs ∧
      r + (lost P).card ≤ zs.length + (absent w P r).card

theorem initial : Keeps w 0 [] := by
  classical
  intro P hp _
  refine ⟨(lost P).toList.map X,?_,?_,to_local P (var_free (lost P).nodup_toList),?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    exact mem_pool.mpr (Or.inl ⟨i,rfl⟩)
  · intro y hy
    obtain ⟨i,m,rfl⟩ := List.mem_map.mp hy
    exact (lost_iff P).mp (mem_toList.mp m)
  simp

theorem extend (h : Keeps w r fs) (hx : Avoids (pool fs) (space w (r+1)) x) :
    Keeps w (r+1) (fs ++ [x]) := by
  classical
  intro P hp sub
  obtain ⟨zs,hz,all,ok,b⟩ := h P (fun z m => sub z (List.mem_append_left _ m))
  have sub' (z) (m : z ∈ zs) : z ∈ pool (fs ++ [x]) := by
    exact mem_pool.mpr ((mem_pool.mp (hz z m)).imp_right (List.mem_append_left _))
  by_cases miss : missing w P (r+1)
  · refine ⟨zs,sub',all,ok,?_⟩
    rw [absent_next,ite_eq_left miss]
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
  rw [absent_next,ite_eq_right miss,List.length_append,List.length_singleton]
  omega

end HookAudit.Forms
