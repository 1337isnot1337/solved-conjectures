import Conjectures.MubayiAttachUpper
import Conjectures.MubayiAttachLower
import Conjectures.MubayiAttachRange
import Conjectures.MubayiConeUpper

/-! Exact reduction from a finite cone to the one-tree attachment. -/
namespace LiuMubayiNonjump.Canopy

private theorem base_lower {n : ℕ} {T : Tree} {v : ℝ} (hn : n=8 ∨ n=16)
    (best : ∀ z x t p, 0 ≤ z → 0 ≤ x → z+x ≤ 1 → Feasible T t p →
      attached n z x t p ≤ v) :
    attachLo n ≤ 27*v := by
  rcases hn with rfl|rfl
  · have h := best (1/3) (2/15) _ _ (by norm_num) (by norm_num) (by norm_num) (basic_test T)
    norm_num [attachLo, attached] at h ⊢
    linarith
  have h := best (1/3) (2/27) _ _ (by norm_num) (by norm_num) (by norm_num) (basic_test T)
  norm_num [attachLo, attached] at h ⊢
  linarith

theorem eight_max {n : ℕ} (hn : n=8 ∨ n=16) (T : Tree) (R : Rooted) (h : Realizes T R) :
    ∃ z x t p, 0 ≤ z ∧ 1/10000 ≤ x ∧ z+x ≤ 1 ∧ 3*x/4 ≤ z ∧ Feasible T t p ∧
      attachLo n ≤ 27*attached n z x t p ∧ 27*attached n z x t p ≤ attachHi n ∧
      (∀ z' x' t' p', 0 ≤ z' → 0 ≤ x' → z'+x' ≤ 1 → Feasible T t' p' →
        attached n z' x' t' p' ≤ attached n z x t p) ∧
      (∃ a ∈ Simp (cone (eight n R)).V, Pol (cone (eight n R)).edges a = attached n z x t p) ∧
      (∀ a ∈ Simp (cone (eight n R)).V, Pol (cone (eight n R)).edges a ≤ attached n z x t p) := by
  have hn' : 0 < n := by omega
  obtain ⟨z,y,w,q,top⟩ := cone_max (eight n R)
  obtain ⟨t,p,hs,hp,lt⟩ := eight_upper hn' h q
  have hz := q.apex
  have hx := q.masses none
  have best : ∀ z' x' t' p', 0 ≤ z' → 0 ≤ x' → z'+x' ≤ 1 → Feasible T t' p' →
      attached n z' x' t' p' ≤ Objective (eight n R) z y w := by
    intro z' x' t' p' hz' hx' hs' f
    obtain ⟨y',w',q',le⟩ := eight_lower hn' h hz' hx' hs' f
    exact le.trans (top _ _ _ q')
  have eq := lt.antisymm (best _ _ _ _ hz hx hs hp)
  have lo := base_lower hn best
  rw [eq] at lo best
  obtain ⟨mass,rate,hi⟩ := attach_range hn hz hx hs hp lo
  refine ⟨z,y none,t,p,hz,mass,hs,rate,hp,lo,hi,best,
    (cone_exact (eight n R) _).mpr ⟨z,y,w,q,eq⟩,?_⟩
  intro a ha
  obtain ⟨z',y',w',q',e⟩ := (cone_exact (eight n R) _).mp ⟨a,ha,rfl⟩
  exact e.symm.trans_le ((top _ _ _ q').trans_eq eq)

end LiuMubayiNonjump.Canopy
