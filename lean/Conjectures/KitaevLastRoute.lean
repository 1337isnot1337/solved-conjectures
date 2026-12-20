import Conjectures.KitaevLastMove

/-! A visit with prescribed neighbor moves followed by the moves of
the last-predecessor group, keeping witnesses for all cuts. -/

namespace KitaevTours.Last
open Finset Surplus SemiTransitive Costs OpenList
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {D : SemiTransitive G} {X : Finset V} {i : V} {h g : V → ℕ} {w v : List V}

def Seen (D : SemiTransitive G) (X : Finset V) (h : V → ℕ) (w : List V) (i : V) :=
  ∃ t, Hit h w (D.costs.point i t) ∧ Hit h w (level (high D i) t) ∧
    (∀ k ≤ capacity V+3, Hit h w (level (during D X i k) t)) ∧
    (∀ k ≤ capacity V+1, Hit h w (level (post D X i k) t))

theorem Seen.lift (s : Seen D X h w i) (f : ∀ p, Hit h w p → Hit g v p) : Seen D X g v i := by
  obtain ⟨t,a,b,c,d⟩ := s
  exact ⟨t,f _ a,f _ b,fun k hk => f _ (c k hk),fun k hk => f _ (d k hk)⟩

theorem visit (D : SemiTransitive G) (X : Finset V) (i : V) (t : ℕ) :
    ∃ w, Route D (D.costs.point i t) (level (post D X i (capacity V+1)) t) w ∧
      Seen D X (D.costs.point i t) w i := by
  have low (x) : D.costs.point i t x ≤ level (during D X i 0) t x :=
    Nat.add_le_add_right (mid_low D i _ x) _
  obtain ⟨p,hp⟩ := interpolate (of_legal (D.costs.legal_point i t))
    ((during_legal D X i 0).level t) low
  obtain ⟨q,hq,inside⟩ := through (D:=D) (fun k => level (during D X i k) t)
    (fun k => (during_legal D X i k).level t)
    (fun k x => Nat.add_le_add_right (during_mono D X i k x) _) (capacity V+3)
  have upper (x) : level (during D X i (capacity V+3)) t x ≤ level (high D i) t x :=
    Nat.add_le_add_right (mid_high (M:=marked D X i _) (fun _ h => h.1) D x) _
  obtain ⟨r,hr⟩ := interpolate ((during_legal D X i _).level t) ((high_legal D i).level t) upper
  obtain ⟨s,hs,afterwards⟩ := through (D:=D) (fun k => level (post D X i k) t)
    (fun k => (post_legal D X i k).level t)
    (fun k x => Nat.add_le_add_right (post_mono D X i k x) _) (capacity V+1)
  rw [post_zero] at hs afterwards
  have before := (hp.join hq).join hr
  refine ⟨_,before.join hs,t,⟨[],_,(List.nil_append _).symm,after_nil _⟩,
    (Hit.end_of before.1).left s,?_,?_⟩
  · exact fun k hk => (((inside k hk).right hp.1).left r).left s
  exact fun k hk => (afterwards k hk).right before.1

end
end KitaevTours.Last
