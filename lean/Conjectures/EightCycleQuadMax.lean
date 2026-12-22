import Conjectures.EightCycleQuadEdges
import Conjectures.EightCycleQuadBound

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n : ℕ}

omit [Fintype A] [Fintype B] in
private theorem union_le {α β : Type} [DecidableEq β]
    (U : Finset α) (f : α → Finset β) (hk : U.card ≤ k) (hn : ∀ x, (f x).card ≤ n) :
    (U.biUnion f).card ≤ k*n := by
  refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => n) (fun x _ => hn x)).trans ?_)
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ hk

theorem Closed.small (g : Closed S)
    (L : ∀ a, (links S a).card ≤ k) (P : ∀ b, (links (flip S) b).card ≤ k) :
    (arcs S).card ≤ k^4 := by
  by_cases e : (arcs S).Nonempty
  · obtain ⟨⟨a,d⟩,m⟩ := e
    have ad : S a d := arc_iff.mp m
    let col (b : B) := (links (flip S) b).image fun x => (x,b)
    let next (x : A) := (links S x).biUnion col
    let visit (b : B) := (links (flip S) b).biUnion next
    have sub : arcs S ⊆ (links S a).biUnion visit := by
      rintro ⟨x,c⟩ h
      have xc : S x c := arc_iff.mp h
      obtain ⟨b,y,ab,yb,yc⟩ : ∃ b y, S a b ∧ S y b ∧ S y c := by
        by_cases ac : S a c
        · exact ⟨c,x,ac,xc,xc⟩
        exact g.step ad xc ac
      exact mem_biUnion.mpr ⟨b,link_iff.mpr ab,mem_biUnion.mpr ⟨y,link_iff.mpr yb,
        mem_biUnion.mpr ⟨c,link_iff.mpr yc,mem_image.mpr ⟨x,link_iff.mpr xc,rfl⟩⟩⟩⟩
    have cl (b : B) : (col b).card ≤ k := card_image_le.trans (P b)
    have nx (x : A) : (next x).card ≤ k*k := union_le _ col (L x) cl
    have vi (b : B) : (visit b).card ≤ k*(k*k) := union_le _ next (P b) nx
    exact (card_le_card sub).trans ((union_le _ visit (L a) vi).trans_eq (by ring))
  rw [not_nonempty_iff_eq_empty.mp e,card_empty]
  exact Nat.zero_le _

theorem Closed.constant (g : Closed S) (u : GraphBounds R h)
    (sub : ∀ ⦃x b⦄, S x b → R x b) : (arcs S).card ≤ h^4 :=
  g.small (g.degree u sub) (g.dual.degree (dual_bounds u) (fun _ _ m => sub m))

variable {T : A → B → Prop}

theorem high_bound (g : Closed S) (u : GraphBounds R h)
    (rt : ∀ ⦃x b⦄, T x b → R x b) (ts : ∀ ⦃x b⦄, S x b → T x b)
    (bd : Bound T h k) (pk : 0 < k) (large : k ≤ (links S a).card) :
    (arcs S).card ≤ 16*h+16*k^2 := by
  obtain ⟨b,hb⟩ := card_pos.mp (pk.trans_le large)
  have v := g.total u (fun _ _ p => rt (ts p)) (link_iff.mp hb)
  exact v.trans ((Nat.mul_le_mul_left 4 (bd S ts g a large)).trans_eq (by ring))

theorem large_bound (u : GraphBounds R h)
    (rt : ∀ ⦃x b⦄, T x b → R x b) (L : Bound T h k) (P : Bound (flip T) h k)
    (pk : 0 < k) (S : A → B → Prop) (ts : ∀ ⦃x b⦄, S x b → T x b) (g : Closed S) :
    (arcs S).card ≤ 16*h+16*k^2+k^4 := by
  by_cases left : ∀ a, (links S a).card ≤ k
  · by_cases right : ∀ b, (links (flip S) b).card ≤ k
    · exact (g.small left right).trans (Nat.le_add_left _ _)
    obtain ⟨b,hb⟩ := not_forall.mp right
    rw [← arcs_dual]
    exact (high_bound g.dual (dual_bounds u) (fun _ _ m => rt m) (fun _ _ m => ts m)
      P pk (a:=b) (le_of_not_ge hb)).trans (Nat.le_add_right _ _)
  obtain ⟨a,ha⟩ := not_forall.mp left
  exact (high_bound g u rt ts L pk (a:=a) (le_of_not_ge ha)).trans (Nat.le_add_right _ _)

end
end EightCycle.Quad
