import Conjectures.CliqueFreePackingCrossSplit

/-!
# Passing local estimates through vertex splitting

Each original directed edge is used at most once. A set of
vertices may project with multiplicity, so we use an inequality
for vertex mass. The radius and participation bounds also pass
to the image.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

variable {I V B : Type} {H F : SimpleGraph I} {G : SimpleGraph V}
    {part : I → B} {f : V → I} {q : I → ℝ} {S D : Finset V} {U : Finset I}
    {Λ h η M : ℝ} {r : ℕ}

structure EdgeMap (G : SimpleGraph V) (F : SimpleGraph I) (f : V → I) : Prop where
  map : ∀ i j, G.Adj i j → F.Adj (f i) (f j)
  inj : ∀ i j k l, G.Adj i j → G.Adj k l → f i = f k → f j = f l → i = k ∧ j = l

theorem EdgeMap.matching (p : EdgeMap G H f) (mat : PartMatching H part) :
    PartMatching G (part ∘ f) :=
  fun i j k hj hk e =>
    (p.inj i j i k hj hk rfl (mat _ _ _ (p.map i j hj) (p.map i k hk) e)).2

theorem EdgeMap.comp {W : Type} {K : SimpleGraph W} {g : W → V}
    (p : EdgeMap G H f) (b : EdgeMap K G g) : EdgeMap K H (f ∘ g) where
  map i j e := p.map _ _ (b.map i j e)
  inj i j k l e d h₁ h₂ := by
    obtain ⟨a,c⟩ := p.inj _ _ _ _ (b.map i j e) (b.map k l d) h₁ h₂
    exact b.inj i j k l e d a c

namespace Sparse

def ordered (G : SimpleGraph V) (S D : Finset V) :=
  (S ×ˢ D).filter fun e => G.Adj e.1 e.2

theorem mem_ordered {e : V × V} :
    e ∈ ordered G S D ↔ (e.1 ∈ S ∧ e.2 ∈ D) ∧ G.Adj e.1 e.2 := by
  simp only [ordered,mem_filter,mem_product]

theorem cross_eq (G : SimpleGraph V) (w : V → ℝ) (S D : Finset V) :
    cross G w S D = ∑ e ∈ ordered G S D, w e.1*w e.2 := by
  rw [ordered,sum_filter,sum_product]
  rfl

variable [DecidableEq I]

theorem cross_image (p : EdgeMap G F f)
    (hq : ∀ i ∈ S.image f ∪ D.image f, 0 < q i) :
    cross G (q ∘ f) S D ≤ cross F q (S.image f) (D.image f) := by
  let g : V × V → I × I := fun e => (f e.1,f e.2)
  have sub : (ordered G S D).image g ⊆ ordered F (S.image f) (D.image f) := by
    intro e he
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨⟨a,b⟩,c⟩ := mem_ordered.mp hv
    exact mem_ordered.mpr ⟨⟨mem_image_of_mem _ a,mem_image_of_mem _ b⟩,p.map _ _ c⟩
  have inj : Set.InjOn g ↑(ordered G S D) := by
    intro e he v hv eq
    obtain ⟨a,b⟩ := p.inj _ _ _ _ (mem_ordered.mp he).2 (mem_ordered.mp hv).2
      (congrArg Prod.fst eq) (congrArg Prod.snd eq)
    exact Prod.ext a b
  rw [cross_eq,cross_eq]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub ?_)
  · rw [sum_image inj]
    exact le_rfl
  intro e he _
  obtain ⟨⟨a,b⟩,_⟩ := mem_ordered.mp he
  exact mul_nonneg (hq _ (mem_union_left _ a)).le (hq _ (mem_union_right _ b)).le

end Sparse

variable [Fintype I] [Fintype V] [instI : DecidableEq I] [DecidableEq V]

structure Scope (H : SimpleGraph I) (part : I → B) (Λ : ℝ) (U : Finset I) : Prop where
  near : ∃ c : I, ∀ i ∈ U, c ∈ reach (closedNeighbors H) (radius Λ) i
  count : ∀ b, ((U.filter fun i => part i = b).card : ℝ) ≤ supportCap Λ

theorem Scope.subset (p : Scope H part Λ U) {T : Finset I} (sub : T ⊆ U) :
    Scope H part Λ T where
  near := by
    obtain ⟨c,hc⟩ := p.near
    exact ⟨c,fun i hi => hc i (sub hi)⟩
  count b := (Nat.cast_le.mpr (card_le_card (filter_subset_filter _ sub))).trans (p.count b)

theorem map_reach (map : ∀ i j, G.Adj i j → H.Adj (f i) (f j))
    {i j : V} {n : ℕ} (h : j ∈ reach (closedNeighbors G) n i) :
    f j ∈ reach (closedNeighbors H) n (f i) := by
  induction n generalizing i with
  | zero =>
    simp only [reach,mem_singleton] at h ⊢
    exact congrArg _ h
  | succ n ih =>
    obtain ⟨v,hv,e⟩ := reach_next.mp h
    refine reach_next.mpr ⟨f v,closed_adjacent.mpr ?_,ih e⟩
    exact (closed_adjacent.mp hv).imp (congrArg f) (map i v)

theorem Scope.image (p : Scope G (part ∘ f) Λ S)
    (map : ∀ i j, G.Adj i j → H.Adj (f i) (f j)) : Scope H part Λ (S.image f) where
  near := by
    obtain ⟨c,hc⟩ := p.near
    refine ⟨f c,fun i hi => ?_⟩
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact map_reach map (hc v hv)
  count b := by
    refine le_trans (Nat.cast_le.mpr ?_) (p.count b)
    refine (card_le_card ?_).trans (card_image_le (f:=f))
    intro i hi
    obtain ⟨hi,hb⟩ := mem_filter.mp hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨hv,hb⟩)

namespace Sparse

/-- Local cross estimate after deleting edges and splitting vertices.
The dual inequality is needed only on sets with bounded total weight. -/
theorem cross_transfer (p : EdgeMap G F f) (sub : F ≤ H) (free : NoClique H (r+2))
    (hq : ∀ i ∈ S ∪ D, 0 < q (f i)) (scope : Scope G (part ∘ f) Λ (S ∪ D))
    (hh : 32 ≤ h) (hh' : h ≤ 20*(log (8*Λ))^2) (he : 0 ≤ η) (he' : η ≤ 2)
    (hs : ∑ i ∈ S, q (f i) ≤ exp h) (hd : ∑ i ∈ D, q (f i) ≤ exp h)
    {P : Price I} (cap : ∀ i ∈ S, P.capped q η (f i)) (cap' : ∀ i ∈ D, P.capped q 2 (f i))
    (up : ∀ i ∈ S ∪ D, ∀ j ∈ S ∪ D, P.between H F q (f i) (f j))
    (lim : exp (factor r*h) ≤ M)
    (test : ∀ U ⊆ (S ∪ D).image f, Scope H part Λ U → (∑ i ∈ U, q i) ≤ supportCap Λ →
      P.tested U M) :
    cross G (q ∘ f) S D ≤ 2*factor r*η*h*(∑ i ∈ S, q (f i)) + exp (-3*h) := by
  cases Subsingleton.elim (Classical.typeDecidableEq I) instI
  have pos : ∀ i ∈ S.image f ∪ D.image f, 0 < q i := by
    rw [← image_union]
    intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact hq v hv
  have hs' : ∑ i ∈ S.image f, q i ≤ ∑ i ∈ S, q (f i) :=
    sum_image_le_of_nonneg fun i hi => (pos i (mem_union_left _ hi)).le
  have hd' : ∑ i ∈ D.image f, q i ≤ ∑ i ∈ D, q (f i) :=
    sum_image_le_of_nonneg fun i hi => (pos i (mem_union_right _ hi)).le
  have small : ∑ i ∈ S.image f ∪ D.image f, q i ≤ supportCap Λ := by
    have nn := sum_nonneg (s:=S.image f ∩ D.image f)
      (fun i hi => (pos i (mem_union_left _ (mem_inter.mp hi).1)).le)
    refine le_trans ?_ (support_bound hh hh' (hs'.trans hs) (hd'.trans hd))
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right nn
  have loc : Scope H part Λ (S.image f ∪ D.image f) := by
    rw [← image_union]
    exact scope.image (fun i j e => sub (p.map i j e))
  have good := test _ (by rw [image_union]; exact Subset.refl _) loc small
  have coeff := factor_pos r
  have hp : 0 < h := by linarith
  refine (cross_image p pos).trans (le_trans ?_
    (add_le_add_left (mul_le_mul_of_nonneg_left hs' (show 0 ≤ 2*factor r*η*h by positivity)) _))
  refine cross_estimate (fun T _ => free T) pos hh he he' (hs'.trans hs) (hd'.trans hd)
    ?_ ?_ ?_ lim good
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact cap v hv
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact cap' v hv
  rw [← image_union]
  intro i hi j hj
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
  exact up v hv u hu

end Sparse

end
end CliqueFreePacking.Drift
