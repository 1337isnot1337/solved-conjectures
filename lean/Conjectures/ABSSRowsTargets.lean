import Conjectures.ABSSRowsWidth

namespace ABSS.Rows
open ABSS.Part Finset Function Equiv
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G} {e : V → V → ℝ}
    {B d Q p K : ℝ} {b : ℕ} {i z x y t : V} {X Z : Finset V} {g : V → V}

def req (G : Board V) (X Y : Finset V) (g : V → V) :=
  let A := around G.R Y
  A.image (nbr G.R) ∪ (A.image g).image (fun z => around G.R (fiber X g z))

theorem req_count (shape : Shape G B d Q) (X Y : Finset V) (g : V → V) :
    vol (req G X Y g) ≤ 2*vol Y*d := by
  let A := around G.R Y
  have cap : vol A ≤ vol Y*d := by
    refine (vol_cover (show A ⊆ Y.biUnion (nbr G.R) from Subset.refl _)).trans
      ((sum_le_sum (fun i _ => shape.degree i)).trans_eq ?_)
    rw [sum_const,nsmul_eq_mul]
    rfl
  have c : vol (A.image g) ≤ vol Y*d := (Nat.cast_le.mpr card_image_le).trans cap
  apply vol_union.trans
  exact (add_le_add ((Nat.cast_le.mpr card_image_le).trans cap)
    ((Nat.cast_le.mpr card_image_le).trans c)).trans_eq (by ring)

omit [Fintype V] in
theorem fiber_out (kept : ∀ x ∈ X, g x ∈ X) (out : z ∉ X) : fiber X g z = ∅ := by
  refine eq_empty_of_forall_notMem ?_
  intro x m
  obtain ⟨h,k⟩ := mem_fiber.mp m
  exact out (k ▸ kept x h)

theorem req_bound (shape : Shape G B d Q) (hb : 0 < b)
    (kept : ∀ x ∈ X, g x ∈ X) (hi : ∀ z ∈ X, vol (fiber X g z) ≤ 2*(b:ℝ))
    (Y : Finset V) (U : Finset V) (m : U ∈ req G X Y g) :
    vol U ≤ 2*(b:ℝ)*d := by
  have d0 := shape.d0
  rcases mem_union.mp m with a|a
  · obtain ⟨v,_,rfl⟩ := mem_image.mp a
    have h : (1:ℝ) ≤ b := by exact_mod_cast hb
    exact (shape.degree _).trans (le_mul_of_one_le_left d0 (by linarith))
  obtain ⟨z,_,rfl⟩ := mem_image.mp a
  refine (vol_cover (show around G.R (fiber X g z) ⊆ (fiber X g z).biUnion (nbr G.R)
    from Subset.refl _)).trans ((sum_le_sum (fun i _ => shape.degree i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ d0
  by_cases u : z ∈ X
  · exact hi z u
  rw [fiber_out kept u,card_empty,Nat.cast_zero]
  positivity

theorem req_near {Y U : Finset V} (sub : U ⊆ Y)
    (ok : ∀ W ∈ req G X Y g, (U ∩ W).card < 40) (x : V) :
    (U.filter (G.R x)).card < 40 := by
  rcases (U.filter (G.R x)).eq_empty_or_nonempty with n|⟨v,m⟩
  · simp [n]
  obtain ⟨a,b⟩ := mem_filter.mp m
  have hit : x ∈ around G.R Y := mem_around.mpr ⟨v,sub a,G.rs b⟩
  refine lt_of_le_of_lt (card_le_card ?_) (ok (nbr G.R x)
    (mem_union_left _ (mem_image_of_mem _ hit)))
  intro y u
  exact mem_inter.mpr ⟨(mem_filter.mp u).1,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp u).2⟩⟩

theorem req_old {Y U : Finset V} (sub : U ⊆ Y)
    (ok : ∀ W ∈ req G X Y g, (U ∩ W).card < 40) (z : V) :
    (U ∩ around G.R (fiber X g z)).card < 40 := by
  rcases (U ∩ around G.R (fiber X g z)).eq_empty_or_nonempty with n|⟨v,m⟩
  · simp [n]
  obtain ⟨a,b⟩ := mem_inter.mp m
  obtain ⟨x,hx,e⟩ := mem_around.mp b
  have hit : x ∈ around G.R Y := mem_around.mpr ⟨v,sub a,G.rs e⟩
  exact ok _ (mem_union_right _ (mem_image_of_mem _ (mem_image.mpr
    ⟨x,hit,(mem_fiber.mp hx).2⟩)))
end
end ABSS.Rows
