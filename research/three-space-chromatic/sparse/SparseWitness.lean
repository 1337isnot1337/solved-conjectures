import SparseSelection
import SparseNeighbourhood
import SparseThinning

/-!
# Selecting one induced witness for a family of palettes

Normalize the charge by 2t. A hole then costs one and an
unordered monochromatic edge costs 1/t. The comparison bounds
on each palette are hypotheses about the finite input.
-/

namespace SparseColour
open Finset
open scoped Classical
noncomputable section

variable {V R : Type*} [Fintype V] [DecidableEq V]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  (G : SimpleGraph V) (I : Finset ℕ) (t : ℕ)

def price (R : Type*) [Field R] (G : SimpleGraph V) (k t : ℕ) (A : Finset V) : R :=
  (cost G k t A : R) / (2*t)

def total (R : Type*) [Field R] (G : SimpleGraph V) (I : Finset ℕ) (t : ℕ)
    (A : Finset V) : R := ∑ k ∈ I, price R G k t A

theorem total_small {r : ℕ} (rp : 0 < r) (ht : 0 < t)
    (kt : 8*I.card*r ≤ t) (pos : ∀ k ∈ I, 0 < k)
    {A : Finset V} (sq : NoSquare G A) (few : A.card ≤ r*r) :
    total R G I t A ≤ (A.card : R) / 8 := by
  have p : (0 : R) < 2*t := by positivity
  have per (k : ℕ) (hk : k ∈ I) :
      price R G k t A ≤ 2*r*A.card / (2*t : R) := by
    apply div_le_div_of_nonneg_right _ p.le
    exact_mod_cast (cost_le_arcs G (pos k hk) t A).trans (small_arcs G sq rp few)
  apply (sum_le_sum per).trans
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
  apply (div_le_iff₀ p).mpr
  have c : (8 : R)*I.card*r ≤ t := by exact_mod_cast kt
  have s : (0 : R) ≤ A.card := Nat.cast_nonneg _
  linarith [mul_le_mul_of_nonneg_right c s]

theorem total_split {A B : Finset V} (ht : 0 < t) (dis : Disjoint A B) :
    total R G I t (A ∪ B) ≤ total R G I t A + total R G I t B +
      (I.card : R) * (boundary G A B).card ∧
    (t : R) * total R G I t (A ∪ B) ≤
      (t : R) * (total R G I t A + total R G I t B) + (I.card : R) * (arcs G A B).card := by
  have p : (0 : R) < t := Nat.cast_pos.mpr ht
  have p2 : (0 : R) < 2*t := by positivity
  have vert (k : ℕ) (_ : k ∈ I) :
      price R G k t (A ∪ B) ≤ price R G k t A + price R G k t B +
        (boundary G A B).card := by
    have u : (cost G k t (A ∪ B) : R) ≤ cost G k t A + (cost G k t B : R) +
        2*t*(boundary G A B).card := by exact_mod_cast via_boundary G dis k t
    unfold price
    rw [← add_div,div_le_iff₀ p2,add_mul,div_mul_cancel₀ _ p2.ne']
    linarith
  have edge (k : ℕ) (_ : k ∈ I) :
      (t : R)*price R G k t (A ∪ B) ≤
        (t : R)*(price R G k t A + price R G k t B) + (arcs G A B).card := by
    have u : (cost G k t (A ∪ B) : R) ≤ cost G k t A + (cost G k t B : R) +
        2*(arcs G A B).card := by exact_mod_cast via_edges G dis k t
    unfold price
    field_simp
    linarith
  have v := sum_le_sum vert
  have e := sum_le_sum edge
  simp only [total,sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum] at v e ⊢
  exact ⟨v,e⟩

private theorem each_price {A : Finset V} {D : ℕ → R} {a : R}
    (bound : ∀ k ∈ I, price R G k t A ≤ D k * A.card)
    (lo : ((∑ k ∈ I, D k) - 3*a) * A.card ≤ total R G I t A) (k : ℕ) (hk : k ∈ I) :
    (D k - 3*a) * A.card ≤ price R G k t A := by
  have rest := sum_le_sum (s := I.erase k) (fun j hj => bound j (mem_erase.mp hj).2)
  rw [← sum_mul] at rest
  rw [← add_sum_erase I D hk, sub_mul, add_mul] at lo
  unfold total at lo
  rw [← add_sum_erase I _ hk] at lo
  linarith

/-- One witness for all palettes, with two cut bounds. The first is in
vertices and the second is in undirected crossing edges. -/
theorem witness {r : ℕ} (rp : 0 < r) (ht : 0 < t)
    (kt : 8*I.card*r ≤ t) (pos : ∀ k ∈ I, 0 < k)
    (U : Finset V) (ne : U.Nonempty) (sq : NoSquare G U)
    (D : ℕ → R) (a : R) (ha : 0 < a) (small : a ≤ 1/16)
    (gap : 1/2 ≤ ∑ k ∈ I, D k)
    (bound : ∀ X ⊆ U, ∀ k ∈ I, price R G k t X ≤ D k * X.card)
    (good : ((∑ k ∈ I, D k)-a)*U.card ≤ total R G I t U) :
    ∃ H ⊆ U, r*r ≤ H.card ∧
      (∀ k ∈ I, (D k - 3*a)*H.card ≤ price R G k t H) ∧
      ∀ S ⊆ H, 2*S.card ≤ H.card →
        gain a U.card (r*r) S.card ≤ (I.card : R)*(boundary G S (H \ S)).card ∧
        (t : R)*gain a U.card (r*r) S.card ≤ (I.card : R)*(arcs G S (H \ S)).card := by
  obtain ⟨H,hu,large,lo,cut⟩ := select (total R G I t) U (r*r) _ a
    (Nat.mul_pos rp rp) ha small gap ne good (fun X sub f =>
      total_small G I t rp ht kt pos (restrict_square G sq sub) f.le)
  refine ⟨H,hu,large,each_price G I t (bound H hu) lo,?_⟩
  intro S sh half
  have v := cut S sh half
  obtain ⟨u,e⟩ := total_split (R := R) G I t ht (disjoint_sdiff : Disjoint S (H \ S))
  rw [union_sdiff_of_subset sh] at u e
  have p : (0 : R) ≤ t := Nat.cast_nonneg _
  exact ⟨by linarith only [v,u], by linarith only [mul_le_mul_of_nonneg_left v p,e]⟩

omit [Fintype V] in
theorem singleton_cut (H : Finset V) (x : V) :
    (arcs G {x} (H \ {x})).card = (neighbours G H x).card ∧
      boundary G {x} (H \ {x}) = neighbours G H x := by
  have e : neighbours G (H \ {x}) x = neighbours G H x := by
    ext y
    by_cases h : y = x
    · subst y
      simp [neighbours]
    simp [neighbours,h]
  rw [arcs_sum,sum_singleton,e]
  exact ⟨rfl, by simpa [neighbours,boundary] using e⟩

omit [Fintype V] in
/-- If the large-cut bound exceeds the minimum degree, only single
vertices can have boundary as small as that degree on the smaller side. -/
theorem minimum_cut {r n : ℕ} (big : (4*I.card+2)*(4*I.card+2) < r)
    (ht : 0 < t) (kt : 8*I.card*r ≤ t) {H : Finset V} (size : r*r ≤ H.card)
    (sq : NoSquare G H) {a : R} (ha : 0 < a)
    (cuts : ∀ S ⊆ H, 2*S.card ≤ H.card →
        gain a n (r*r) S.card ≤ (I.card : R)*(boundary G S (H \ S)).card ∧
        (t : R)*gain a n (r*r) S.card ≤ (I.card : R)*(arcs G S (H \ S)).card) :
    ∃ v ∈ H, let d := (neighbours G H v).card
             (∀ x ∈ H, d ≤ (neighbours G H x).card) ∧ t ≤ 4*I.card*d ∧
             ((I.card : R)*d < a*(↑(r*r) : R) →
               ∀ S ⊆ H, 2*S.card ≤ H.card → 2 ≤ S.card →
                 d < (boundary G S (H \ S)).card) := by
  have hr : 2 ≤ r := by nlinarith
  have hL : 2 ≤ r*r := by nlinarith
  obtain ⟨v,vH,deg⟩ := exists_min_image H (neighbours G H · |>.card)
    (card_pos.mp (by omega))
  let d := (neighbours G H v).card
  have lower : t ≤ 4*I.card*d := by
    have k := (cuts {v} (singleton_subset_iff.mpr vH) (by rw [card_singleton]; omega)).2
    rw [card_singleton,gain,ite_eq_left (by omega),(singleton_cut G H v).1,Nat.cast_one] at k
    have e : (t : R) ≤ 4*I.card*d := by unfold d; linarith
    exact_mod_cast e
  refine ⟨v,vH,deg,lower,?_⟩
  intro threshold S sh half two
  have pos : 0 < I.card := by
    by_contra! h
    have z : I.card = 0 := by omega
    simp [z] at lower
    omega
  have rd : r ≤ d := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith
  by_contra! b
  have up := (cuts S sh half).1
  by_cases few : S.card < r*r
  · rw [gain,ite_eq_left few] at up
    have c : S.card ≤ 4*I.card*(boundary G S (H \ S)).card := by
      have w : (S.card : R) ≤ 4*I.card*(boundary G S (H \ S)).card := by linarith
      exact_mod_cast w
    exact b.not_gt (separated G sq sh deg (big.trans_le rd) two c)
  rw [gain,ite_eq_right few] at up
  have bp : ((boundary G S (H \ S)).card : R) ≤ d := Nat.cast_le.mpr b
  have p := mul_le_mul_of_nonneg_left bp (Nat.cast_nonneg I.card)
  have z := mul_nonneg (rate_pos ha n).le (Nat.cast_nonneg (α := R) S.card)
  unfold d at p
  linarith only [threshold,up,p,z]

/-- Delete vertices D and edges E. Each deleted edge needs only one
orientation in E. The strict budget leaves a monochromatic edge. -/
theorem survives {A : Finset V} {k : ℕ} (ht : 0 < t) {c : R}
    (lo : c*A.card ≤ price R G k t A)
    (D : Finset V) (E : Finset (V × V)) (budget : (D.card : R) + E.card / (t : R) < c*A.card)
    (f : V → Fin k) :
    ∃ x ∈ A \ D, ∃ y ∈ A \ D, G.Adj x y ∧ f x = f y ∧ (x,y) ∉ E ∧ (y,x) ∉ E := by
  by_contra no
  let u (x : V) := if x ∈ D then none else some (f x)
  have h : holes u A ⊆ D := by
    intro x hx
    have := (mem_filter.mp hx).2
    by_contra n
    simp [u,n] at this
  have e : conflicts G u A ⊆ E ∪ E.image Prod.swap := by
    rintro ⟨x,y⟩ m
    obtain ⟨a,b,eq⟩ := mem_filter.mp m
    obtain ⟨xA,yA,adj⟩ := (mem_arcs G).mp a
    have xd : x ∉ D := fun l => b (ite_eq_left l)
    have yd : y ∉ D := fun l => b (eq.trans (ite_eq_left l))
    by_cases l : (x,y) ∈ E
    · exact mem_union_left _ l
    have back : (y,x) ∈ E := by
      by_contra bad
      exact no ⟨x,mem_sdiff.mpr ⟨xA,xd⟩,y,mem_sdiff.mpr ⟨yA,yd⟩,
        adj,by simpa [u,xd,yd] using eq,l,bad⟩
    exact mem_union_right _ (mem_image.mpr ⟨(y,x),back,rfl⟩)
  have up : cost G k t A ≤ 2*t*D.card + 2*E.card := by
    apply (cost_le G t A u).trans
    apply Nat.add_le_add (Nat.mul_le_mul_left _ (card_le_card h))
    rw [two_mul]
    exact (card_le_card e).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have p : (0 : R) < t := Nat.cast_pos.mpr ht
  have u' : (cost G k t A : R) ≤ 2*t*D.card + 2*E.card := by exact_mod_cast up
  apply (budget.trans_le lo).not_ge
  unfold price
  field_simp
  linarith

end
end SparseColour
