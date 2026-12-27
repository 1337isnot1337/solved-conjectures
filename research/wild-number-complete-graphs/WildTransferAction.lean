import WildTransferBits

/-! # Relabelling the six vertices and fifteen edges of an old core -/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

/-- Only the six one-bit labels need to be checked on the table. -/
private theorem vertex_action {σ : List ℕ} (h : σ ∈ orders) :
    relabel σ 1 = 1 ∧ vertices.toFinset.image (relabel σ) = vertices.toFinset := by
  have table : (orders.all fun s => relabel s 1 == 1 &&
      vertices.all fun i => (vertices.map (relabel s)).contains i) = true := by
    decide +kernel
  have check := List.all_eq_true.mp table σ h
  rw [Bool.and_eq_true] at check
  obtain ⟨one,hit⟩ := check
  refine ⟨beq_iff_eq.mp one,(eq_of_subset_of_card_le ?_ card_image_le).symm⟩
  intro i hi
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp (List.contains_iff_mem.mp
    (List.all_eq_true.mp hit i (List.mem_toFinset.mp hi)))
  exact mem_image.mpr ⟨j,List.mem_toFinset.mpr hj,eq⟩

/-- The relabelling fold distributes over union of bit masks. -/
private theorem relabel_union (σ : List ℕ) (a b : ℕ) :
    relabel σ (a ||| b) = relabel σ a ||| relabel σ b := by
  let step (e m : ℕ) (p : ℕ × ℕ) := if e &&& p.1 == 0 then m else m ||| p.2
  have merge (x y i j : ℕ) :
      step (a ||| b) (x ||| y) (i,j) = step a x (i,j) ||| step b y (i,j) := by
    simp only [step,beq_iff_eq,Nat.and_or_distrib_right,Nat.or_eq_zero_iff]
    apply Nat.eq_of_testBit_eq
    intro k
    by_cases left : a &&& i = 0 <;> by_cases right : b &&& i = 0 <;>
      simp [left,right,Nat.testBit_or] <;>
      cases x.testBit k <;> cases y.testBit k <;> cases j.testBit k <;> decide
  have fold (ps : List (ℕ × ℕ)) (x y : ℕ) :
      ps.foldl (step (a ||| b)) (x ||| y) =
      ps.foldl (step a) x ||| ps.foldl (step b) y := by
    induction ps generalizing x y with
    | nil => rfl
    | cons p ps ih =>
      obtain ⟨i,j⟩ := p
      simp only [List.foldl_cons,merge,ih]
  exact fold (vertices.zip (1 :: σ)) 0 0

/-- Each tabulated order fixes the distinguished vertex, permutes the old
vertices and acts on each edge by relabelling its two endpoints. -/
theorem order_action {σ : List ℕ} (h : σ ∈ orders) :
    relabel σ 1 = 1 ∧ vertices.toFinset.image (relabel σ) = vertices.toFinset ∧
    ∀ e ∈ edges, (bits e).image (relabel σ) = bits (relabel σ e) := by
  obtain ⟨one,onto⟩ := vertex_action h
  have vertex {i : ℕ} (hi : i ∈ vertices) : relabel σ i ∈ vertices := by
    rw [← List.mem_toFinset,← onto]
    exact mem_image_of_mem _ (List.mem_toFinset.mpr hi)
  refine ⟨one,onto,?_⟩
  intro e he
  obtain ⟨a,ha,b,hb,_,rfl⟩ := edge_ends he
  rw [bits_edge_or ha hb,relabel_union,bits_edge_or (vertex ha) (vertex hb),
    image_insert,image_singleton]

end WildFour.Factorization.Rooted.Transfer
