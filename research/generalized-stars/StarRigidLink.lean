import StarResidual
import StarRigid

/-! # Equality in the rounded bound inside each link -/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {P : Finset A}
    {i t r : ℕ}

/-- Forming the link at P removes exactly P from the block at the extended set. -/
theorem linkFamily_block {v : A} (h : v ∉ P) :
    linkBlock (linkFamily E P) {v} = linkBlock E (insert v P) \ P := by
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with mem | mem
    · obtain rfl := mem_singleton.mp mem
      exact mem_sdiff.mpr ⟨subset_linkBlock E _ (mem_insert_self ..), h⟩
    obtain ⟨Y, hy, xy⟩ := mem_biUnion.mp mem
    obtain ⟨hy, vy⟩ := mem_filter.mp hy
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hy
    obtain ⟨ef, pf⟩ := mem_filter.mp hf
    obtain ⟨xf, out⟩ := mem_sdiff.mp xy
    have vf := (mem_sdiff.mp (vy (mem_singleton_self _))).1
    exact mem_sdiff.mpr ⟨subset_linkBlock_of_edge ef (insert_subset vf pf) xf, out⟩
  · intro hx
    obtain ⟨inside, out⟩ := mem_sdiff.mp hx
    rcases mem_union.mp inside with mem | mem
    · exact subset_linkBlock _ _ (mem_singleton.mpr ((mem_insert.mp mem).resolve_right out))
    obtain ⟨F, hf, xf⟩ := mem_biUnion.mp mem
    obtain ⟨ef, sub⟩ := mem_filter.mp hf
    have pf := (subset_insert v P).trans sub
    have vf := sub (mem_insert_self ..)
    have edge : F \ P ∈ linkFamily E P :=
      mem_image.mpr ⟨F, mem_filter.mpr ⟨ef, pf⟩, rfl⟩
    exact subset_linkBlock_of_edge edge (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨vf, h⟩))
      (mem_sdiff.mpr ⟨xf, out⟩)

/-- Equality in the incidence bound forces equality at every i-set. -/
theorem ShortLinks.rounded_local_eq (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (eq : E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i))
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i) :
    linkDegree E P = rounded (V.card-i) (t+1) (r-i) := by
  have upper (Q : Finset A) (hq : Q ∈ powersetCard i V) :
      linkDegree E Q ≤ rounded (V.card-i) (t+1) (r-i) :=
    cap.rounded_degree u gap V sub (mem_powersetCard.mp hq).1 (mem_powersetCard.mp hq).2
  have total : (∑ Q ∈ powersetCard i V, linkDegree E Q) =
      ∑ _Q ∈ powersetCard i V, rounded (V.card-i) (t+1) (r-i) := by
    rw [sum_linkDegree_on u i V sub, sum_const, smul_eq_mul, card_powersetCard, eq]
  exact (sum_eq_sum_iff_of_le upper).mp total P (mem_powersetCard.mpr ⟨pv, hp⟩)

/-- Delete i of the i+1 marked vertices and apply the rank-one equality theorem
at the remaining vertex. Each edge through that vertex lifts by restoring the i-set. -/
theorem ShortLinks.rigid_link_cases (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (fit : r ≤ i+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (rem : (V.card-i) % (t+1) = t ∨ (V.card-i) % (t+1) = 0)
    (eq : E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i))
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i+1) :
    let B := linkBlock E P
    (B.card = i+1+t ∨ (B.card = i+t ∧ (V.card-i) % (t+1) = t)) ∧
      ∀ F : Finset A, F.card = r → P ⊆ F → F ⊆ B → F ∈ E := by
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < P.card by omega)
  let Q := P.erase v
  have part : Q ⊆ P := erase_subset _ _
  have qv := part.trans pv
  have hq : Q.card = i := Nat.add_right_cancel ((card_erase_add_one hv).trans hp)
  have out : v ∉ Q := notMem_erase _ _
  have ins : insert v Q = P := insert_erase hv
  have localSize : (V \ Q).card = V.card-i := by rw [card_sdiff_of_subset qv, hq]
  have localEq : (linkFamily E Q).card = rounded (V \ Q).card (t+1) (r-i) := by
    rw [linkFamily_card, localSize]
    exact cap.rounded_local_eq u gap V sub eq Q qv hq
  have uniform : Uniform (linkFamily E Q) (r-i) := by
    intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    obtain ⟨ef, qf⟩ := mem_filter.mp hf
    rw [card_sdiff_of_subset qf, u F ef, hq]
  have inside : ∀ X ∈ linkFamily E Q, X ⊆ V \ Q := by
    intro X hx
    obtain ⟨F, hf, rfl⟩ := mem_image.mp hx
    exact sdiff_subset_sdiff (sub F (mem_filter.mp hf).1) (Subset.refl _)
  have result := (cap.in_link hq).rigid uniform (by omega) (by omega) (V \ Q) inside
    (by rw [localSize]; exact rem) localEq v (mem_sdiff.mpr ⟨pv hv, out⟩)
  dsimp only at result ⊢
  rw [linkFamily_block out, ins] at result
  obtain ⟨size, full, _⟩ := result
  rw [card_sdiff_of_subset (part.trans (subset_linkBlock E P)), hq, localSize] at size
  refine ⟨by omega, ?_⟩
  intro F fr pf fb
  have qf := part.trans pf
  have small : F \ Q ∈ linkFamily E Q := full (F \ Q)
    (by rw [card_sdiff_of_subset qf, fr, hq]) (mem_sdiff.mpr ⟨pf hv, out⟩)
    (sdiff_subset_sdiff fb (Subset.refl _))
  obtain ⟨G, hg, same⟩ := mem_image.mp small
  obtain ⟨eg, qg⟩ := mem_filter.mp hg
  have geq : G = F := (sdiff_union_of_subset qg).symm.trans
    ((congrArg (fun X => X ∪ Q) same).trans (sdiff_union_of_subset qf))
  exact geq ▸ eg

theorem ShortLinks.rigid_link (cap : ShortLinks E (i+1) t) (u : Uniform E r)
    (gap : i+3 ≤ r) (fit : r ≤ i+t) (V : Finset A) (sub : ∀ e ∈ E, e ⊆ V)
    (rem : (V.card-i) % (t+1) = t)
    (eq : E.card * r.choose i = V.card.choose i * rounded (V.card-i) (t+1) (r-i))
    (P : Finset A) (pv : P ⊆ V) (hp : P.card = i+1) :
    let B := linkBlock E P
    (B.card = i+1+t ∨ B.card = i+t) ∧
      ∀ F : Finset A, F.card = r → P ⊆ F → F ⊆ B → F ∈ E := by
  obtain ⟨size, full⟩ := cap.rigid_link_cases u gap fit V sub (.inl rem) eq P pv hp
  exact ⟨size.imp_right And.left, full⟩

end Stars
