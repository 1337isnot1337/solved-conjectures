import StarFirstAnyDefs
import StarFirstSingleton

/-!
# Starting with one known point

Consider a set Y excluding x. Suppose every safe set avoiding x
also avoids all of Y. This holds if all points of Y can be exposed
in succession, each at cost AB, starting from x. We show that
|Y| ≤ b−c+1. At c = b this rules out a path through three points.
-/

namespace Stars.FirstAny
open Finset Stars.Nested

variable {r n b c A B : ℕ} {R : Finset (Fin r → Fin n)}

private theorem piece (h : Hyp R b c A B)
    (P : Finset (Fin r)) (size : P.card = b+1) :
    ∃ S ⊆ P, S.Nonempty ∧ safe R (A*B) S := by
  apply Nested.safe_piece
  rw [size, show r - (b+1) = r-b-1 by omega]
  exact h.ld

private theorem pad (h : Hyp R b c A B) (f : Facts R b c A B)
    {Z : Finset (Fin r)} (count : Z.card = c-1)
    (sing : ∀ z ∈ Z, safe R (A*B) {z}) :
    ∃ S ⊆ Zᶜ, c < S.card ∧ safe R (A*B) S := by
  have size := h.size
  have two := h.two
  have cs : Zᶜ.card = b+1 := by rw [card_compl, Fintype.card_fin]; omega
  obtain ⟨S, sub, ne, good⟩ := piece h _ cs
  refine ⟨S, sub, ?_, good⟩
  by_contra! le
  have pos := card_pos.mpr ne
  obtain ⟨T, tz, ct⟩ := exists_subset_card_eq (show c-S.card ≤ Z.card by omega)
  have sep : Disjoint S T := disjoint_left.mpr fun _ hs ht => mem_compl.mp (sub hs) (tz ht)
  have full : safe R (A*B) T := by
    clear ct sep
    induction T using Finset.induction_on with
    | empty => simp [Nested.safe]
    | @insert x U _ ih =>
      obtain ⟨xz, uz⟩ := insert_subset_iff.mp tz
      simpa only [singleton_union] using Nested.safe_union (sing x xz) (ih uz)
  exact f.miss (S ∪ T) (by rw [card_union_of_disjoint sep]; omega) (Nested.safe_union good full)

private theorem few_targets (h : Hyp R b c A B) (f : Facts R b c A B)
    {Z S : Finset (Fin r)} (count : Z.card = c-1)
    (sing : ∀ z ∈ Z, safe R (A*B) {z})
    (sub : S ⊆ Zᶜ) (large : c < S.card) (good : safe R (A*B) S) :
    False := by
  have size := h.size
  have two := h.two
  have sep : Disjoint S Z := disjoint_left.mpr fun _ hy => mem_compl.mp (sub hy)
  have bound : (S ∪ Z)ᶜ.card ≤ b-c := by
    rw [card_compl, Fintype.card_fin, card_union_of_disjoint sep]
    omega
  have step (x : Fin r) (hx : x ∉ S) :
      ∃ y, y ≠ x ∧ peak R {x} y ≤ A ∧ y ∉ S ∧ y ∉ Z := by
    have out : K R (A*B) x ⊆ (S ∪ Z)ᶜ := by
      intro y hy
      refine mem_compl.mpr (fun hit => ?_)
      rcases mem_union.mp hit with ys | yz
      · exact arrow_out hy good hx ys
      · exact arrow_out hy (sing y yz)
          (by simpa [ne_comm] using (mem_K.mp hy).1) (mem_singleton_self _)
    have bad : ¬ Eligible R A x := by
      intro eligible
      exact (Nat.not_succ_le_self _) ((f.lower x eligible).trans ((card_le_card out).trans bound))
    unfold Eligible at bad
    push Not at bad
    obtain ⟨y, yx, cheap⟩ := bad
    have ad := Nat.le_mul_of_pos_right A (show 0 < B by have := h.bpos; omega)
    have miss := mem_compl.mp (out (mem_K.mpr ⟨yx, cheap.trans ad⟩))
    exact ⟨y, yx, cheap, fun ys => miss (mem_union_left _ ys), fun yz => miss (mem_union_right _ yz)⟩
  obtain ⟨x, hx⟩ := card_pos.mp (show 0 < Z.card by omega)
  obtain ⟨y, yx, xy, ys, _⟩ := step x (fun xs => disjoint_left.mp sep xs hx)
  obtain ⟨z, zy, yz, _, nz⟩ := step y ys
  exact f.noPath x y z yx zy (fun eq => nz (eq ▸ hx)) xy yz

/-- Every safe set avoiding x also avoids Y. A large Y would force
a forbidden number of singleton members on the remaining points. -/
theorem reach_bound (h : Hyp R b c A B) (f : Facts R b c A B)
    (x : Fin r) (Y : Finset (Fin r)) (nx : x ∉ Y)
    (stop : ∀ S, safe R (A*B) S → x ∉ S → Disjoint S Y) :
    Y.card ≤ b-c+1 := by
  by_contra! gt
  obtain ⟨U, uy, cu⟩ := exists_subset_card_eq (show b-c+2 ≤ Y.card by omega)
  have nxu : x ∉ U := fun hx => nx (uy hx)
  have two := h.two
  have cb := h.cb
  have size := h.size
  let W := (insert x U)ᶜ
  have cw : W.card + 1 = c-2+c := by
    rw [show W = (insert x U)ᶜ from rfl, card_compl, Fintype.card_fin, card_insert_of_notMem nxu]
    omega
  have pieces (P : Finset (Fin r)) (sub : P ⊆ W) (cp : P.card = c-2+1) :
      ∃ T ⊆ P, T.Nonempty ∧ safe R (A*B) T := by
    have out : x ∉ P := fun hx => mem_compl.mp (sub hx) (mem_insert_self _ _)
    have sep : Disjoint P U := disjoint_left.mpr fun _ hp hu =>
      mem_compl.mp (sub hp) (mem_insert_of_mem hu)
    obtain ⟨T, ts, ne, good⟩ := piece h (P ∪ U) (by rw [card_union_of_disjoint sep]; omega)
    have xt : x ∉ T := fun hx => ((mem_union.mp (ts hx)).elim out nxu)
    have away := stop T good xt
    refine ⟨T, ?_, ne, good⟩
    intro y hy
    exact (mem_union.mp (ts hy)).resolve_right fun hu => disjoint_left.mp away hy (uy hu)
  obtain ⟨Z, _, count, sing⟩ := select_singletons W (c-2) c cw (by omega)
    (safe R (A*B)) Nested.safe_union pieces (fun S _ cs => f.miss S cs)
  obtain ⟨S, sub, large, good⟩ := pad h f count sing
  exact few_targets h f count sing sub large good

theorem target_bound (h : Hyp R b c A B) (f : Facts R b c A B)
    (x : Fin r) : (K R (A*B) x).card ≤ b-c+1 := by
  apply reach_bound h f x _ (by simp)
  intro S good xs
  exact disjoint_left.mpr fun _ ys hy => arrow_out hy good xs ys

theorem no_two_steps (h : Hyp R b b A B) (f : Facts R b b A B)
    (x y z : Fin r) (yx : y ≠ x) (zy : z ≠ y) (zx : z ≠ x)
    (xy : y ∈ K R (A*B) x) (yz : z ∈ K R (A*B) y) : False := by
  have bound := reach_bound h f x {y,z} (by simp [yx.symm, zx.symm]) (by
    intro S good xs
    have ys := arrow_out xy good xs
    have zs := arrow_out yz good ys
    exact disjoint_left.mpr fun a ha aa => by
      simp only [mem_insert, mem_singleton] at aa
      exact aa.elim (fun e => ys (e ▸ ha)) (fun e => zs (e ▸ ha)))
  simp [zy.symm] at bound

end Stars.FirstAny
