import WildTightInteraction

/-!
# Mapping a fully coloured square

If the fourth colour breaks a fully coloured square, at some image
point all three original pairs fail to commute.
-/

namespace WildFour.Factorization.Rooted.Design.Tight

section Maps
variable {V : Type*} {a b c d : V → V} {x : V}

private theorem mismatch (ab : Pair a b) (ad : Pair a d) (bd : Pair b d)
    (bad : a (d x) ≠ d (a x)) (other : b (d x) ≠ d (b x)) :
    a (d (a x)) ≠ b (d (b x)) := by
  rw [ad.braid x bad,bd.braid x other]
  have D := ad.right
  have clash := ab.diff (d x)
  grind

private theorem image_failure (ab : Pair a b) (ad : Single a d) (bd : Single b d)
    (sq : a (b x) = b (a x)) (bad : a (d x) ≠ d (a x)) (other : b (d x) ≠ d (b x)) :
    a (b (d (a (b x)))) ≠ b (a (d (a (b x)))) := by
  have h := mismatch ab ad.toPair bd.toPair bad other
  have t := opposite ab ad bd.toPair sq bad
  have u := opposite ab.flip bd ad.toPair sq.symm other
  have A := ab.left
  have B := ab.right
  grind

/-- Suppose a,b,c give all edges on four points. Take the corner x
at which the fourth colour fails to preserve both the a- and b-edge. -/
theorem broken (ab : Pair a b) (ac : Pair a c) (bc : Pair b c)
    (ad : Single a d) (bd : Single b d) (cd : Single c d)
    (sq : a (b x) = b (a x)) (diag : c x = a (b x))
    (bad : a (d x) ≠ d (a x)) (other : b (d x) ≠ d (b x)) :
    let y := d (c x)
    a (b y) ≠ b (a y) ∧ a (c y) ≠ c (a y) ∧ b (c y) ≠ c (b y) := by
  have A := ab.left
  have B := ab.right
  have C := ac.right
  have D := ad.right
  have ca := diagonal ab ac bc sq diag
  have cb : c (b x) = a x := by grind
  have t := opposite ab ad bd.toPair sq bad
  have u := opposite ab.flip bd ad.toPair sq.symm other
  dsimp only
  refine ⟨by rw [diag]; exact image_failure ab ad bd sq bad other,?_⟩
  by_cases last : c (d x) = d (c x)
  · have fail₁ := adjacent ac ad cd.toPair (x := x) (by grind) bad last
    have fail₂ := adjacent bc bd cd.toPair (x := x) (by grind) other last
    have first := image_failure ac ad cd (x := a x) (by grind) (by grind) fail₁
    have second := image_failure bc bd cd (x := b x) (by grind) (by grind) fail₂
    grind
  · have m := mismatch ac ad.toPair cd.toPair bad last
    have n := mismatch bc bd.toPair cd.toPair other last
    have p := opposite ac.flip cd ad.toPair (x := x) (by grind) last
    grind

end Maps

open Finset
variable {V C : Type*} [DecidableEq V] [Fintype V] [Fintype C] [DecidableEq C]
  {F : Factorization V C} {a b c d : C} {x : V} {Q : Finset V}

theorem piece_corner (ab : Good F a b) (q : Q ∈ pieces F {a,b}) (hx : x ∈ Q) :
    Q = quad (F.mate a) (F.mate b) x := by
  obtain ⟨four,h⟩ := piece_iff.mp q
  have ax := h a (by simp) x hx
  have bx := h b (by simp) x hx
  symm
  refine eq_of_subset_of_card_le ?_ ?_
  · exact insert_subset hx (insert_subset ax (insert_subset bx
      (singleton_subset_iff.mpr (h a (by simp) _ bx))))
  rw [four,(partners ab.ne).four]

theorem piece_diag (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (q : Q ∈ pieces F {a,b}) (hc : ∀ y ∈ Q, F.mate c y ∈ Q) (hx : x ∈ Q) :
    F.mate c x = F.mate a (F.mate b x) := by
  have h := hc _ hx
  rw [piece_corner ab q hx] at h
  simp only [quad,mem_insert,mem_singleton] at h
  exact ((h.resolve_left (F.ne c x)).resolve_left
    ((F.colour_mate_inj x).ne ac.ne.symm)).resolve_left ((F.colour_mate_inj x).ne bc.ne.symm)

theorem piece_out (q : Q ∈ pieces F {a,b}) (hx : x ∈ Q) : x ∉ hole F a b :=
  outside_square.mpr ⟨Q,q,hx⟩

theorem image_commute (nv : Fintype.card V = 34)
    (ab : Good F a b) (ac : Good F a c) (bc : Good F b c)
    (ad : Good F a d) (bd : Good F b d) (cd : Good F c d)
    (q : Q ∈ pieces F {a,b}) (hc : ∀ y ∈ Q, F.mate c y ∈ Q)
    (no : ∀ z ∈ Q, F.mate d z ∉ hole F a b ∩ hole F a c ∩ hole F b c) (hx : x ∈ Q) :
    F.mate a (F.mate d x) = F.mate d (F.mate a x) := by
  by_contra bad
  have y : ∃ v ∈ Q, v ∈ hole F a d ∧ v ∈ hole F b d := by
    have h := ad.hit.mpr bad
    by_cases k : x ∈ hole F b d
    · exact ⟨x,hx,h,k⟩
    exact ⟨F.mate a x,(piece_iff.mp q).2 a (by simp) _ hx,
      ad.step.mpr h,(toggle nv ab ad bd h (piece_out q hx)).mpr k⟩
  obtain ⟨v,hv,ba,bb⟩ := y
  have h := broken (ab.pair nv) (ac.pair nv) (bc.pair nv) (ad.single nv) (bd.single nv)
    (cd.single nv) (ab.square.mp (piece_out q hv)) (piece_diag ab ac bc q hc hv)
    (ad.hit.mp ba) (bd.hit.mp bb)
  exact no _ (hc v hv) (mem_inter.mpr ⟨mem_inter.mpr ⟨ab.hit.mpr h.1,
    ac.hit.mpr h.2.1⟩,bc.hit.mpr h.2.2⟩)

end WildFour.Factorization.Rooted.Design.Tight
