import Conjectures.MinimalSpanningForests.Group
import Conjectures.MinimalSpanningForests.Tools
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Isoperimetry inside the faces

A finite set `W` of vertices has at least `2 M |W|` boundary edges with label in `S_A`, where `M` is
the order of `B`. The graph is connected, locally finite and has degree at most `7 M`.
-/

open Set
open WiredMinimalSpanningForestEnds (LocallyFinite DegreeLE)

namespace MinimalSpanningForests

/-! ## The free group -/

/-- The word of `g` ends with the inverse of the letter `s`. -/
def down (g : F2) (s : Fin 2 × Bool) : Prop := g.toWord.getLast? = some (s.1, !s.2)

/-- A letter, as an element of the free group. -/
def lt' (s : Fin 2 × Bool) : F2 := FreeGroup.mk [s]

lemma lt'_eq (s : Fin 2 × Bool) :
    lt' s = FreeGroup.of s.1 ∨ lt' s = (FreeGroup.of s.1)⁻¹ := by
  obtain ⟨i, _ | _⟩ := s
  · right; rw [FreeGroup.of, FreeGroup.inv_mk]; rfl
  · left; rfl

lemma lt'_inv (s : Fin 2 × Bool) : (lt' s)⁻¹ = lt' (s.1, !s.2) := by
  rw [lt', FreeGroup.inv_mk]; rfl

lemma down_unique {g : F2} {s t : Fin 2 × Bool} (hs : down g s) (ht : down g t) : s = t := by
  have := Option.some.inj (hs.symm.trans ht)
  have h1 := congrArg Prod.fst this
  have h2 := Bool.not_inj (congrArg Prod.snd this)
  exact Prod.ext h1 h2

lemma down_of_not_down {g : F2} {s : Fin 2 × Bool} (h : ¬ down g s) :
    down (g * lt' s) (s.1, !s.2) := by
  have := FreeGroup.toWord_mul_mk_eq s.1 s.2 g
  have h' : ¬ (FreeGroup.toWord g).getLast? = some (s.1, !s.2) := h
  change (FreeGroup.toWord (g * FreeGroup.mk [(s.1, s.2)])).getLast? = _
  rw [this, ite_eq_right h']
  simp

open scoped Classical in
lemma card_up (g : F2) : 3 ≤ (Finset.univ.filter fun s ↦ ¬ down g s).card := by
  have h1 : (Finset.univ.filter fun s ↦ down g s).card ≤ 1 :=
    Finset.card_le_one.2 fun a ha b hb ↦
      down_unique (Finset.mem_filter.1 ha).2 (Finset.mem_filter.1 hb).2
  have h2 := Finset.card_filter_add_card_filter_not (s := Finset.univ) fun s ↦ down g s
  have h3 : (Finset.univ : Finset (Fin 2 × Bool)).card = 4 := rfl
  omega

/-! ## The graph -/

variable {B : Type} [Group B]

/-- The face of a vertex. -/
noncomputable def fc (x : Gam B) : Gam B ⧸ Asub B := QuotientGroup.mk x

lemma fc_eq {x y : Gam B} : fc x = fc y ↔ x⁻¹ * y ∈ Asub B := QuotientGroup.eq

lemma fc_mul_av (x : Gam B) (g : F2) (n : ℤ) (b : B) : fc (x * av g n b) = fc x :=
  (fc_eq.2 (by rw [inv_mul_cancel_left]; exact mem_Asub.2 ⟨g, n, b, rfl⟩)).symm

lemma fc_eq_of_SA {x y : Gam B} (h : x⁻¹ * y ∈ SA B) : fc x = fc y := fc_eq.2 (SA_sub h)

lemma fc_brg (x : Gam B) : fc (x * brg) ≠ fc x := fun h ↦ by
  have := fc_eq.1 h.symm
  rw [inv_mul_cancel_left] at this
  exact brg_notMem this

lemma exists_co (x : Gam B) : ∃ c : F2 × ℤ × B, x = (fc x).out * av c.1 c.2.1 c.2.2 := by
  have h : (fc x).out⁻¹ * x ∈ Asub B := fc_eq.1 (Quotient.out_eq' (fc x))
  obtain ⟨g, n, b, h⟩ := mem_Asub.1 h
  exact ⟨(g, n, b), by rw [← h, mul_inv_cancel_left]⟩

/-- The coordinates inside the face, with respect to a fixed base point of the face. -/
noncomputable def co (x : Gam B) : F2 × ℤ × B := Classical.choose (exists_co x)

lemma co_spec (x : Gam B) : x = (fc x).out * av (co x).1 (co x).2.1 (co x).2.2 :=
  Classical.choose_spec (exists_co x)

lemma co_mul_av (x : Gam B) (g : F2) (n : ℤ) (b : B) :
    co (x * av g n b) = ((co x).1 * g, (co x).2.1 + n, (co x).2.2 * b) := by
  have h := co_spec (x * av g n b)
  rw [fc_mul_av] at h
  nth_rewrite 1 [co_spec x] at h
  rw [mul_assoc, av_mul, mul_right_inj, av_inj] at h
  exact Prod.ext h.1.symm (Prod.ext h.2.1.symm h.2.2.symm)

lemma small_lt' (s : Fin 2 × Bool) : Small (lt' s) 0 := Or.inr ⟨rfl, s.1, lt'_eq s⟩

lemma lt'_ne_one (s : Fin 2 × Bool) : lt' s ≠ 1 := by
  intro h
  rcases lt'_eq s with h' | h' <;> rw [h'] at h
  · exact FreeGroup.of_ne_one _ h
  · exact FreeGroup.of_ne_one _ (inv_eq_one.1 h)

lemma lt'_injective : Function.Injective lt' := by
  have : ∀ s, FreeGroup.toWord (lt' s) = [s] := fun s ↦ by
    rw [lt', FreeGroup.toWord_mk]; rfl
  intro s t h
  have h1 := this s
  rw [h, this t] at h1
  exact (List.cons.inj h1).1.symm

lemma av_mem_SA {g : F2} {n : ℤ} {b : B} (h : Small g n) (hne : g ≠ 1 ∨ n ≠ 0 ∨ b ≠ 1) :
    av g n b ∈ SA B := by
  refine ⟨fun e ↦ ?_, g, n, b, h, rfl⟩
  rw [← av_one, av_inj] at e
  tauto

lemma SA_finite [Finite B] : (SA B).Finite := by
  have h1 : {q : F2 × ℤ | Small q.1 q.2}.Finite := by
    refine ((finite_range fun i : Fin 2 ↦ ((FreeGroup.of i : F2), (0 : ℤ))).union
      ((finite_range fun i : Fin 2 ↦ ((FreeGroup.of i : F2)⁻¹, (0 : ℤ))).union
        (toFinite {(1, 0), (1, 1), (1, -1)}))).subset ?_
    rintro ⟨g, n⟩ (⟨h, h' | h' | h'⟩ | ⟨h, i, h' | h'⟩) <;> dsimp only at h h' <;> subst h h'
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inr (Or.inr (by simp))
    · exact Or.inl ⟨i, rfl⟩
    · exact Or.inr (Or.inl ⟨i, rfl⟩)
  refine ((h1.prod (finite_univ (α := B))).image fun q ↦ av q.1.1 q.1.2 q.2).subset ?_
  rintro _ ⟨-, g, n, b, h, rfl⟩
  exact ⟨((g, n), b), ⟨h, mem_univ _⟩, rfl⟩

open scoped Classical in
lemma exists_small_finset : ∃ T : Finset (F2 × ℤ), T.card ≤ 7 ∧ ∀ g n, Small g n → (g, n) ∈ T := by
  refine ⟨(Finset.univ.image fun s : Fin 2 × Bool ↦ (lt' s, (0 : ℤ))) ∪
    (Finset.range 3).image fun k : ℕ ↦ (1, (k : ℤ) - 1), ?_, ?_⟩
  · refine (Finset.card_union_le _ _).trans ?_
    have h1 : (Finset.univ.image fun s : Fin 2 × Bool ↦ (lt' s, (0 : ℤ))).card ≤ 4 :=
      Finset.card_image_le
    have h2 : ((Finset.range 3).image fun k : ℕ ↦ ((1 : F2), (k : ℤ) - 1)).card ≤ 3 :=
      Finset.card_image_le
    omega
  · have h3 : ∀ k : ℕ, k < 3 → ((1 : F2), (k : ℤ) - 1) ∈
        (Finset.range 3).image fun k : ℕ ↦ ((1 : F2), (k : ℤ) - 1) := fun k hk ↦
      Finset.mem_image_of_mem _ (Finset.mem_range.2 hk)
    have h4 : ∀ s : Fin 2 × Bool, (lt' s, (0 : ℤ)) ∈
        Finset.univ.image fun s : Fin 2 × Bool ↦ (lt' s, (0 : ℤ)) := fun s ↦
      Finset.mem_image_of_mem _ (Finset.mem_univ _)
    rintro g n (⟨rfl, rfl | rfl | rfl⟩ | ⟨rfl, i, rfl | rfl⟩)
    · exact Finset.mem_union_right _ (h3 1 (by norm_num))
    · exact Finset.mem_union_right _ (h3 2 (by norm_num))
    · exact Finset.mem_union_right _ (h3 0 (by norm_num))
    · exact Finset.mem_union_left _ (h4 (i, true))
    · have := h4 (i, false)
      rw [show lt' (i, false) = (FreeGroup.of i)⁻¹ by rw [FreeGroup.of, FreeGroup.inv_mk]; rfl]
        at this
      exact Finset.mem_union_left _ this

lemma SA_ncard_le [Finite B] : (SA B).ncard + 1 ≤ 7 * Nat.card B := by
  classical
  have := Fintype.ofFinite B
  obtain ⟨T, hT, hT'⟩ := exists_small_finset
  have h1 : insert 1 (SA B) ⊆ ((T ×ˢ (Finset.univ : Finset B)).image fun q ↦
      av q.1.1 q.1.2 q.2 : Finset (Gam B)) := by
    have key : ∀ g n b, Small g n → (av g n b : Gam B) ∈
        ((T ×ˢ (Finset.univ : Finset B)).image fun q ↦ av q.1.1 q.1.2 q.2) := fun g n b h ↦
      Finset.mem_image.2 ⟨((g, n), b), Finset.mem_product.2 ⟨hT' g n h, Finset.mem_univ _⟩, rfl⟩
    rintro x (rfl | ⟨-, g, n, b, h, rfl⟩)
    · rw [← av_one]
      exact key _ _ _ (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact key g n b h
  have h2 := ncard_le_ncard h1 (Finset.finite_toSet _)
  rw [ncard_insert_of_notMem (fun h ↦ h.1 rfl) SA_finite, ncard_coe_finset] at h2
  refine h2.trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_right _ hT

lemma neighborSet_eq (x : Gam B) :
    (Gr B).neighborSet x = (fun a ↦ x * a) '' insert brg (SA B) := by
  ext y
  rw [SimpleGraph.mem_neighborSet, gr_adj]
  constructor
  · rintro (h | rfl)
    · exact ⟨_, Or.inr h, mul_inv_cancel_left _ _⟩
    · exact ⟨_, Or.inl rfl, rfl⟩
  · rintro ⟨a, rfl | h, rfl⟩
    · exact Or.inr rfl
    · left; change x⁻¹ * (x * a) ∈ _; rwa [inv_mul_cancel_left]

/-- All degrees are at most `7 M`. -/
lemma degreeLE [Finite B] : DegreeLE (Gr B) (7 * Nat.card B) := fun x ↦ by
  rw [neighborSet_eq]
  refine ⟨(SA_finite.insert _).image _, (ncard_image_le (SA_finite.insert _)).trans ?_⟩
  exact (ncard_insert_le _ _).trans SA_ncard_le

lemma locallyFinite [Finite B] : LocallyFinite (Gr B) := degreeLE.locallyFinite

/-! ## The boundary of a finite set -/

lemma abd_finite [Finite B] (W : Finset (Gam B)) :
    {e : (Gr B).edgeSet | ∃ x ∈ W, ∃ y ∉ W, x⁻¹ * y ∈ SA B ∧ (e : Sym2 (Gam B)) = s(x, y)}.Finite := by
  refine (WiredMinimalSpanningForestEnds.finite_touching locallyFinite W).subset ?_
  rintro e ⟨x, hx, y, -, -, h⟩
  exact ⟨x, hx, by rw [h]; exact Sym2.mem_mk_left _ _⟩

/-- The `A`-edges with exactly one endpoint in `W`. -/
noncomputable def abd [Finite B] (W : Finset (Gam B)) : Finset (Gr B).edgeSet :=
  (abd_finite W).toFinset

lemma mem_abd [Finite B] {W : Finset (Gam B)} {e : (Gr B).edgeSet} : e ∈ abd W ↔
    ∃ x ∈ W, ∃ y ∉ W, x⁻¹ * y ∈ SA B ∧ (e : Sym2 (Gam B)) = s(x, y) := by
  rw [abd, Finite.mem_toFinset]; rfl

/-- **The isoperimetric inequality of Section 3**: `|∂_A W| ≥ 2 M |W|`. -/
theorem two_mul_le_card_abd [Finite B] (W : Finset (Gam B)) :
    2 * Nat.card B * W.card ≤ (abd W).card := by
  classical
  have := Fintype.ofFinite B
  let nb : Gam B → (Fin 2 × Bool) × B → Gam B := fun x q ↦ x * av (lt' q.1) 0 q.2
  have hnb : ∀ x, Function.Injective (nb x) := fun x q q' h ↦ by
    have := av_inj.1 (mul_left_cancel h)
    exact Prod.ext (lt'_injective this.1) this.2.2
  let up : Gam B → Finset ((Fin 2 × Bool) × B) := fun x ↦
    (Finset.univ.filter fun s ↦ ¬ down (co x).1 s) ×ˢ Finset.univ
  have hup : ∀ x, 3 * Nat.card B ≤ (up x).card := fun x ↦ by
    rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card]
    exact Nat.mul_le_mul_right _ (card_up _)
  let Q : Finset (Gam B × Gam B) := W.biUnion fun x ↦ (up x).image fun q ↦ (x, nb x q)
  have hQ : 3 * Nat.card B * W.card ≤ Q.card := by
    rw [Finset.card_biUnion]
    · rw [mul_comm, ← smul_eq_mul]
      refine Finset.card_nsmul_le_sum _ _ _ fun x _ ↦ ?_
      rw [Finset.card_image_of_injective _ fun q q' h ↦ hnb x (congrArg Prod.snd h)]
      exact hup x
    · intro x _ y _ hxy
      refine Finset.disjoint_left.2 fun q h1 h2 ↦ hxy ?_
      obtain ⟨_, -, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨_, -, h⟩ := Finset.mem_image.1 h2
      exact (congrArg Prod.fst h).symm
  have hQin : (Q.filter fun q ↦ q.2 ∈ W).card ≤ Nat.card B * W.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := Prod.snd)
      (fun q hq ↦ (Finset.mem_filter.1 hq).2) _ fun y _ ↦ ?_
    by_cases hd : ∃ s, down (co y).1 s
    · obtain ⟨s, hs⟩ := hd
      have hsub : ((Q.filter fun q ↦ q.2 ∈ W).filter fun q ↦ q.2 = y) ⊆
          Finset.univ.image fun b : B ↦ (y * av (lt' s) 0 b, y) := by
        intro q hq
        obtain ⟨hq1, rfl⟩ := Finset.mem_filter.1 hq
        obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hq1).1
        obtain ⟨⟨t, b⟩, ht, rfl⟩ := Finset.mem_image.1 hx
        have ht' := (Finset.mem_filter.1 (Finset.mem_product.1 ht).1).2
        have h1 := down_of_not_down ht'
        have h2 : s = (t.1, !t.2) := by
          refine down_unique hs ?_
          change down (co (x * av (lt' t) 0 b)).1 _
          rw [co_mul_av]; exact h1
        refine Finset.mem_image.2 ⟨b⁻¹, Finset.mem_univ _, ?_⟩
        refine Prod.ext ?_ rfl
        change x * av (lt' t) 0 b * av (lt' s) 0 b⁻¹ = x
        rw [h2, ← lt'_inv, mul_assoc, av_mul, mul_inv_cancel, mul_inv_cancel, add_zero, av_one,
          mul_one]
      refine (Finset.card_le_card hsub).trans (Finset.card_image_le.trans ?_)
      rw [Finset.card_univ, Nat.card_eq_fintype_card]
    · rw [Finset.card_eq_zero.2]
      · exact Nat.zero_le _
      refine Finset.eq_empty_of_forall_notMem fun q hq ↦ hd ?_
      obtain ⟨hq1, rfl⟩ := Finset.mem_filter.1 hq
      obtain ⟨x, -, hx⟩ := Finset.mem_biUnion.1 (Finset.mem_filter.1 hq1).1
      obtain ⟨⟨t, b⟩, ht, rfl⟩ := Finset.mem_image.1 hx
      refine ⟨(t.1, !t.2), ?_⟩
      change down (co (x * av (lt' t) 0 b)).1 _
      rw [co_mul_av]
      exact down_of_not_down (Finset.mem_filter.1 (Finset.mem_product.1 ht).1).2
  have hsum := Finset.card_filter_add_card_filter_not (s := Q) fun q ↦ q.2 ∈ W
  have hQout : (Q.filter fun q ↦ q.2 ∉ W).card ≤ (abd W).card := by
    have hprop : ∀ q ∈ Q.filter fun q ↦ q.2 ∉ W,
        q.1 ∈ W ∧ q.2 ∉ W ∧ q.1⁻¹ * q.2 ∈ SA B := by
      intro q hq
      obtain ⟨hq, hW⟩ := Finset.mem_filter.1 hq
      obtain ⟨x, hx, hx'⟩ := Finset.mem_biUnion.1 hq
      obtain ⟨⟨t, b⟩, ht, rfl⟩ := Finset.mem_image.1 hx'
      refine ⟨hx, hW, ?_⟩
      change x⁻¹ * (x * _) ∈ _
      rw [inv_mul_cancel_left]
      exact av_mem_SA (small_lt' t) (Or.inl (lt'_ne_one t))
    refine Finset.card_le_card_of_injOn
      (fun q ↦ if h : (Gr B).Adj q.1 q.2 then ⟨s(q.1, q.2), h⟩ else Classical.choice ?_) ?_ ?_
    · exact ⟨⟨s(1, brg), (gr_adj.2 (Or.inr (one_mul _).symm) : (Gr B).Adj 1 brg)⟩⟩
    · intro q hq
      obtain ⟨h1, h2, h3⟩ := hprop q hq
      have h : (Gr B).Adj q.1 q.2 := gr_adj.2 (Or.inl h3)
      dsimp only
      rw [dite_eq_left h]
      exact Finset.mem_coe.2 (mem_abd.2 ⟨_, h1, _, h2, h3, rfl⟩)
    · intro q hq q' hq' he
      obtain ⟨h1, h2, h3⟩ := hprop q hq
      obtain ⟨h1', h2', h3'⟩ := hprop q' hq'
      dsimp only at he
      rw [dite_eq_left (show (Gr B).Adj q.1 q.2 from gr_adj.2 (Or.inl h3)),
        dite_eq_left (show (Gr B).Adj q'.1 q'.2 from gr_adj.2 (Or.inl h3'))] at he
      rcases Sym2.eq_iff.1 (congrArg Subtype.val he) with ⟨e1, e2⟩ | ⟨e1, e2⟩
      · exact Prod.ext e1 e2
      · rw [e1] at h1; exact (h2' h1).elim
  nlinarith

end MinimalSpanningForests
