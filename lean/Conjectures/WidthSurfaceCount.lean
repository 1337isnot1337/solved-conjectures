import Conjectures.WidthSurfaceDisk
import Conjectures.WidthSurfaceGlue
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Degrees and genus of the glued surface
-/

namespace WidthSurface

/-- The unit steps. -/
def units : Finset (ℤ × ℤ) := {(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)}

@[simp] theorem mem_units {u : ℤ × ℤ} : u ∈ units ↔ Unit6 u := by
  simp [units, Unit6]

instance (L : ℤ) (p u : ℤ × ℤ) : Decidable (Flag L p u) := by
  unfold Flag Unit6; infer_instance

/-- All flags of the hexagon. -/
def flags (L : ℤ) : Finset ((ℤ × ℤ) × (ℤ × ℤ)) :=
  (hexSet L ×ˢ units).filter fun f => Flag L f.1 f.2

theorem mem_flags {L : ℤ} {f : (ℤ × ℤ) × (ℤ × ℤ)} : f ∈ flags L ↔ Flag L f.1 f.2 := by
  simp only [flags, Finset.mem_filter, Finset.mem_product, mem_hexSet, mem_units,
    and_iff_right_iff_imp]
  exact fun h => ⟨h.2.1, h.1⟩

theorem flags_inner {L : ℤ} {p : ℤ × ℤ} (h : Hex (L - 1) p) :
    (units.filter (Flag L p)).card = 6 := by
  rw [Finset.filter_true_of_mem]
  · rfl
  · intro u hu
    have inn : ∀ {e : ℤ × ℤ}, Unit6 e → Hex L (p + e) := by
      intro e he
      have := h.add he.hex
      rwa [sub_add_cancel] at this
    rw [mem_units] at hu
    exact ⟨hu, h.mono (by omega), inn hu, inn hu.rot⟩

theorem flags_per {L i : ℤ} (h0 : 0 ≤ i) (h1 : i < 6 * L) :
    (units.filter (Flag L (per L i))).card = if Corner L i then 2 else 3 := by
  have hu := dir_unit L i
  have d1 : dir L i ≠ rot (dir L i) := by
    rcases hu with h | h | h | h | h | h <;> rw [h] <;> decide
  have d2 : dir L i ≠ rot (rot (dir L i)) := by
    rcases hu with h | h | h | h | h | h <;> rw [h] <;> decide
  have d3 : rot (dir L i) ≠ rot (rot (dir L i)) := by
    rcases hu with h | h | h | h | h | h <;> rw [h] <;> decide
  have d4 : ¬ Hex L (per L i + rot (-dir L i)) := by
    intro h3
    clear hu d1 d2 d3
    unfold per dir Hex rot at h3
    split_ifs at h3 <;> simp only [Prod.mk_add_mk, Prod.neg_mk] at h3 <;> omega
  have hF := flag_dir h0 h1
  have f2 : Flag L (per L i) (rot (dir L i)) := ⟨hu.rot, hF.2.1, hF.2.2.2, per_in2 h0 h1⟩
  have f3 : Flag L (per L i) (rot (rot (dir L i))) ↔ ¬ Corner L i := by
    rw [← per_in3 h0 h1, sub_eq_add_neg, ← rot_three]
    exact ⟨fun h => h.2.2.2, fun h => ⟨hu.rot.rot, hF.2.1, per_in2 h0 h1, h⟩⟩
  split_ifs with hc
  · have : units.filter (Flag L (per L i)) = {dir L i, rot (dir L i)} := by
      ext u
      simp only [Finset.mem_filter, mem_units, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases per_only h0 h1 h h'.2.2.1 with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr rfl
        · exact absurd hc (f3.1 h')
        · exact absurd h'.2.2.2 d4
      · rintro (rfl | rfl)
        · exact ⟨hu, hF⟩
        · exact ⟨hu.rot, f2⟩
    rw [this, Finset.card_pair d1]
  · have : units.filter (Flag L (per L i)) = {dir L i, rot (dir L i), rot (rot (dir L i))} := by
      ext u
      simp only [Finset.mem_filter, mem_units, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨h, h'⟩
        rcases per_only h0 h1 h h'.2.2.1 with rfl | rfl | rfl | rfl
        · exact .inl rfl
        · exact .inr (.inl rfl)
        · exact .inr (.inr rfl)
        · exact absurd h'.2.2.2 d4
      · rintro (rfl | rfl | rfl)
        · exact ⟨hu, hF⟩
        · exact ⟨hu.rot, f2⟩
        · exact ⟨hu.rot.rot, f3.2 hc⟩
    rw [this, Finset.card_eq_three.2 ⟨_, _, _, d1, d2, d3, rfl⟩]

/-- The six corners. -/
def corners (L : ℤ) : Finset ℤ := {0, L, 2 * L, 3 * L, 4 * L, 5 * L}

@[simp] theorem mem_corners {L i : ℤ} : i ∈ corners L ↔ Corner L i := by
  simp [corners, Corner]

theorem corners_card {L : ℤ} (h : 0 < L) : (corners L).card = 6 := by
  unfold corners
  repeat rw [Finset.card_insert_of_notMem (by simp; omega)]
  simp

theorem corners_sub {L : ℤ} (h : 0 < L) : corners L ⊆ Finset.Ico 0 (6 * L) := by
  intro i hi
  rw [mem_corners] at hi
  rw [Finset.mem_Ico]
  unfold Corner at hi
  omega

/-- A sum over the perimeter that counts corners twice and other points three times. -/
theorem sum_corner {L : ℤ} (h : 0 < L) (P : ℤ → Prop) [DecidablePred P] :
    (∑ i ∈ (Finset.Ico 0 (6 * L)).filter P, if Corner L i then 2 else 3) +
      ((corners L).filter P).card = 3 * ((Finset.Ico 0 (6 * L)).filter P).card := by
  have e : ((corners L).filter P).card =
      ∑ i ∈ (Finset.Ico 0 (6 * L)).filter P, if Corner L i then 1 else 0 := by
    rw [Finset.sum_boole]
    simp only [Nat.cast_id]
    congr 1
    ext i
    have := @corners_sub L h i
    simp only [Finset.mem_filter, mem_corners] at *
    tauto
  rw [e, ← Finset.sum_add_distrib, Finset.sum_const_nat (m := 3), mul_comm]
  intro i _
  split_ifs <;> rfl

theorem flags_card (n : ℕ) : (flags ((n : ℤ) + 1)).card = 18 * (n + 1) ^ 2 := by
  have h1 : (flags ((n : ℤ) + 1)).card =
      ∑ p ∈ hexSet ((n : ℤ) + 1), (units.filter (Flag ((n : ℤ) + 1) p)).card := by
    unfold flags
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.card_filter]
  have e1 : ((n : ℤ) + 1) - 1 = n := by omega
  rw [h1, ← Finset.sum_filter_add_sum_filter_not (hexSet ((n : ℤ) + 1)) (Hex n)]
  have h2 : (hexSet ((n : ℤ) + 1)).filter (Hex n) = hexSet n := by
    ext p
    simp only [Finset.mem_filter, mem_hexSet, and_iff_right_iff_imp]
    exact Hex.mono (by omega)
  rw [h2, Finset.sum_const_nat (m := 6), hexSet_card]
  swap
  · intro p hp
    rw [mem_hexSet] at hp
    exact flags_inner (by rwa [e1])
  have h3 : (hexSet ((n : ℤ) + 1)).filter (fun p => ¬ Hex n p) =
      (Finset.Ico (0 : ℤ) (6 * (n + 1))).image (per (n + 1)) := by
    ext p
    simp only [Finset.mem_filter, mem_hexSet, Finset.mem_image, Finset.mem_Ico]
    constructor
    · intro hp
      obtain ⟨i, h0, h1, h2⟩ := per_surj (L := (n : ℤ) + 1) (by omega) (by rw [Rim, e1]; exact hp)
      exact ⟨i, ⟨h0, h1⟩, h2⟩
    · rintro ⟨i, ⟨h0, h1⟩, rfl⟩
      have := per_rim h0 h1
      rwa [Rim, e1] at this
  rw [h3, Finset.sum_image]
  swap
  · intro i hi j hj hij
    simp only [Finset.coe_Ico, Set.mem_Ico] at hi hj
    exact per_inj hi.1 hi.2 hj.1 hj.2 hij
  rw [Finset.sum_congr rfl fun i hi => flags_per (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2]
  have h4 := sum_corner (L := (n : ℤ) + 1) (by omega) fun _ => True
  simp only [Finset.filter_true, corners_card (show (0 : ℤ) < n + 1 by omega), Int.card_Ico] at h4
  have h5 : (6 * ((n : ℤ) + 1) - 0).toNat = 6 * (n + 1) := by omega
  rw [h5] at h4
  nlinarith

namespace Wall

variable {V : Type*} {L : ℤ} (W : Wall V L)

theorem flag_card_nbr (x : W.Vert) :
    Nat.card (W.surface.graph.neighborSet x) =
      Nat.card {f : (ℤ × ℤ) × (ℤ × ℤ) // Flag L f.1 f.2 ∧ W.pt f.1 = x.1} := by
  symm
  refine Nat.card_eq_of_bijective
    (fun f => ⟨⟨W.pt (f.1.1 + f.1.2), _, f.2.1.2.2.1, rfl⟩,
      ⟨_, f.1.1, f.1.2, f.2.1, f.2.2, rfl, rfl⟩⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨p, u⟩, h1, h2⟩ ⟨⟨q, v⟩, h3, h4⟩ h
    have h5 : W.pt (p + u) = W.pt (q + v) := congrArg (fun z => z.1.1) h
    obtain ⟨rfl, rfl⟩ := W.flag_unique h1 h3 (h2.trans h4.symm) h5
    rfl
  · rintro ⟨⟨y, hy⟩, c, p, u, hf, h1, h2, -⟩
    exact ⟨⟨(p, u), hf, h1⟩, by simp only [h2]⟩

theorem card_flag_fst (x : V ⊕ (ℤ × ℤ)) [DecidableEq (V ⊕ (ℤ × ℤ))] :
    Nat.card {f : (ℤ × ℤ) × (ℤ × ℤ) // Flag L f.1 f.2 ∧ W.pt f.1 = x} =
      ∑ p ∈ (hexSet L).filter (fun p => W.pt p = x), (units.filter (Flag L p)).card := by
  have : Nat.card {f : (ℤ × ℤ) × (ℤ × ℤ) // Flag L f.1 f.2 ∧ W.pt f.1 = x} =
      ((((hexSet L).filter (fun p => W.pt p = x)) ×ˢ units).filter
        fun f => Flag L f.1 f.2).card := by
    refine Nat.subtype_card _ fun f => ?_
    simp only [Finset.mem_filter, Finset.mem_product, mem_hexSet, mem_units]
    exact ⟨fun h => ⟨h.2, h.1.1.2⟩, fun h => ⟨⟨⟨h.1.2.1, h.2⟩, h.1.1⟩, h.1⟩⟩
  rw [this, Finset.card_filter, Finset.sum_product]
  exact Finset.sum_congr rfl fun p _ => (Finset.card_filter _ _).symm

/-- Interior vertices have degree six. -/
theorem degree_inr (x : W.Vert) {p : ℤ × ℤ} (h : x.1 = .inr p) :
    Nat.card (W.surface.graph.neighborSet x) = 6 := by
  classical
  obtain ⟨q, hq, e⟩ := x.2
  have hp : Hex (L - 1) p := by
    rcases W.cases hq with ⟨a, b⟩ | ⟨i, _, _, _, b⟩ <;> rw [e, h] at b
    · cases Sum.inr_injective b; exact a
    · cases b
  have hs : (hexSet L).filter (fun q => W.pt q = x.1) = {p} := by
    ext q
    simp only [Finset.mem_filter, mem_hexSet, Finset.mem_singleton]
    constructor
    · rintro ⟨hq, e⟩
      rcases W.cases hq with ⟨_, b⟩ | ⟨i, _, _, _, b⟩ <;> rw [e, h] at b
      · exact (Sum.inr_injective b).symm
      · cases b
    · rintro rfl
      exact ⟨hp.mono (by omega), by rw [h, W.pt_inner hp]⟩
  rw [flag_card_nbr, card_flag_fst, hs, Finset.sum_singleton, flags_inner hp]

/-- A boundary vertex has three neighbors for each visit of the walk, less one for each corner. -/
theorem degree_inl [DecidableEq V] (x : W.Vert) {a : V} (h : x.1 = .inl a) :
    Nat.card (W.surface.graph.neighborSet x) + ((corners L).filter fun i => W.w i = a).card =
      3 * ((Finset.Ico 0 (6 * L)).filter fun i => W.w i = a).card := by
  have hL := W.three
  have hs : (hexSet L).filter (fun q => W.pt q = x.1) =
      ((Finset.Ico 0 (6 * L)).filter fun i => W.w i = a).image (per L) := by
    ext q
    simp only [Finset.mem_filter, mem_hexSet, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨hq, e⟩
      rcases W.cases hq with ⟨_, b⟩ | ⟨i, h0, h1, h2, b⟩ <;> rw [e, h] at b
      · cases b
      · exact ⟨i, ⟨⟨h0, h1⟩, (Sum.inl_injective b).symm⟩, h2⟩
    · rintro ⟨i, ⟨⟨h0, h1⟩, h2⟩, rfl⟩
      exact ⟨(per_rim h0 h1).1, by rw [h, W.pt_per h0 h1, h2]⟩
  rw [← sum_corner (by omega), flag_card_nbr, card_flag_fst, hs, Finset.sum_image]
  · congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
    exact flags_per this.1 this.2
  · intro i hi j hj hij
    have hi := Finset.mem_Ico.1 (Finset.mem_filter.1 hi).1
    have hj := Finset.mem_Ico.1 (Finset.mem_filter.1 hj).1
    exact per_inj hi.1 hi.2 hj.1 hj.2 hij

theorem vert_eq [DecidableEq V] : (hexSet L).image W.pt =
    ((Finset.Ico 0 (6 * L)).image W.w).disjSum (hexSet (L - 1)) := by
  ext x
  simp only [Finset.mem_image, mem_hexSet]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rcases W.cases hp with ⟨a, b⟩ | ⟨i, h0, h1, _, b⟩ <;> rw [b]
    · exact Finset.inr_mem_disjSum.2 (mem_hexSet.2 a)
    · exact Finset.inl_mem_disjSum.2 (Finset.mem_image_of_mem _ (Finset.mem_Ico.2 ⟨h0, h1⟩))
  · rcases x with a | p
    · rw [Finset.inl_mem_disjSum]
      intro h
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 h
      rw [Finset.mem_Ico] at hi
      exact ⟨per L i, (per_rim hi.1 hi.2).1, W.pt_per hi.1 hi.2⟩
    · rw [Finset.inr_mem_disjSum, mem_hexSet]
      exact fun h => ⟨p, h.mono (by omega), W.pt_inner h⟩

theorem card_vert [DecidableEq V] : Nat.card W.Vert =
    ((Finset.Ico 0 (6 * L)).image W.w).card + (hexSet (L - 1)).card := by
  rw [← Finset.card_disjSum, ← W.vert_eq]
  refine Nat.subtype_card _ fun x => ?_
  simp only [Finset.mem_image, mem_hexSet]

instance : Finite W.Vert := by
  classical
  refine Set.Finite.subset (s := ((hexSet L).image W.pt : Set (V ⊕ (ℤ × ℤ))))
    (Finset.finite_toSet _) ?_
  rintro x ⟨p, hp, rfl⟩
  exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ (mem_hexSet.2 hp))

theorem card_face : Nat.card {t : W.Vert × W.Vert × W.Vert //
    W.surface.face t.1 t.2.1 t.2.2} = (flags L).card := by
  have e : Nat.card {f : (ℤ × ℤ) × (ℤ × ℤ) // Flag L f.1 f.2} = (flags L).card :=
    Nat.subtype_card _ fun f => mem_flags
  rw [← e]
  symm
  refine Nat.card_eq_of_bijective
    (fun f => ⟨(⟨W.pt f.1.1, _, f.2.2.1, rfl⟩, ⟨W.pt (f.1.1 + f.1.2), _, f.2.2.2.1, rfl⟩,
      ⟨W.pt (f.1.1 + rot f.1.2), _, f.2.2.2.2, rfl⟩), f.1.1, f.1.2, f.2, rfl, rfl, rfl⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨p, u⟩, h1⟩ ⟨⟨q, v⟩, h3⟩ h
    have h4 : W.pt p = W.pt q := congrArg (fun z => z.1.1.1) h
    have h5 : W.pt (p + u) = W.pt (q + v) := congrArg (fun z => z.1.2.1.1) h
    obtain ⟨rfl, rfl⟩ := W.flag_unique h1 h3 h4 h5
    rfl
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩, ⟨z, hz⟩⟩, p, u, hf, h1, h2, h3⟩
    simp only at h1 h2 h3
    subst h1 h2 h3
    exact ⟨⟨(p, u), hf⟩, rfl⟩

theorem card_edge : 2 * Nat.card W.surface.graph.edgeSet = (flags L).card := by
  classical
  have := Fintype.ofFinite W.Vert
  have e : Nat.card {f : (ℤ × ℤ) × (ℤ × ℤ) // Flag L f.1 f.2} = (flags L).card :=
    Nat.subtype_card _ fun f => mem_flags
  rw [← e, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card,
    ← SimpleGraph.dart_card_eq_twice_card_edges, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_eq_of_bijective
    (fun f => ⟨(⟨W.pt f.1.1, _, f.2.2.1, rfl⟩, ⟨W.pt (f.1.1 + f.1.2), _, f.2.2.2.1, rfl⟩),
      _, f.1.1, f.1.2, f.2, rfl, rfl, rfl⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨p, u⟩, h1⟩ ⟨⟨q, v⟩, h3⟩ h
    have h4 : W.pt p = W.pt q := congrArg (fun z => z.toProd.1.1) h
    have h5 : W.pt (p + u) = W.pt (q + v) := congrArg (fun z => z.toProd.2.1) h
    obtain ⟨rfl, rfl⟩ := W.flag_unique h1 h3 h4 h5
    rfl
  · rintro ⟨⟨⟨x, hx⟩, ⟨y, hy⟩⟩, c, p, u, hf, h1, h2, h3⟩
    simp only at h1 h2
    subst h1 h2
    exact ⟨⟨(p, u), hf⟩, rfl⟩

/-- The genus of the glued surface, from the number of vertices on the boundary walk. -/
theorem genus [DecidableEq V] {n g : ℕ} (hn : L = (n : ℤ) + 1)
    (h : ((Finset.Ico 0 (6 * L)).image W.w).card + 2 * g = 3 * (n + 1) + 1) :
    W.surface.HasGenus g := by
  have h1 := W.card_face
  have h2 := W.card_edge
  have h3 := W.card_vert
  have h4 := flags_card n
  rw [← hn] at h4
  rw [show L - 1 = (n : ℤ) by omega, hexSet_card] at h3
  refine ⟨6 * (n + 1) ^ 2, by rw [h1, h4]; ring, ?_⟩
  rw [h3]
  nlinarith

end Wall
end WidthSurface
