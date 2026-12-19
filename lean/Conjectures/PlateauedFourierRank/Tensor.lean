import Conjectures.PlateauedFourierRank.Coset

/-!
# Counting tensor squares (formula (7) of the proof)

Instead of `W ⊗ W` we use the functions `(α, β) ↦ α x * β x` on pairs of functionals vanishing
on `T_C`; these are the images of the tensor squares `x̄ ⊗ x̄` under the canonical embedding.
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

variable {a : G → ℤ} (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)

variable (a) in
/-- Functionals vanishing on `T_C`. -/
def InA (C : Finset G) (α : V) : Prop := ∀ t ∈ T a C, α t = 0

variable (a) in
/-- The image of the tensor square of `x̄`. -/
def sq (C : Finset G) (x : G) : V × V → ZMod 2 :=
  fun p => if InA a C p.1 ∧ InA a C p.2 then p.1 x * p.2 x else 0

variable (a) in
/-- The image of `x̄ ⊗ z̄ + z̄ ⊗ x̄`. -/
def br (C : Finset G) (x z : G) : V × V → ZMod 2 := sq a C (x + z) + sq a C x + sq a C z

theorem two_zmod2 : (2 : ZMod 2) = 0 := rfl

omit [Fintype G] in
theorem br_apply (x z : G) (p : V × V) :
    br a C x z p = if InA a C p.1 ∧ InA a C p.2 then p.1 x * p.2 z + p.1 z * p.2 x else 0 := by
  unfold br sq
  simp only [Pi.add_apply]
  split_ifs
  · simp only [map_add]
    linear_combination (p.1 x * p.2 x + p.1 z * p.2 z) * two_zmod2
  · simp

omit [Fintype G] in
theorem br_comm (x z : G) : br a C x z = br a C z x := by
  ext p; rw [br_apply, br_apply]; split_ifs <;> ring

omit [Fintype G] in
theorem br_add_right (x y z : G) : br a C x (y + z) = br a C x y + br a C x z := by
  ext p; simp only [Pi.add_apply, br_apply]; split_ifs
  · simp only [map_add]; ring
  · simp

omit [Fintype G] in
theorem br_self (x : G) : br a C x x = 0 := by
  ext p; rw [br_apply]; split_ifs
  · simp only [Pi.zero_apply]; linear_combination (p.1 x * p.2 x) * two_zmod2
  · rfl

omit [Fintype G] in
theorem sq_add_T {x t : G} (ht : t ∈ T a C) : sq a C (x + t) = sq a C x := by
  ext p; unfold sq; split_ifs with h
  · rw [map_add, map_add, h.1 t ht, h.2 t ht]; simp
  · rfl

variable (a) in
/-- The span `B` of the tensor squares. -/
def Bsp (C : Finset G) : Submodule (ZMod 2) (V × V → ZMod 2) :=
  Submodule.span (ZMod 2) ((C.image (sq a C) : Finset _) : Set (V × V → ZMod 2))

theorem sq_mem_B {x : G} (hx : x ∈ C) : sq a C x ∈ Bsp a C :=
  Submodule.subset_span (by simp only [Finset.coe_image]; exact ⟨x, hx, rfl⟩)

include hC in
theorem br_mem_of_edge {x z : G} (hx : x ∈ C) (hz : z ∈ C) (he : Edge a z x) : br a C x z ∈ Bsp a C := by
  have hzx : z + x ∈ C := hC.closed hz he.to_sum
  unfold br
  rw [add_comm x z]
  exact (Bsp a C).add_mem ((Bsp a C).add_mem (sq_mem_B hzx) (sq_mem_B hx)) (sq_mem_B hz)

/-- The transvection on functionals: `α ↦ α + α z • u`. -/
def tvd (z : G) (u : V) (p : V × V) : V × V := (p.1 + p.1 z • u, p.2 + p.2 z • u)

omit [Fintype G] in
theorem sq_tvd {z : G} (hz : z ∈ C) {u : V} (hu : u ∈ U a z) (x : G) :
    LinearMap.funLeft (ZMod 2) (ZMod 2) (tvd z u) (sq a C x) = sq a C (x + u x • z) := by
  have hT : ∀ t ∈ T a C, u t = 0 := fun t ht => ht.1 u (U_le_L hz hu)
  have hInA : ∀ α : V, InA a C (α + α z • u) ↔ InA a C α := by
    intro α
    unfold InA
    refine forall₂_congr (fun t ht => ?_)
    simp [hT t ht]
  ext p
  rw [LinearMap.funLeft_apply]
  unfold sq tvd
  simp only [hInA]
  split_ifs
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, map_add, map_smul]
    ring
  · rfl

include hC in
theorem B_tvd {z : G} (hz : z ∈ C) {u : V} (hu : u ∈ U a z) :
    Submodule.map (LinearMap.funLeft (ZMod 2) (ZMod 2) (tvd z u)) (Bsp a C) ≤ Bsp a C := by
  unfold Bsp
  rw [Submodule.map_span, Submodule.span_le]
  rintro _ ⟨Φ, hΦ, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hΦ
  obtain ⟨x, hx, rfl⟩ := hΦ
  rw [sq_tvd hz hu]
  apply sq_mem_B
  rcases zmod2_cases (u x) with h | h
  · rw [h, zero_smul, add_zero]; exact hx
  · rw [h, one_smul, add_comm]
    exact hC.closed hz (Edge.to_sum ⟨(hC.supp hz).1, (hC.supp hz).2, (hC.supp hx).1, u, hu, h⟩)

omit [Fintype G] in
theorem br_tvd {z : G} (hz : z ∈ C) {u : V} (hu : u ∈ U a z) (x y : G) :
    LinearMap.funLeft (ZMod 2) (ZMod 2) (tvd z u) (br a C x y) =
      br a C (x + u x • z) (y + u y • z) := by
  unfold br
  rw [map_add, map_add, sq_tvd hz hu, sq_tvd hz hu,
    sq_tvd hz hu]
  congr 3
  simp only [map_add, add_smul]; abel

include hC in
theorem br_mem {x y : G} (hx : x ∈ C) (hy : y ∈ C) : br a C x y ∈ Bsp a C := by
  have hR := hC.conn hx hy
  induction hR with
  | refl => rw [br_self]; exact (Bsp a C).zero_mem
  | tail hxy he ih =>
    rename_i y' z
    have hy'C : y' ∈ C := hC.closedR hx hxy
    have hzC : z ∈ C := hC.closed hy'C he
    have ih' := ih hy'C
    obtain ⟨-, -, -, u, hu, huy⟩ := hC.symm_edge hy'C hzC he
    rcases zmod2_cases (u x) with hux | hux
    · have := B_tvd hC hzC hu ⟨_, ih', rfl⟩
      rw [br_tvd hzC hu, hux, huy, zero_smul, add_zero, one_smul, br_add_right] at this
      have h2 := (Bsp a C).sub_mem this ih'
      rwa [add_sub_cancel_left] at h2
    · exact br_mem_of_edge hC hx hzC ⟨(hC.supp hzC).1, (hC.supp hzC).2, (hC.supp hx).1, u, hu, hux⟩

/-- The rank of `C` modulo `T_C`. -/
def hdim (a : G → ℤ) (C : Finset G) : ℕ :=
  finrank (ZMod 2) (Submodule.map (T a C).mkQ (Submodule.span (ZMod 2) (C : Set G)))

include hC in
/-- Formula (7): the number of fibres is at least `h(h+1)/2`. -/
theorem choose_le_card_image : (hdim a C + 1).choose 2 ≤ (C.image (sq a C)).card := by
  set W := G ⧸ T a C
  set s : Set W := (T a C).mkQ '' (C : Set G)
  obtain ⟨b, hbs, hbspan, hbli⟩ := exists_linearIndependent (ZMod 2) s
  have hbli' : LinearIndepOn (ZMod 2) id b := hbli
  let _ : Fintype b := Fintype.ofFinite b
  have hcard : Fintype.card b = hdim a C := by
    unfold hdim
    rw [Submodule.map_span]
    change Fintype.card b = finrank (ZMod 2) (Submodule.span (ZMod 2) s)
    rw [← hbspan, finrank_span_set_eq_card hbli', Set.toFinset_card]
  let B' := Basis.extend hbli'
  let idx : b → (hbli'.extend (Set.subset_univ b)) := fun i => ⟨i.1, hbli'.subset_extend _ i.2⟩
  have hB'idx : ∀ i, B' (idx i) = i.1 := fun i => Basis.extend_apply_self hbli' (idx i)
  have hidx : Function.Injective idx := fun i j h => Subtype.ext (by simpa [idx] using congrArg Subtype.val h)
  let αs : b → V := fun i => (B'.coord (idx i)) ∘ₗ (T a C).mkQ
  have hxs : ∀ i : b, ∃ x ∈ C, (T a C).mkQ x = i.1 := by
    intro i
    obtain ⟨x, hx, he⟩ := hbs i.2
    exact ⟨x, hx, he⟩
  choose xs hxsC hxsq using hxs
  have hαA : ∀ i, InA a C (αs i) := by
    intro i t ht
    have : (T a C).mkQ t = 0 := (Submodule.Quotient.mk_eq_zero _).mpr ht
    simp only [αs, LinearMap.coe_comp, Function.comp_apply, this, map_zero]
  have hαx : ∀ i j : b, αs i (xs j) = if i = j then 1 else 0 := by
    intro i j
    simp only [αs, LinearMap.coe_comp, Function.comp_apply]
    rw [hxsq j, ← hB'idx j, Basis.coord_apply, Basis.repr_self, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · rw [ite_eq_right (fun h' => h (hidx h').symm), ite_eq_right h]
  -- the family indexed by unordered pairs
  let F : Sym2 b → (V × V → ZMod 2) := Sym2.lift ⟨fun i j => if i = j then sq a C (xs i) else br a C (xs i) (xs j),
    fun i j => by
      by_cases h : i = j
      · subst h; rfl
      · show (if i = j then sq a C (xs i) else br a C (xs i) (xs j)) =
          (if j = i then sq a C (xs j) else br a C (xs j) (xs i))
        rw [ite_eq_right h, ite_eq_right (Ne.symm h), br_comm]⟩
  have hFmem : ∀ s, F s ∈ Bsp a C := by
    intro s
    induction s using Sym2.ind with
    | _ i j =>
      simp only [F, Sym2.lift_mk]
      split_ifs
      · exact sq_mem_B (hxsC i)
      · exact br_mem hC (hxsC i) (hxsC j)
  have heval : ∀ (s : Sym2 b) (k l : b), F s (αs k, αs l) = if s = s(k, l) then 1 else 0 := by
    intro s k l
    induction s using Sym2.ind with
    | _ i j =>
      simp only [F, Sym2.lift_mk]
      have prod0 : ∀ p q r t : b, ¬ (p = q ∧ r = t) →
          (if p = q then (1 : ZMod 2) else 0) * (if r = t then 1 else 0) = 0 := by
        intro p q r t h
        by_cases h1 : p = q
        · rw [ite_eq_left h1, ite_eq_right (fun h2 => h ⟨h1, h2⟩)]; ring
        · rw [ite_eq_right h1]; ring
      by_cases hij : i = j
      · subst hij
        rw [ite_eq_left rfl]
        simp only [sq]
        rw [ite_eq_left ⟨hαA k, hαA l⟩, hαx, hαx]
        by_cases hA : k = i ∧ l = i
        · obtain ⟨rfl, rfl⟩ := hA; simp
        · rw [prod0 _ _ _ _ hA, ite_eq_right]
          rw [Sym2.eq_iff]
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hA ⟨rfl, rfl⟩
      · rw [ite_eq_right hij, br_apply, ite_eq_left ⟨hαA k, hαA l⟩]
        simp only [hαx]
        by_cases hA : k = i ∧ l = j
        · obtain ⟨rfl, rfl⟩ := hA
          rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Ne.symm hij), ite_eq_left rfl]; ring
        · by_cases hB : k = j ∧ l = i
          · obtain ⟨rfl, rfl⟩ := hB
            rw [ite_eq_right hij, ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (Sym2.eq_swap)]; ring
          · rw [prod0 _ _ _ _ hA, prod0 _ _ _ _ hB, ite_eq_right]
            · ring
            rw [Sym2.eq_iff]
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hA ⟨rfl, rfl⟩
            · exact hB ⟨rfl, rfl⟩
  have hli : LinearIndependent (ZMod 2) F := by
    rw [Fintype.linearIndependent_iff]
    intro g hg s
    induction s using Sym2.ind with
    | _ k l =>
      have := congrFun hg (αs k, αs l)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, heval, Pi.zero_apply, mul_ite, mul_one,
        mul_zero] at this
      rw [Finset.sum_ite_eq'] at this
      simpa using this
  let FB : Sym2 b → Bsp a C := fun s => ⟨F s, hFmem s⟩
  have hliB : LinearIndependent (ZMod 2) FB := LinearIndependent.of_comp (Bsp a C).subtype hli
  have h1 := hliB.fintype_card_le_finrank
  rw [Sym2.card, hcard] at h1
  have h2 : finrank (ZMod 2) (Bsp a C) ≤ (C.image (sq a C)).card := finrank_span_finset_le_card _
  exact le_trans h1 h2

theorem card_image_sq_mul_le : (C.image (sq a C)).card * (fs (T a C)).card ≤ C.card :=
  stable_card (T a C) C (sq a C) (fun x _ t ht => ht.2 x ‹_›) (fun x _ t ht => sq_add_T ht)

end PlateauedFourierRank
