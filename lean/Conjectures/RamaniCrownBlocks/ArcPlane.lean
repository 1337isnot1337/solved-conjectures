import Conjectures.RamaniCrownBlocks.Arc
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Ten lines in general position in a plane of order eight

Every pair built from ten lines of a plane of order eight with no three concurrent is a block of
64 edges with a minimum five-fold transversal of 37 points. Such lines exist in the plane over the
field of eight elements. The file also records that a projective plane of every prime power order
exists.
-/

open Finset Configuration

namespace RamaniCrownBlocks

section Spec

variable {P L : Type*} [Fintype P] [Fintype L] [Membership P L] [ProjectivePlane P L]
  [DecidableEq P]

open Classical in
omit [Fintype L] [ProjectivePlane P L] in
/-- Incidences between the points of a line and a set of lines. -/
lemma sum_lines_through (D : Finset L) (l : L) :
    ∑ p ∈ lineSet P l, #{l' ∈ D | p ∈ l'} = ∑ l' ∈ D, #(lineSet P l' ∩ lineSet P l) := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun l' _ => ?_
  rw [← card_filter]
  congr 1
  ext p
  simp [and_comm]

variable {D : Finset L} {F : L}

open Classical in
/-- The block and transversal from ten lines, no three concurrent, in a plane of order eight. -/
lemma arc_spec (ho : ProjectivePlane.order P L = 8) (hD : #D = 10)
    (h3 : ∀ p : P, #{l ∈ D | p ∈ l} ≤ 2) (hF : F ∈ D) :
    IsBlock (8 + 1) (arcBlock P D F) ∧ IsTransversal 5 (arcBlock P D F) (arcSet P D F) ∧
      #(arcBlock P D F) = 64 ∧ #(arcSet P D F) = 37 := by
  have hline : ∀ l : L, #(lineSet P l) = 9 := fun l => by rw [card_lineSet, ho]
  -- every point on a member of `D` is on exactly two of them
  have htwo : ∀ l ∈ D, ∀ p ∈ lineSet P l, #{l' ∈ D | p ∈ l'} = 2 := by
    intro l hl
    refine (sum_eq_sum_iff_of_le fun p _ => h3 p).1 ?_
    rw [sum_lines_through, ← add_sum_erase _ _ hl, inter_self, hline,
      sum_congr rfl fun l' hl' => card_lineSet_inter (P := P) (ne_of_mem_erase hl'), sum_const,
      sum_const, hline, card_erase_of_mem hl, hD]
    rfl
  have hval : ∀ p : P, #{l ∈ D | p ∈ l} = if #{l ∈ D | p ∈ l} = 2 then 2 else 0 := by
    intro p
    split_ifs with h
    · exact h
    · by_contra h0
      obtain ⟨l, hl⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
      rw [mem_filter] at hl
      exact h (htwo l hl.1 p (mem_lineSet.2 hl.2))
  have hcompl : ∀ p, p ∉ arcSet P D F ↔ #{l ∈ D | p ∈ l} = 2 ∧ p ∉ F := by
    intro p
    rw [mem_arcSet, not_not]
    constructor
    · rintro ⟨l, hl, l', hl', hlF, hlF', hne, hp, hp'⟩
      have hge : 1 < #{l ∈ D | p ∈ l} := one_lt_card.2
        ⟨l, mem_filter.2 ⟨hl, hp⟩, l', mem_filter.2 ⟨hl', hp'⟩, hne⟩
      refine ⟨le_antisymm (h3 p) hge, fun hpF => ?_⟩
      have : 2 < #{l ∈ D | p ∈ l} := two_lt_card.2 ⟨l, mem_filter.2 ⟨hl, hp⟩, l',
        mem_filter.2 ⟨hl', hp'⟩, F, mem_filter.2 ⟨hF, hpF⟩, hne, hlF, hlF'⟩
      exact absurd (h3 p) (by omega)
    · rintro ⟨h, hpF⟩
      obtain ⟨l, hl, l', hl', hne⟩ := one_lt_card.1 (by omega : 1 < #{l ∈ D | p ∈ l})
      rw [mem_filter] at hl hl'
      exact ⟨l, hl.1, l', hl'.1, by rintro rfl; exact hpF hl.2, by rintro rfl; exact hpF hl'.2,
        hne, hl.2, hl'.2⟩
  have hFsub : lineSet P F ⊆ arcSet P D F := fun p hp => by
    by_contra h
    exact ((hcompl p).1 h).2 (mem_lineSet.1 hp)
  -- there are 45 intersection points, nine of them on `F`
  have h45 : #{p : P | #{l ∈ D | p ∈ l} = 2} = 45 := by
    have h1 := sum_card_inter (D.image (lineSet P)) univ
    have h4 : ∀ p : P, #{E ∈ D.image (lineSet P) | p ∈ E} = #{l ∈ D | p ∈ l} := fun p => by
      rw [filter_image, card_image_of_injective _ lineSet_injective]; simp
    rw [sum_congr rfl fun p _ => (h4 p).trans (hval p), ← sum_filter, sum_const,
      sum_image fun _ _ _ _ h => lineSet_injective h, sum_congr rfl fun l _ => by
        rw [inter_univ, hline], sum_const, hD, smul_eq_mul, smul_eq_mul] at h1
    omega
  have hset : ({p | #{l ∈ D | p ∈ l} = 2} : Finset P) \ lineSet P F = (arcSet P D F)ᶜ := by
    ext p
    rw [mem_compl, hcompl, mem_sdiff, mem_lineSet]
    simp
  have hFtwo : lineSet P F ⊆ ({p | #{l ∈ D | p ∈ l} = 2} : Finset P) := fun p hp =>
    mem_filter.2 ⟨mem_univ _, htwo F hF p hp⟩
  have hcardP : Fintype.card P = 73 := by rw [ProjectivePlane.card_points P L, ho]; rfl
  have hcardL : Fintype.card L = 73 := by rw [ProjectivePlane.card_lines P L, ho]; rfl
  have hB : #(arcSet P D F) = 37 := by
    have h1 := card_sdiff_add_card_eq_card hFtwo
    rw [hset, card_compl, hcardP, hline, h45] at h1
    have h4 := card_le_univ (arcSet P D F)
    omega
  have hlines : ({l | l ∉ D ∨ l = F} : Finset L) = (D.erase F)ᶜ := by
    ext l; simp [or_comm]
  have hcard : #(arcBlock P D F) = 64 := by
    have h1 : arcBlock P D F = ((D.erase F)ᶜ).image (lineSet P) := by
      ext E; rw [mem_arcBlock, ← hlines]; simp
    rw [h1, card_image_of_injective _ lineSet_injective, card_compl, hcardL,
      card_erase_of_mem hF, hD]
  have hblock : IsBlock (8 + 1) (arcBlock P D F) := by
    have h1 := isBlock_lines (P := P) (A := ({l | l ∉ D ∨ l = F} : Finset L))
      ⟨F, by simp⟩
    rw [ho] at h1
    convert h1
    ext E; simp [mem_arcBlock]
  refine ⟨hblock, ⟨fun p _ => ?_, fun E hE => ?_⟩, hcard, hB⟩
  · -- every point lies on a line outside `D`
    obtain ⟨l, hl⟩ : ∃ l : L, p ∈ l ∧ l ∉ D := by
      by_contra! hc
      have h1 := card_lines_through (L := L) p
      have h4 : ({l : L | p ∈ l} : Finset L) ⊆ {l ∈ D | p ∈ l} := fun l hl => by
        have := (mem_filter.1 hl).2
        exact mem_filter.2 ⟨hc l this, this⟩
      have h5 := (card_le_card h4).trans (h3 p)
      omega
    exact mem_points.2 ⟨_, mem_arcBlock.2 ⟨l, .inl hl.2, rfl⟩, mem_lineSet.2 hl.1⟩
  · obtain ⟨l, hl, rfl⟩ := mem_arcBlock.1 hE
    by_cases hlF : l = F
    · rw [hlF, inter_eq_left.2 hFsub, hline]; omega
    · have hlD := hl.resolve_right hlF
      have h1 := sum_lines_through (P := P) D l
      rw [sum_congr rfl fun l' hl' => card_lineSet_inter (P := P) (l := l') (l' := l)
        (by rintro rfl; exact hlD hl'), sum_const, hD, sum_congr rfl fun p _ => hval p,
        ← sum_filter, sum_const, smul_eq_mul, smul_eq_mul] at h1
      have h4 : (lineSet P l) \ arcSet P D F =
          {p ∈ lineSet P l | #{l ∈ D | p ∈ l} = 2} \ (lineSet P F ∩ lineSet P l) := by
        ext p
        rw [mem_sdiff, hcompl, mem_sdiff, mem_filter, mem_inter, mem_lineSet, mem_lineSet]
        tauto
      have h5 : lineSet P F ∩ lineSet P l ⊆ {p ∈ lineSet P l | #{l ∈ D | p ∈ l} = 2} :=
        fun p hp => by
          rw [mem_inter] at hp
          exact mem_filter.2 ⟨hp.2, htwo F hF p hp.1⟩
      have h6 := card_sdiff_add_card_eq_card h5
      rw [← h4, card_lineSet_inter (Ne.symm hlF)] at h6
      have h7 := card_inter_add_card_sdiff (lineSet P l) (arcSet P D F)
      rw [hline] at h7
      omega

end Spec

universe u

/-- An arc pair consists of a block with 64 edges and a minimum five-fold transversal with 37
points. -/
theorem IsArcPair.spec {V : Type u} [DecidableEq V] {G : Finset (Finset V)} {B : Finset V}
    (hp : IsArcPair G B) :
    IsBlock (8 + 1) G ∧ IsMinTransversal 5 G B ∧ #G = 64 ∧ #B = 37 := by
  classical
  obtain ⟨P, L, _, _, _, _, D, F, f, ho, hD, h3, hF, rfl, rfl⟩ := hp
  obtain ⟨h1, h2, h4, h5⟩ := arc_spec ho hD h3 hF
  refine ⟨h1.relabel f, IsMinTransversal.relabel ⟨h2, fun C hC => ?_⟩ f,
    by rw [card_relabel, h4], by rw [card_map, h5]⟩
  obtain ⟨C', hC'⟩ := h1.exists_min (h := 5) (by omega)
  refine le_trans ?_ (hC'.2 C hC)
  by_contra! hlt
  have h6 := lower_bound h1 hC' (by omega) (by omega) (by rw [h4]; omega)
  omega

/-! ### Desarguesian planes -/

section Field

variable (K : Type u) [Field K] [Fintype K] [DecidableEq K]

noncomputable instance : Fintype (Projectivization K (Fin 3 → K)) := Fintype.ofFinite _

lemma order_field : ProjectivePlane.order (Projectivization K (Fin 3 → K))
    (Projectivization K (Fin 3 → K)) = Fintype.card K := by
  have h1 := ProjectivePlane.card_points (Projectivization K (Fin 3 → K))
    (Projectivization K (Fin 3 → K))
  have h2 := Projectivization.card_of_finrank K (Fin 3 → K) (n := 3) (by simp)
  rw [Nat.card_eq_fintype_card, h1, Nat.card_eq_fintype_card] at h2
  simp only [sum_range_succ, sum_range_zero] at h2
  nlinarith

end Field

/-- There is a projective plane of order `q`, that is, some finite projective plane in the sense
of Mathlib has order `q`. -/
def PlaneExists (q : ℕ) : Prop :=
  ∃ (P L : Type) (_ : Fintype P) (_ : Fintype L) (_ : Membership P L) (_ : ProjectivePlane P L),
    ProjectivePlane.order P L = q

theorem planeExists_of_isPrimePow {q : ℕ} (hq : IsPrimePow q) : PlaneExists q := by
  classical
  obtain ⟨p, n, hp, hn, rfl⟩ := (isPrimePow_nat_iff _).1 hq
  have : Fact p.Prime := ⟨hp⟩
  have : Fintype (GaloisField p n) := Fintype.ofFinite _
  refine ⟨Projectivization (GaloisField p n) (Fin 3 → GaloisField p n),
    Projectivization (GaloisField p n) (Fin 3 → GaloisField p n), inferInstance, inferInstance,
    inferInstance, inferInstance, (order_field (GaloisField p n)).trans ?_⟩
  rw [← Nat.card_eq_fintype_card, GaloisField.card p n hn.ne']

section Eight

variable {K : Type u} [Field K]

/-- Coordinates of the ten lines: `Y = 0`, `Z = 0`, and `X + a Y + a² Z = 0` for `a` in the
field. -/
def arcVec : Option (Option K) → Fin 3 → K
  | none => ![0, 1, 0]
  | some none => ![0, 0, 1]
  | some (some a) => ![1, a, a ^ 2]

lemma arcVec_ne (i : Option (Option K)) : arcVec i ≠ 0 := by
  intro h
  rcases i with _ | _ | a
  · simpa [arcVec] using congrFun h 1
  · simpa [arcVec] using congrFun h 2
  · simpa [arcVec] using congrFun h 0

/-- The ten lines as points of the dual plane. -/
def arcLine (i : Option (Option K)) : Projectivization K (Fin 3 → K) :=
  Projectivization.mk K (arcVec i) (arcVec_ne i)

lemma arcLine_injective : Function.Injective (arcLine (K := K)) := by
  intro i j h
  rw [arcLine, arcLine, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  have h2 := congrFun hc 2
  rcases i with _ | _ | a <;> rcases j with _ | _ | b <;> simp [arcVec] at h0 h1 h2 ⊢
  · subst h0; simp at h1
  · subst h0; simp at h2
  · subst h0; simpa using h1.symm

variable [Fintype K] [DecidableEq K]

lemma arc_concurrent [CharP K 2] {x y z : K} (h : ¬(x = 0 ∧ y = 0 ∧ z = 0)) :
    #{i : Option (Option K) | ![x, y, z] ⬝ᵥ arcVec i = 0} ≤ 2 := by
  rw [card_filter, Fintype.sum_option, Fintype.sum_option, ← card_filter]
  simp only [arcVec, Matrix.vec3_dotProduct, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, mul_zero, mul_one, zero_add, add_zero]
  by_cases hy : y = 0
  · by_cases hz : z = 0
    · have hx : x ≠ 0 := fun hx => h ⟨hx, hy, hz⟩
      simp [hy, hz, hx]
    · have h1 : #{a : K | x + y * a + z * a ^ 2 = 0} ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and, hy, zero_mul, add_zero] at ha hb
        have h3 : z * (a - b) ^ 2 = 0 := by
          have h4 : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
          linear_combination ha - hb + (z * b ^ 2 - z * a * b) * h4
        exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1
          ((mul_eq_zero.1 h3).resolve_left hz))
      simp only [hy, hz, ite_true, ite_false] at *
      omega
  · by_cases hz : z = 0
    · have h1 : #{a : K | x + y * a + z * a ^ 2 = 0} ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        simp only [mem_filter, mem_univ, true_and, hz, zero_mul, add_zero] at ha hb
        exact mul_left_cancel₀ hy (by linear_combination ha - hb)
      simp only [hy, hz, ite_true, ite_false] at *
      omega
    · have h1 : #{a : K | x + y * a + z * a ^ 2 = 0} ≤ 2 := by
        by_contra! hc
        obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.1 hc
        simp only [mem_filter, mem_univ, true_and] at ha hb hc
        have h3 : y + (a + b) * z = 0 := mul_left_cancel₀ (sub_ne_zero.2 hab)
          (by linear_combination ha - hb)
        have h4 : y + (a + c) * z = 0 := mul_left_cancel₀ (sub_ne_zero.2 hac)
          (by linear_combination ha - hc)
        exact hz (mul_left_cancel₀ (sub_ne_zero.2 hbc) (by linear_combination h3 - h4))
      simp only [hy, hz, ite_false]
      omega

end Eight

/-- An arc pair exists on the natural numbers. -/
theorem exists_isArcPair : ∃ (G : Finset (Finset ℕ)) (B : Finset ℕ), IsArcPair G B := by
  classical
  let K := GaloisField 2 3
  have : Fintype K := Fintype.ofFinite _
  have hK : Fintype.card K = 8 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 3 (by omega)]; rfl
  let D : Finset (Projectivization K (Fin 3 → K)) := univ.map ⟨arcLine, arcLine_injective⟩
  obtain ⟨f⟩ : Nonempty (Projectivization K (Fin 3 → K) ↪ ℕ) :=
    ⟨(Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding⟩
  refine ⟨_, _, Projectivization K (Fin 3 → K), Projectivization K (Fin 3 → K), inferInstance,
    inferInstance, inferInstance, inferInstance, D, arcLine none, f, (order_field K).trans hK,
    ?_, fun p => ?_, mem_map_of_mem _ (mem_univ _), rfl, rfl⟩
  · rw [card_map, card_univ, Fintype.card_option, Fintype.card_option, hK]
  · induction p using Projectivization.ind with | h v hv => ?_
    have h1 : v = ![v 0, v 1, v 2] := by ext i; fin_cases i <;> rfl
    have h2 := arc_concurrent (K := K) (x := v 0) (y := v 1) (z := v 2) (by
      rintro ⟨h3, h4, h5⟩
      exact hv (by ext i; fin_cases i <;> simpa))
    rw [filter_map, card_map]
    rw [← h1] at h2
    convert h2 using 3
    exact Projectivization.orthogonal_mk _ _

end RamaniCrownBlocks
