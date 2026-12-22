import Conjectures.PermExpandersAbelian
import Conjectures.PermExpandersGroupTools
import Conjectures.PermExpandersTools

/-!
# Synchronizing Many Groups (`synchronization.md`)

Complete formalization of `results/permutation-group-expanders/synchronization.md`:
1. **Orthogonal coordinate-slice decomposition on `L²₀(∏ i, Q i)`** (no irreducibles needed!):
   telescoping along the normal tail chain `tailSubgroup k = {g | ∀ i < k, g i = 1}` decomposes
   `L²₀(∏ i, Q i)` into `Q`-invariant pairwise-orthogonal subspaces `V_i` on which coordinate
   subgroup `i` has zero mean.
2. **Direct product synchronization (`synchronization.md` §1):**
   `direct_product_sync` combines row lists of length `d` (bias `≤ 3/4`) across `b` factors
   into a good list for `∏ i, Q i` of length `O(d * W)` using `AbelianBiasProvider` (discharged
   unconditionally via `abelianBiasProvider_64`).
3. **Subgroup synchronization (`synchronization.md` §§2–3):**
   `sync_subdirect_product` proves that any finite group `U` with `b ≥ 1` surjective projections
   `π_i : U →* P_i` (`⨅ ker π_i = ⊥`, `Nat.log 2 |P_i| ≤ L`, `L ≥ 1`) has a good list of length
   `≤ syncConst * b * (1 + L) ^ syncExp`, linear in `b` and polynomial in `1 + L`!
-/

namespace PermExpanders

open scoped BigOperators Classical

section DirectProductSync

/-- Subgroup of `∀ i : Fin b, Q i` fixing all coordinates `< k`. -/
def tailSubgroup {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] (k : Fin (b + 1)) :
    Subgroup (∀ i : Fin b, Q i) where
  carrier := {g | ∀ i : Fin b, i.1 < k.1 → g i = 1}
  mul_mem' {a c} ha hc i hi := by simp [ha i hi, hc i hi]
  one_mem' i _ := rfl
  inv_mem' {a} ha i hi := by simp [ha i hi]

instance tailSubgroup_normal {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] (k : Fin (b + 1)) :
    (tailSubgroup Q k).Normal where
  conj_mem a ha g i hi := by simp [ha i hi]

/-- Subgroup of `∀ i : Fin b, Q i` supported solely in coordinate `i`. -/
def coordSubgroup {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] (i : Fin b) :
    Subgroup (∀ j : Fin b, Q j) where
  carrier := {g | ∀ j : Fin b, j ≠ i → g j = 1}
  mul_mem' {a c} ha hc j hj := by simp [ha j hj, hc j hj]
  one_mem' j _ := rfl
  inv_mem' {a} ha j hj := by simp [ha j hj]

/-- Embedding of `Q i` into `coordSubgroup Q i` via `Pi.mulSingle i`. -/
def coordEquiv {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] (i : Fin b) :
    Q i ≃* coordSubgroup Q i where
  toFun q := ⟨Pi.mulSingle i q, fun j hj => Pi.mulSingle_eq_of_ne hj q⟩
  invFun g := g.1 i
  left_inv q := by simp
  right_inv g := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj, g.2 j hj]
  map_mul' q₁ q₂ := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Pi.mulSingle_eq_of_ne hj]

/-- Orthogonal coordinate slice `slice Q i f = P_{i+1} f - P_i f` on `∏ i, Q i`. -/
noncomputable def coordSlice {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)]
    (i : Fin b) (f : (∀ j : Fin b, Q j) → ℝ) : (∀ j : Fin b, Q j) → ℝ := by
  classical
  exact fun x =>
    projInv (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f x -
    projInv (tailSubgroup Q ⟨i.1, by omega⟩) f x

lemma tailSubgroup_antitone {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)]
    {k₁ k₂ : Fin (b + 1)} (h : k₁.1 ≤ k₂.1) :
    tailSubgroup Q k₂ ≤ tailSubgroup Q k₁ :=
  fun _ hg i hi => hg i (lt_of_lt_of_le hi h)

lemma tailSubgroup_zero {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] :
    tailSubgroup Q 0 = ⊤ := by
  ext g
  simp [tailSubgroup]

lemma tailSubgroup_last {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] :
    tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩ = ⊥ := by
  ext g
  simp only [tailSubgroup, Subgroup.mem_mk, Subgroup.mem_bot]
  constructor
  · intro h; ext i; exact h i i.isLt
  · rintro rfl i _; rfl

/-- On any `tailSubgroup (i+1)`-invariant function, averaging over `coordSubgroup i`
equals averaging over `tailSubgroup i` (because `tailSubgroup i = coordSubgroup i × tailSubgroup (i+1)`). -/
lemma projInv_coordSubgroup_eq_tailSubgroup {b : ℕ} (Q : Fin b → Type*)
    [∀ i, Group (Q i)] [∀ i, Fintype (Q i)] (i : Fin b)
    (h : (∀ j : Fin b, Q j) → ℝ)
    (hinv : ∀ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩, ∀ x, h ((t : ∀ j, Q j) * x) = h x) :
    projInv (coordSubgroup Q i) h = projInv (tailSubgroup Q ⟨i.1, by omega⟩) h := by
  classical
  -- Bijection `coordSubgroup Q i × tailSubgroup Q (i+1) ≃ tailSubgroup Q i` via `(c, t) ↦ c * t`.
  let e : coordSubgroup Q i × tailSubgroup Q ⟨i.1 + 1, by omega⟩ ≃
      tailSubgroup Q ⟨i.1, by omega⟩ :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, fun j hj => by
        have h1 : p.1.1 j = 1 := p.1.2 j (fun hje => by rw [hje] at hj; dsimp at hj; omega)
        have h2 : p.2.1 j = 1 := p.2.2 j (by dsimp at hj ⊢; omega)
        simp [h1, h2]⟩
      invFun := fun g =>
        (⟨Pi.mulSingle i (g.1 i), fun j hj => Pi.mulSingle_eq_of_ne hj _⟩,
         ⟨fun j => if j = i then 1 else g.1 j, fun j hj => by
           by_cases hji : j = i
           · simp [hji]
           · simp only [hji, ↓reduceIte]
             exact g.2 j (by have : j.1 ≠ i.1 := fun h => hji (Fin.ext h); dsimp at hj ⊢; omega)⟩)
      left_inv := fun ⟨c, t⟩ => by
        ext j
        · by_cases hji : j = i
          · subst hji; simp [t.2 j (by dsimp; omega)]
          · simp [Pi.mulSingle_eq_of_ne hji, c.2 j hji]
        · by_cases hji : j = i
          · subst hji; simp [t.2 j (by dsimp; omega)]
          · simp [hji, c.2 j hji]
      right_inv := fun g => by
        ext j
        by_cases hji : j = i
        · subst hji; simp
        · simp [hji] }
  have hcard : Fintype.card (tailSubgroup Q ⟨i.1, by omega⟩) =
      Fintype.card (coordSubgroup Q i) * Fintype.card (tailSubgroup Q ⟨i.1 + 1, by omega⟩) := by
    rw [← Fintype.card_prod]
    exact (Fintype.card_congr e).symm
  ext x
  unfold projInv
  rw [← Fintype.sum_equiv e (fun p => h ((e p : ∀ j, Q j) * x))
    (fun g => h ((g : ∀ j, Q j) * x)) (fun _ => rfl), Fintype.sum_prod_type]
  have hterm : ∀ c : coordSubgroup Q i,
      ∑ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩, h ((c.1 * t.1) * x) =
        (Fintype.card (tailSubgroup Q ⟨i.1 + 1, by omega⟩) : ℝ) * h (c.1 * x) := by
    intro c
    have hinner : ∀ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩, h ((c.1 * t.1) * x) = h (c.1 * x) := by
      intro t
      have hcomm : c.1 * t.1 = t.1 * c.1 := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [t.2 j (by dsimp; omega)]
        · simp [c.2 j hji]
      rw [hcomm, mul_assoc]
      exact hinv t (c.1 * x)
    simp [hinner, Finset.sum_const, nsmul_eq_mul]
  change (∑ c : coordSubgroup Q i, h (c.1 * x)) / (Fintype.card (coordSubgroup Q i) : ℝ) =
    (∑ c : coordSubgroup Q i, ∑ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩, h ((c.1 * t.1) * x)) /
      (Fintype.card (tailSubgroup Q ⟨i.1, by omega⟩) : ℝ)
  simp_rw [hterm, ← Finset.mul_sum, hcard, Nat.cast_mul]
  have hne : (Fintype.card (tailSubgroup Q ⟨i.1 + 1, by omega⟩) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hne]

/-- Key properties of `coordSlice Q i f`: telescoping sum, pairwise orthogonality,
commutation with `cayleyAvg`, and zero mean on `coordSubgroup Q i`. -/
lemma coordSlice_props {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)]
    (f : (∀ j : Fin b, Q j) → ℝ) (hf : IsZeroMean f) :
    (∀ x, f x = ∑ i : Fin b, coordSlice Q i f x) ∧
    (∀ i j : Fin b, i ≠ j → innerProd (coordSlice Q i f) (coordSlice Q j f) = 0) ∧
    (∀ i : Fin b, projPerp (coordSubgroup Q i) (coordSlice Q i f) = coordSlice Q i f) ∧
    (∀ {m : ℕ} (T : Fin m → (∀ j : Fin b, Q j)) (i : Fin b),
      cayleyAvg T (coordSlice Q i f) = coordSlice Q i (cayleyAvg T f)) := by
  classical
  have hP0 : ∀ x, projInv (tailSubgroup Q 0) f x = 0 := by
    intro x
    unfold projInv
    have hsum : ∑ g : tailSubgroup Q 0, f (g.1 * x) = 0 := by
      let e : tailSubgroup Q 0 ≃ (∀ j : Fin b, Q j) :=
        { toFun := fun g => g.1 * x
          invFun := fun y => ⟨y * x⁻¹, by rw [tailSubgroup_zero]; trivial⟩
          left_inv := fun g => by ext; simp
          right_inv := fun y => by simp }
      rw [Fintype.sum_equiv e (fun g => f (g.1 * x)) f (fun _ => rfl)]
      exact hf
    simp [hsum]
  have hPb : ∀ x, projInv (tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩) f x = f x := by
    intro x
    unfold projInv
    have hmem_one : ∀ g : tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩, g = 1 := fun g =>
      Subtype.ext (Subgroup.mem_bot.mp (tailSubgroup_last Q ▸ g.2))
    have hcard1 : Fintype.card (tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩) = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨1, hmem_one⟩
    have hsum : ∑ g : tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩, f (g.1 * x) = f x := by
      rw [Finset.sum_eq_single (1 : tailSubgroup Q ⟨b, Nat.lt_succ_self b⟩)]
      · simp
      · intro g _ hne; exact absurd (hmem_one g) hne
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum, hcard1]; simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Telescoping sum: `∑ i : Fin b, (P_{i+1} f x - P_i f x) = P_b f x - P_0 f x = f x`.
    intro x
    have htele : ∀ k : ℕ, (hk : k ≤ b) →
        ∑ i ∈ Finset.range k,
          (if hi : i < b then
            projInv (tailSubgroup Q ⟨i + 1, by omega⟩) f x -
            projInv (tailSubgroup Q ⟨i, by omega⟩) f x
          else 0) =
        projInv (tailSubgroup Q ⟨k, by omega⟩) f x - projInv (tailSubgroup Q 0) f x := by
      intro k
      induction k with
      | zero =>
        intro _
        simp only [Finset.range_zero, Finset.sum_empty]
        change 0 = projInv (tailSubgroup Q 0) f x - projInv (tailSubgroup Q 0) f x
        ring
      | succ k ihk =>
        intro hk
        rw [Finset.sum_range_succ, ihk (by omega)]
        have hlt : k < b := by omega
        simp only [hlt, ↓reduceDIte]
        ring
    have hrange : ∑ i : Fin b, coordSlice Q i f x =
        ∑ i ∈ Finset.range b,
          (if hi : i < b then
            projInv (tailSubgroup Q ⟨i + 1, by omega⟩) f x -
            projInv (tailSubgroup Q ⟨i, by omega⟩) f x
          else 0) := by
      rw [← Fin.sum_univ_eq_sum_range (fun i =>
        if hi : i < b then
          projInv (tailSubgroup Q ⟨i + 1, by omega⟩) f x -
          projInv (tailSubgroup Q ⟨i, by omega⟩) f x
        else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [coordSlice, i.isLt]
    rw [hrange, htele b le_rfl, hPb x, hP0 x, sub_zero]
  · -- Pairwise orthogonality for `i ≠ j`.
    have horth_lt : ∀ i j : Fin b, i.1 < j.1 →
        innerProd (coordSlice Q i f) (coordSlice Q j f) = 0 := by
      intro i j hij
      let Hi1 := tailSubgroup Q ⟨i.1 + 1, by omega⟩
      let Hi := tailSubgroup Q ⟨i.1, by omega⟩
      let Hj1 := tailSubgroup Q ⟨j.1 + 1, by omega⟩
      let Hj := tailSubgroup Q ⟨j.1, by omega⟩
      have hHj_le_Hi1 : Hj ≤ Hi1 := tailSubgroup_antitone Q (by dsimp; omega)
      have hHj1_le_Hj : Hj1 ≤ Hj := tailSubgroup_antitone Q (by dsimp; omega)
      have hHj_le_Hi : Hj ≤ Hi := tailSubgroup_antitone Q (by dsimp; omega)
      have hinner_le : ∀ {A B : Subgroup (∀ l, Q l)} [Fintype A] [Fintype B], A ≤ B →
          innerProd (projInv B f) (projInv A f) = innerProd (projInv B f) f := by
        intro A B _ _ hAB
        have h := innerProd_projInv_left A (projInv B f) f
        rw [projInv_of_le hAB f] at h
        exact h.symm
      have h1 : innerProd (projInv Hi1 f) (coordSlice Q j f) = 0 := by
        change innerProd (projInv Hi1 f) (fun x => projInv Hj1 f x - projInv Hj f x) = 0
        rw [innerProd_sub_right, hinner_le (hHj1_le_Hj.trans hHj_le_Hi1),
          hinner_le hHj_le_Hi1, sub_self]
      have h2 : innerProd (projInv Hi f) (coordSlice Q j f) = 0 := by
        change innerProd (projInv Hi f) (fun x => projInv Hj1 f x - projInv Hj f x) = 0
        rw [innerProd_sub_right, hinner_le (hHj1_le_Hj.trans hHj_le_Hi),
          hinner_le hHj_le_Hi, sub_self]
      change innerProd (fun x => projInv Hi1 f x - projInv Hi f x) (coordSlice Q j f) = 0
      rw [innerProd_comm, innerProd_sub_right, innerProd_comm _ (projInv Hi1 f),
        innerProd_comm _ (projInv Hi f), h1, h2, sub_zero]
    intro i j hij
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
    · exact horth_lt i j hlt
    · rw [innerProd_comm]; exact horth_lt j i hgt
  · -- Zero mean on `coordSubgroup Q i`: `projInv (coordSubgroup Q i) (coordSlice Q i f) = 0`.
    intro i
    have hinv : ∀ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩, ∀ x,
        coordSlice Q i f (t.1 * x) = coordSlice Q i f x := by
      intro t x
      unfold coordSlice
      have h1 := projInv_mul_left (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f t x
      have hle : tailSubgroup Q ⟨i.1 + 1, by omega⟩ ≤ tailSubgroup Q ⟨i.1, by omega⟩ :=
        tailSubgroup_antitone Q (by dsimp; omega)
      have h2 := projInv_mul_left (tailSubgroup Q ⟨i.1, by omega⟩) f ⟨t.1, hle t.2⟩ x
      simp only [h1, h2]
    have hzero : projInv (coordSubgroup Q i) (coordSlice Q i f) = 0 := by
      rw [projInv_coordSubgroup_eq_tailSubgroup Q i _ hinv]
      ext x
      unfold projInv coordSlice
      simp only [Finset.sum_sub_distrib, sub_div]
      change projInv (tailSubgroup Q ⟨i.1, by omega⟩)
          (projInv (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f) x -
        projInv (tailSubgroup Q ⟨i.1, by omega⟩)
          (projInv (tailSubgroup Q ⟨i.1, by omega⟩) f) x = 0
      have h1 : projInv (tailSubgroup Q ⟨i.1, by omega⟩)
          (projInv (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f) =
          projInv (tailSubgroup Q ⟨i.1, by omega⟩) f := by
        -- Wait: `tailSubgroup (i+1) ≤ tailSubgroup i`, so averaging over the LARGER subgroup
        -- absorbs averaging over the smaller subgroup!
        ext y
        unfold projInv
        rw [← Finset.sum_div, Finset.sum_comm]
        have hinner : ∀ t : tailSubgroup Q ⟨i.1 + 1, by omega⟩,
            ∑ g : tailSubgroup Q ⟨i.1, by omega⟩, f (t.1 * (g.1 * y)) =
              ∑ g : tailSubgroup Q ⟨i.1, by omega⟩, f (g.1 * y) := by
          intro t
          let t' : tailSubgroup Q ⟨i.1, by omega⟩ :=
            ⟨t.1, tailSubgroup_antitone Q (by dsimp; omega) t.2⟩
          refine Fintype.sum_equiv (Equiv.mulLeft t') _ _ fun g => by
            simp [t', mul_assoc]
        simp only [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hne : (Fintype.card (tailSubgroup Q ⟨i.1 + 1, by omega⟩) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr Fintype.card_ne_zero
        field_simp [hne]
      have h2 : projInv (tailSubgroup Q ⟨i.1, by omega⟩)
          (projInv (tailSubgroup Q ⟨i.1, by omega⟩) f) =
          projInv (tailSubgroup Q ⟨i.1, by omega⟩) f :=
        projInv_of_le le_rfl f
      rw [h1, h2, sub_self]
    ext x
    simp [projPerp, hzero]
  · -- Commutation with `cayleyAvg T`.
    intro m T i
    ext x
    unfold coordSlice cayleyAvg
    have hsub : ∑ k : Fin m, regAction (T k) (fun y =>
          projInv (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f y -
          projInv (tailSubgroup Q ⟨i.1, by omega⟩) f y) x =
        (∑ k : Fin m, regAction (T k) (projInv (tailSubgroup Q ⟨i.1 + 1, by omega⟩) f) x) -
        (∑ k : Fin m, regAction (T k) (projInv (tailSubgroup Q ⟨i.1, by omega⟩) f) x) := by
      rw [← Finset.sum_sub_distrib]; rfl
    rw [hsub, sub_div]
    have h1 := congrFun (projInv_cayleyAvg_comm (tailSubgroup Q ⟨i.1 + 1, by omega⟩) T f) x
    have h2 := congrFun (projInv_cayleyAvg_comm (tailSubgroup Q ⟨i.1, by omega⟩) T f) x
    unfold cayleyAvg at h1 h2
    linarith

/-- Orthogonal Pythagoras for a finite sum of pairwise orthogonal functions. -/
lemma normSq_finset_sum_orth {G : Type*} [Group G] [Fintype G] {ι : Type*} [Fintype ι]
    (u : ι → G → ℝ) (horth : ∀ i j : ι, i ≠ j → innerProd (u i) (u j) = 0) :
    normSq (fun x => ∑ i : ι, u i x) = ∑ i : ι, normSq (u i) := by
  classical
  have hgen : ∀ s : Finset ι,
      normSq (fun x => ∑ i ∈ s, u i x) = ∑ i ∈ s, normSq (u i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [normSq, innerProd]
    | @insert a s ha ih =>
      have hsplit : (fun x => ∑ i ∈ insert a s, u i x) =
          fun x => u a x + ∑ i ∈ s, u i x := by
        ext x; exact Finset.sum_insert ha
      rw [hsplit, normSq_add, ih, Finset.sum_insert ha]
      have hip : innerProd (u a) (fun x => ∑ i ∈ s, u i x) = 0 := by
        unfold innerProd
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun i hi => horth a i (fun h => ha (h ▸ hi))
      rw [hip]; ring
  exact hgen Finset.univ

/-- Convexity of `normSq` for an average of `d` functions: `‖(1/d) ∑_j F_j‖² ≤ (1/d) ∑_j ‖F_j‖²`. -/
lemma normSq_avg_fin_le {G : Type*} [Group G] [Fintype G] {d : ℕ} (hd : 0 < d)
    (F : Fin d → G → ℝ) :
    normSq (fun x => (∑ j : Fin d, F j x) / (d : ℝ)) ≤
      (∑ j : Fin d, normSq (F j)) / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hpt : ∀ x : G, (∑ j : Fin d, F j x) ^ 2 ≤ (d : ℝ) * ∑ j : Fin d, (F j x) ^ 2 := by
    intro x
    have hnn : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (F i x - F j x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp : ∑ i : Fin d, ∑ j : Fin d, (F i x - F j x) ^ 2 =
        2 * ((d : ℝ) * ∑ i : Fin d, (F i x) ^ 2 - (∑ i : Fin d, F i x) ^ 2) := by
      calc
        ∑ i : Fin d, ∑ j : Fin d, (F i x - F j x) ^ 2
            = ∑ i : Fin d, ∑ j : Fin d, ((F i x) ^ 2 - 2 * (F i x * F j x) + (F j x) ^ 2) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        _ = (∑ i : Fin d, ∑ _j : Fin d, (F i x) ^ 2) - 2 * (∑ i : Fin d, ∑ j : Fin d, F i x * F j x) +
            (∑ _i : Fin d, ∑ j : Fin d, (F j x) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (d : ℝ) * ∑ i : Fin d, (F i x) ^ 2 - 2 * (∑ i : Fin d, F i x) ^ 2 +
            (d : ℝ) * ∑ j : Fin d, (F j x) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ = _ := by ring
    linarith
  rw [normSq_eq_sum_sq]
  calc
    ∑ x : G, ((∑ j : Fin d, F j x) / (d : ℝ)) ^ 2
        = (∑ x : G, (∑ j : Fin d, F j x) ^ 2) / (d : ℝ) ^ 2 := by
          simp_rw [div_pow]; rw [← Finset.sum_div]
    _ ≤ (∑ x : G, (d : ℝ) * ∑ j : Fin d, (F j x) ^ 2) / (d : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpt x) (sq_nonneg _)
    _ = (∑ j : Fin d, normSq (F j)) / (d : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [normSq_eq_sum_sq]
          field_simp [ne_of_gt hd_pos]

/-- **Column-Subgroup Synchronization Lemma (reused by both `synchronization.md` §1 and `alternating.md` §2):**
Given `d ≥ 1` subgroups `H_j ≤ G` (`j : Fin d`), lists `col j : Fin L_col → H_j` each with
bias `≤ 3 / 4`, and a uniform average squared-distance bound
`(∑ j, normSq (projPerp (H_j) f)) / d ≥ c * normSq f` (`c > 0`, `c ≤ 1`) for all `f ∈ L²₀(G)`,
the concatenated list of length `d * L_col` has `HasBias` at most `1 - (7 / 32) * c`! -/
theorem column_subgroups_concat_bias {G : Type*} [Group G] [Fintype G]
    {d L_col : ℕ} (hd : 0 < d) (hL : 0 < L_col)
    (H : Fin d → Subgroup G) [∀ j, Fintype (H j)]
    (col : ∀ j : Fin d, Fin L_col → H j)
    (hcol : ∀ j : Fin d, HasBias (col j) (3 / 4))
    {c : ℝ} (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hdist : ∀ f : G → ℝ, IsZeroMean f →
      c * normSq f ≤ (∑ j : Fin d, normSq (projPerp (H j) f)) / (d : ℝ)) :
    HasBias (fun idx : Fin (d * L_col) =>
      let p := finProdFinEquiv.symm idx
      (col p.1 p.2 : G)) (1 - (7 / 32 : ℝ) * c) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hL_pos : (0 : ℝ) < (L_col : ℝ) := Nat.cast_pos.mpr hL
  have hb0 : 0 ≤ 1 - (7 / 32 : ℝ) * c := by linarith
  let T : Fin (d * L_col) → G := fun idx =>
    let p := finProdFinEquiv.symm idx
    (col p.1 p.2 : G)
  refine ⟨Nat.mul_pos hd hL, hb0, fun f hf => ?_⟩
  -- Rewrite `cayleyAvg T f` as the average over `j : Fin d` of `cayleyAvg (col j) f`.
  have havg_eq : cayleyAvg T f = fun x =>
      (∑ j : Fin d, cayleyAvg (fun k => (col j k : G)) f x) / (d : ℝ) := by
    ext x
    unfold cayleyAvg T
    rw [Fintype.sum_equiv finProdFinEquiv.symm
      (fun idx => regAction (col (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2 : G) f x)
      (fun p : Fin d × Fin L_col => regAction (col p.1 p.2 : G) f x) (fun _ => rfl),
      Fintype.sum_prod_type, ← Finset.sum_div, div_div, Nat.cast_mul, mul_comm (L_col : ℝ)]
  rw [havg_eq]
  have hconv := normSq_avg_fin_le hd (fun j => cayleyAvg (fun k => (col j k : G)) f)
  have hdrop : ∀ j : Fin d,
      normSq (cayleyAvg (fun k => (col j k : G)) f) ≤
        normSq f - (7 / 16 : ℝ) * normSq (projPerp (H j) f) := fun j => by
    have := cayleyAvg_subgroup_normSq_drop (H j) (hcol j) f
    norm_num at this ⊢
    exact this
  have hsum : (∑ j : Fin d, normSq (cayleyAvg (fun k => (col j k : G)) f)) / (d : ℝ) ≤
      (1 - (7 / 16 : ℝ) * c) * normSq f := by
    calc
      (∑ j : Fin d, normSq (cayleyAvg (fun k => (col j k : G)) f)) / (d : ℝ)
          ≤ (∑ j : Fin d, (normSq f - (7 / 16 : ℝ) * normSq (projPerp (H j) f))) / (d : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hdrop j) hd_pos.le
      _ = normSq f - (7 / 16 : ℝ) * ((∑ j : Fin d, normSq (projPerp (H j) f)) / (d : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, ← Finset.mul_sum, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hd_pos),
              mul_div_assoc]
      _ ≤ normSq f - (7 / 16 : ℝ) * (c * normSq f) := by linarith [hdist f hf]
      _ = (1 - (7 / 16 : ℝ) * c) * normSq f := by ring
  have hsq : 1 - (7 / 16 : ℝ) * c ≤ (1 - (7 / 32 : ℝ) * c) ^ 2 := by
    nlinarith [sq_nonneg ((7 / 32 : ℝ) * c)]
  exact (hconv.trans hsum).trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f))

/-- Homomorphism `colHom` from `CyclicProd b (fun i => ord i)` to `∀ i : Fin b, Q i`
sending `(a_i)_i ↦ (s_i ^ (a_i.val))_i` when `s_i ^ (ord i) = 1`. -/
def colHom {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)]
    (s : ∀ i : Fin b, Q i) (ord : Fin b → ℕ) [∀ i, NeZero (ord i)]
    (hord : ∀ i : Fin b, s i ^ ord i = 1) :
    CyclicProd b ord →* (∀ i : Fin b, Q i) where
  toFun a i := s i ^ (Multiplicative.toAdd a i).val
  map_one' := by ext i; simp [ZMod.val_zero]
  map_mul' a c := by
    ext i
    simp only [Pi.mul_apply, toAdd_mul, Pi.add_apply, ← pow_add]
    have hmod : (Multiplicative.toAdd a i + Multiplicative.toAdd c i).val =
        ((Multiplicative.toAdd a i).val + (Multiplicative.toAdd c i).val) % ord i :=
      ZMod.val_add _ _
    rw [hmod]
    have hdiv := Nat.div_add_mod ((Multiplicative.toAdd a i).val + (Multiplicative.toAdd c i).val) (ord i)
    conv_rhs => rw [← hdiv, pow_add, pow_mul, hord i, one_pow, one_mul]

/-- Every single-coordinate element `Pi.mulSingle i (s i)` lies in the range of `colHom`. -/
lemma mulSingle_mem_colHom_range {b : ℕ} (Q : Fin b → Type*) [∀ i, Group (Q i)]
    (s : ∀ i : Fin b, Q i) (ord : Fin b → ℕ) [∀ i, NeZero (ord i)]
    (hord : ∀ i : Fin b, s i ^ ord i = 1) (i : Fin b) :
    Pi.mulSingle i (s i) ∈ (colHom Q s ord hord).range := by
  classical
  refine ⟨Multiplicative.ofAdd (fun j : Fin b => if hj : j = i then (1 : ZMod (ord j)) else 0), ?_⟩
  ext j
  by_cases hj : j = i
  · subst hj
    simp only [colHom, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, ↓reduceDIte, Pi.mulSingle_eq_same]
    by_cases h1 : ord j = 1
    · have hs1 : s j = 1 := by simpa [h1] using hord j
      rw [hs1, one_pow]
    · have hgt : 1 < ord j := by have := NeZero.pos (ord j); omega
      have hval1 : (1 : ZMod (ord j)).val = 1 := by
        have : Fact (1 < ord j) := ⟨hgt⟩
        exact ZMod.val_one (ord j)
      rw [hval1, pow_one]
  · simp [colHom, hj, ZMod.val_zero]

/-- **Direct Product Synchronization Theorem (`synchronization.md` §1):**
Given a direct product `∏_{i : Fin b} Q i`, good lists of length `≤ d` (`d ≥ 1`) for each
factor `Q i`, and positive multiples `ord i j` of the element orders with
`W := 1 + sup_j (Nat.log 2 (∏ i, ord i j) + 3)`, there is a good list for `∏ i, Q i` of length
`≤ dpConst * d * W` (for an explicit absolute constant `dpConst`, using `AbelianBiasProvider 64`). -/
def dpConst : ℕ := ampConst * 64 * (37 ^ 128) ^ 12

theorem direct_product_sync (hGG : GabberGalilBound)
    {b d : ℕ} (hd : 1 ≤ d)
    (Q : Fin b → Type*) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)]
    (row : ∀ i : Fin b, Fin d → Q i)
    (hrow : ∀ i : Fin b, HasBias (row i) (3 / 4))
    (ord : Fin b → Fin d → ℕ) [∀ i j, NeZero (ord i j)]
    (hord : ∀ i j, (row i j) ^ (ord i j) = 1)
    (W : ℕ) (hW1 : 1 ≤ W)
    (hW : ∀ j : Fin d, Nat.log 2 (∏ i : Fin b, ord i j) + 3 ≤ W) :
    ∃ (m : ℕ) (S : Fin m → (∀ i : Fin b, Q i)),
      m ≤ dpConst * d * W ∧ IsGoodList S := by
  classical
  let L_col : ℕ := 64 * W
  have hL_pos : 0 < L_col := by dsimp only [L_col]; omega
  -- For each column `j`, build a list of length `L_col` in `H j := (colHom ...).range` with bias `≤ 3/4`.
  let ψ : ∀ j : Fin d, CyclicProd b (fun i => ord i j) →* (∀ i : Fin b, Q i) :=
    fun j => colHom Q (fun i => row i j) (fun i => ord i j) (fun i => hord i j)
  let H : Fin d → Subgroup (∀ i : Fin b, Q i) := fun j => (ψ j).range
  have hcol_ex : ∀ j : Fin d, ∃ col : Fin L_col → H j, HasBias col (3 / 4) := by
    intro j
    obtain ⟨S_ab, hS_ab⟩ := exists_good_list_cyclicProd b (fun i => ord i j)
    have hlen_le : 64 * (Nat.log 2 (∏ i : Fin b, ord i j) + 3) ≤ L_col :=
      Nat.mul_le_mul_left 64 (hW j)
    have hpad := hasBias_repeatEven_good (by omega) hlen_le hS_ab
    have hpush := hasBias_map_surjective (ψ j).rangeRestrict (ψ j).rangeRestrict_surjective hpad
    exact ⟨fun k => (ψ j).rangeRestrict (repeatEven (by omega) S_ab L_col k), hpush⟩
  choose col hcol using hcol_ex
  -- Prove the average squared distance bound `(∑ j, normSq (projPerp (H j) f)) / d ≥ (1 / 8) * normSq f`.
  have hdist : ∀ f : (∀ i : Fin b, Q i) → ℝ, IsZeroMean f →
      (1 / 8 : ℝ) * normSq f ≤ (∑ j : Fin d, normSq (projPerp (H j) f)) / (d : ℝ) := by
    intro f hf
    obtain ⟨hsum_sl, horth_sl, hperp_sl, hcomm_sl⟩ := coordSlice_props Q f hf
    have hf_eq : f = fun x => ∑ i : Fin b, coordSlice Q i f x := funext hsum_sl
    have hnorm_f : normSq f = ∑ i : Fin b, normSq (coordSlice Q i f) := by
      conv_lhs => rw [hf_eq]
      exact normSq_finset_sum_orth _ horth_sl
    -- For each `i : Fin b`, prove `(∑ j, normSq (projPerp (H j) (coordSlice Q i f))) / d ≥ (1/8) * normSq (coordSlice Q i f)`.
    have hslice_bound : ∀ i : Fin b,
        (1 / 8 : ℝ) * normSq (coordSlice Q i f) ≤
          (∑ j : Fin d, normSq (projPerp (H j) (coordSlice Q i f))) / (d : ℝ) := by
      intro i
      let u := coordSlice Q i f
      -- Row `i` embedded into `coordSubgroup Q i` has bias `≤ 3/4` on `u = projPerp (coordSubgroup Q i) u`.
      let Si_sub : Fin d → coordSubgroup Q i := fun j => coordEquiv Q i (row i j)
      have hSi_bias : HasBias Si_sub (3 / 4) := hasBias_mulEquiv (coordEquiv Q i) (hrow i)
      have hu_bias : normSq (cayleyAvg (fun j => (Si_sub j : ∀ l, Q l)) u) ≤
          (3 / 4 : ℝ) ^ 2 * normSq u := by
        have h := cayleyAvg_subgroup_on_projPerp (coordSubgroup Q i) hSi_bias u
        rwa [hperp_sl i] at h
      have hip_le : innerProd (cayleyAvg (fun j => (Si_sub j : ∀ l, Q l)) u) u ≤
          (3 / 4 : ℝ) * normSq u := by
        have h1 := abs_innerProd_le_of_normSq (by norm_num) (by norm_num) (normSq_nonneg u)
          hu_bias (by simp : normSq u ≤ (1 : ℝ) ^ 2 * normSq u)
        linarith [(le_abs_self _).trans h1]
      have havg_disp : (∑ j : Fin d, normSq (fun x => regAction (Si_sub j : ∀ l, Q l) u x - u x)) /
          (d : ℝ) = 2 * normSq u - 2 * innerProd (cayleyAvg (fun j => (Si_sub j : ∀ l, Q l)) u) u := by
        have hterm : ∀ j : Fin d,
            normSq (fun x => regAction (Si_sub j : ∀ l, Q l) u x - u x) =
              2 * normSq u - 2 * innerProd (regAction (Si_sub j : ∀ l, Q l) u) u := fun j => by
          rw [normSq_sub, regAction_normSq]; ring
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
        have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hd_pos), mul_div_assoc]
        congr 2
        unfold innerProd cayleyAvg
        rw [Finset.sum_comm, Finset.sum_div]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, div_mul_eq_mul_div]
      have hterm_le : ∀ j : Fin d,
          normSq (fun x => regAction (Si_sub j : ∀ l, Q l) u x - u x) ≤
            4 * normSq (projPerp (H j) u) := by
        intro j
        have hmem : (Si_sub j : ∀ l, Q l) ∈ H j :=
          mulSingle_mem_colHom_range Q (fun l => row l j) (fun l => ord l j)
            (fun l => hord l j) i
        exact normSq_regAction_sub_le_four_projPerp (H j) hmem u
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsum_le : (∑ j : Fin d, normSq (fun x => regAction (Si_sub j : ∀ l, Q l) u x - u x)) /
          (d : ℝ) ≤ 4 * ((∑ j : Fin d, normSq (projPerp (H j) u)) / (d : ℝ)) := by
        rw [← mul_div_assoc, Finset.mul_sum]
        exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => hterm_le j) hd_pos.le
      linarith
    -- Now sum `normSq (projPerp (H j) f) = ∑ i, normSq (projPerp (H j) (coordSlice Q i f))`
    -- (since `projPerp (H j)` is a linear combination of `regAction`, it commutes with `coordSlice`!).
    have hperp_orth : ∀ j : Fin d,
        normSq (projPerp (H j) f) = ∑ i : Fin b, normSq (projPerp (H j) (coordSlice Q i f)) := by
      intro j
      -- Express `projPerp (H j)` as `id - cayleyAvg` over `H j` so it commutes with `coordSlice`!
      let eH : Fin (Fintype.card (H j)) ≃ H j := (Fintype.equivFin (H j)).symm
      let SH : Fin (Fintype.card (H j)) → (∀ l : Fin b, Q l) := fun k => (eH k).1⁻¹
      have hproj_eq : ∀ g : (∀ l : Fin b, Q l) → ℝ,
          projInv (H j) g = cayleyAvg SH g := by
        intro g
        ext x
        unfold projInv cayleyAvg SH regAction
        congr 1
        symm
        exact Fintype.sum_equiv eH (fun k => g (((eH k).1⁻¹)⁻¹ * x)) (fun h : H j => g (h.1 * x))
          (fun k => by simp)
      have hcomm_perp : ∀ i : Fin b,
          projPerp (H j) (coordSlice Q i f) = coordSlice Q i (projPerp (H j) f) := by
        intro i
        have hc := hcomm_sl SH i
        rw [← hproj_eq, ← hproj_eq] at hc
        ext x
        simp only [projPerp, coordSlice]
        have hlin : ∀ (K : Subgroup (∀ l : Fin b, Q l)) [Fintype K],
            projInv K (projPerp (H j) f) x =
              projInv K f x - projInv K (projInv (H j) f) x := by
          intro K _
          change (∑ k : K, (f (k.1 * x) - projInv (H j) f (k.1 * x))) / (Fintype.card K : ℝ) =
            (∑ k : K, f (k.1 * x)) / (Fintype.card K : ℝ) -
            (∑ k : K, projInv (H j) f (k.1 * x)) / (Fintype.card K : ℝ)
          rw [Finset.sum_sub_distrib, sub_div]
        have h1 := hlin (tailSubgroup Q ⟨i.1 + 1, by omega⟩)
        have h2 := hlin (tailSubgroup Q ⟨i.1, by omega⟩)
        have hc' := congrFun hc x
        simp only [coordSlice] at hc'
        linarith
      have hzm_perp : IsZeroMean (projPerp (H j) f) := by
        unfold IsZeroMean projPerp
        rw [Finset.sum_sub_distrib, hf, zero_sub, neg_eq_zero]
        unfold projInv
        rw [← Finset.sum_div, Finset.sum_comm]
        have h0 : ∀ h : H j, ∑ x : ∀ l : Fin b, Q l, f (h.1 * x) = 0 := fun h => by
          rw [Fintype.sum_equiv (Equiv.mulLeft h.1) (fun x => f (h.1 * x)) f (fun _ => rfl)]
          exact hf
        simp [h0]
      obtain ⟨hsum_p, horth_p, _, _⟩ := coordSlice_props Q (projPerp (H j) f) hzm_perp
      have hp_eq : projPerp (H j) f = fun x => ∑ i : Fin b, coordSlice Q i (projPerp (H j) f) x :=
        funext hsum_p
      conv_lhs => rw [hp_eq]
      rw [normSq_finset_sum_orth _ horth_p]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hcomm_perp i]
    rw [hnorm_f, Finset.mul_sum]
    calc
      ∑ i : Fin b, (1 / 8 : ℝ) * normSq (coordSlice Q i f)
          ≤ ∑ i : Fin b, (∑ j : Fin d, normSq (projPerp (H j) (coordSlice Q i f))) / (d : ℝ) :=
            Finset.sum_le_sum fun i _ => hslice_bound i
      _ = (∑ j : Fin d, ∑ i : Fin b, normSq (projPerp (H j) (coordSlice Q i f))) / (d : ℝ) := by
            rw [← Finset.sum_div, Finset.sum_comm]
      _ = (∑ j : Fin d, normSq (projPerp (H j) f)) / (d : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => (hperp_orth j).symm
  -- Apply `column_subgroups_concat_bias` with `c = 1/8` (`1 - 7/256 ≤ 1 - 1/37`) and amplify!
  have hconcat := column_subgroups_concat_bias (by omega) hL_pos H col hcol
    (c := 1 / 8) (by norm_num) (by norm_num) hdist
  have hmono : HasBias _ (1 - 1 / (37 : ℕ)) :=
    hasBias_mono hconcat (by norm_num)
  obtain ⟨m', S', hm', hgood⟩ := amplify_gap hGG (M := 37) (by norm_num) hmono
  refine ⟨m', S', ?_, hgood⟩
  calc
    m' ≤ ampConst * (d * L_col) * 37 ^ ampExp := hm'
    _ = dpConst * d * W := by
        unfold dpConst L_col
        rw [pow_ampExp_eq 37]
        generalize ((37 ^ 128) ^ 12 : ℕ) = c37
        ring

end DirectProductSync

section SubdirectProductSync

/-- Exponent in the polynomial-in-`(1 + L)` bound for `sync_subdirect_product`. -/
def syncExp : ℕ := polyLogExp + 3 + (Nat.log 2 extConst + 1)

/-- Constant factor in `sync_subdirect_product` (`synchronization.md` §3). -/
def syncConst : ℕ := 2 ^ (Nat.log 2 extConst + 1) * (dpConst * polyLogConst * 6)

/-- **Arbitrary Subgroups of Products of Small Groups (`synchronization.md` §3):**
Given a finite group `U` with `b ≥ 1` surjective projections `π i : U →* P i` whose kernels
intersect trivially (`⨅ i, (π i).ker = ⊥`) and `∀ i, Nat.log 2 |P i| ≤ L` (`L ≥ 1`),
there is a good list for `U` of length `≤ syncConst * b * (1 + L) ^ syncExp`. -/
theorem sync_subdirect_product.{u, v} (hGG : GabberGalilBound)
    {U : Type u} [Group U] [Fintype U]
    {b L : ℕ} (hb : 1 ≤ b) (hL : 1 ≤ L)
    (P : Fin b → Type v) [∀ i, Group (P i)] [∀ i, Fintype (P i)]
    (π : ∀ i : Fin b, U →* P i)
    (hπ_surj : ∀ i : Fin b, Function.Surjective (π i))
    (hπ_inj : (⨅ i : Fin b, (π i).ker) = ⊥)
    (hP_log : ∀ i : Fin b, Nat.log 2 (Fintype.card (P i)) ≤ L) :
    ∃ (m : ℕ) (S : Fin m → U),
      m ≤ syncConst * b * (1 + L) ^ syncExp ∧ IsGoodList S := by
  classical
  -- Step 1: Take a chief series of length ≤ L for each `P i`, padded with `⊥` to exact length `L`.
  have hchief_pad : ∀ i : Fin b, ∃ (C : Fin (L + 1) → Subgroup (P i)),
      C 0 = ⊤ ∧
      C ⟨L, Nat.lt_succ_self L⟩ = ⊥ ∧
      (∀ j, (C j).Normal) ∧
      (∀ j : Fin L, C ⟨j.1 + 1, by omega⟩ ≤ C ⟨j.1, by omega⟩) ∧
      (∀ j : Fin L, ∀ N : Subgroup (P i), N.Normal →
        C ⟨j.1 + 1, by omega⟩ ≤ N → N ≤ C ⟨j.1, by omega⟩ →
        N = C ⟨j.1 + 1, by omega⟩ ∨ N = C ⟨j.1, by omega⟩) := by
    intro i
    obtain ⟨r, S, hr, h0, hlast, hnorm, hanti, hmin⟩ := exists_chief_series (P := P i)
    have hrL : r ≤ L := hr.trans (hP_log i)
    let C : Fin (L + 1) → Subgroup (P i) := fun j =>
      if hj : j.1 ≤ r then S ⟨j.1, by omega⟩ else ⊥
    refine ⟨C, by simp [C, h0], ?_, ?_, ?_, ?_⟩
    · by_cases hEq : L = r
      · subst hEq; simp [C, hlast]
      · have : ¬ L ≤ r := by omega
        simp [C, this]
    · intro j; dsimp only [C]; split_ifs
      · exact hnorm _
      · exact inferInstance
    · intro j
      dsimp only [C]
      split_ifs with h1 h2 h2
      · exact hanti ⟨j.1, by omega⟩
      · omega
      · exact bot_le
      · exact le_rfl
    · intro j N hN hlo hhi
      dsimp only [C] at hlo hhi ⊢
      split_ifs at hlo hhi ⊢ with h1 h2 h2
      · exact hmin ⟨j.1, by omega⟩ N hN hlo hhi
      · omega
      · have hjr : j.1 = r := by omega
        have hSj : S ⟨j.1, by omega⟩ = ⊥ := by
          have : (⟨j.1, by omega⟩ : Fin (r + 1)) = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext hjr
          rw [this, hlast]
        rw [hSj] at hhi ⊢
        exact Or.inl (le_antisymm hhi bot_le)
      · exact Or.inl (le_antisymm hhi bot_le)
  choose C hC0 hCL hCnorm hCanti hCmin using hchief_pad
  -- Step 2: Define the normal chain `U_j = ⨅ i, (C i j).comap (π i)` in `U`.
  let Uchain : Fin (L + 1) → Subgroup U := fun j =>
    ⨅ i : Fin b, (C i j).comap (π i)
  have hU0 : Uchain 0 = ⊤ := by
    ext x; simp [Uchain, hC0]
  have hUL : Uchain ⟨L, Nat.lt_succ_self L⟩ = ⊥ := by
    rw [← hπ_inj]
    ext x
    simp [Uchain, hCL, Subgroup.mem_iInf, MonoidHom.mem_ker]
  have hUnorm : ∀ j, (Uchain j).Normal := fun j =>
    Subgroup.normal_iInf_normal (fun i => (hCnorm i j).comap (π i))
  have hUanti : ∀ j : Fin L, Uchain ⟨j.1 + 1, by omega⟩ ≤ Uchain ⟨j.1, by omega⟩ := fun j =>
    iInf_mono fun i => Subgroup.comap_mono (hCanti i j)
  -- Step 3: For each layer `j : Fin L`, build a good list for `U_j ⧸ (U_{j+1}.subgroupOf U_j)`
  -- of length `≤ dpConst * polyLogConst * 6 * b * (1 + L) ^ 4611`!
  let layerCost : ℕ := dpConst * (polyLogConst * (1 + L) ^ polyLogExp) * (6 * b * (1 + L) ^ 2)
  have hlayer : ∀ j : Fin L,
      let Vj := Uchain ⟨j.1, by omega⟩
      let Vj1 := Uchain ⟨j.1 + 1, by omega⟩
      have : (Vj1.subgroupOf Vj).Normal := (hUnorm ⟨j.1 + 1, by omega⟩).comap _
      ∃ (m : ℕ) (S : Fin m → ↥Vj ⧸ Vj1.subgroupOf Vj),
        m ≤ layerCost ∧ IsGoodList S := by
    intro j
    let V := Uchain ⟨j.1, by omega⟩
    let K : Subgroup V := (Uchain ⟨j.1 + 1, by omega⟩).subgroupOf (Uchain ⟨j.1, by omega⟩)
    have : K.Normal := (hUnorm ⟨j.1 + 1, by omega⟩).comap _
    -- For each `i : Fin b`, extract either triviality (`r = 0`) or a simple quotient `Sgrp`
    -- (`|Sgrp| ≤ |P i|`) with `1 ≤ r ≤ L + 1` surjective homs from `V` to `Sgrp` whose kernel
    -- intersection equals `((C i (j+1)).comap (π i)).subgroupOf V`.
    have hcoord_maps : ∀ i : Fin b,
        ∃ (r : ℕ) (Sgrp : Fin r → Type v)
          (_ : ∀ t, Group (Sgrp t)) (_ : ∀ t, Fintype (Sgrp t)) (_ : ∀ t, IsSimpleGroup (Sgrp t))
          (φ : ∀ t : Fin r, V →* Sgrp t),
          r ≤ L + 1 ∧
          (∀ t : Fin r, Fintype.card (Sgrp t) ≤ Fintype.card (P i)) ∧
          (∀ t : Fin r, Function.Surjective (φ t)) ∧
          (⨅ t : Fin r, (φ t).ker) =
            ((C i ⟨j.1 + 1, by omega⟩).comap (π i)).subgroupOf (Uchain ⟨j.1, by omega⟩) := by
      intro i
      let Cij := C i ⟨j.1, by omega⟩
      let Cij1 := C i ⟨j.1 + 1, by omega⟩
      have : Cij.Normal := hCnorm i ⟨j.1, by omega⟩
      have : Cij1.Normal := hCnorm i ⟨j.1 + 1, by omega⟩
      let Qi := P i ⧸ Cij1
      let mk := QuotientGroup.mk' Cij1
      let Fi : Subgroup Qi := Cij.map mk
      have : Fi.Normal := (hCnorm i ⟨j.1, by omega⟩).map mk (QuotientGroup.mk'_surjective _)
      let img : Subgroup Qi := ((Uchain ⟨j.1, by omega⟩).map (π i)).map mk
      have : (Uchain ⟨j.1, by omega⟩).Normal := hUnorm ⟨j.1, by omega⟩
      have himg0_norm : ((Uchain ⟨j.1, by omega⟩).map (π i)).Normal :=
        (hUnorm ⟨j.1, by omega⟩).map (π i) (hπ_surj i)
      have himg_norm : img.Normal :=
        himg0_norm.map mk (QuotientGroup.mk'_surjective _)
      have himg_le : img ≤ Fi := by
        rintro _ ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        exact ⟨π i u, Subgroup.mem_iInf.mp hu i, rfl⟩
      let Npre : Subgroup (P i) := img.comap mk
      have hNpre_norm : Npre.Normal := himg_norm.comap mk
      have hNpre_lo : Cij1 ≤ Npre := by
        intro p hp
        change QuotientGroup.mk p ∈ img
        rw [(QuotientGroup.eq_one_iff p).mpr hp]
        exact img.one_mem
      have hNpre_hi : Npre ≤ Cij := by
        intro p hp
        rcases himg_le hp with ⟨c, hc, hce⟩
        have hdiff : c⁻¹ * p ∈ Cij1 := (QuotientGroup.eq (s := Cij1)).mp hce
        have hdiff' : c⁻¹ * p ∈ Cij := hCanti i j hdiff
        simpa using Cij.mul_mem hc hdiff'
      rcases hCmin i j Npre hNpre_norm hNpre_lo hNpre_hi with hbot | hfull
      · have hle_next : Uchain ⟨j.1, by omega⟩ ≤ Cij1.comap (π i) := by
          intro u hu
          have hmem : π i u ∈ Npre := ⟨π i u, ⟨u, hu, rfl⟩, rfl⟩
          rwa [hbot] at hmem
        have hsub_top :
            (Cij1.comap (π i)).subgroupOf (Uchain ⟨j.1, by omega⟩) = ⊤ := by
          ext ⟨u, hu⟩
          simp [Subgroup.mem_subgroupOf, hle_next hu]
        exact ⟨0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
          fun t => Fin.elim0 t, Nat.zero_le _, fun t => Fin.elim0 t,
          fun t => Fin.elim0 t, by simp [hsub_top, Cij1]⟩
      · by_cases hFi_bot : Fi = ⊥
        · have hle_next : Uchain ⟨j.1, by omega⟩ ≤ Cij1.comap (π i) := by
            intro u hu
            have hmem : mk (π i u) ∈ Fi := ⟨π i u, Subgroup.mem_iInf.mp hu i, rfl⟩
            rw [hFi_bot, Subgroup.mem_bot] at hmem
            change QuotientGroup.mk (π i u) = 1 at hmem
            exact (QuotientGroup.eq_one_iff (π i u)).mp hmem
          have hsub_top :
              (Cij1.comap (π i)).subgroupOf (Uchain ⟨j.1, by omega⟩) = ⊤ := by
            ext ⟨u, hu⟩
            simp [Subgroup.mem_subgroupOf, hle_next hu]
          exact ⟨0, Fin.elim0, fun t => Fin.elim0 t, fun t => Fin.elim0 t, fun t => Fin.elim0 t,
            fun t => Fin.elim0 t, Nat.zero_le _, fun t => Fin.elim0 t,
            fun t => Fin.elim0 t, by simp [hsub_top, Cij1]⟩
        · have hFi_card : 1 < Fintype.card Fi := by
            by_contra hle
            have hsub : Subsingleton Fi := Fintype.card_le_one_iff_subsingleton.mp (by omega)
            apply hFi_bot
            ext q
            simp only [Subgroup.mem_bot]
            constructor
            · intro hq
              have : (⟨q, hq⟩ : Fi) = 1 := Subsingleton.elim _ _
              exact congrArg Subtype.val this
            · rintro rfl; exact Fi.one_mem
          obtain ⟨A, hA_norm, hA_lt, hA_max⟩ := exists_maximal_proper_normal hFi_card
          have : A.Normal := hA_norm
          have : IsSimpleGroup (↥Fi ⧸ A) :=
            isSimpleGroup_quotient_of_maximal_normal A hA_lt hA_max
          have hFi_min : ∀ N : Subgroup Qi, N.Normal → N ≤ Fi → N = ⊥ ∨ N = Fi := by
            intro N hN hNFi
            let M : Subgroup (P i) := N.comap mk
            have hM_norm : M.Normal := hN.comap mk
            have hM_lo : Cij1 ≤ M := fun p hp => by
              change QuotientGroup.mk p ∈ N
              rw [(QuotientGroup.eq_one_iff p).mpr hp]
              exact N.one_mem
            have hM_hi : M ≤ Cij := fun p hp => by
              rcases hNFi hp with ⟨c, hc, hce⟩
              have hdiff : c⁻¹ * p ∈ Cij1 := (QuotientGroup.eq (s := Cij1)).mp hce
              simpa using Cij.mul_mem hc (hCanti i j hdiff)
            rcases hCmin i j M hM_norm hM_lo hM_hi with hMbot | hMtop
            · left
              ext q
              induction q using QuotientGroup.induction_on with
              | H p =>
                simp only [Subgroup.mem_bot]
                constructor
                · intro hq
                  have hpM : p ∈ M := hq
                  rw [hMbot] at hpM
                  exact (QuotientGroup.eq_one_iff p).mpr hpM
                · intro h1; rw [h1]; exact N.one_mem
            · right
              ext q
              induction q using QuotientGroup.induction_on with
              | H p =>
                constructor
                · exact fun hq => hNFi hq
                · rintro ⟨c, hc, hce⟩
                  rw [← hce]
                  have hcM : c ∈ M := by rw [hMtop]; exact hc
                  exact hcM
          let A_Q : Subgroup Qi := A.map Fi.subtype
          have hA_Q_lt : A_Q < Fi := by
            refine lt_of_le_of_ne ?_ ?_
            · rintro _ ⟨x, _, rfl⟩; exact x.2
            · intro heq
              apply hA_lt.ne
              ext x
              simp only [Subgroup.mem_top, iff_true]
              have hx : x.1 ∈ A_Q := by rw [heq]; exact x.2
              rcases hx with ⟨y, hy, hyx⟩
              have : y = x := Subtype.ext hyx
              exact this ▸ hy
          obtain ⟨gs, hgs_len, hgs_bot⟩ :=
            minimal_normal_conjugate_separation Fi hFi_bot hFi_min A_Q hA_Q_lt
          have hFi_le_P : Fintype.card Fi ≤ Fintype.card (P i) := by
            have h1 : Fintype.card Fi ≤ Fintype.card Qi :=
              Fintype.card_le_of_injective Subtype.val Subtype.val_injective
            have h2 : Fintype.card Qi ≤ Fintype.card (P i) :=
              Fintype.card_le_of_surjective mk (QuotientGroup.mk'_surjective _)
            exact h1.trans h2
          have hS_le_P : Fintype.card (↥Fi ⧸ A) ≤ Fintype.card (P i) :=
            (Fintype.card_le_of_surjective _ (QuotientGroup.mk'_surjective A)).trans hFi_le_P
          have hgs_le_L : gs.length ≤ L + 1 := by
            rw [Nat.card_eq_fintype_card] at hgs_len
            have := Nat.log_mono_right (b := 2) hFi_le_P
            have := hP_log i
            omega
          let projFi : V →* Fi :=
            { toFun := fun v => ⟨mk (π i v.1), ⟨π i v.1, Subgroup.mem_iInf.mp v.2 i, rfl⟩⟩
              map_one' := by ext; simp
              map_mul' := fun x y => by ext; simp }
          have hprojFi_surj : Function.Surjective projFi := by
            rintro ⟨q, hq⟩
            have hq_img : q ∈ img := by
              rcases hq with ⟨c, hc, rfl⟩
              have hcN : c ∈ Npre := by rw [hfull]; exact hc
              exact hcN
            rcases hq_img with ⟨_, ⟨u, hu, rfl⟩, hqe⟩
            exact ⟨⟨u, hu⟩, Subtype.ext hqe⟩
          let conjFi : Qi → (Fi ≃* Fi) := fun g =>
            { toFun := fun x => ⟨g⁻¹ * x.1 * g, by
                have h := (inferInstance : Fi.Normal).conj_mem x.1 x.2 g⁻¹
                rwa [inv_inv] at h⟩
              invFun := fun x => ⟨g * x.1 * g⁻¹, (inferInstance : Fi.Normal).conj_mem x.1 x.2 g⟩
              left_inv := fun x => by ext; group
              right_inv := fun x => by ext; group
              map_mul' := fun x y => by ext; simp only [Subgroup.coe_mul]; group }
          let φ : Fin gs.length → V →* (↥Fi ⧸ A) := fun t =>
            (QuotientGroup.mk' A).comp ((conjFi (gs.get t)).toMonoidHom.comp projFi)
          have hφ_surj : ∀ t : Fin gs.length, Function.Surjective (φ t) := fun t =>
            (QuotientGroup.mk'_surjective A).comp
              ((conjFi (gs.get t)).surjective.comp hprojFi_surj)
          have hφ_ker : (⨅ t : Fin gs.length, (φ t).ker) =
              (Cij1.comap (π i)).subgroupOf (Uchain ⟨j.1, by omega⟩) := by
            ext ⟨u, hu⟩
            simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_subgroupOf,
              Subgroup.mem_comap]
            constructor
            · intro hall
              have hmem_bot : mk (π i u) ∈ (⨅ g ∈ gs, A_Q.map (MulAut.conj g).toMonoidHom) := by
                refine Subgroup.mem_iInf.mpr fun g => Subgroup.mem_iInf.mpr fun hg => ?_
                obtain ⟨t, rfl⟩ := List.mem_iff_get.mp hg
                have ht := hall t
                dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom] at ht
                change QuotientGroup.mk (conjFi (gs.get t) (projFi ⟨u, hu⟩)) = 1 at ht
                have hA_mem : conjFi (gs.get t) (projFi ⟨u, hu⟩) ∈ A :=
                  (QuotientGroup.eq_one_iff _).mp ht
                refine ⟨(conjFi (gs.get t) (projFi ⟨u, hu⟩)).1, ⟨_, hA_mem, rfl⟩, ?_⟩
                change gs.get t * ((gs.get t)⁻¹ * mk (π i u) * gs.get t) * (gs.get t)⁻¹ = mk (π i u)
                group
              rw [hgs_bot, Subgroup.mem_bot] at hmem_bot
              change QuotientGroup.mk (π i u) = 1 at hmem_bot
              exact (QuotientGroup.eq_one_iff (π i u)).mp hmem_bot
            · intro hmem t
              dsimp only [φ, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
              have h1 : mk (π i u) = 1 := (QuotientGroup.eq_one_iff (π i u)).mpr hmem
              have h2 : conjFi (gs.get t) (projFi ⟨u, hu⟩) = 1 := by
                ext; simp [conjFi, projFi, h1]
              rw [h2, map_one]
          exact ⟨gs.length, fun _ => (↥Fi ⧸ A), fun _ => inferInstance, fun _ => inferInstance,
            fun _ => inferInstance, φ, hgs_le_L, fun _ => hS_le_P, hφ_surj, hφ_ker⟩
    choose r Sgrp instG instF instS φ hr_le hS_card hφ_surj hφ_ker using hcoord_maps
    let : ∀ i t, Group (Sgrp i t) := instG
    let : ∀ i t, Fintype (Sgrp i t) := instF
    let : ∀ i t, IsSimpleGroup (Sgrp i t) := instS
    -- Combine all simple maps across `i : Fin b` into a single index type `Σ i : Fin b, Fin (r i)`.
    let ι := Σ i : Fin b, Fin (r i)
    let allIdx : List ι := (List.finRange b).flatMap fun i => (List.finRange (r i)).map (Sigma.mk i)
    have hallIdx_mem : ∀ α : ι, α ∈ allIdx := fun ⟨i, t⟩ => by
      simp only [allIdx, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
      exact ⟨i, t, rfl⟩
    have hallIdx_len : allIdx.length ≤ b * (L + 1) := by
      have hsum_le : ∀ l : List (Fin b), (l.map r).sum ≤ l.length * (L + 1) := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons]
          have := hr_le a
          nlinarith
      have hlen_eq : allIdx.length = ((List.finRange b).map r).sum := by
        simp only [allIdx, List.length_flatMap, List.length_map, List.length_finRange]
      rw [hlen_eq]
      simpa [List.length_finRange] using hsum_le (List.finRange b)
    -- Apply `greedy_independent_coordinates` to `allIdx`!
    obtain ⟨kept, hkept_len, _, hkept_ker, hkept_surj⟩ :=
      greedy_independent_coordinates (V := V) (fun α : ι => Sgrp α.1 α.2) (fun α => φ α.1 α.2)
        (fun α => hφ_surj α.1 α.2) allIdx
    have hker_all : (⨅ α ∈ allIdx, (φ α.1 α.2).ker) = K := by
      ext v
      simp only [Subgroup.mem_iInf, K, Uchain, Subgroup.mem_subgroupOf]
      constructor
      · intro h i
        have hmem : v ∈ ⨅ t : Fin (r i), (φ i t).ker :=
          Subgroup.mem_iInf.mpr fun t => h ⟨i, t⟩ (hallIdx_mem ⟨i, t⟩)
        rw [hφ_ker i] at hmem
        exact hmem
      · intro h α _
        have hmem : v ∈ ((C α.1 ⟨j.1 + 1, by omega⟩).comap (π α.1)).subgroupOf V := h α.1
        rw [← hφ_ker α.1] at hmem
        exact Subgroup.mem_iInf.mp hmem α.2
    -- Deduplicate `kept` so `kd.get` is injective while preserving length bound, kernel, and surjectivity.
    let kd : List ι := kept.dedup
    have hkd_nodup : kd.Nodup := List.nodup_dedup kept
    have hkd_len : kd.length ≤ b * (L + 1) :=
      (List.Sublist.length_le (List.dedup_sublist kept)).trans (hkept_len.trans hallIdx_len)
    have hkd_ker : (⨅ α ∈ kd, (φ α.1 α.2).ker) = K := by
      rw [← hker_all, ← hkept_ker]
      ext v
      simp [kd, Subgroup.mem_iInf, List.mem_dedup]
    let Q_kept : Fin kd.length → Type v := fun idx => Sgrp (kd.get idx).1 (kd.get idx).2
    let ψ_prod : V →* (∀ idx : Fin kd.length, Q_kept idx) :=
      { toFun := fun v idx => φ (kd.get idx).1 (kd.get idx).2 v
        map_one' := by ext idx; exact map_one _
        map_mul' := fun x y => by ext idx; exact map_mul _ x y }
    have hψ_surj : Function.Surjective ψ_prod := by
      intro y
      let y_full : ∀ α : ι, Sgrp α.1 α.2 := fun α =>
        if h : ∃ idx : Fin kd.length, kd.get idx = α then
          cast (congrArg (fun β : ι => Sgrp β.1 β.2) (Classical.choose_spec h)) (y (Classical.choose h))
        else 1
      obtain ⟨v, hv⟩ := hkept_surj y_full
      refine ⟨v, funext fun idx => ?_⟩
      have hmem_kd : kd.get idx ∈ kd := List.get_mem kd idx
      have hmem_kept : kd.get idx ∈ kept := List.mem_dedup.mp hmem_kd
      have hv_eq := hv (kd.get idx) hmem_kept
      change φ (kd.get idx).1 (kd.get idx).2 v = y idx
      rw [hv_eq]
      have hex : ∃ idx' : Fin kd.length, kd.get idx' = kd.get idx := ⟨idx, rfl⟩
      simp only [y_full, hex, ↓reduceDIte]
      have hidx_eq : Classical.choose hex = idx :=
        (List.Nodup.get_inj_iff hkd_nodup).mp (Classical.choose_spec hex)
      have hcast : ∀ (idx₁ idx₂ : Fin kd.length) (h : kd.get idx₁ = kd.get idx₂),
          idx₁ = idx₂ → cast (congrArg (fun β : ι => Sgrp β.1 β.2) h) (y idx₁) = y idx₂ := by
        rintro idx₁ _ h rfl; rfl
      exact hcast (Classical.choose hex) idx (Classical.choose_spec hex) hidx_eq
    have hψ_ker : ψ_prod.ker = K := by
      rw [← hkd_ker]
      ext v
      simp only [MonoidHom.mem_ker, Subgroup.mem_iInf]
      constructor
      · intro hv α hα
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hα
        exact congrFun hv idx
      · intro h
        ext idx
        exact h (kd.get idx) (List.get_mem kd idx)
    let eQ : (∀ idx : Fin kd.length, Q_kept idx) ≃* (V ⧸ K) :=
      ((QuotientGroup.quotientMulEquivOfEq hψ_ker).symm.trans
        (QuotientGroup.quotientKerEquivOfSurjective ψ_prod hψ_surj)).symm
    -- Now produce a good list for `∀ idx : Fin kd.length, Q_kept idx` of length `≤ layerCost`!
    let d := polyLogConst * (1 + L) ^ polyLogExp
    have hd1 : 1 ≤ d :=
      Nat.mul_pos one_le_polyLogConst (Nat.one_le_pow _ _ (by omega))
    have hrow_ex : ∀ idx : Fin kd.length, ∃ row : Fin d → Q_kept idx, HasBias row (3 / 4) := by
      intro idx
      obtain ⟨m₀, S₀, hm₀, hgood₀⟩ := good_list_poly_log hGG (U := Q_kept idx)
      have hcard_le : Fintype.card (Q_kept idx) ≤ Fintype.card (P (kd.get idx).1) :=
        hS_card (kd.get idx).1 (kd.get idx).2
      have hlog_le : Nat.log 2 (Fintype.card (Q_kept idx)) ≤ L :=
        (Nat.log_mono_right hcard_le).trans (hP_log (kd.get idx).1)
      have hm₀_le : m₀ ≤ d := hm₀.trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (by omega) polyLogExp))
      exact ⟨repeatEven hgood₀.1 S₀ d, hasBias_repeatEven_good hgood₀.1 hm₀_le hgood₀⟩
    choose row hrow using hrow_ex
    let ord : Fin kd.length → Fin d → ℕ := fun idx k => orderOf (row idx k)
    have : ∀ idx k, NeZero (ord idx k) := fun idx k =>
      ⟨(orderOf_pos (row idx k)).ne'⟩
    have hord : ∀ idx k, (row idx k) ^ (ord idx k) = 1 := fun idx k =>
      pow_orderOf_eq_one (row idx k)
    let W : ℕ := 6 * b * (1 + L) ^ 2
    have hW1 : 1 ≤ W := by
      dsimp only [W]
      have : 1 ≤ (1 + L) ^ 2 := Nat.one_le_pow _ _ (by omega)
      nlinarith
    have hW_bound : ∀ k : Fin d, Nat.log 2 (∏ idx : Fin kd.length, ord idx k) + 3 ≤ W := by
      intro k
      have hprod_le : ∏ idx : Fin kd.length, ord idx k ≤ (2 ^ (L + 1)) ^ kd.length := by
        calc
          ∏ idx : Fin kd.length, ord idx k
              ≤ ∏ idx : Fin kd.length, Fintype.card (Q_kept idx) := by
                refine Finset.prod_le_prod fun idx _ => ?_
                exact orderOf_le_card_univ
          _ ≤ ∏ _idx : Fin kd.length, 2 ^ (L + 1) := by
                refine Finset.prod_le_prod fun idx _ => ?_
                have hcard_le : Fintype.card (Q_kept idx) ≤ Fintype.card (P (kd.get idx).1) :=
                  hS_card (kd.get idx).1 (kd.get idx).2
                have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (Fintype.card (P (kd.get idx).1))
                have hpow : 2 ^ (Nat.log 2 (Fintype.card (P (kd.get idx).1)) + 1) ≤ 2 ^ (L + 1) :=
                  Nat.pow_le_pow_right (by norm_num) (by have := hP_log (kd.get idx).1; omega)
                omega
          _ = (2 ^ (L + 1)) ^ kd.length := by simp
      have hlog_prod : Nat.log 2 (∏ idx : Fin kd.length, ord idx k) ≤ (L + 1) * kd.length := by
        have h1 := Nat.log_mono_right (b := 2) hprod_le
        rw [← pow_mul, Nat.log_pow (by norm_num : 1 < 2)] at h1
        exact h1
      have hkd_mul : (L + 1) * kd.length ≤ b * (1 + L) ^ 2 := by
        calc
          (L + 1) * kd.length ≤ (L + 1) * (b * (L + 1)) := Nat.mul_le_mul_left _ hkd_len
          _ = b * (1 + L) ^ 2 := by ring
      have h1L : 1 ≤ b * (1 + L) ^ 2 := by
        have : 1 ≤ (1 + L) ^ 2 := Nat.one_le_pow _ _ (by omega)
        nlinarith
      have hW_eq : W = 6 * (b * (1 + L) ^ 2) := by dsimp only [W]; ring
      omega
    obtain ⟨m_dp, S_dp, hm_dp, hgood_dp⟩ :=
      direct_product_sync hGG hd1 Q_kept row hrow ord hord W hW1 hW_bound
    exact ⟨m_dp, fun t => eQ (S_dp t), hm_dp, hasBias_mulEquiv eQ hgood_dp⟩
  -- Step 4: Combine all `L` normal layers via `normal_series_tree`!
  obtain ⟨m_all, S_all, hm_all, hgood_all⟩ :=
    normal_series_tree hGG L hL Uchain (fun _ => layerCost) hU0 hUL hUnorm hUanti hlayer
  refine ⟨m_all, S_all, ?_, hgood_all⟩
  -- Bound `extConst ^ (Nat.clog 2 L) * (L * layerCost) ≤ syncConst * b * (1 + L) ^ syncExp`.
  have hsum_cost : ∑ _j : Fin L, layerCost = L * layerCost := by simp
  rw [hsum_cost] at hm_all
  let eC := Nat.log 2 extConst + 1
  have hC_le : extConst ≤ 2 ^ eC := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) extConst).le
  have hclog_le : 2 ^ Nat.clog 2 L ≤ 2 * L := by
    by_cases hL1 : L = 1
    · subst hL1; simp
    · have h1 : Nat.clog 2 L ≤ Nat.log 2 L + 1 := by
        rw [← Nat.clog_pow 2 (Nat.log 2 L + 1) one_lt_two]
        exact Nat.clog_mono_right 2 (Nat.lt_pow_succ_log_self one_lt_two L).le
      have h2 : 2 ^ Nat.log 2 L ≤ L := Nat.pow_log_le_self 2 (by omega)
      calc
        2 ^ Nat.clog 2 L ≤ 2 ^ (Nat.log 2 L + 1) := Nat.pow_le_pow_right (by norm_num) h1
        _ = 2 * 2 ^ Nat.log 2 L := by rw [pow_succ']
        _ ≤ 2 * L := Nat.mul_le_mul_left 2 h2
  have hpowC : extConst ^ Nat.clog 2 L ≤ 2 ^ eC * (1 + L) ^ eC := by
    calc
      extConst ^ Nat.clog 2 L ≤ (2 ^ eC) ^ Nat.clog 2 L := Nat.pow_le_pow_left hC_le _
      _ = (2 ^ Nat.clog 2 L) ^ eC := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ (2 * L) ^ eC := Nat.pow_le_pow_left hclog_le eC
      _ ≤ (2 * (1 + L)) ^ eC := Nat.pow_le_pow_left (by omega) eC
      _ = 2 ^ eC * (1 + L) ^ eC := mul_pow 2 (1 + L) eC
  have hL_le : L ≤ 1 + L := by omega
  calc
    m_all ≤ extConst ^ Nat.clog 2 L * (L * layerCost) := hm_all
    _ ≤ (2 ^ eC * (1 + L) ^ eC) * ((1 + L) * layerCost) :=
        Nat.mul_le_mul hpowC (Nat.mul_le_mul_right _ hL_le)
    _ = syncConst * b * (1 + L) ^ syncExp := by
        have hpow : (1 + L) ^ syncExp =
            (1 + L) ^ eC * ((1 + L) * ((1 + L) ^ polyLogExp * (1 + L) ^ 2)) := by
          have hexp : syncExp = eC + (1 + (polyLogExp + 2)) := by
            dsimp only [syncExp, eC]; omega
          simp only [hexp, pow_add, pow_one]
        rw [hpow]
        unfold syncConst layerCost eC
        generalize (2 ^ (Nat.log 2 extConst + 1) : ℕ) = c2e
        generalize ((1 + L) ^ (Nat.log 2 extConst + 1) : ℕ) = pe
        generalize ((1 + L) ^ polyLogExp : ℕ) = p4609
        generalize ((1 + L) ^ 2 : ℕ) = p2
        ring

end SubdirectProductSync

end PermExpanders
