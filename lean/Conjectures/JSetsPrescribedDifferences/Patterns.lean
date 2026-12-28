import Conjectures.JSetsPrescribedDifferences.Build
import Mathlib.Data.Fin.VecNotation

/-!
# The criterion for idempotent classes

The extension criterion of `PATTERNS.md`. A set essential for the class of J-sets or of CR sets,
with all differences in `D`, exists exactly when there is a collection of finite patterns with three
closure properties.
-/

open Finset Filter Topology
open scoped Pointwise

namespace JSetsPrescribedDifferences

theorem ExtCR.extJ {𝒦 : Set (Finset ℤ)} (h : ExtCR 𝒦) : ExtJ 𝒦 := fun U hU k f hk hf =>
  let ⟨_, hR⟩ := h U hU k hk
  let ⟨H, _, hH⟩ := hR f hf
  ⟨H, hH⟩

/-! ### Necessity -/

section Necessity

attribute [local instance] Ultrafilter.add

/-- The finite patterns with a translate in `W`. -/
def patternsIn (W : Set ℕ) : Set (Finset ℤ) :=
  {P | P.Nonempty ∧ ∃ u : ℤ, ∀ a ∈ P, ∃ w ∈ W, (w : ℤ) = u + a}

/-- A set in an idempotent ultrafilter has a subset in the ultrafilter whose points all return to
it. -/
theorem exists_returning {p : Ultrafilter ℕ} (hp : p + p = p) {A : Set ℕ} (hA : A ∈ p) :
    ∃ W ⊆ A, W ∈ p ∧ ∀ x ∈ W, {y | x + y ∈ W} ∈ p := by
  have hid : ∀ B : Set ℕ, B ∈ p → {x | {y | x + y ∈ B} ∈ p} ∈ p := fun B hB => by
    change ∀ᶠ x : ℕ in p, x ∈ B at hB
    rw [← hp, Ultrafilter.eventually_add] at hB
    exact hB
  refine ⟨{x | x ∈ A ∧ {y | x + y ∈ A} ∈ p}, fun x hx => hx.1, inter_mem hA (hid A hA),
    fun x hx => ?_⟩
  filter_upwards [hx.2, hid _ hx.2] with y h1 h2
  exact ⟨h1, by simpa only [Set.mem_ofPred_eq, add_assoc] using h2⟩

theorem patternClass_patternsIn {W D : Set ℕ} (hW : W.Nonempty) (hD : diff W ⊆ D) :
    PatternClass D (patternsIn W) where
  nonempty := by
    obtain ⟨w, hw⟩ := hW
    exact ⟨{0}, by simp, w, by simpa using hw⟩
  ne P hP := hP.1
  shift := by
    rintro P ⟨hP, u, hu⟩ t
    refine ⟨hP.image _, u - t, fun a ha => ?_⟩
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
    obtain ⟨w, hw, h⟩ := hu b hb
    exact ⟨w, hw, by omega⟩
  sub := fun P ⟨_, u, hu⟩ Q hQ hQ' => ⟨hQ', u, fun a ha => hu a (hQ ha)⟩
  diff_mem := by
    rintro P ⟨_, u, hu⟩ a ha d hd had
    obtain ⟨w, hw, h⟩ := hu a ha
    obtain ⟨v, hv, h'⟩ := hu _ had
    exact hD ⟨hd, w, hw, by rwa [show w + d = v by omega]⟩
  join := by
    rintro U ⟨hU, u, hu⟩ V ⟨_, v, hv⟩
    refine ⟨v - u, hU.mono subset_union_left, u, fun a ha => ?_⟩
    rcases mem_union.1 ha with ha | ha
    · exact hu a ha
    · obtain ⟨b, hb, rfl⟩ := mem_image.1 ha
      obtain ⟨w, hw, h⟩ := hv b hb
      exact ⟨w, hw, by omega⟩

/-- For a fixed pattern in `W`, an index set that works for the intersection of the corresponding
translates of `W` extends the pattern. -/
theorem exists_core {p : Ultrafilter ℕ} {W : Set ℕ} (hWp : ∀ x ∈ W, {y | x + y ∈ W} ∈ p)
    {U : Finset ℤ} (hU : U ∈ patternsIn W) :
    ∃ C ∈ p, ∀ (k : ℕ) (f : Fin k → ℕ → ℕ) (H : Finset ℕ), 0 < k → Passes C f H →
      U + cols f H ∈ patternsIn W := by
  obtain ⟨hne, u, hu⟩ := hU
  choose! g hg hgu using hu
  refine ⟨⋂ a ∈ U, {y | g a + y ∈ W}, (biInter_finset_mem U).2 fun a ha => hWp _ (hg a ha), ?_⟩
  rintro k f H hk ⟨_, a, _, ha⟩
  refine ⟨hne.add ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hk⟩)⟩, u + a, fun b hb => ?_⟩
  obtain ⟨c, hc, s, hs, rfl⟩ := mem_add.1 hb
  obtain ⟨j, -, rfl⟩ := mem_image.1 hs
  refine ⟨_, Set.mem_iInter₂.1 (ha j) c hc, ?_⟩
  have := hgu c hc
  push_cast
  linarith

/-- Necessity in the criterion for J-sets. -/
theorem IsCSet.exists_patternClass {A D : Set ℕ} (hA : IsCSet A) (hD : diff A ⊆ D) :
    ∃ 𝒦, PatternClass D 𝒦 ∧ ExtJ 𝒦 := by
  obtain ⟨p, hp, hAp, hL⟩ := hA
  obtain ⟨W, hWA, hW, hWp⟩ := exists_returning hp hAp
  refine ⟨patternsIn W, patternClass_patternsIn (p.nonempty_of_mem hW) fun d hd =>
    hD ⟨hd.1, hd.2.imp fun a ha => ⟨hWA ha.1, hWA ha.2⟩⟩, fun U hU k f hk hf => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_core hWp hU
  obtain ⟨H, hH⟩ := hL C hC k f hf
  exact ⟨H, hH.1, h k f H hk hH⟩

/-- Necessity in the criterion for CR sets. -/
theorem IsEssentialCR.exists_patternClass {A D : Set ℕ} (hA : IsEssentialCR A) (hD : diff A ⊆ D) :
    ∃ 𝒦, PatternClass D 𝒦 ∧ ExtCR 𝒦 := by
  obtain ⟨p, hp, hAp, hL⟩ := hA
  obtain ⟨W, hWA, hW, hWp⟩ := exists_returning hp hAp
  refine ⟨patternsIn W, patternClass_patternsIn (p.nonempty_of_mem hW) fun d hd =>
    hD ⟨hd.1, hd.2.imp fun a ha => ⟨hWA ha.1, hWA ha.2⟩⟩, fun U hU k hk => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_core hWp hU
  obtain ⟨R, hR⟩ := hL C hC k
  refine ⟨R, fun f hf => ?_⟩
  obtain ⟨H, hHR, hH⟩ := hR f hf
  exact ⟨H, hHR, hH.1, h k f H hk hH⟩

end Necessity

/-! ### Placement of patterns -/

namespace PatternClass

variable {D : Set ℕ} {𝒦 : Set (Finset ℤ)}

/-- The positive amounts by which a permitted translation can be increased meet every infinite
finite-sums set. -/
theorem ipStar (h : PatternClass D 𝒦) (hX : ExtJ 𝒦) {U V : Finset ℤ} (hU : U ∈ 𝒦) {t₀ : ℤ}
    (ht : U ∪ V.image (t₀ + ·) ∈ 𝒦) :
    IPStar {d : ℕ | 0 < d ∧ U ∪ V.image (t₀ + d + ·) ∈ 𝒦} := by
  intro x hx
  obtain ⟨H, hH, hK⟩ := hX _ ht 2 ![fun _ => 1, fun i => 1 + x i] two_pos
    (Fin.forall_fin_two.2 ⟨fun _ => one_pos, fun _ => Nat.add_pos_left one_pos _⟩)
  refine ⟨H, hH, sum_pos (fun i _ => hx i) hH, ?_⟩
  refine h.sub _ (h.shift _ hK (-(H.card : ℤ))) _ (fun a ha => ?_)
    ((h.ne U hU).mono subset_union_left)
  rcases mem_union.1 ha with ha | ha
  · refine mem_image.2 ⟨a + H.card, add_mem_add (mem_union_left _ ha)
      (mem_image.2 ⟨0, mem_univ _, by simp⟩), by ring⟩
  · obtain ⟨v, hv, rfl⟩ := mem_image.1 ha
    refine mem_image.2 ⟨(t₀ + v) + (H.card + ∑ i ∈ H, x i : ℕ),
      add_mem_add (mem_union_right _ (mem_image_of_mem _ hv))
        (mem_image.2 ⟨1, mem_univ _, by simp [sum_add_distrib]⟩), ?_⟩
    push_cast
    ring

/-- The positive translations in property 2 have bounded gaps. -/
theorem bounded_gaps (h : PatternClass D 𝒦) (hX : ExtJ 𝒦) {U V : Finset ℤ} (hU : U ∈ 𝒦)
    (hV : V ∈ 𝒦) : ∃ L, ∀ a : ℕ, 0 < a → ∃ T : ℕ, a ≤ T ∧ T ≤ a + L ∧
      U ∪ V.image ((T : ℤ) + ·) ∈ 𝒦 := by
  obtain ⟨t₀, ht⟩ := h.join U hU V hV
  obtain ⟨L, hL⟩ := (h.ipStar hX hU ht).bounded_gaps
  refine ⟨L + 2 * t₀.natAbs + 1, fun a ha => ?_⟩
  obtain ⟨n, ⟨hn, hn'⟩, h1, h2⟩ := hL (a + t₀.natAbs + 1) (by omega)
  refine ⟨(t₀ + n).toNat, by omega, by omega, ?_⟩
  rwa [Int.toNat_of_nonneg (by omega)]

/-- A pattern can be placed at a position in any given thick set. -/
theorem exists_place (h : PatternClass D 𝒦) (hX : ExtJ 𝒦) {U V : Finset ℤ} (hU : U ∈ 𝒦)
    (hV : V ∈ 𝒦) {G : Set ℕ} (hG : Thick G) : ∃ T ∈ G, U ∪ V.image ((T : ℤ) + ·) ∈ 𝒦 := by
  obtain ⟨L, hL⟩ := h.bounded_gaps hX hU hV
  obtain ⟨a, ha, haG⟩ := hG L
  obtain ⟨T, h1, h2, h3⟩ := hL a ha
  exact ⟨T, haG T h1 h2, h3⟩

end PatternClass

/-! ### Concatenation of blocks -/

section Concat

variable {ok : ℕ → Prop} {h T : ℕ → ℕ} {P : ℕ → Finset ℕ}

/-- `Rep ok h T P m i x` says that `x` is a sum of elements of the blocks `T j + P j` over an
increasing list of successful steps `j < i`, where each parameter `h j` is at least `m` plus the sum
of the earlier terms. The empty sum is allowed. -/
inductive Rep (ok : ℕ → Prop) (h T : ℕ → ℕ) (P : ℕ → Finset ℕ) (m : ℕ) : ℕ → ℕ → Prop
  | nil : Rep ok h T P m 0 0
  | step {i x : ℕ} (hx : Rep ok h T P m i x) (j : ℕ) (hij : i ≤ j) (hj : ok j) (hh : m + x ≤ h j)
      (q : ℕ) (hq : q ∈ P j) : Rep ok h T P m (j + 1) (x + (T j + q))

theorem Rep.mono {m n i x : ℕ} (hmn : m ≤ n) (hx : Rep ok h T P n i x) : Rep ok h T P m i x := by
  induction hx with
  | nil => exact .nil
  | step _ j hij hj hh q hq ih => exact .step ih j hij hj (by omega) q hq

theorem Rep.concat {m n i x : ℕ} (hx : Rep ok h T P m i x) (hn : m + x ≤ n)
    (hni : ∀ j < i, h j < n) {j y : ℕ} (hy : Rep ok h T P n j y) :
    y = 0 ∨ Rep ok h T P m j (x + y) := by
  induction hy with
  | nil => exact Or.inl rfl
  | @step i' y' _ j hij hj hh q hq ih =>
    right
    rcases ih with rfl | ih
    · rw [zero_add]
      exact .step hx j (not_lt.1 fun hji => by have := hni j hji; omega) hj (by omega) q hq
    · rw [← add_assoc]
      exact .step ih j hij hj (by omega) q hq

end Concat

/-! ### The construction -/

/-- A finite set of natural numbers as a pattern in the integers. -/
def toInt (P : Finset ℕ) : Finset ℤ := P.image Nat.cast

@[simp] theorem mem_toInt {P : Finset ℕ} {n : ℕ} : (n : ℤ) ∈ toInt P ↔ n ∈ P := by
  simp [toInt]

/-- What the construction uses about the class `L`: for each pattern `U` in the
collection, a set belongs to `L` if it contains positive translates of all `P` with `U + P` in the
collection. -/
def Detects (L : Set ℕ → Prop) (𝒦 : Set (Finset ℤ)) : Prop :=
  ∀ U ∈ 𝒦, ∀ B : Set ℕ, (∀ P : Finset ℕ, P.Nonempty → U + toInt P ∈ 𝒦 →
    ∃ T, 0 < T ∧ ∀ q ∈ P, T + q ∈ B) → L B

theorem cols_eq_toInt {k : ℕ} (f : Fin k → ℕ → ℕ) (H : Finset ℕ) :
    cols f H = toInt (univ.image fun j => ∑ t ∈ H, f j t) := by
  rw [toInt, image_image]
  rfl

theorem passes_of_translate {k : ℕ} {f : Fin k → ℕ → ℕ} {H : Finset ℕ} (hH : H.Nonempty) {B : Set ℕ}
    {T : ℕ} (hT : 0 < T) (h : ∀ q ∈ univ.image (fun j => ∑ t ∈ H, f j t), T + q ∈ B) :
    Passes B f H := ⟨hH, T, hT, fun i => h _ (mem_image_of_mem _ (mem_univ i))⟩

theorem ExtJ.detects {𝒦 : Set (Finset ℤ)} (hX : ExtJ 𝒦) : Detects IsJSet 𝒦 := by
  intro U hU B hB k f hf
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨{0}, singleton_nonempty 0, 1, one_pos, fun i => i.elim0⟩
  obtain ⟨H, hH, h⟩ := hX U hU k f hk hf
  rw [cols_eq_toInt] at h
  obtain ⟨T, hT, h⟩ := hB _ ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hk⟩)⟩ h
  exact ⟨H, passes_of_translate hH hT h⟩

theorem ExtCR.detects {𝒦 : Set (Finset ℤ)} (hX : ExtCR 𝒦) : Detects IsCR 𝒦 := by
  intro U hU B hB k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨1, fun f _ => ⟨{0}, by simp, singleton_nonempty 0, 1, one_pos, fun i => i.elim0⟩⟩
  obtain ⟨R, hR⟩ := hX U hU k hk
  refine ⟨R, fun f hf => ?_⟩
  obtain ⟨H, hHR, hH, h⟩ := hR f hf
  rw [cols_eq_toInt] at h
  obtain ⟨T, hT, h⟩ := hB _ ⟨_, mem_image_of_mem _ (mem_univ ⟨0, hk⟩)⟩ h
  exact ⟨H, hHR, passes_of_translate hH hT h⟩

/-- A state of the construction. The first set carries the idempotent, the second one is the set
that is being built. If `D` is not thick, they agree. -/
structure State (D : Set ℕ) (𝒦 : Set (Finset ℤ)) (w : ℕ → ℝ) (δ : ℝ) (s : Finset ℕ × Finset ℕ) :
    Prop where
  sub : s.1 ⊆ s.2
  mem : insert 0 (toInt s.1) ∈ 𝒦
  stage : Stage D w δ s.2
  eq : ¬ Thick D → s.2 = s.1

variable {D : Set ℕ} {𝒦 : Set (Finset ℤ)} {w : ℕ → ℝ} {δ : ℝ}

theorem PatternClass.stage (h : PatternClass D 𝒦) {B : Finset ℕ} (h0 : 0 ∉ B)
    (hB : insert 0 (toInt B) ∈ 𝒦) (hw : ∑ b ∈ B, w b < δ) : Stage D w δ B where
  sub b hb := h.diff_mem _ hB 0 (mem_insert_self _ _) b
    (Nat.pos_of_ne_zero fun h => h0 (h ▸ hb)) (by simp [hb])
  diff_sub := by
    rintro d ⟨hd, a, ha, had⟩
    exact h.diff_mem _ hB a (mem_insert_of_mem (mem_toInt.2 ha)) d hd
      (mem_insert_of_mem (by exact_mod_cast mem_toInt.2 had))
  wt := hw

/-- One step: a block with pattern `V` is added to both sets at a distant place. -/
theorem State.add (h : PatternClass D 𝒦) (hX : ExtJ 𝒦) (h0 : 0 ∉ D) (hw0 : ∀ n, 0 ≤ w n)
    (hw : Tendsto w atTop (𝓝 0)) {s : Finset ℕ × Finset ℕ} (hs : State D 𝒦 w δ s) {V : Finset ℕ}
    (hV : toInt V ∈ 𝒦) (N : ℕ) :
    ∃ T, N < T ∧ State D 𝒦 w δ (s.1 ∪ V.image (T + ·), s.2 ∪ V.image (T + ·)) := by
  have hmem : ∀ T : ℕ, insert 0 (toInt s.1) ∪ (toInt V).image ((T : ℤ) + ·) =
      insert 0 (toInt (s.1 ∪ V.image (T + ·))) := by
    intro T
    simp only [toInt, image_union, image_image, insert_union]
    congr 3
  by_cases hD : Thick D
  · have hVD : diff (V : Set ℕ) ⊆ D := by
      rintro d ⟨hd, a, ha, had⟩
      exact h.diff_mem _ hV a (mem_toInt.2 ha) d hd (by exact_mod_cast mem_toInt.2 had)
    obtain ⟨G, hG, hG'⟩ := hs.stage.add hw0 hw hD hVD N
    obtain ⟨T, hT, hTK⟩ := h.exists_place hX hs.mem hV hG
    obtain ⟨h1, h2⟩ := hG' T hT
    exact ⟨T, h1, union_subset_union_left hs.sub, hmem T ▸ hTK, h2, fun h => absurd hD h⟩
  · obtain ⟨N', hN'⟩ := exists_far hw0 hw hs.stage.wt V
    obtain ⟨T, hT, hTK⟩ := h.exists_place hX hs.mem hV (G := {T | N + N' < T}) fun L =>
      ⟨N + N' + 1, by omega, fun n h1 _ => by simp only [Set.mem_ofPred_eq]; omega⟩
    simp only [Set.mem_ofPred_eq] at hT
    rw [hmem T] at hTK
    have heq := hs.eq hD
    refine ⟨T, by omega, union_subset_union_left hs.sub, hTK, ?_, fun _ => by dsimp only; rw [heq]⟩
    have h2 := hN' T (by omega)
    dsimp only
    rw [heq] at h2 ⊢
    refine h.stage (fun h3 => ?_) hTK h2
    rcases mem_union.1 h3 with h3 | h3
    · exact h0 (hs.stage.sub 0 (hs.sub h3))
    · obtain ⟨v, _, hv⟩ := mem_image.1 h3
      omega

/-- The realization of one more difference in the thick case. -/
theorem State.add_diff (hw0 : ∀ n, 0 ≤ w n) (hw : Tendsto w atTop (𝓝 0))
    {s : Finset ℕ × Finset ℕ} (hs : State D 𝒦 w δ s) (hD : Thick D) {d : ℕ} (hd : 0 < d)
    (hdD : d ∈ D) : ∃ A, s.2 ⊆ A ∧ State D 𝒦 w δ (s.1, A) ∧ d ∈ diff (A : Set ℕ) := by
  obtain ⟨G, hG, hG'⟩ := hs.stage.add hw0 hw hD (V := {0, d}) (by
    rintro c ⟨hc, a, ha, hac⟩
    simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hac
    have : c = d := by omega
    exact this ▸ hdD) 0
  obtain ⟨T, -, hT⟩ := hG 0
  obtain ⟨-, h2⟩ := hG' T (hT T le_rfl (by omega))
  exact ⟨_, subset_union_left, ⟨hs.sub.trans subset_union_left, hs.mem, h2, fun h => absurd hD h⟩,
    hd, T, by simp, by simp⟩

/-- Sufficiency in the criterion, for any partition regular class `L` that detects the
collection. -/
theorem PatternClass.exists_essential {L : Set ℕ → Prop} (hL : Regular L) (h : PatternClass D 𝒦)
    (hX : ExtJ 𝒦) (hdet : Detects L 𝒦) (h0 : 0 ∉ D) (hw0 : ∀ n, 0 ≤ w n)
    (hw : Tendsto w atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ⊆ D, Essential L A ∧ diff A ⊆ D ∧ (Thick D → diff A = D) ∧ Light w ε A := by
  classical
  obtain ⟨e, he⟩ := exists_list (ℕ × Finset ℕ)
  let U : ℕ → Finset ℕ → Finset ℕ := fun n B => insert 0 (B.filter (· ≤ (e n).1))
  let good : ℕ → Finset ℕ → Prop := fun n B => (e n).2.Nonempty ∧ toInt (U n B + (e n).2) ∈ 𝒦
  have hsingle : insert 0 (toInt ∅) ∈ 𝒦 := by
    obtain ⟨P, hP⟩ := h.nonempty
    obtain ⟨a, ha⟩ := h.ne P hP
    refine h.sub _ (h.shift P hP (-a)) _ (fun b hb => ?_) (insert_nonempty _ _)
    have : b = 0 := by simpa [toInt] using hb
    exact mem_image.2 ⟨a, ha, by omega⟩
  obtain ⟨S, hS0, hS, hR⟩ := exists_run (State D 𝒦 w (ε / 2))
    (fun n s s' => (s.1 ⊆ s'.1 ∧ s.2 ⊆ s'.2) ∧
      (∃ T, good n s.1 → n < T ∧ ∀ u ∈ U n s.1, ∀ q ∈ (e n).2, T + (u + q) ∈ s'.1) ∧
      (Thick D → n ∈ D → n ∈ diff (s'.2 : Set ℕ))) (∅, ∅)
    ⟨Subset.rfl, hsingle, Stage.empty (half_pos hε), fun _ => rfl⟩ (by
      intro n s hs
      obtain ⟨s', hs', hss, hT⟩ : ∃ s', State D 𝒦 w (ε / 2) s' ∧ (s.1 ⊆ s'.1 ∧ s.2 ⊆ s'.2) ∧
          ∃ T, good n s.1 → n < T ∧ ∀ u ∈ U n s.1, ∀ q ∈ (e n).2, T + (u + q) ∈ s'.1 := by
        by_cases hg : good n s.1
        · obtain ⟨T, hT, hs'⟩ := hs.add h hX h0 hw0 hw hg.2 n
          exact ⟨_, hs', ⟨subset_union_left, subset_union_left⟩, T, fun _ => ⟨hT, fun u hu q hq =>
            mem_union_right _ (mem_image_of_mem _ (add_mem_add hu hq))⟩⟩
        · exact ⟨s, hs, ⟨Subset.rfl, Subset.rfl⟩, 0, fun h => absurd h hg⟩
      by_cases hd : Thick D ∧ n ∈ D
      · obtain ⟨A, hA, hA', hdA⟩ := hs'.add_diff hw0 hw hd.1
          (Nat.pos_of_ne_zero fun h => h0 (h ▸ hd.2)) hd.2
        exact ⟨(s'.1, A), hA', ⟨hss.1, hss.2.trans hA⟩, hT, fun _ _ => hdA⟩
      · exact ⟨s', hs', hss, hT, fun h1 h2 => absurd ⟨h1, h2⟩ hd⟩)
  have hsub := fun n => (hR n).1
  choose T hT using fun n => (hR n).2.1
  have hex := fun n => (hR n).2.2
  have hmB : Monotone fun n => (S n).1 := monotone_nat_of_le_succ fun n => (hsub n).1
  have hmA : Monotone fun n => (S n).2 := monotone_nat_of_le_succ fun n => (hsub n).2
  obtain ⟨h1, h2, h3⟩ := Stage.iUnion hw0 (half_lt_self hε) (fun n => (hS n).stage) hmA
  refine ⟨_, h1, ?_, h2, fun hD => h2.antisymm fun d hd => ?_, h3⟩
  swap
  · obtain ⟨hd0, a, ha, had⟩ := hex d hD hd
    exact ⟨hd0, a, Set.mem_iUnion.2 ⟨_, ha⟩, Set.mem_iUnion.2 ⟨_, had⟩⟩
  let V : ℕ → Set ℕ := fun m =>
    {x | 0 < x ∧ ∃ i, Rep (fun n => good n (S n).1) (fun n => (e n).1) T (fun n => (e n).2) m i x}
  have hVB : ∀ {m i x}, Rep (fun n => good n (S n).1) (fun n => (e n).1) T
      (fun n => (e n).2) m i x → x = 0 ∨ x ∈ (S i).1 := by
    intro m i x hx
    induction hx with
    | nil => exact Or.inl rfl
    | @step i x _ j hij hj hh q hq ih =>
      right
      rw [show x + (T j + q) = T j + (x + q) by ring]
      refine (hT j hj).2 x ?_ q hq
      rcases ih with rfl | ih
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_filter.2 ⟨hmB hij ih, by omega⟩)
  obtain ⟨p, hp, hVp, hpL⟩ := hL.exists_idempotent V
    (fun m n hmn x ⟨hx, i, hi⟩ => ⟨hx, i, hi.mono hmn⟩) (fun m => by
      let B' : Finset ℕ := (range (m + 1)).filter fun x => ∃ n, x ∈ (S n).1
      have hB' : ∀ᶠ n in atTop, ∀ x ∈ B', x ∈ (S n).1 := (eventually_all_finset B').2 fun x hx => by
        obtain ⟨n, hn⟩ := (mem_filter.1 hx).2
        filter_upwards [eventually_ge_atTop n] with k hk using hmB hk hn
      obtain ⟨N, hN⟩ := eventually_atTop.1 hB'
      have hfil : ∀ n, N ≤ n → (S n).1.filter (· ≤ m) = B' := fun n hn => by
        ext x
        simp only [B', mem_filter, mem_range]
        exact ⟨fun hx => ⟨by omega, n, hx.1⟩, fun hx =>
          ⟨hN n hn x (mem_filter.2 ⟨mem_range.2 hx.1, hx.2⟩), by omega⟩⟩
      refine hdet (toInt (insert 0 B')) ?_ _ fun P hP hPK => ?_
      · refine h.sub _ (hS N).mem _ (fun a ha => ?_) ((insert_nonempty _ _).image _)
        rw [toInt, image_insert, Nat.cast_zero] at ha
        refine insert_subset_insert _ (image_subset_image ?_) ha
        rw [← hfil N le_rfl]
        exact filter_subset _ _
      · obtain ⟨n, hn, hen⟩ := he (m, P) N
        have hU : U n (S n).1 = insert 0 B' := by
          simp only [U, hen]
          rw [hfil n hn]
        have hg : good n (S n).1 := by
          refine ⟨by rwa [hen], ?_⟩
          rw [hU, hen]
          convert hPK
          exact image_add (Nat.castAddMonoidHom ℤ)
        refine ⟨T n, by have := (hT n hg).1; omega, fun q hq => ⟨?_, n + 1, ?_⟩⟩
        · have := (hT n hg).1
          omega
        · have := Rep.step (T := T) (Rep.nil (ok := fun n => good n (S n).1)
            (h := fun n => (e n).1) (T := T) (P := fun n => (e n).2) (m := m)) n (Nat.zero_le n) hg
            (by simp [hen]) q (by rwa [hen])
          rwa [zero_add] at this) (by
    rintro m x ⟨hx, i, hi⟩
    refine ⟨m + x + (range i).sup (fun j => (e j).1) + 1, fun y ⟨hy, j, hj⟩ => ?_⟩
    refine ⟨by omega, j, (hi.concat (by omega) (fun k hk => ?_) hj).resolve_left (by omega)⟩
    have := Finset.le_sup (f := fun j => (e j).1) (mem_range.2 hk)
    omega)
  refine ⟨p, hp, mem_of_superset (hVp 0) ?_, hpL⟩
  rintro x ⟨hx, i, hi⟩
  exact Set.mem_iUnion.2 ⟨i, (hS i).sub ((hVB hi).resolve_left (by omega))⟩

end JSetsPrescribedDifferences
