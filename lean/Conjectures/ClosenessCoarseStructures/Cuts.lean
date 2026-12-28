import Conjectures.ClosenessCoarseStructures.Basic
import Mathlib.Topology.Compactification.StoneCech
import Mathlib.Topology.Instances.Nat
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Order.Filter.Ultrafilter.Cardinality

/-!
# Structures on `ℕ` that cross a small set of cuts

For a nonprincipal ultrafilter `p` on `ℕ` the entourages of the usual metric structure for which the
set of crossed cuts is not in `p` form a finitary coarse structure without a countable base. If `p`
returns to each of its members under shifts in both directions, then this structure has the same
close pairs as the usual metric structure. There are `2 ^ 𝔠` such ultrafilters.
-/

open Set Filter Topology Cardinal
open scoped SetRel

namespace ClosenessCoarseStructures

open CoarseStructure

/-- The coarse structure of the usual metric on `ℕ`. -/
noncomputable def usual : CoarseStructure ℕ := ofMetric ℕ

lemma mem_usual {E : SetRel ℕ ℕ} : E ∈ usual.entourages ↔
    (∀ x, (x, x) ∈ E) ∧ ∃ r : ℕ, ∀ x y, (x, y) ∈ E → x ≤ y + r ∧ y ≤ x + r := by
  have key : ∀ (x y r : ℕ), dist x y ≤ r ↔ x ≤ y + r ∧ y ≤ x + r := by
    intro x y r
    rw [Nat.dist_eq, abs_le, ← @Nat.cast_le ℝ, ← @Nat.cast_le ℝ]
    push_cast
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor
  · rintro ⟨hE, r, hr⟩
    obtain ⟨n, hn⟩ := exists_nat_ge r
    exact ⟨hE, n, fun x y h => (key x y n).1 ((hr x y h).trans hn)⟩
  · rintro ⟨hE, r, hr⟩
    exact ⟨hE, r, fun x y h => (key x y r).2 (hr x y h)⟩

/-- The set `D(E)` of cuts that `E` crosses. The cut `c` lies between `c - 1` and `c`; the condition
forces `1 ≤ c`. -/
def cuts (E : SetRel ℕ ℕ) : Set ℕ := {c | ∃ x y, (x, y) ∈ E ∧ min x y < c ∧ c ≤ max x y}

lemma cuts_mono {E F : SetRel ℕ ℕ} (h : E ⊆ F) : cuts E ⊆ cuts F :=
  fun _ ⟨x, y, hxy, hc⟩ => ⟨x, y, h hxy, hc⟩

lemma cuts_inv (E : SetRel ℕ ℕ) : cuts E.inv = cuts E := by
  ext c
  constructor <;> rintro ⟨x, y, h, h1, h2⟩ <;>
    exact ⟨y, x, h, by rwa [min_comm], by rwa [max_comm]⟩

lemma cuts_comp (E F : SetRel ℕ ℕ) : cuts (E ○ F) ⊆ cuts E ∪ cuts F := by
  rintro c ⟨x, y, ⟨z, h1, h2⟩, h3, h4⟩
  by_cases h : min x z < c ∧ c ≤ max x z
  · exact Or.inl ⟨x, z, h1, h⟩
  · exact Or.inr ⟨z, y, h2, by omega⟩

/-- The structure `𝓔_p` of all entourages of the usual structure for which the set of crossed
cuts is not in the nonprincipal ultrafilter `p`. -/
noncomputable def cutStructure (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ cofinite) :
    CoarseStructure ℕ where
  entourages := {E | E ∈ usual.entourages ∧ cuts E ∉ p}
  refl_mem E h := usual.refl_mem E h.1
  comp_mem E hE F hF := ⟨usual.comp_mem E hE.1 F hF.1, fun h =>
    (Ultrafilter.union_mem_iff.1 (mem_of_superset h (cuts_comp E F))).elim hE.2 hF.2⟩
  inv_mem E hE := ⟨usual.inv_mem E hE.1, by rw [cuts_inv]; exact hE.2⟩
  subset_mem E hE F hF h := ⟨usual.subset_mem E hE.1 F hF h, fun h' =>
    hE.2 (mem_of_superset h' (cuts_mono hF))⟩
  cover := by
    refine eq_univ_of_forall fun ⟨a, b⟩ => ⟨{q | q.1 = q.2 ∨ q = (a, b)},
      ⟨mem_usual.2 ⟨fun x => Or.inl rfl, a + b, ?_⟩, fun h => ?_⟩, Or.inr rfl⟩
    · rintro x y (h | h)
      · obtain rfl : x = y := h
        omega
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        omega
    · have hfin : (cuts {q : ℕ × ℕ | q.1 = q.2 ∨ q = (a, b)}).Finite := by
        refine (finite_Iic (max a b)).subset ?_
        rintro c ⟨x, y, h | h, h1, h2⟩
        · obtain rfl : x = y := h
          omega
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
          exact h2
      exact Ultrafilter.compl_mem_iff_notMem.1 (hp hfin.compl_mem_cofinite) h

variable {p : Ultrafilter ℕ} {hp : (p : Filter ℕ) ≤ cofinite}

/-- The entourage that joins `c - 1` and `c` for each `c ∈ P`. -/
def stepRel (P : Set ℕ) : SetRel ℕ ℕ := {q | q.1 = q.2 ∨ (q.2 ∈ P ∧ q.1 + 1 = q.2)}

lemma stepRel_mem_usual (P : Set ℕ) : stepRel P ∈ usual.entourages := by
  refine mem_usual.2 ⟨fun x => Or.inl rfl, 1, ?_⟩
  rintro x y (h | ⟨-, h⟩) <;> simp only at h <;> omega

lemma cuts_stepRel (P : Set ℕ) : cuts (stepRel P) = {c ∈ P | 1 ≤ c} := by
  ext c
  constructor
  · rintro ⟨x, y, h | ⟨hP, h⟩, h1, h2⟩ <;> simp only at h
    · omega
    · obtain rfl : c = y := by omega
      exact ⟨hP, by omega⟩
  · rintro ⟨hP, hc⟩
    exact ⟨c - 1, c, Or.inr ⟨hP, by simp only; omega⟩, by omega, by omega⟩

lemma finite_notMem {s : Set ℕ} (hp : (p : Filter ℕ) ≤ cofinite) (hs : s.Finite) : s ∉ p :=
  Ultrafilter.compl_mem_iff_notMem.1 (hp hs.compl_mem_cofinite)

lemma cutStructure_subset : (cutStructure p hp).entourages ⊆ usual.entourages := fun _ h => h.1

lemma univ_step_notMem : stepRel univ ∉ (cutStructure p hp).entourages := by
  rintro ⟨-, h⟩
  refine h (mem_of_superset (hp (finite_singleton 0).compl_mem_cofinite) ?_)
  rw [cuts_stepRel]
  exact fun c hc => ⟨trivial, Nat.one_le_iff_ne_zero.2 hc⟩

lemma cutStructure_ssubset : (cutStructure p hp).entourages ⊂ usual.entourages :=
  ⟨cutStructure_subset, fun h => univ_step_notMem (h (stepRel_mem_usual univ))⟩

lemma encard_le_of_near {s : Set ℕ} {x r : ℕ} (h : ∀ y ∈ s, x ≤ y + r ∧ y ≤ x + r) :
    s.encard ≤ (2 * r + 1 : ℕ) := by
  have h1 : s ⊆ ((Finset.Icc (x - r) (x + r) : Finset ℕ) : Set ℕ) := by
    intro y hy
    have := h y hy
    simp only [Finset.coe_Icc, mem_Icc]
    omega
  refine (encard_le_encard h1).trans ?_
  rw [encard_coe_eq_coe_finsetCard, Nat.card_Icc]
  exact_mod_cast (by omega)

lemma usual_finitary : usual.IsFinitary := by
  intro E hE
  obtain ⟨-, r, hr⟩ := mem_usual.1 hE
  refine ⟨2 * r + 1, fun x => ⟨encard_le_of_near (x := x) (r := r) ?_,
    encard_le_of_near (x := x) (r := r) ?_⟩⟩
  · rintro y ⟨_, rfl, h⟩
    exact hr _ _ h
  · rintro y ⟨_, rfl, h⟩
    exact (hr _ _ h).symm

lemma usual_isMetrizable : usual.IsMetrizable := ⟨inferInstance, rfl⟩

lemma cutStructure_finitary : (cutStructure p hp).IsFinitary := fun E hE => usual_finitary E hE.1

/-- **Lemma 2.** For every nonprincipal ultrafilter `p` the structure `𝓔_p` has no countable
base. -/
theorem cutStructure_not_hasCountableBase : ¬ (cutStructure p hp).HasCountableBase := by
  intro hB
  obtain ⟨E₀, hE₀, -⟩ := exists_mem (𝓔 := cutStructure p hp) 0 0
  obtain ⟨F, hF, -, -, hmono, hcof⟩ := exists_seq hB ⟨E₀, hE₀⟩
  have hinf : ∀ n m, ∃ c, m < c ∧ c ∉ cuts (F n) := by
    intro n m
    by_contra! h
    refine finite_notMem hp (finite_Iic m) ?_
    refine mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 (hF n).2) fun c hc => ?_
    by_contra hcm
    exact hc (h c (not_le.1 hcm))
  choose g hg1 hg2 using hinf
  let c : ℕ → ℕ := fun n => Nat.rec (g 0 0) (fun n x => g (n + 1) x) n
  have hc0 : ∀ n, 1 ≤ c n ∧ c n ∉ cuts (F n) := by
    intro n
    cases n with
    | zero => exact ⟨hg1 0 0, hg2 0 0⟩
    | succ n => exact ⟨(Nat.succ_le_succ (Nat.zero_le _)).trans (hg1 (n + 1) (c n)), hg2 _ _⟩
  have hcm : StrictMono c := strictMono_nat_of_lt_succ fun n => hg1 (n + 1) (c n)
  have key : ∀ i : ℕ, i < 2 → {x | ∃ n, n % 2 = i ∧ c n = x} ∈ p := by
    intro i hi
    by_contra hP
    have hmem : stepRel {x | ∃ n, n % 2 = i ∧ c n = x} ∈ (cutStructure p hp).entourages :=
      ⟨stepRel_mem_usual _, fun h => hP (mem_of_superset h (by
        rw [cuts_stepRel]; exact fun _ h => h.1))⟩
    obtain ⟨m, hm⟩ := hcof _ hmem
    have h1 := hc0 (2 * m + i)
    refine h1.2 ⟨c (2 * m + i) - 1, c (2 * m + i), ?_, by omega, by omega⟩
    refine hmono (by omega : m ≤ 2 * m + i) (hm (Or.inr ⟨⟨_, by omega, rfl⟩, ?_⟩))
    simp only
    omega
  obtain ⟨x, ⟨n, hn, hx⟩, ⟨m, hm, hx'⟩⟩ :=
    p.nonempty_of_mem (inter_mem (key 0 (by omega)) (key 1 (by omega)))
  have := hcm.injective (hx.trans hx'.symm)
  omega

theorem cutStructure_not_isMetrizable : ¬ (cutStructure p hp).IsMetrizable :=
  fun h => cutStructure_not_hasCountableBase h.hasCountableBase

/-- Different ultrafilters give different structures. -/
lemma cutStructure_injective {q : Ultrafilter ℕ} {hq : (q : Filter ℕ) ≤ cofinite}
    (h : cutStructure p hp = cutStructure q hq) : p = q := by
  refine Ultrafilter.eq_of_le fun P hP => ?_
  by_contra hPp
  have hmem : stepRel P ∈ (cutStructure p hp).entourages :=
    ⟨stepRel_mem_usual P, fun h => hPp (mem_of_superset h (by
      rw [cuts_stepRel]; exact fun _ h => h.1))⟩
  rw [h] at hmem
  refine hmem.2 (mem_of_superset (inter_mem hP (hq (finite_singleton 0).compl_mem_cofinite)) ?_)
  rw [cuts_stepRel]
  exact fun c hc => ⟨hc.1, Nat.one_le_iff_ne_zero.2 hc.2⟩

/-! ### Close sets -/

/-- The property of the ultrafilter in Lemma 3: for `Z ∈ p` and `m` there are `i, j > m` with
`Z - i ∈ p` and `Z + j ∈ p`. -/
def Returning (p : Ultrafilter ℕ) : Prop :=
  ∀ Z ∈ p, ∀ m : ℕ, (∃ i > m, {c | c + i ∈ Z} ∈ p) ∧ ∃ j > m, {c | j ≤ c ∧ c - j ∈ Z} ∈ p

lemma left_good (hR : Returning p) {X Y : Set ℕ} {r : ℕ}
    (h : ∀ x ∈ X, ∃ y ∈ Y, x ≤ y + r ∧ y ≤ x + r) (j : ℕ) :
    ∃ R, ∀ᶠ c in p, ∀ x ∈ X, x + j = c → ∃ y ∈ Y, y < c ∧ x ≤ y + R := by
  by_cases hZ : {c | ∃ x ∈ X, x + j = c} ∈ p
  · obtain ⟨i, hi, hi'⟩ := (hR _ hZ r).2
    refine ⟨i + r, mem_of_superset hi' ?_⟩
    rintro c ⟨hic, x', hx', hx'c⟩ x - hxc
    obtain ⟨y, hy, h1, h2⟩ := h x' hx'
    exact ⟨y, hy, by omega, by omega⟩
  · refine ⟨0, mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hZ) ?_⟩
    exact fun c hc x hx hxc => (hc ⟨x, hx, hxc⟩).elim

lemma right_good (hR : Returning p) {X Y : Set ℕ} {r : ℕ}
    (h : ∀ x ∈ X, ∃ y ∈ Y, x ≤ y + r ∧ y ≤ x + r) (j : ℕ) :
    ∃ R, ∀ᶠ c in p, ∀ x ∈ X, x + 1 = c + j → ∃ y ∈ Y, c ≤ y ∧ y ≤ x + R := by
  by_cases hZ : {c | ∃ x ∈ X, x + 1 = c + j} ∈ p
  · obtain ⟨i, hi, hi'⟩ := (hR _ hZ r).1
    refine ⟨i + r, mem_of_superset hi' ?_⟩
    rintro c ⟨x', hx', hx'c⟩ x - hxc
    obtain ⟨y, hy, h1, h2⟩ := h x' hx'
    exact ⟨y, hy, by omega, by omega⟩
  · refine ⟨0, mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hZ) ?_⟩
    exact fun c hc x hx hxc => (hc ⟨x, hx, hxc⟩).elim

/-- A cut `c` is good for `(X, Y)` if every point of `X` within `r` of the cut has a point of `Y`
on the same side within distance `R`. -/
def GoodCut (X Y : Set ℕ) (r R c : ℕ) : Prop :=
  ∀ x ∈ X, (x < c → c ≤ x + r → ∃ y ∈ Y, y < c ∧ x ≤ y + R) ∧
    (c ≤ x → x < c + r → ∃ y ∈ Y, c ≤ y ∧ y ≤ x + R)

/-- The claim in Section 4 for one of the two pairs: some `R` works for almost all cuts. -/
lemma exists_goodCut (hR : Returning p) {X Y : Set ℕ} {r : ℕ}
    (h : ∀ x ∈ X, ∃ y ∈ Y, x ≤ y + r ∧ y ≤ x + r) :
    ∃ R₀, ∀ R ≥ R₀, ∀ᶠ c in p, GoodCut X Y r R c := by
  choose f hf using left_good hR h
  choose g hg using right_good hR h
  refine ⟨∑ j ∈ Finset.range (r + 1), (f j + g j), fun R hRR => ?_⟩
  have h1 := (eventually_all_finset (Finset.range (r + 1))).2 fun j _ => (hf j).and (hg j)
  filter_upwards [h1] with c hc x hx
  have hle : ∀ j ≤ r, f j + g j ≤ R := fun j hj =>
    (Finset.single_le_sum (f := fun j => f j + g j) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hj))).trans hRR
  constructor
  · intro h1 h2
    have hj : c - x ≤ r := by omega
    obtain ⟨y, hy, h3, h4⟩ :=
      (hc (c - x) (Finset.mem_range.2 (by omega))).1 x hx (by omega)
    have := hle _ hj
    exact ⟨y, hy, h3, by omega⟩
  · intro h1 h2
    have hj : x + 1 - c ≤ r := by omega
    obtain ⟨y, hy, h3, h4⟩ :=
      (hc (x + 1 - c) (Finset.mem_range.2 (by omega))).2 x hx (by omega)
    have := hle _ hj
    exact ⟨y, hy, h3, by omega⟩

/-- An ultrafilter contains a member of a given member in which different points have distance at
least `k`. -/
lemma exists_sparse {G : Set ℕ} (hG : G ∈ p) (k : ℕ) :
    ∃ Φ ∈ p, Φ ⊆ G ∧ ∀ c ∈ Φ, ∀ c' ∈ Φ, c < c' → c + k ≤ c' := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨G, hG, Subset.rfl, fun c _ c' _ h => by omega⟩
  have h1 : (⋃ a ∈ Iio k, {c : ℕ | c % k = a}) ∈ p :=
    mem_of_superset univ_mem fun c _ => mem_biUnion (Nat.mod_lt c hk) rfl
  obtain ⟨a, -, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff (finite_Iio k)).1 h1
  refine ⟨_, inter_mem hG ha, inter_subset_left, ?_⟩
  rintro c ⟨-, hc⟩ c' ⟨-, hc'⟩ hlt
  have h2 : k ∣ c' - c := (Nat.modEq_iff_dvd' hlt.le).1 (hc.trans hc'.symm)
  have := Nat.le_of_dvd (by omega) h2
  omega

/-- The entourage that contains the pairs of distance at most `R` that cross no cut in `Φ`. -/
def avoid (Φ : Set ℕ) (R : ℕ) : SetRel ℕ ℕ :=
  {q | (q.1 ≤ q.2 + R ∧ q.2 ≤ q.1 + R) ∧ ∀ c ∈ Φ, ¬ (min q.1 q.2 < c ∧ c ≤ max q.1 q.2)}

lemma avoid_mem {Φ : Set ℕ} (hΦ : Φ ∈ p) (R : ℕ) : avoid Φ R ∈ (cutStructure p hp).entourages := by
  refine ⟨mem_usual.2 ⟨fun x => ⟨by simp, fun c _ h => by simp only at h; omega⟩, R,
    fun x y h => h.1⟩, fun h => ?_⟩
  obtain ⟨c, h1, x, y, hxy, hc⟩ := p.nonempty_of_mem (inter_mem hΦ h)
  exact hxy.2 c h1 hc

/-- The three cases in Section 4. -/
lemma exists_avoid {X Y Φ : Set ℕ} {r R : ℕ} (hrR : r ≤ R)
    (h : ∀ x ∈ X, ∃ y ∈ Y, x ≤ y + r ∧ y ≤ x + r) (hgood : ∀ c ∈ Φ, GoodCut X Y r R c)
    (hΦ : ∀ c ∈ Φ, ∀ c' ∈ Φ, c < c' → c + (R + r) ≤ c') :
    X ⊆ (avoid Φ R).image Y := by
  intro x hx
  by_cases h2 : ∃ c ∈ Φ, x < c ∧ c ≤ x + r
  · obtain ⟨c, hc, h3, h4⟩ := h2
    obtain ⟨y, hy, h5, h6⟩ := (hgood c hc x hx).1 h3 h4
    refine ⟨y, hy, ⟨by simp only; omega, by simp only; omega⟩, fun c' hc' h7 => ?_⟩
    simp only at h7
    have := hΦ c' hc' c hc (by omega)
    omega
  by_cases h3 : ∃ c ∈ Φ, c ≤ x ∧ x < c + r
  · obtain ⟨c, hc, h3, h4⟩ := h3
    obtain ⟨y, hy, h5, h6⟩ := (hgood c hc x hx).2 h3 h4
    refine ⟨y, hy, ⟨by simp only; omega, by simp only; omega⟩, fun c' hc' h7 => ?_⟩
    simp only at h7
    have := hΦ c hc c' hc' (by omega)
    omega
  · push Not at h2 h3
    obtain ⟨y, hy, h4, h5⟩ := h x hx
    refine ⟨y, hy, ⟨by simp only; omega, by simp only; omega⟩, fun c' hc' h7 => ?_⟩
    simp only at h7
    have := h2 c' hc'
    have := h3 c' hc'
    omega

/-- For a returning ultrafilter the structure `𝓔_p` has the same close pairs as the usual one. -/
theorem cutStructure_deltaEquiv (hR : Returning p) : (cutStructure p hp).DeltaEquiv usual := by
  intro A B
  refine ⟨fun ⟨E, hE, h⟩ => ⟨E, hE.1, h⟩, ?_⟩
  rintro ⟨E, hE, hAB, hBA⟩
  obtain ⟨-, r, hr⟩ := mem_usual.1 hE
  have h1 : ∀ x ∈ A, ∃ y ∈ B, x ≤ y + r ∧ y ≤ x + r := fun x hx =>
    let ⟨y, hy, hxy⟩ := hAB hx
    ⟨y, hy, (hr _ _ hxy).symm⟩
  have h2 : ∀ x ∈ B, ∃ y ∈ A, x ≤ y + r ∧ y ≤ x + r := fun x hx =>
    let ⟨y, hy, hxy⟩ := hBA hx
    ⟨y, hy, (hr _ _ hxy).symm⟩
  obtain ⟨R₁, hR₁⟩ := exists_goodCut hR h1
  obtain ⟨R₂, hR₂⟩ := exists_goodCut hR h2
  let R := R₁ + R₂ + r
  obtain ⟨Φ, hΦ, hG, hs⟩ := exists_sparse
    (inter_mem (hR₁ R (by omega)) (hR₂ R (by omega))) (R + r)
  exact ⟨avoid Φ R, avoid_mem hΦ R,
    exists_avoid (by omega) h1 (fun c hc => (hG hc).1) hs,
    exists_avoid (by omega) h2 (fun c hc => (hG hc).2) hs⟩

/-- Remark 2: if `p` contains the range of a sequence of positive integers with gaps that tend to
infinity, then this range and its shift by one are close in the usual structure but not in
`𝓔_p`. In particular not every nonprincipal ultrafilter works. -/
theorem not_close_of_sparse {c : ℕ → ℕ} (hc0 : 1 ≤ c 0) (hc : StrictMono c)
    (hgap : Tendsto (fun n => c (n + 1) - c n) atTop atTop) (hcp : range c ∈ p) :
    usual.Close (range c) (range fun n => c n - 1) ∧
      ¬ (cutStructure p hp).Close (range c) (range fun n => c n - 1) := by
  have hc1 : ∀ n, 1 ≤ c n := fun n => hc0.trans (hc.monotone (Nat.zero_le n))
  constructor
  · refine ⟨{q | q.1 ≤ q.2 + 1 ∧ q.2 ≤ q.1 + 1}, mem_usual.2 ⟨fun x => by simp, 1,
      fun x y h => h⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, by simp only [mem_ofPred_eq]; omega⟩
    · rintro _ ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, by simp only [mem_ofPred_eq]; omega⟩
  · rintro ⟨E, hE, h1, -⟩
    obtain ⟨-, r, hr⟩ := mem_usual.1 hE.1
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hgap.eventually_gt_atTop (r + 1))
    refine hE.2 (mem_of_superset (inter_mem hcp
      (hp (finite_Iic (c N)).compl_mem_cofinite)) ?_)
    rintro _ ⟨⟨n, rfl⟩, hn⟩
    have hn' : N < n := by
      by_contra h
      exact hn (hc.monotone (not_lt.1 h))
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := h1 ⟨n, rfl⟩
    have h2 : c k - 1 ≤ c n + r ∧ c n ≤ c k - 1 + r := hr _ _ hk
    have h3 := hc1 k
    have h4 := hc1 n
    obtain rfl : k = n := by
      rcases lt_trichotomy k n with h | h | h
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        have h5 := hN m (by omega)
        have h6 := hc.monotone (by omega : k ≤ m)
        omega
      · exact h
      · have h5 := hN n (by omega)
        have h6 := hc.monotone (by omega : n + 1 ≤ k)
        omega
    exact ⟨c k - 1, c k, hk, by omega, by omega⟩

/-! ### Returning ultrafilters -/

/-- A point of a minimal set for a pair of maps `f, g` with `g ∘ f = id` on the set is a cluster
point of its orbit under `f`. -/
lemma mapClusterPt_of_minimal {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f g : Y → Y}
    (hf : Continuous f) (hg : Continuous g) {M : Set Y} (hM : IsClosed M)
    (hfM : MapsTo f M M) (hgf : ∀ x ∈ M, g (f x) = x)
    (hmin : ∀ V ⊆ M, IsClosed V → V.Nonempty → MapsTo f V V → MapsTo g V V → V = M)
    {x : Y} (hx : x ∈ M) : MapClusterPt x atTop fun n => f^[n] x := by
  have hit : ∀ n, f^[n] x ∈ M := fun n => hfM.iterate n hx
  have hL : {y | MapClusterPt y atTop fun n => f^[n] x} = M := by
    refine hmin _ ?_ isClosed_setOfPred_clusterPt (exists_clusterPt_of_compactSpace _) ?_ ?_
    · intro y hy
      by_contra h
      obtain ⟨n, hn⟩ := (MapClusterPt.frequently hy (hM.isOpen_compl.mem_nhds h)).exists
      exact hn (hit n)
    · intro y hy
      have h1 := MapClusterPt.continuousAt_comp hf.continuousAt hy
      refine MapClusterPt.of_comp (φ := fun n => n + 1) (tendsto_add_atTop_nat 1) ?_
      refine h1.congrFun (Eventually.of_forall fun n => ?_)
      simp [Function.iterate_succ_apply']
    · intro y hy
      have h1 := MapClusterPt.continuousAt_comp hg.continuousAt hy
      have h2 : MapClusterPt (g y) (map (fun n => n + 1) atTop) (g ∘ fun n => f^[n] x) := by
        rwa [map_add_atTop_eq_nat]
      refine (show MapClusterPt (g y) atTop ((g ∘ fun n => f^[n] x) ∘ fun n => n + 1) from
        h2).congrFun (Eventually.of_forall fun n => ?_)
      simp only [Function.comp, Function.iterate_succ_apply']
      exact hgf _ (hit n)
  rw [← hL] at hx
  exact hx

/-- Every nonempty closed set that two maps of a compact space send into itself contains a minimal
such set. -/
lemma exists_minimal {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] {f g : Y → Y} {K : Set Y}
    (hK : IsClosed K) (hne : K.Nonempty) (hf : MapsTo f K K) (hg : MapsTo g K K) :
    ∃ M ⊆ K, IsClosed M ∧ M.Nonempty ∧ MapsTo f M M ∧ MapsTo g M M ∧
      ∀ V ⊆ M, IsClosed V → V.Nonempty → MapsTo f V V → MapsTo g V V → V = M := by
  let S : Set (Set Y) := {V | IsClosed V ∧ V.Nonempty ∧ MapsTo f V V ∧ MapsTo g V V}
  obtain ⟨M, hMK, hM⟩ := zorn_superset_nonempty S (fun c hc hchain hcne => by
    refine ⟨⋂₀ c, ⟨isClosed_sInter fun V hV => (hc hV).1, ?_, ?_, ?_⟩,
      fun V hV => sInter_subset_of_mem hV⟩
    · have : Nonempty c := hcne.to_subtype
      exact IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed
        (fun V hV W hW => (hchain.total hV hW).elim (fun h => ⟨V, hV, Subset.rfl, h⟩)
          fun h => ⟨W, hW, h, Subset.rfl⟩) (fun V hV => (hc hV).2.1)
        (fun V hV => (hc hV).1.isCompact) (fun V hV => (hc hV).1)
    · exact fun x hx V hV => (hc hV).2.2.1 (hx V hV)
    · exact fun x hx V hV => (hc hV).2.2.2 (hx V hV)) K ⟨hK, hne, hf, hg⟩
  exact ⟨M, hMK, hM.prop.1, hM.prop.2.1, hM.prop.2.2.1, hM.prop.2.2.2,
    fun V hV h1 h2 h3 h4 => (hM.eq_of_subset ⟨h1, h2, h3, h4⟩ hV)⟩

lemma continuous_map (m : ℕ → ℕ) : Continuous (Ultrafilter.map m) :=
  continuous_generateFrom_iff.2 (by
    rintro _ ⟨s, rfl⟩
    exact ultrafilter_isOpen_basic (m ⁻¹' s))

lemma iterate_map (m : ℕ → ℕ) (n : ℕ) (p : Ultrafilter ℕ) :
    (Ultrafilter.map m)^[n] p = p.map m^[n] := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', ih, Ultrafilter.map_map,
      ← Function.iterate_succ']

/-- **Lemma 3**, in a form that finds the ultrafilter in a given closed set of nonprincipal
ultrafilters that is invariant under the shift and its inverse. -/
theorem exists_returning {K : Set (Ultrafilter ℕ)} (hK : IsClosed K) (hne : K.Nonempty)
    (hcof : ∀ p ∈ K, (p : Filter ℕ) ≤ cofinite)
    (hs : MapsTo (Ultrafilter.map Nat.succ) K K) (hpr : MapsTo (Ultrafilter.map Nat.pred) K K) :
    ∃ p ∈ K, Returning p := by
  obtain ⟨M, hMK, hM, ⟨p, hp⟩, h1, h2, hmin⟩ := exists_minimal hK hne hs hpr
  refine ⟨p, hMK hp, fun Z hZ m => ?_⟩
  have hnhds : ∀ᶠ q : Ultrafilter ℕ in 𝓝 p, Z ∈ q := (ultrafilter_isOpen_basic Z).mem_nhds hZ
  have hps : ∀ q ∈ M, Ultrafilter.map Nat.pred (Ultrafilter.map Nat.succ q) = q := by
    intro q _
    rw [Ultrafilter.map_map]
    exact Ultrafilter.map_id q
  have hsp : ∀ q ∈ M, Ultrafilter.map Nat.succ (Ultrafilter.map Nat.pred q) = q := by
    intro q hq
    refine Ultrafilter.eq_of_le fun s hsq => ?_
    have h0 : ({0}ᶜ : Set ℕ) ∈ q := hcof q (hMK hq) (finite_singleton 0).compl_mem_cofinite
    refine Ultrafilter.mem_map.2 (Ultrafilter.mem_map.2 (mem_of_superset (inter_mem hsq h0) ?_))
    rintro (_ | c) ⟨hc, h0⟩
    · exact (h0 rfl).elim
    · exact hc
  constructor
  · have hcl := mapClusterPt_of_minimal (continuous_map _) (continuous_map _) hM h1 hps
      hmin hp
    obtain ⟨i, hi, hZi⟩ := (frequently_atTop'.1 (hcl.frequently hnhds)) m
    refine ⟨i, hi, ?_⟩
    rw [iterate_map] at hZi
    refine mem_of_superset (Ultrafilter.mem_map.1 hZi) fun c hc => ?_
    simpa [Nat.succ_iterate] using hc
  · have hcl := mapClusterPt_of_minimal (continuous_map _) (continuous_map _) hM h2 hsp
      (fun V hV a b c d => hmin V hV a b d c) hp
    obtain ⟨i, hi, hZi⟩ := (frequently_atTop'.1 (hcl.frequently hnhds)) m
    refine ⟨i, hi, ?_⟩
    rw [iterate_map] at hZi
    refine mem_of_superset (inter_mem (Ultrafilter.mem_map.1 hZi)
      (hcof p (hMK hp) (finite_Iio i).compl_mem_cofinite)) fun c hc => ?_
    refine ⟨not_lt.1 hc.2, ?_⟩
    simpa [Nat.pred_iterate] using hc.1

/-! ### Many returning ultrafilters -/

/-- The points of the interval `[4ⁿ, 4ⁿ + n]` that have distance at least `m` from its ends. -/
def core (n m : ℕ) : Set ℕ := {x | 4 ^ n + m ≤ x ∧ x + m ≤ 4 ^ n + n}

lemma core_mono {n m m' : ℕ} (h : m ≤ m') : core n m' ⊆ core n m := fun x hx => by
  simp only [core, mem_ofPred_eq] at *
  omega

lemma core_disjoint {n n' m m' x : ℕ} (h : x ∈ core n m) (h' : x ∈ core n' m') : n = n' := by
  simp only [core, mem_ofPred_eq] at h h'
  have key : ∀ a b : ℕ, a < b → 4 ^ a + a < 4 ^ b := by
    intro a b hab
    have h1 : 4 ^ (a + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by omega) hab
    have h2 : a < 4 ^ a := Nat.lt_pow_self (by omega)
    rw [pow_succ] at h1
    omega
  rcases lt_trichotomy n n' with hlt | heq | hlt
  · have := key _ _ hlt; omega
  · exact heq
  · have := key _ _ hlt; omega

/-- The filter generated by the unions of the sets `core n m` over `n ∈ Q`, for `Q ∈ q`
and `m ∈ ℕ`. -/
def coreFilter (q : Ultrafilter ℕ) : Filter ℕ where
  sets := {A | ∃ m, ∀ᶠ n in q, core n m ⊆ A}
  univ_sets := ⟨0, Eventually.of_forall fun _ => subset_univ _⟩
  sets_of_superset := fun ⟨m, h⟩ hAB => ⟨m, h.mono fun _ h' => h'.trans hAB⟩
  inter_sets := fun ⟨m, h⟩ ⟨m', h'⟩ => ⟨max m m', (h.and h').mono fun _ h'' =>
    subset_inter ((core_mono (le_max_left _ _)).trans h''.1)
      ((core_mono (le_max_right _ _)).trans h''.2)⟩

lemma mem_coreFilter {q : Ultrafilter ℕ} {A : Set ℕ} :
    A ∈ coreFilter q ↔ ∃ m, ∀ᶠ n in q, core n m ⊆ A := Iff.rfl

lemma eventually_ge {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ cofinite) (N : ℕ) :
    ∀ᶠ n in q, N ≤ n :=
  mem_of_superset (hq (finite_Iio N).compl_mem_cofinite) fun n (h : ¬ n < N) => not_lt.1 h

lemma coreFilter_neBot {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ cofinite) :
    (coreFilter q).NeBot := by
  refine ⟨fun h => ?_⟩
  obtain ⟨m, hm⟩ := mem_coreFilter.1 (h ▸ mem_bot : ∅ ∈ coreFilter q)
  obtain ⟨n, hn, hn'⟩ := (hm.and (eventually_ge hq (2 * m))).exists
  exact hn (show 4 ^ n + m ∈ core n m from ⟨le_rfl, by omega⟩)

lemma coreFilter_le_cofinite {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ cofinite) :
    coreFilter q ≤ cofinite := by
  rw [Nat.cofinite_eq_atTop]
  intro A hA
  obtain ⟨N, hN⟩ := mem_atTop_sets.1 hA
  refine ⟨0, (eventually_ge hq N).mono fun n hn x hx => hN x ?_⟩
  have h2 : n < 4 ^ n := Nat.lt_pow_self (by omega)
  have := hx.1
  omega

/-- For each nonprincipal ultrafilter `q` there is a returning ultrafilter that contains the filter
`coreFilter q`. -/
lemma exists_returning_le {q : Ultrafilter ℕ} (hq : (q : Filter ℕ) ≤ cofinite) :
    ∃ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ coreFilter q ∧ Returning p := by
  have := coreFilter_neBot hq
  refine exists_returning (K := {p | (p : Filter ℕ) ≤ coreFilter q}) ?_
    ⟨Ultrafilter.of _, Ultrafilter.of_le _⟩ (fun p hp => hp.trans (coreFilter_le_cofinite hq)) ?_ ?_
  · have : {p : Ultrafilter ℕ | (p : Filter ℕ) ≤ coreFilter q} =
        ⋂ A ∈ coreFilter q, {p : Ultrafilter ℕ | A ∈ p} := by
      ext p
      simp only [mem_iInter]
      rfl
    rw [this]
    exact isClosed_biInter fun A _ => ultrafilter_isClosed_basic A
  · rintro p hp A ⟨m, hm⟩
    refine hp ⟨m + 1, hm.mono fun n hn x hx => hn ?_⟩
    simp only [core, mem_ofPred_eq] at *
    omega
  · rintro p hp A ⟨m, hm⟩
    refine hp ⟨m + 1, hm.mono fun n hn x hx => hn ?_⟩
    simp only [core, mem_ofPred_eq, Nat.pred_eq_sub_one] at *
    omega

lemma eq_of_le_coreFilter {p q q' : Ultrafilter ℕ} (h : (p : Filter ℕ) ≤ coreFilter q)
    (h' : (p : Filter ℕ) ≤ coreFilter q') : q = q' := by
  refine Ultrafilter.eq_of_le fun Q hQ => ?_
  by_contra hQ'
  have h1 : (⋃ n ∈ Q, core n 0) ∈ p := h' ⟨0, mem_of_superset hQ fun n hn =>
    subset_biUnion_of_mem (u := fun n => core n 0) hn⟩
  have h2 : (⋃ n ∈ Qᶜ, core n 0) ∈ p :=
    h ⟨0, mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hQ') fun n hn =>
      subset_biUnion_of_mem (u := fun n => core n 0) hn⟩
  obtain ⟨x, hx1, hx2⟩ := p.nonempty_of_mem (inter_mem h1 h2)
  obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.1 hx1
  obtain ⟨n', hn', hxn'⟩ := mem_iUnion₂.1 hx2
  exact hn' (core_disjoint hxn hxn' ▸ hn)

/-- There are `2 ^ 𝔠` nonprincipal ultrafilters on `ℕ`. -/
lemma mk_nonprincipal : #{q : Ultrafilter ℕ // (q : Filter ℕ) ≤ cofinite} = 2 ^ 𝔠 := by
  have h0 : #(Ultrafilter ℕ) = 2 ^ 𝔠 := by
    rw [mk_ultrafilter_of_infinite, mk_nat, two_power_aleph0]
  have : Infinite (Ultrafilter ℕ) := Infinite.of_injective pure Ultrafilter.pure_injective
  have h1 := mk_compl_of_infinite (range (pure : ℕ → Ultrafilter ℕ)) (by
    refine mk_range_le.trans_lt ?_
    rw [h0, mk_nat]
    exact aleph0_lt_continuum.trans (cantor 𝔠))
  rw [← h0, ← h1]
  refine mk_congr (Equiv.subtypeEquivRight fun q => ⟨?_, fun h => ?_⟩)
  · rintro hq ⟨a, rfl⟩
    exact finite_notMem hq (finite_singleton a) (mem_pure.2 rfl)
  · exact q.le_cofinite_or_eq_pure.resolve_right fun ⟨a, ha⟩ => h ⟨a, ha.symm⟩

/-- There are at most `2 ^ 𝔠` coarse structures on `ℕ`. -/
lemma mk_coarseStructure_le : #(CoarseStructure ℕ) ≤ 2 ^ 𝔠 := by
  have h := mk_le_of_injective (f := fun 𝓔 : CoarseStructure ℕ => 𝓔.entourages)
    fun _ _ h => CoarseStructure.ext h
  rwa [mk_set, mk_set, mk_eq_aleph0 (ℕ × ℕ), two_power_aleph0] at h

/-- There are exactly `2 ^ 𝔠` finitary coarse structures that are smaller than the usual one, have
the same close pairs and are not metrizable. -/
theorem mk_smaller : #{𝓔 : CoarseStructure ℕ | 𝓔.entourages ⊂ usual.entourages ∧ 𝓔.IsFinitary ∧
    𝓔.DeltaEquiv usual ∧ ¬ 𝓔.IsMetrizable} = 2 ^ 𝔠 := by
  refine le_antisymm ((mk_set_le _).trans mk_coarseStructure_le) ?_
  rw [← mk_nonprincipal]
  choose P hP hR using fun q : {q : Ultrafilter ℕ // (q : Filter ℕ) ≤ cofinite} =>
    exists_returning_le q.2
  have hPc := fun q => (hP q).trans (coreFilter_le_cofinite q.2)
  refine mk_le_of_injective (f := fun q => ⟨cutStructure (P q) (hPc q), cutStructure_ssubset,
    cutStructure_finitary, cutStructure_deltaEquiv (hR q), cutStructure_not_isMetrizable⟩) ?_
  intro q q' h
  have h1 : P q = P q' := cutStructure_injective (hp := hPc q) (hq := hPc q')
    (congrArg Subtype.val h)
  exact Subtype.ext (eq_of_le_coreFilter (hP q) (h1 ▸ hP q'))

end ClosenessCoarseStructures
