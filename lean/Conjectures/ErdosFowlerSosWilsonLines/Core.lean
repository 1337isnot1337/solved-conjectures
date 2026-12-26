import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.Configuration
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic

/-!
# A sharp line bound for finite linear spaces

A formalization of `results/erdos-fowler-sos-wilson-lines/PROOF.md`.  A finite linear space on
a finite set of points is a finite set of point sets (lines), each with at least two points,
such that every pair of distinct points lies on exactly one line.

On `v = n² + n + 1` points with at least two lines, outside the three exceptions (near pencils,
projective planes of order `n`, projective planes of order `n` with one line broken):

* `line_bound` : for `n ≥ 3` there are at least `n² + 3n + 1` lines;
* `equality_iff` : for `n ≥ 5`, the spaces with exactly `n² + 3n + 1` lines are the planes of
  order `n` with two lines broken into `n + 1` lines each, and the deletions from a projective
  plane of order `n + 1` in which two lines keep at most one point each;
* `equality_possible_iff` : for `n ≥ 5` such a space exists iff there is a projective plane of
  order `n` or `n + 1`;
* `disjoint_line_bound` (`n ≥ 3`), `disjoint_equality_iff` and `disjoint_line_bound_of_no_plane`
  (`n ≥ 5`) : the statements about two disjoint lines of size `n + 1`.
-/

namespace ErdosFowlerSosWilsonLines

open Finset

/-! ## Definitions -/

variable {α β : Type*}

/-- `lines` is a linear space on the point set `S`. -/
def IsTwoDesignOn (S : Finset α) (lines : Finset (Finset α)) : Prop :=
  (∀ L ∈ lines, L ⊆ S ∧ 2 ≤ L.card) ∧
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∃! L : Finset α, L ∈ lines ∧ x ∈ L ∧ y ∈ L

/-- A near pencil: a linear space with a line containing all points but one. -/
def IsNearPencil {v : ℕ} (lines : Finset (Finset (Fin v))) : Prop :=
  IsTwoDesignOn univ lines ∧ ∃ L ∈ lines, L.card + 1 = v

/-- Families of point sets on `n² + n + 1` points. -/
abbrev LineFamily (n : ℕ) := Finset (Finset (Fin (n ^ 2 + n + 1)))

/-- A projective plane of order `n`: a linear space on `n² + n + 1` points with all lines of
size `n + 1`. -/
def IsProjectivePlane (n : ℕ) (lines : LineFamily n) : Prop :=
  2 ≤ n ∧ IsTwoDesignOn univ lines ∧ ∀ L ∈ lines, L.card = n + 1

/-- A projective plane of order `n` with one line replaced by a linear space, with at least two
lines, on its points. -/
def IsOneLineBreak (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ plane : LineFamily n, IsProjectivePlane n plane ∧
    ∃ L ∈ plane, ∃ replacement : LineFamily n,
      2 ≤ replacement.card ∧ IsTwoDesignOn L replacement ∧
      lines = plane.erase L ∪ replacement

/-- Construction A: a projective plane of order `n` with two different lines replaced by linear
spaces with exactly `n + 1` lines each. -/
def IsTwoLineBreak (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ plane : LineFamily n, IsProjectivePlane n plane ∧
    ∃ L₁ ∈ plane, ∃ L₂ ∈ plane, L₁ ≠ L₂ ∧ ∃ R₁ R₂ : LineFamily n,
      R₁.card = n + 1 ∧ IsTwoDesignOn L₁ R₁ ∧ R₂.card = n + 1 ∧ IsTwoDesignOn L₂ R₂ ∧
      lines = (plane.erase L₁).erase L₂ ∪ R₁ ∪ R₂

/-- The points that `φ` sends into `M`. -/
def trace [Fintype α] [DecidableEq β] (φ : α → β) (M : Finset β) : Finset α :=
  univ.filter fun x => φ x ∈ M

/-- The form in which constructions B and C appear here: take a projective plane of order `n + 1` and keep `n² + n + 1` of its
points (the image of `φ`), in such a way that two different lines `M₁`, `M₂` keep at most one
point each.  The lines are the traces with at least two points. -/
def IsPlaneDeletion (n : ℕ) (lines : LineFamily n) : Prop :=
  ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane ∧
    ∃ φ : Fin (n ^ 2 + n + 1) ↪ Fin ((n + 1) ^ 2 + (n + 1) + 1),
      ∃ M₁ ∈ plane, ∃ M₂ ∈ plane, M₁ ≠ M₂ ∧ (trace φ M₁).card ≤ 1 ∧ (trace φ M₂).card ≤ 1 ∧
        lines = (plane.image (trace φ)).filter fun L => 2 ≤ L.card

/-! ## Basic facts about linear spaces -/

section basic

variable [DecidableEq α] {S : Finset α} {𝓛 : Finset (Finset α)}

/-- The lines through `x`. -/
def thru (𝓛 : Finset (Finset α)) (x : α) : Finset (Finset α) := 𝓛.filter fun L => x ∈ L

lemma mem_thru {x : α} {L : Finset α} : L ∈ thru 𝓛 x ↔ L ∈ 𝓛 ∧ x ∈ L := mem_filter

omit [DecidableEq α] in
lemma IsTwoDesignOn.sub (h : IsTwoDesignOn S 𝓛) {L} (hL : L ∈ 𝓛) : L ⊆ S := (h.1 L hL).1

omit [DecidableEq α] in
lemma IsTwoDesignOn.two (h : IsTwoDesignOn S 𝓛) {L} (hL : L ∈ 𝓛) : 2 ≤ L.card := (h.1 L hL).2

omit [DecidableEq α] in
lemma IsTwoDesignOn.eq_of_mem (h : IsTwoDesignOn S 𝓛) {L M} (hL : L ∈ 𝓛) (hM : M ∈ 𝓛)
    {x y : α} (hxy : x ≠ y) (hxL : x ∈ L) (hyL : y ∈ L) (hxM : x ∈ M) (hyM : y ∈ M) : L = M :=
  (h.2 x (h.sub hL hxL) y (h.sub hL hyL) hxy).unique ⟨hL, hxL, hyL⟩ ⟨hM, hxM, hyM⟩

omit [DecidableEq α] in
lemma IsTwoDesignOn.line (h : IsTwoDesignOn S 𝓛) {x y : α} (hx : x ∈ S) (hy : y ∈ S)
    (hxy : x ≠ y) : ∃ L ∈ 𝓛, x ∈ L ∧ y ∈ L :=
  (h.2 x hx y hy hxy).exists

lemma IsTwoDesignOn.inter_le_one (h : IsTwoDesignOn S 𝓛) {L M} (hL : L ∈ 𝓛) (hM : M ∈ 𝓛)
    (hLM : L ≠ M) : (L ∩ M).card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_inter] at hx hy
  by_contra hxy
  exact hLM (h.eq_of_mem hL hM hxy hx.1 hy.1 hx.2 hy.2)

omit [DecidableEq α] in
/-- A linear space contained in another one on the same points is equal to it. -/
lemma IsTwoDesignOn.eq_of_subset {𝓜 : Finset (Finset α)} (h : IsTwoDesignOn S 𝓛)
    (h' : IsTwoDesignOn S 𝓜) (hsub : 𝓛 ⊆ 𝓜) : 𝓛 = 𝓜 := by
  refine Subset.antisymm hsub fun M hM => ?_
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (h'.two hM)
  obtain ⟨L, hL, hxL, hyL⟩ := h.line (h'.sub hM hx) (h'.sub hM hy) hxy
  rwa [h'.eq_of_mem hM (hsub hL) hxy hx hy hxL hyL]

/-- The other points of the lines of a subfamily through `x` are disjoint. -/
lemma IsTwoDesignOn.pairwiseDisjoint_erase (h : IsTwoDesignOn S 𝓛) {G : Finset (Finset α)}
    (hG : G ⊆ 𝓛) (x : α) :
    ((thru G x : Finset (Finset α)) : Set (Finset α)).PairwiseDisjoint (fun L => L.erase x) := by
  intro L hL M hM hLM
  rw [mem_coe, mem_thru] at hL hM
  refine disjoint_left.2 fun y hyL hyM => hLM ?_
  rw [mem_erase] at hyL hyM
  exact h.eq_of_mem (hG hL.1) (hG hM.1) hyL.1.symm hL.2 hyL.2 hM.2 hyM.2

lemma IsTwoDesignOn.biUnion_erase (h : IsTwoDesignOn S 𝓛) {x : α} (hx : x ∈ S) :
    (thru 𝓛 x).biUnion (fun L => L.erase x) = S.erase x := by
  ext y
  simp only [mem_biUnion, mem_thru, mem_erase]
  constructor
  · rintro ⟨L, ⟨hL, _⟩, hyx, hyL⟩
    exact ⟨hyx, h.sub hL hyL⟩
  · rintro ⟨hyx, hy⟩
    obtain ⟨L, hL, hxL, hyL⟩ := h.line hx hy hyx.symm
    exact ⟨L, ⟨hL, hxL⟩, hyx, hyL⟩

lemma card_erase_sum {G : Finset (Finset α)} {x : α} :
    ∑ L ∈ thru G x, (L.erase x).card = ∑ L ∈ thru G x, (L.card - 1) :=
  sum_congr rfl fun _ hL => card_erase_of_mem (mem_thru.1 hL).2

/-- The lines through `x` partition the other points. -/
lemma IsTwoDesignOn.sum_thru (h : IsTwoDesignOn S 𝓛) {x : α} (hx : x ∈ S) :
    ∑ L ∈ thru 𝓛 x, (L.card - 1) = S.card - 1 := by
  rw [← card_erase_sum, ← card_biUnion (h.pairwiseDisjoint_erase Subset.rfl x),
    h.biUnion_erase hx, card_erase_of_mem hx]

/-- Joining a point off `L` to the points of `L`. -/
lemma IsTwoDesignOn.join (h : IsTwoDesignOn S 𝓛) {L} (hL : L ∈ 𝓛) {x : α} (hx : x ∈ S)
    (hxL : x ∉ L) :
    ∃ f : α → Finset α, (∀ z ∈ L, f z ∈ 𝓛 ∧ x ∈ f z ∧ z ∈ f z) ∧ Set.InjOn f L ∧
      (L.image f ⊆ thru 𝓛 x) ∧ (L.image f).card = L.card := by
  have hex : ∀ z, ∃ M : Finset α, z ∈ L → M ∈ 𝓛 ∧ x ∈ M ∧ z ∈ M := by
    intro z
    by_cases hz : z ∈ L
    · obtain ⟨M, hM, h1, h2⟩ := h.line hx (h.sub hL hz) (by rintro rfl; exact hxL hz)
      exact ⟨M, fun _ => ⟨hM, h1, h2⟩⟩
    · exact ⟨∅, fun h => absurd h hz⟩
  choose f hf using hex
  have hinj : Set.InjOn f L := by
    intro a ha b hb hab
    by_contra hne
    have h1 := hf a ha
    have h2 := hf b hb
    have : f a = L := h.eq_of_mem h1.1 hL hne h1.2.2 (hab ▸ h2.2.2) ha hb
    exact hxL (this ▸ h1.2.1)
  refine ⟨f, hf, hinj, fun M hM => ?_, card_image_of_injOn hinj⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.1 hM
  exact mem_thru.2 ⟨(hf z hz).1, (hf z hz).2.1⟩

lemma IsTwoDesignOn.card_le_thru (h : IsTwoDesignOn S 𝓛) {L} (hL : L ∈ 𝓛) {x : α} (hx : x ∈ S)
    (hxL : x ∉ L) : L.card ≤ (thru 𝓛 x).card := by
  obtain ⟨f, -, -, hsub, hcard⟩ := h.join hL hx hxL
  exact hcard ▸ card_le_card hsub

/-- If a point off `L` has degree at most `|L|`, every line through it meets `L`. -/
lemma IsTwoDesignOn.meets (h : IsTwoDesignOn S 𝓛) {L} (hL : L ∈ 𝓛) {x : α} (hx : x ∈ S)
    (hxL : x ∉ L) (hdeg : (thru 𝓛 x).card ≤ L.card) {M} (hM : M ∈ 𝓛) (hxM : x ∈ M) :
    ∃ z ∈ L, z ∈ M := by
  obtain ⟨f, hf, -, hsub, hcard⟩ := h.join hL hx hxL
  have heq : L.image f = thru 𝓛 x := eq_of_subset_of_card_le hsub (hcard ▸ hdeg)
  have : M ∈ L.image f := heq ▸ mem_thru.2 ⟨hM, hxM⟩
  obtain ⟨z, hz, rfl⟩ := mem_image.1 this
  exact ⟨z, hz, (hf z hz).2.2⟩

/-- The de Bruijn–Erdős inequality (through Mathlib's `Configuration.HasLines.card_le`). -/
lemma IsTwoDesignOn.card_le_lines (h : IsTwoDesignOn S 𝓛) (h2 : 2 ≤ 𝓛.card) :
    S.card ≤ 𝓛.card := by
  classical
  let : Membership S 𝓛 := ⟨fun L p => (p : α) ∈ (L : Finset α)⟩
  have hfull : ∀ L ∈ 𝓛, ∃ p ∈ S, p ∉ L := by
    intro L hL
    by_contra hc
    push Not at hc
    obtain ⟨M, hM, hML⟩ := exists_mem_ne (by omega : 1 < 𝓛.card) L
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (h.two hM)
    exact hML (h.eq_of_mem hM hL hxy hx hy (hc x (h.sub hM hx)) (hc y (h.sub hM hy)))
  have huniq : ∀ {p₁ p₂ : S} {l₁ l₂ : 𝓛}, p₁ ∈ l₁ → p₂ ∈ l₁ → p₁ ∈ l₂ → p₂ ∈ l₂ →
      p₁ = p₂ ∨ l₁ = l₂ := by
    intro p₁ p₂ l₁ l₂ a b c d
    by_cases hp : p₁ = p₂
    · exact Or.inl hp
    · exact Or.inr (Subtype.ext
        (h.eq_of_mem l₁.2 l₂.2 (fun e => hp (Subtype.ext e)) a b c d))
  have : Configuration.HasLines S 𝓛 :=
    { exists_point := fun l => by
        obtain ⟨p, hp, hpl⟩ := hfull l.1 l.2
        exact ⟨⟨p, hp⟩, hpl⟩
      exists_line := fun p => by
        by_contra hc
        push Not at hc
        have hall : ∀ L ∈ 𝓛, (p : α) ∈ L := fun L hL => hc ⟨L, hL⟩
        obtain ⟨L, hL, M, hM, hLM⟩ := one_lt_card.1 (by omega : 1 < 𝓛.card)
        obtain ⟨a, ha, hap⟩ := exists_mem_ne (h.two hL : 1 < L.card) (p : α)
        obtain ⟨b, hb, hbp⟩ := exists_mem_ne (h.two hM : 1 < M.card) (p : α)
        have hab : a ≠ b := fun e =>
          hLM (h.eq_of_mem hL hM hap (e ▸ ha |> fun _ => ha) (hall L hL) (e ▸ hb) (hall M hM))
        obtain ⟨N, hN, haN, hbN⟩ := h.line (h.sub hL ha) (h.sub hM hb) hab
        have hNL : N = L := h.eq_of_mem hN hL hap haN (hall N hN) ha (hall L hL)
        have hNM : N = M := h.eq_of_mem hN hM hbp hbN (hall N hN) hb (hall M hM)
        exact hLM (hNL.symm.trans hNM)
      eq_or_eq := huniq
      mkLine := fun {p₁ p₂} hp => by
        have := h.line p₁.2 p₂.2 (fun e => hp (Subtype.ext e))
        exact ⟨this.choose, this.choose_spec.1⟩
      mkLine_ax := fun {p₁ p₂} hp =>
        (h.line p₁.2 p₂.2 (fun e => hp (Subtype.ext e))).choose_spec.2 }
  simpa using Configuration.HasLines.card_le S 𝓛

end basic

/-! ## Counting over a linear space on all points -/

section counting

variable [Fintype α] [DecidableEq α] {𝓛 : Finset (Finset α)}

lemma sum_sum_lines (𝓛 : Finset (Finset α)) (w : α → ℝ) :
    ∑ L ∈ 𝓛, ∑ x ∈ L, w x = ∑ x, ((thru 𝓛 x).card : ℝ) * w x := by
  have h1 : ∀ L : Finset α, ∑ x ∈ L, w x = ∑ x, if x ∈ L then w x else 0 := by
    intro L; rw [sum_ite_mem, univ_inter]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul]
  rfl

lemma sum_card_lines (𝓛 : Finset (Finset α)) :
    ∑ L ∈ 𝓛, L.card = ∑ x, (thru 𝓛 x).card := by
  have := sum_sum_lines 𝓛 (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this

/-- The quadratic form of the incidence matrix of a linear space. -/
lemma sum_sq_lines (h : IsTwoDesignOn univ 𝓛) (z : α → ℝ) :
    ∑ L ∈ 𝓛, (∑ x ∈ L, z x) ^ 2
      = ∑ x, (((thru 𝓛 x).card : ℝ) - 1) * z x ^ 2 + (∑ x, z x) ^ 2 := by
  have h1 : ∀ L ∈ 𝓛, (∑ x ∈ L, z x) ^ 2 = ∑ x ∈ L, z x * ∑ y ∈ L, z y := fun L _ => by
    rw [sq, sum_mul]
  have h2 : ∀ x, ∑ L ∈ thru 𝓛 x, ∑ y ∈ L, z y
      = ((thru 𝓛 x).card : ℝ) * z x + ((∑ y, z y) - z x) := by
    intro x
    have h3 : ∀ L ∈ thru 𝓛 x, ∑ y ∈ L, z y = z x + ∑ y ∈ L.erase x, z y := fun L hL =>
      (add_sum_erase L z (mem_thru.1 hL).2).symm
    rw [sum_congr rfl h3, sum_add_distrib, sum_const, nsmul_eq_mul,
      ← sum_biUnion (h.pairwiseDisjoint_erase Subset.rfl x), h.biUnion_erase (mem_univ x),
      sum_erase_eq_sub (mem_univ x)]
  have h4 : ∑ L ∈ 𝓛, ∑ x ∈ L, z x * ∑ y ∈ L, z y
      = ∑ x, z x * ∑ L ∈ thru 𝓛 x, ∑ y ∈ L, z y := by
    rw [sum_comm' (t' := univ) (s' := fun x => thru 𝓛 x)]
    · exact sum_congr rfl fun x _ => (mul_sum _ _ _).symm
    · intro L x; simp [mem_thru]
  rw [sum_congr rfl h1, h4, sq (∑ x, z x), sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  rw [h2]; ring

lemma sum_card_mul (h : IsTwoDesignOn univ 𝓛) :
    ∑ L ∈ 𝓛, (L.card : ℝ) * ((L.card : ℝ) - 1)
      = (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) - 1) := by
  have h1 := sum_sq_lines h (fun _ => 1)
  have h2 := sum_sum_lines 𝓛 (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, one_pow, card_univ] at h1 h2
  simp_rw [mul_sub, mul_one, ← sq]
  rw [sum_sub_distrib, h1, h2, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one]
  ring

/-- A linear system with only the trivial solution needs at least as many equations as
unknowns. -/
lemma card_le_of_injective (H : Finset α) (K : Finset (Finset α))
    (h : ∀ z : α → ℝ, (∀ x ∉ H, z x = 0) → (∀ L ∈ K, ∑ x ∈ L, z x = 0) → ∀ x, z x = 0) :
    H.card ≤ K.card := by
  let M : Matrix K H ℝ := fun L x => if (x : α) ∈ (L : Finset α) then 1 else 0
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro u hu
    let z : α → ℝ := fun x => if hx : x ∈ H then u ⟨x, hx⟩ else 0
    have hz : ∀ x, z x = 0 := by
      refine h z (fun x hx => dite_eq_right hx) fun L hL => ?_
      have h0 := congrFun hu ⟨L, hL⟩
      have h1 : ∀ x : H, M ⟨L, hL⟩ x * u x = if (x : α) ∈ L then z x else 0 := by
        intro x
        have : z x = u x := dite_eq_left x.2
        simp only [M]
        split <;> simp [this]
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at h0
      rw [sum_congr rfl fun x _ => h1 x,
        sum_coe_sort H (fun x => if x ∈ L then z x else 0), sum_ite_mem] at h0
      rw [← h0]
      symm
      refine sum_subset inter_subset_right fun x hx hx' => ?_
      exact dite_eq_right fun hH => hx' (mem_inter.2 ⟨hH, hx⟩)
    funext x
    have := hz x
    simpa [z, x.2] using this
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-! ### Projective planes -/

/-- A linear space on `s² + s + 1` points with all lines of size `s + 1`. -/
structure IsPlane (s : ℕ) (P : Finset (Finset α)) : Prop where
  two_le : 2 ≤ s
  card_points : Fintype.card α = s ^ 2 + s + 1
  design : IsTwoDesignOn univ P
  size : ∀ L ∈ P, L.card = s + 1

lemma IsPlane.deg {s : ℕ} {P : Finset (Finset α)} (h : IsPlane s P) (x : α) :
    (thru P x).card = s + 1 := by
  have h1 := h.design.sum_thru (mem_univ x)
  have h2 : ∑ L ∈ thru P x, (L.card - 1) = (thru P x).card * s := by
    rw [sum_congr rfl (g := fun _ => s), sum_const, smul_eq_mul]
    intro L hL
    rw [h.size L (mem_thru.1 hL).1]; rfl
  rw [h2, card_univ, h.card_points] at h1
  have h3 : (thru P x).card * s = (s + 1) * s := by rw [h1, Nat.add_sub_cancel]; ring
  exact Nat.eq_of_mul_eq_mul_right (by have := h.two_le; omega) h3

lemma IsPlane.card_lines {s : ℕ} {P : Finset (Finset α)} (h : IsPlane s P) :
    P.card = s ^ 2 + s + 1 := by
  have h1 := sum_card_lines P
  rw [sum_congr rfl h.size, sum_const, smul_eq_mul, sum_congr rfl (fun x _ => h.deg x), sum_const,
    card_univ, smul_eq_mul, h.card_points] at h1
  exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos s) h1

lemma IsPlane.meet {s : ℕ} {P : Finset (Finset α)} (h : IsPlane s P) {L M} (hL : L ∈ P)
    (hM : M ∈ P) : ∃ z ∈ L, z ∈ M := by
  by_cases hsub : M ⊆ L
  · obtain ⟨x, hx⟩ := card_pos.1 (by have := h.design.two hM; omega : 0 < M.card)
    exact ⟨x, hsub hx, hx⟩
  · obtain ⟨x, hxM, hxL⟩ := not_subset.1 hsub
    exact h.design.meets hL (mem_univ x) hxL (by rw [h.deg, h.size L hL]) hM hxM

/-! ### Transport along an equivalence -/

variable [Fintype β] [DecidableEq β]

omit [DecidableEq α] [Fintype α] [Fintype β] in
lemma IsTwoDesignOn.map {S : Finset α} {P : Finset (Finset α)} (h : IsTwoDesignOn S P)
    (e : α ≃ β) : IsTwoDesignOn (S.image e) (P.image (image e)) := by
  refine ⟨fun L hL => ?_, fun x hx y hy hxy => ?_⟩
  · obtain ⟨M, hM, rfl⟩ := mem_image.1 hL
    exact ⟨image_subset_image (h.sub hM), by
      rw [card_image_of_injective _ e.injective]; exact h.two hM⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    have hab : a ≠ b := fun c => hxy (c ▸ rfl)
    obtain ⟨M, hM, haM, hbM⟩ := h.line ha hb hab
    refine ⟨M.image e, ⟨mem_image_of_mem _ hM, mem_image_of_mem _ haM, mem_image_of_mem _ hbM⟩,
      ?_⟩
    rintro L ⟨hL, h1, h2⟩
    obtain ⟨N, hN, rfl⟩ := mem_image.1 hL
    rw [e.injective.mem_finset_image] at h1 h2
    rw [h.eq_of_mem hN hM hab h1 h2 haM hbM]

omit [DecidableEq α] in
/-- A plane on any point type gives a plane on the standard labels. -/
lemma IsPlane.toProjectivePlane {s : ℕ} {P : Finset (Finset α)} (h : IsPlane s P)
    (e : α ≃ Fin (s ^ 2 + s + 1)) : IsProjectivePlane s (P.image (image e)) := by
  refine ⟨h.two_le, ?_, fun L hL => ?_⟩
  · have := h.design.map e
    rwa [image_univ_equiv] at this
  · obtain ⟨M, hM, rfl⟩ := mem_image.1 hL
    rw [card_image_of_injective _ e.injective, h.size M hM]

/-- Traces of a plane give a linear space. -/
lemma trace_design {P : Finset (Finset β)} (hP : IsTwoDesignOn univ P) (φ : α → β)
    (hφ : Function.Injective φ) :
    IsTwoDesignOn univ ((P.image (trace φ)).filter fun L => 2 ≤ L.card) := by
  refine ⟨fun L hL => ⟨subset_univ _, (mem_filter.1 hL).2⟩, fun x _ y _ hxy => ?_⟩
  obtain ⟨M, hM, hx, hy⟩ := hP.line (mem_univ (φ x)) (mem_univ (φ y)) (hφ.ne hxy)
  have hxM : x ∈ trace φ M := mem_filter.2 ⟨mem_univ _, hx⟩
  have hyM : y ∈ trace φ M := mem_filter.2 ⟨mem_univ _, hy⟩
  refine ⟨trace φ M, ⟨mem_filter.2 ⟨mem_image_of_mem _ hM,
    one_lt_card.2 ⟨x, hxM, y, hyM, hxy⟩⟩, hxM, hyM⟩, ?_⟩
  rintro L ⟨hL, h1, h2⟩
  obtain ⟨N, hN, rfl⟩ := mem_image.1 (mem_filter.1 hL).1
  rw [hP.eq_of_mem hN hM (hφ.ne hxy) (mem_filter.1 h1).2 (mem_filter.1 h2).2 hx hy]

end counting

/-- A space whose lines are all traces of lines of a plane of order `n + 1`, with two plane lines
keeping at most one point, is a plane deletion. -/
lemma planeDeletion_of_embedding [Fintype β] [DecidableEq β] {n : ℕ} {𝓛 : LineFamily n}
    (h𝓛 : IsTwoDesignOn univ 𝓛) {P : Finset (Finset β)} (hP : IsPlane (n + 1) P)
    (φ : Fin (n ^ 2 + n + 1) → β) (hφ : Function.Injective φ)
    (hex : ∀ L ∈ 𝓛, ∃ M ∈ P, trace φ M = L)
    {M₁ M₂ : Finset β} (h1 : M₁ ∈ P) (h2 : M₂ ∈ P) (h12 : M₁ ≠ M₂)
    (c1 : (trace φ M₁).card ≤ 1) (c2 : (trace φ M₂).card ≤ 1) : IsPlaneDeletion n 𝓛 := by
  let e : β ≃ Fin ((n + 1) ^ 2 + (n + 1) + 1) := Fintype.equivFinOfCardEq hP.card_points
  have htr : ∀ M : Finset β, trace (fun x => e (φ x)) (M.image e) = trace φ M := by
    intro M
    ext x
    simp only [trace, mem_filter, mem_univ, true_and, e.injective.mem_finset_image]
  refine ⟨P.image (image e), hP.toProjectivePlane e, ⟨fun x => e (φ x), e.injective.comp hφ⟩,
    M₁.image e, mem_image_of_mem _ h1, M₂.image e, mem_image_of_mem _ h2,
    fun h => h12 (image_injective e.injective h), ?_, ?_, ?_⟩
  · exact (congrArg card (htr M₁)).trans_le c1
  · exact (congrArg card (htr M₂)).trans_le c2
  · have himg : (P.image (image e)).image (trace fun x => e (φ x)) = P.image (trace φ) := by
      rw [image_image]
      exact image_congr fun M _ => htr M
    show 𝓛 = ((P.image (image e)).image (trace fun x => e (φ x))).filter fun L => 2 ≤ L.card
    rw [himg]
    refine h𝓛.eq_of_subset (trace_design hP.design φ hφ) fun L hL => ?_
    obtain ⟨M, hM, rfl⟩ := hex L hL
    exact mem_filter.2 ⟨mem_image_of_mem _ hM, h𝓛.two hL⟩

/-! ## The longest line and the degrees -/

section bound

variable {n : ℕ} {𝓛 : LineFamily n}

/-- A line has at most `n + 2` points, and a line of size `n + 2` forces equality and meets every
other line. -/
lemma line_le (hn : 3 ≤ n) (h : IsTwoDesignOn univ 𝓛) (hb : 2 ≤ 𝓛.card)
    (hnear : ¬ IsNearPencil 𝓛) (hb' : 𝓛.card ≤ n ^ 2 + 3 * n + 1) {L} (hL : L ∈ 𝓛) :
    L.card ≤ n + 2 ∧ (L.card = n + 2 →
      𝓛.card = n ^ 2 + 3 * n + 1 ∧ ∀ M ∈ 𝓛, M ≠ L → ∃ z ∈ L, z ∈ M) := by
  have hLv : L.card ≤ n ^ 2 + n + 1 := (card_le_univ L).trans_eq (Fintype.card_fin _)
  have hne1 : L.card ≠ n ^ 2 + n + 1 := by
    intro e
    have hLu : L = univ :=
      eq_of_subset_of_card_le (subset_univ L) (by rw [card_univ, Fintype.card_fin]; omega)
    obtain ⟨M, hM, hML⟩ := exists_mem_ne (by omega : 1 < 𝓛.card) L
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (h.two hM)
    exact hML (h.eq_of_mem hM hL hxy hx hy (hLu ▸ mem_univ x) (hLu ▸ mem_univ y))
  have hne2 : L.card + 1 ≠ n ^ 2 + n + 1 := fun e => hnear ⟨h, L, hL, e⟩
  have hcompl : (Lᶜ).card = n ^ 2 + n + 1 - L.card := by rw [card_compl]; simp
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (show 1 < (Lᶜ).card by omega)
  rw [mem_compl] at hx hy
  have h2k : 2 * L.card ≤ 𝓛.card := by
    obtain ⟨f, hf, -, -, hfc⟩ := h.join hL (mem_univ x) hx
    obtain ⟨g, hg, -, -, hgc⟩ := h.join hL (mem_univ y) hy
    have hint : (L.image f ∩ L.image g).card ≤ 1 := by
      refine card_le_one.2 fun M hM N hN => ?_
      have key : ∀ M ∈ L.image f ∩ L.image g, M ∈ 𝓛 ∧ x ∈ M ∧ y ∈ M := by
        intro M hM
        rw [mem_inter, mem_image, mem_image] at hM
        obtain ⟨⟨a, ha, rfl⟩, ⟨b, hb, e⟩⟩ := hM
        exact ⟨(hf a ha).1, (hf a ha).2.1, e ▸ (hg b hb).2.1⟩
      have k1 := key M hM
      have k2 := key N hN
      exact h.eq_of_mem k1.1 k2.1 hxy k1.2.1 k1.2.2 k2.2.1 k2.2.2
    have hsub : L.image f ∪ L.image g ⊆ 𝓛.erase L := by
      intro M hM
      rw [mem_union, mem_image, mem_image] at hM
      rw [mem_erase]
      rcases hM with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨fun e => hx (e ▸ (hf a ha).2.1), (hf a ha).1⟩
      · exact ⟨fun e => hy (e ▸ (hg a ha).2.1), (hg a ha).1⟩
    have h1 := card_le_card hsub
    have h2 := card_union_add_card_inter (L.image f) (L.image g)
    rw [card_erase_of_mem hL] at h1
    omega
  -- the lines meeting `L`
  set 𝓜 := (𝓛.erase L).filter fun M => ∃ z ∈ L, z ∈ M with h𝓜
  have h𝓜mem : ∀ M ∈ 𝓜, M ≠ L ∧ M ∈ 𝓛 ∧ ∃ z ∈ L, z ∈ M := by
    intro M hM
    rw [h𝓜, mem_filter, mem_erase] at hM
    exact ⟨hM.1.1, hM.1.2, hM.2⟩
  have hsum1 : ∑ M ∈ 𝓜, (M \ L).card = L.card * (Lᶜ).card := by
    have h1 : ∑ M ∈ 𝓜, (M \ L).card = ∑ z ∈ Lᶜ, (𝓜.filter fun M => z ∈ M).card := by
      have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (fun (M : Finset (Fin (n ^ 2 + n + 1))) z => z ∈ M) (s := 𝓜) (t := Lᶜ)
      refine Eq.trans (sum_congr rfl fun M _ => congrArg card ?_) h2
      ext z
      simp [bipartiteAbove, and_comm]
    rw [h1, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun z hz => ?_
    rw [mem_compl] at hz
    obtain ⟨f, hf, -, hsub, hfc⟩ := h.join hL (mem_univ z) hz
    have : 𝓜.filter (fun M => z ∈ M) = L.image f := by
      ext M
      rw [mem_filter, mem_image]
      constructor
      · rintro ⟨hM, hzM⟩
        obtain ⟨-, hM𝓛, a, haL, haM⟩ := h𝓜mem M hM
        refine ⟨a, haL, ?_⟩
        exact h.eq_of_mem (hf a haL).1 hM𝓛 (show z ≠ a by rintro rfl; exact hz haL)
          (hf a haL).2.1 (hf a haL).2.2 hzM haM
      · rintro ⟨a, ha, rfl⟩
        refine ⟨?_, (hf a ha).2.1⟩
        rw [h𝓜, mem_filter, mem_erase]
        exact ⟨⟨fun e => hz (e ▸ (hf a ha).2.1), (hf a ha).1⟩, a, ha, (hf a ha).2.2⟩
    rw [this, hfc]
  have hsum2 : ∑ M ∈ 𝓜, (M \ L).offDiag.card ≤ (Lᶜ).offDiag.card := by
    rw [← card_biUnion]
    · refine card_le_card fun p hp => ?_
      rw [mem_biUnion] at hp
      obtain ⟨M, -, hp⟩ := hp
      rw [mem_offDiag, mem_sdiff, mem_sdiff] at hp
      rw [mem_offDiag, mem_compl, mem_compl]
      exact ⟨hp.1.2, hp.2.1.2, hp.2.2⟩
    · intro M hM N hN hMN
      refine disjoint_left.2 fun p hp hq => hMN ?_
      rw [mem_offDiag, mem_sdiff, mem_sdiff] at hp hq
      exact h.eq_of_mem (h𝓜mem M hM).2.1 (h𝓜mem N hN).2.1 hp.2.2 hp.1.1 hp.2.1.1 hq.1.1 hq.2.1.1
  have h𝓜card : 𝓜.card ≤ 𝓛.card - 1 :=
    (card_filter_le _ _).trans (card_erase_of_mem hL).le
  -- the arithmetic
  have hN : ((Lᶜ).card : ℤ) = (n : ℤ) ^ 2 + n + 1 - L.card := by
    rw [hcompl]; push_cast [hLv]; ring
  have key : ((Lᶜ).card : ℤ) * ((2 * n - 1) * L.card - ((n : ℤ) ^ 2 + n))
      ≤ n * (n - 1) * 𝓜.card := by
    have h0 : (0 : ℤ) ≤ ∑ M ∈ 𝓜, (((M \ L).card : ℤ) - n) * (((M \ L).card : ℤ) - (n - 1)) := by
      refine sum_nonneg fun M _ => ?_
      rcases le_or_gt (n : ℤ) ((M \ L).card : ℤ) with hc | hc
      · exact mul_nonneg (by omega) (by omega)
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    have hoff : ∀ s : Finset (Fin (n ^ 2 + n + 1)),
        (s.offDiag.card : ℤ) = (s.card : ℤ) * s.card - s.card := by
      intro s
      rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
    have h1 : ∑ M ∈ 𝓜, (((M \ L).card : ℤ) * (M \ L).card - (M \ L).card)
        ≤ ((Lᶜ).card : ℤ) * (Lᶜ).card - (Lᶜ).card := by
      simp_rw [← hoff]
      exact_mod_cast hsum2
    have h2 : ∑ M ∈ 𝓜, ((M \ L).card : ℤ) = L.card * (Lᶜ).card := by exact_mod_cast hsum1
    have h3 : ∑ M ∈ 𝓜, (((M \ L).card : ℤ) - n) * (((M \ L).card : ℤ) - (n - 1))
        = ∑ M ∈ 𝓜, (((M \ L).card : ℤ) * (M \ L).card - (M \ L).card)
          - (2 * n - 2) * ∑ M ∈ 𝓜, ((M \ L).card : ℤ) + n * (n - 1) * 𝓜.card := by
      rw [mul_sum, ← sum_sub_distrib, mul_comm ((n : ℤ) * (n - 1)), ← nsmul_eq_mul, ← sum_const,
        ← sum_add_distrib]
      exact sum_congr rfl fun M _ => by ring
    rw [h3, h2] at h0
    have e : (n : ℤ) ^ 2 + n = (Lᶜ).card + L.card - 1 := by rw [hN]; ring
    rw [e]
    nlinarith [h0, h1]
  have hm : (𝓜.card : ℤ) ≤ (n : ℤ) ^ 2 + 3 * n := by
    have : 𝓜.card ≤ n ^ 2 + 3 * n := by omega
    exact_mod_cast this
  have hn' : (3 : ℤ) ≤ n := by exact_mod_cast hn
  have hodd : Odd (n ^ 2 + 3 * n + 1) := by
    have : Even (n * (n + 3)) := by
      rcases Nat.even_or_odd n with he | ho
      · exact he.mul_right _
      · exact (ho.add_odd (by decide : Odd 3)).mul_left _
    rw [show n ^ 2 + 3 * n + 1 = n * (n + 3) + 1 by ring]
    exact this.add_one
  have hk2 : L.card ≤ n ^ 2 := by
    have h3 : 3 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
    omega
  have hk2' : (L.card : ℤ) ≤ (n : ℤ) ^ 2 := by exact_mod_cast hk2
  have hle : L.card ≤ n + 2 := by
    by_contra hc
    have hk : (n : ℤ) + 3 ≤ L.card := by exact_mod_cast (show n + 3 ≤ L.card by omega)
    rw [hN] at key
    have p1 : 0 ≤ ((L.card : ℤ) - n - 2) * ((2 * n - 1) * ((n : ℤ) ^ 2 - L.card)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
    have p2 : (n : ℤ) ^ 2 - n + 1 ≤ ((L.card : ℤ) - n - 2) * ((n : ℤ) ^ 2 - n + 1) :=
      le_mul_of_one_le_left (by nlinarith) (by linarith)
    have p3 : (n : ℤ) * (n - 1) * 𝓜.card ≤ n * (n - 1) * ((n : ℤ) ^ 2 + 3 * n) :=
      mul_le_mul_of_nonneg_left hm (mul_nonneg (by linarith) (by linarith))
    nlinarith [p1, p2, p3]
  refine ⟨hle, fun e => ?_⟩
  have hmeq : 𝓜.card = n ^ 2 + 3 * n := by
    have h1 : (n ^ 2 + 3 * n : ℤ) - 1 < 𝓜.card := by
      by_contra hc
      rw [hN, e] at key
      push_cast at key
      have p3 : (n : ℤ) * (n - 1) * 𝓜.card ≤ n * (n - 1) * ((n : ℤ) ^ 2 + 3 * n - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
      nlinarith
    have h2 : n ^ 2 + 3 * n < 𝓜.card + 1 := by
      have : ((n ^ 2 + 3 * n : ℕ) : ℤ) < ((𝓜.card + 1 : ℕ) : ℤ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hbeq : 𝓛.card = n ^ 2 + 3 * n + 1 := by omega
  refine ⟨hbeq, fun M hM hML => ?_⟩
  have : 𝓜 = 𝓛.erase L := by
    refine eq_of_subset_of_card_le (filter_subset _ _) ?_
    rw [card_erase_of_mem hL]; omega
  exact (h𝓜mem M (this ▸ mem_erase.2 ⟨hML, hM⟩)).2.2

/-- The degree identity `Σ (|L| - n) (|L| - n - 1) = n (n + 1) (b - v) - 2 n E`. -/
lemma degree_identity (h : IsTwoDesignOn univ 𝓛) :
    ∑ L ∈ 𝓛, ((L.card : ℝ) - n) * ((L.card : ℝ) - (n + 1))
      = n * (n + 1) * ((𝓛.card : ℝ) - ((n : ℝ) ^ 2 + n + 1))
        - 2 * n * ∑ x, (((thru 𝓛 x).card : ℝ) - (n + 1)) := by
  have h1 := sum_card_mul h
  have h2 := sum_sum_lines 𝓛 (fun _ => (1 : ℝ))
  simp only [sum_const, nsmul_eq_mul, mul_one, Fintype.card_fin] at h1 h2
  push_cast at h1
  have h3 : ∀ L ∈ 𝓛, ((L.card : ℝ) - n) * ((L.card : ℝ) - (n + 1))
      = (L.card : ℝ) * ((L.card : ℝ) - 1) - 2 * n * L.card + n * (n + 1) := fun L _ => by ring
  rw [sum_congr rfl h3, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, h2, sum_const,
    nsmul_eq_mul, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

lemma excess_le (hn : 1 ≤ n) (h : IsTwoDesignOn univ 𝓛) :
    2 * ∑ x, (((thru 𝓛 x).card : ℝ) - (n + 1))
      ≤ (n + 1) * ((𝓛.card : ℝ) - ((n : ℝ) ^ 2 + n + 1)) := by
  have h0 : (0 : ℝ) ≤ ∑ L ∈ 𝓛, ((L.card : ℝ) - n) * ((L.card : ℝ) - (n + 1)) := by
    refine sum_nonneg fun L _ => ?_
    rcases le_or_gt L.card n with hc | hc
    · have : (L.card : ℝ) ≤ n := by exact_mod_cast hc
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have : (n : ℝ) + 1 ≤ L.card := by exact_mod_cast hc
      exact mul_nonneg (by linarith) (by linarith)
  rw [degree_identity h] at h0
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine le_of_mul_le_mul_left ?_ hn'
  nlinarith

/-- `Σ_{L ∋ x} (n + 1 - |L|) = n (r_x - (n + 1))`. -/
lemma sum_deficit (h : IsTwoDesignOn univ 𝓛) (x : Fin (n ^ 2 + n + 1)) :
    ∑ L ∈ thru 𝓛 x, ((n : ℤ) + 1 - L.card) = n * ((thru 𝓛 x).card - ((n : ℤ) + 1)) := by
  have h1 := h.sum_thru (mem_univ x)
  rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
  have h2 : ∑ L ∈ thru 𝓛 x, ((L.card : ℤ) - 1) = (n : ℤ) ^ 2 + n := by
    have h3 : ∀ L ∈ thru 𝓛 x, (L.card : ℤ) - 1 = ((L.card - 1 : ℕ) : ℤ) := fun L hL => by
      have := h.two (mem_thru.1 hL).1
      omega
    rw [sum_congr rfl h3]
    exact_mod_cast h1
  have h4 : ∀ L ∈ thru 𝓛 x, (n : ℤ) + 1 - L.card = n - ((L.card : ℤ) - 1) := fun L _ => by ring
  rw [sum_congr rfl h4, sum_sub_distrib, h2, sum_const, nsmul_eq_mul]
  ring

/-! ## The rank bound for intersecting lines of size `n + 1` -/

/-- The quadratic form of `n I + J - C Cᵀ` is nonnegative, where the columns of `C` are pairwise
intersecting lines of size `n + 1`. -/
lemma key_psd (hn : 1 ≤ n) (h : IsTwoDesignOn univ 𝓛) {G : LineFamily n} (hG : G ⊆ 𝓛)
    (hsize : ∀ g ∈ G, g.card = n + 1)
    (hmeet : ∀ g ∈ G, ∀ k ∈ G, ∃ x ∈ g, x ∈ k) (z : Fin (n ^ 2 + n + 1) → ℝ) :
    ∑ g ∈ G, (∑ x ∈ g, z x) ^ 2 ≤ n * ∑ x, z x ^ 2 + (∑ x, z x) ^ 2 := by
  set t : Finset (Fin (n ^ 2 + n + 1)) → ℝ := fun g => ∑ x ∈ g, z x with ht
  set T := ∑ g ∈ G, t g with hT
  set a : Fin (n ^ 2 + n + 1) → ℝ := fun x => ∑ g ∈ G, if x ∈ g then t g else 0 with ha
  set w : Fin (n ^ 2 + n + 1) → ℝ := fun x => (a x - T / (n + 1)) / n with hw
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hq0 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hza : ∀ u : Fin (n ^ 2 + n + 1) → ℝ,
      ∑ x, u x * a x = ∑ g ∈ G, t g * ∑ x ∈ g, u x := by
    intro u
    simp only [ha, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    simp only [mul_ite, mul_zero]
    rw [sum_ite_mem, univ_inter]
    exact sum_congr rfl fun x _ => mul_comm _ _
  have hsuma : ∑ x, a x = (n + 1) * T := by
    have h1 := hza (fun _ => 1)
    simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1, hT, mul_sum]
    refine sum_congr rfl fun g hg => ?_
    rw [hsize g hg]; push_cast; ring
  have hsumw : ∑ x, w x = T / (n + 1) := by
    simp only [hw]
    rw [← sum_div, sum_sub_distrib, hsuma, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hwg : ∀ g ∈ G, ∑ x ∈ g, w x = t g := by
    intro g hg
    have h1 : ∑ x ∈ g, a x = n * t g + T := by
      have h2 : ∑ x ∈ g, a x = ∑ k ∈ G, t k * ((g ∩ k).card : ℝ) := by
        simp only [ha]
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_ite_mem, sum_const, nsmul_eq_mul, mul_comm]
      have h3 : ∀ k ∈ G, t k * ((g ∩ k).card : ℝ) = t k + if k = g then n * t g else 0 := by
        intro k hk
        split
        · next e => subst e; rw [inter_self, hsize k hk]; push_cast; ring
        · next e =>
          have h4 := h.inter_le_one (hG hg) (hG hk) (Ne.symm e)
          obtain ⟨x, hxg, hxk⟩ := hmeet g hg k hk
          have h5 : 0 < (g ∩ k).card := card_pos.2 ⟨x, mem_inter.2 ⟨hxg, hxk⟩⟩
          rw [show (g ∩ k).card = 1 by omega]
          simp
      rw [h2, sum_congr rfl h3, sum_add_distrib, sum_ite_eq' G g (fun _ => (n : ℝ) * t g),
        ite_eq_left hg, ← hT, add_comm]
    simp only [hw]
    rw [← sum_div, sum_sub_distrib, h1, sum_const, hsize g hg, nsmul_eq_mul]
    push_cast
    field_simp
    ring
  have hB : ∀ u : Fin (n ^ 2 + n + 1) → ℝ,
      n * ∑ x, u x * w x + (∑ x, u x) * ∑ x, w x = ∑ g ∈ G, t g * ∑ x ∈ g, u x := by
    intro u
    have h1 : (n : ℝ) * ∑ x, u x * w x = ∑ x, u x * a x - (∑ x, u x) * (T / (n + 1)) := by
      rw [mul_sum, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun x _ => ?_
      simp only [hw]
      field_simp
    rw [h1, hsumw, hza]; ring
  have hzw := hB z
  have hww := hB w
  have e1 : ∑ g ∈ G, t g * ∑ x ∈ g, z x = ∑ g ∈ G, t g ^ 2 :=
    sum_congr rfl fun g _ => (sq (t g)).symm
  have e2 : ∑ g ∈ G, t g * ∑ x ∈ g, w x = ∑ g ∈ G, t g ^ 2 :=
    sum_congr rfl fun g hg => by rw [hwg g hg]; exact (sq (t g)).symm
  rw [e1] at hzw
  rw [e2] at hww
  have h0 : 0 ≤ n * ∑ x, (z x - w x) ^ 2 + (∑ x, (z x - w x)) ^ 2 :=
    add_nonneg (mul_nonneg (Nat.cast_nonneg n) (sum_nonneg fun _ _ => sq_nonneg _))
      (sq_nonneg _)
  have h1 : ∑ x, (z x - w x) ^ 2 = ∑ x, z x ^ 2 - 2 * ∑ x, z x * w x + ∑ x, w x * w x := by
    rw [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by ring
  rw [h1, sum_sub_distrib] at h0
  show ∑ g ∈ G, t g ^ 2 ≤ _
  nlinarith [h0, hzw, hww]

/-- The quadratic form of `B Bᵀ`, where `B` consists of the columns of the other lines. -/
lemma rest_form (hn : 1 ≤ n) (h : IsTwoDesignOn univ 𝓛) {G : LineFamily n} (hG : G ⊆ 𝓛)
    (hsize : ∀ g ∈ G, g.card = n + 1)
    (hmeet : ∀ g ∈ G, ∀ k ∈ G, ∃ x ∈ g, x ∈ k) (z : Fin (n ^ 2 + n + 1) → ℝ) :
    ∑ x, (((thru 𝓛 x).card : ℝ) - (n + 1)) * z x ^ 2 ≤ ∑ L ∈ 𝓛 \ G, (∑ x ∈ L, z x) ^ 2 := by
  have h1 := sum_sq_lines h z
  have h2 := key_psd hn h hG hsize hmeet z
  have h3 := sum_sdiff (f := fun L => (∑ x ∈ L, z x) ^ 2) hG
  have h4 : ∑ x, (((thru 𝓛 x).card : ℝ) - (n + 1)) * z x ^ 2
      = ∑ x, (((thru 𝓛 x).card : ℝ) - 1) * z x ^ 2 - n * ∑ x, z x ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun x _ => by ring
  linarith

/-! ## Breaking lines of a plane -/

/-- Replace the parts of a linear space outside `G` by the sets in `K`. -/
lemma merge_design {G K : LineFamily n} (h : IsTwoDesignOn univ 𝓛) (hG : G ⊆ 𝓛)
    (hK2 : ∀ k ∈ K, 2 ≤ k.card)
    (hsep : ∀ k ∈ K, ∀ g ∈ G, (k ∩ g).card ≤ 1)
    (huniq : ∀ k ∈ K, ∀ k' ∈ K, k ≠ k' → (k ∩ k').card ≤ 1)
    (hcov : ∀ x y, x ≠ y → (∀ g ∈ G, x ∈ g → y ∉ g) → ∃ k ∈ K, x ∈ k ∧ y ∈ k) :
    IsTwoDesignOn univ (G ∪ K) := by
  refine ⟨fun L hL => ⟨subset_univ _, ?_⟩, fun x _ y _ hxy => ?_⟩
  · rcases mem_union.1 hL with hL | hL
    exacts [h.two (hG hL), hK2 L hL]
  have two : ∀ s t : Finset (Fin (n ^ 2 + n + 1)), (s ∩ t).card ≤ 1 → x ∈ s → y ∈ s → x ∈ t →
      y ∈ t → False := fun s t hst h1 h2 h3 h4 =>
    hxy (card_le_one.1 hst x (mem_inter.2 ⟨h1, h3⟩) y (mem_inter.2 ⟨h2, h4⟩))
  by_cases hex : ∃ g ∈ G, x ∈ g ∧ y ∈ g
  · obtain ⟨g, hg, hx, hy⟩ := hex
    refine ⟨g, ⟨mem_union_left _ hg, hx, hy⟩, ?_⟩
    rintro L ⟨hL, h1, h2⟩
    rcases mem_union.1 hL with hL | hL
    · exact h.eq_of_mem (hG hL) (hG hg) hxy h1 h2 hx hy
    · exact (two L g (hsep L hL g hg) h1 h2 hx hy).elim
  · have hmiss : ∀ g ∈ G, x ∈ g → y ∉ g := fun g hg hx hy => hex ⟨g, hg, hx, hy⟩
    obtain ⟨k, hk, hx, hy⟩ := hcov x y hxy hmiss
    refine ⟨k, ⟨mem_union_right _ hk, hx, hy⟩, ?_⟩
    rintro L ⟨hL, h1, h2⟩
    rcases mem_union.1 hL with hL | hL
    · exact (hex ⟨L, hL, h1, h2⟩).elim
    · by_contra hne
      exact two L k (huniq L hL k hk hne) h1 h2 hx hy

/-- If every line outside `G` through two points of `k` lies in `k`, and no line of `G` has two
points in `k`, the lines outside `G` contained in `k` form a linear space on `k`. -/
lemma restrict_design {G : LineFamily n} {k : Finset (Fin (n ^ 2 + n + 1))}
    (h : IsTwoDesignOn univ 𝓛) (hsep : ∀ g ∈ G, (k ∩ g).card ≤ 1)
    (hin : ∀ M ∈ 𝓛, M ∉ G → ∀ x ∈ M, ∀ y ∈ M, x ≠ y → x ∈ k → y ∈ k → M ⊆ k) :
    IsTwoDesignOn k ((𝓛 \ G).filter fun M => M ⊆ k) := by
  refine ⟨fun L hL => ?_, fun x hx y hy hxy => ?_⟩
  · rw [mem_filter, mem_sdiff] at hL
    exact ⟨hL.2, h.two hL.1.1⟩
  obtain ⟨M, hM, hxM, hyM⟩ := h.line (mem_univ x) (mem_univ y) hxy
  have hMG : M ∉ G := fun hMG =>
    hxy (card_le_one.1 (hsep M hMG) x (mem_inter.2 ⟨hx, hxM⟩) y (mem_inter.2 ⟨hy, hyM⟩))
  refine ⟨M, ⟨mem_filter.2 ⟨mem_sdiff.2 ⟨hM, hMG⟩, hin M hM hMG x hxM y hyM hxy hx hy⟩,
    hxM, hyM⟩, ?_⟩
  rintro L ⟨hL, h1, h2⟩
  rw [mem_filter, mem_sdiff] at hL
  exact h.eq_of_mem hL.1.1 hM hxy h1 h2 hxM hyM

/-! ## Three points of minimum degree -/

/-- The points all of whose lines have size `n + 1`. -/
def regular (𝓛 : LineFamily n) : Finset (Fin (n ^ 2 + n + 1)) :=
  univ.filter fun x => ∀ L ∈ 𝓛, x ∈ L → L.card = n + 1

lemma mem_regular {x} : x ∈ regular 𝓛 ↔ ∀ L ∈ 𝓛, x ∈ L → L.card = n + 1 := by
  simp [regular]

lemma deg_ge (hn : 1 ≤ n) (h : IsTwoDesignOn univ 𝓛) (hmax : ∀ L ∈ 𝓛, L.card ≤ n + 1)
    (x : Fin (n ^ 2 + n + 1)) :
    n + 1 ≤ (thru 𝓛 x).card ∧ ((thru 𝓛 x).card = n + 1 ↔ x ∈ regular 𝓛) := by
  have h1 := sum_deficit h x
  have h0 : ∀ L ∈ thru 𝓛 x, (0 : ℤ) ≤ (n : ℤ) + 1 - L.card := fun L hL => by
    have := hmax L (mem_thru.1 hL).1; omega
  have h2 := sum_nonneg h0
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  rw [h1] at h2
  have h3 := le_of_mul_le_mul_left (by simpa using h2 : (n : ℤ) * 0 ≤ _) hn'
  refine ⟨by omega, fun e => ?_, fun hx => ?_⟩
  · rw [mem_regular]
    intro L hL hxL
    have h4 : ∑ L ∈ thru 𝓛 x, ((n : ℤ) + 1 - L.card) = 0 := by rw [h1, e]; push_cast; ring
    have := (sum_eq_zero_iff_of_nonneg h0).1 h4 L (mem_thru.2 ⟨hL, hxL⟩)
    omega
  · have h4 : ∑ L ∈ thru 𝓛 x, ((n : ℤ) + 1 - L.card) = 0 := by
      refine sum_eq_zero fun L hL => ?_
      have := mem_regular.1 hx L (mem_thru.1 hL).1 (mem_thru.1 hL).2
      omega
    rw [h1] at h4
    rcases mul_eq_zero.1 h4 with h5 | h5 <;> omega

/-- The arithmetic of Section 5: `D` is the number of points minus the number of selected lines
and `F` the number of points of degree above `n + 1`. -/
lemma deficiency_le_two {n D F b : ℤ} (hn : 3 ≤ n) (hFCS : (n + 1) ^ 2 * D ^ 2 ≤ F * (D * (D + n)))
    (hFlin : (n + 1) * D * 2 - D * (D - 1) ≤ 2 * F) (hFK : F ≤ D + b - (n ^ 2 + n + 1))
    (hbz : b ≤ n ^ 2 + 3 * n + 1) (hDn : D ≤ n ^ 2 - 2 * n + 1)
    (hstrict : 4 ≤ n ∨ b < n ^ 2 + 3 * n + 1) : D ≤ 2 := by
  by_contra hcon
  have hD3 : 3 ≤ D := by omega
  have hquad : (n + 1) ^ 2 * D ≤ F * (D + n) := by
    refine le_of_mul_le_mul_left ?_ (show (0 : ℤ) < D by omega)
    calc D * ((n + 1) ^ 2 * D) = (n + 1) ^ 2 * D ^ 2 := by ring
      _ ≤ F * (D * (D + n)) := hFCS
      _ = D * (F * (D + n)) := by ring
  have h3 : D = 3 → F ≤ 3 + 2 * n → (4 : ℤ) ≤ n → False := by
    intro e hF h4
    subst e
    omega
  have large : (4 : ℤ) ≤ n → F ≤ D + 2 * n → False := by
    intro hn4 hF
    rcases eq_or_lt_of_le hD3 with e | e
    · exact h3 e.symm (by omega) hn4
    have hD4 : 4 ≤ D := by omega
    have h5 : (n + 1) ^ 2 * D ≤ (D + 2 * n) * (D + n) :=
      hquad.trans (mul_le_mul_of_nonneg_right hF (by omega))
    have e1 : 0 < 2 * n ^ 2 - 4 * n - 12 := by nlinarith
    have e2 : 0 < n * (n ^ 2 - 4 * n + 1) := mul_pos (by omega) (by nlinarith)
    rcases le_total D (n + 1) with hm | hm
    · nlinarith [mul_nonneg (show 0 ≤ D - 4 by omega) (show (0 : ℤ) ≤ n + 1 - D by omega)]
    · nlinarith [mul_nonneg (show 0 ≤ D - (n + 1) by omega)
        (show (0 : ℤ) ≤ n ^ 2 - 2 * n + 1 - D by omega)]
  rcases hstrict with h4 | hlt
  · exact large h4 (by omega)
  · rcases eq_or_lt_of_le hn with e | e
    · subst e
      have : D ≤ 4 := by omega
      interval_cases D <;> omega
    · exact large (by omega) (by omega)

set_option maxHeartbeats 800000 in
-- the whole case analysis of Section 5 is one proof
/-- Section 5: with all lines of size at most `n + 1` and three points of degree `n + 1`, the
space is a plane, a broken plane, or a plane with two broken lines. -/
theorem three_regular (hn : 3 ≤ n) (h : IsTwoDesignOn univ 𝓛)
    (hb : 𝓛.card ≤ n ^ 2 + 3 * n + 1) (hstrict : 4 ≤ n ∨ 𝓛.card < n ^ 2 + 3 * n + 1)
    (hmax : ∀ L ∈ 𝓛, L.card ≤ n + 1) (hR : 3 ≤ (regular 𝓛).card) :
    IsProjectivePlane n 𝓛 ∨ IsOneLineBreak n 𝓛 ∨
      (IsTwoLineBreak n 𝓛 ∧ 𝓛.card = n ^ 2 + 3 * n + 1) := by
  have hn1 : 1 ≤ n := by omega
  have hdeg := deg_ge hn1 h hmax
  set G : LineFamily n := 𝓛.filter fun L => ∃ p ∈ regular 𝓛, p ∈ L with hGdef
  have hG : G ⊆ 𝓛 := filter_subset _ _
  have hsize : ∀ g ∈ G, g.card = n + 1 := fun g hg => by
    rw [hGdef, mem_filter] at hg
    obtain ⟨hg, p, hp, hpg⟩ := hg
    exact mem_regular.1 hp g hg hpg
  have hGreg : ∀ p ∈ regular 𝓛, thru G p = thru 𝓛 p := by
    intro p hp
    ext L
    rw [mem_thru, mem_thru, hGdef, mem_filter]
    exact ⟨fun x => ⟨x.1.1, x.2⟩, fun x => ⟨⟨x.1, p, hp, x.2⟩, x.2⟩⟩
  have hmeetG : ∀ g ∈ G, ∀ M ∈ 𝓛, M.card = n + 1 → ∃ x ∈ g, x ∈ M := by
    intro g hg M hM hMc
    obtain ⟨hg𝓛, p, hp, hpg⟩ := mem_filter.1 (hGdef ▸ hg)
    by_cases hpM : p ∈ M
    · exact ⟨p, hpg, hpM⟩
    obtain ⟨x, hxM, hxg⟩ := h.meets hM (mem_univ p) hpM
      (by rw [((hdeg p).2).2 hp, hMc]) hg𝓛 hpg
    exact ⟨x, hxg, hxM⟩
  have hmeet : ∀ g ∈ G, ∀ k ∈ G, ∃ x ∈ g, x ∈ k := fun g hg k hk =>
    hmeetG g hg k (hG hk) (hsize k hk)
  have h3n : 3 * n ≤ G.card := by
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hR
    obtain ⟨p, q, r, hpq, hpr, hqr, rfl⟩ := card_eq_three.1 hTc
    have hp := hT (show p ∈ ({p, q, r} : Finset _) by simp)
    have hq := hT (show q ∈ ({p, q, r} : Finset _) by simp)
    have hr := hT (show r ∈ ({p, q, r} : Finset _) by simp)
    have c : ∀ x ∈ regular 𝓛, (thru 𝓛 x).card = n + 1 := fun x hx => ((hdeg x).2).2 hx
    have i : ∀ x y : Fin (n ^ 2 + n + 1), x ≠ y → (thru 𝓛 x ∩ thru 𝓛 y).card ≤ 1 := by
      intro x y hxy
      refine card_le_one.2 fun L hL M hM => ?_
      rw [mem_inter, mem_thru, mem_thru] at hL hM
      exact h.eq_of_mem hL.1.1 hM.1.1 hxy hL.1.2 hL.2.2 hM.1.2 hM.2.2
    have hsub : thru 𝓛 p ∪ thru 𝓛 q ∪ thru 𝓛 r ⊆ G := by
      rw [← hGreg p hp, ← hGreg q hq, ← hGreg r hr]
      exact union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
        (filter_subset _ _)
    have h1 := card_union_add_card_inter (thru 𝓛 p) (thru 𝓛 q)
    have h2 := card_union_add_card_inter (thru 𝓛 p ∪ thru 𝓛 q) (thru 𝓛 r)
    have h3 : ((thru 𝓛 p ∪ thru 𝓛 q) ∩ thru 𝓛 r).card ≤ 2 := by
      rw [union_inter_distrib_right]
      exact (card_union_le _ _).trans (add_le_add (i p r hpr) (i q r hqr))
    have h4 := card_le_card hsub
    have h5 := i p q hpq
    rw [c p hp, c q hq] at h1
    rw [c r hr] at h2
    omega
  set c : Fin (n ^ 2 + n + 1) → ℕ := fun x => (thru G x).card with hc
  have hUx : ∀ x, ((thru G x).biUnion fun L => L.erase x).card = c x * n := by
    intro x
    rw [card_biUnion (h.pairwiseDisjoint_erase hG x), card_erase_sum,
      sum_congr rfl (g := fun _ => n), sum_const, smul_eq_mul]
    intro L hL
    rw [hsize L (mem_thru.1 hL).1]; rfl
  have hUsub : ∀ x, ((thru G x).biUnion fun L => L.erase x) ⊆ univ.erase x := by
    intro x y hy
    obtain ⟨L, -, hy⟩ := mem_biUnion.1 hy
    exact mem_erase.2 ⟨(mem_erase.1 hy).1, mem_univ _⟩
  have hecard : ∀ x : Fin (n ^ 2 + n + 1), (univ.erase x).card = (n + 1) * n := by
    intro x
    rw [card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    have : (n + 1) * n = n ^ 2 + n := by ring
    omega
  have hcle : ∀ x, c x ≤ n + 1 := by
    intro x
    have h1 := card_le_card (hUsub x)
    rw [hUx, hecard] at h1
    exact Nat.le_of_mul_le_mul_right h1 (by omega)
  have hcreg : ∀ x, c x = n + 1 ↔ x ∈ regular 𝓛 := by
    intro x
    constructor
    · intro e
      have hfull : ((thru G x).biUnion fun L => L.erase x) = univ.erase x :=
        eq_of_subset_of_card_le (hUsub x) (by rw [hUx, hecard, e])
      rw [mem_regular]
      intro L hL hxL
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (h.two hL : 1 < L.card) x
      have : y ∈ (thru G x).biUnion fun L => L.erase x := by
        rw [hfull]; exact mem_erase.2 ⟨hyx, mem_univ _⟩
      obtain ⟨g, hg, hyg⟩ := mem_biUnion.1 this
      rw [mem_thru] at hg
      rw [h.eq_of_mem hL (hG hg.1) hyx.symm hxL hy hg.2 (mem_erase.1 hyg).2]
      exact hsize g hg.1
    · intro hx
      simp only [hc]
      rw [hGreg x hx]
      exact ((hdeg x).2).2 hx
  set s : Fin (n ^ 2 + n + 1) → ℕ := fun x => n + 1 - c x with hs
  -- the number of missing neighbours
  set Mis : Fin (n ^ 2 + n + 1) → Finset (Fin (n ^ 2 + n + 1)) :=
    fun x => univ.erase x \ (thru G x).biUnion fun L => L.erase x with hMisdef
  have hMis : ∀ x y, y ∈ Mis x ↔ y ≠ x ∧ ∀ g ∈ G, x ∈ g → y ∉ g := by
    intro x y
    simp only [hMisdef, mem_sdiff, mem_erase, mem_univ, and_true, mem_biUnion, mem_thru]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun g hg hx hy => h2 ⟨g, ⟨hg, hx⟩, h1, hy⟩⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun ⟨g, ⟨hg, hx⟩, _, hy⟩ => h2 g hg hx hy⟩
  have hMiscard : ∀ x, (Mis x).card = n * s x := by
    intro x
    simp only [hMisdef]
    rw [card_sdiff_of_subset (hUsub x), hUx, hecard]
    simp only [hs]
    rw [mul_comm n, Nat.sub_mul]
  -- moments
  have hcs : ∀ x, (s x : ℤ) = n + 1 - c x := fun x => by
    have := hcle x; simp only [hs]; omega
  have hsumc : ∑ x, c x = G.card * (n + 1) := by
    simp only [hc]
    rw [← sum_card_lines, sum_congr rfl hsize, sum_const, smul_eq_mul]
  have hsumc2 : ∑ x, c x * (c x - 1) = G.card * (G.card - 1) := by
    have h1 : ∀ x, c x * (c x - 1) = (G.offDiag.filter fun p => x ∈ p.1 ∧ x ∈ p.2).card := by
      intro x
      have : (G.offDiag.filter fun p => x ∈ p.1 ∧ x ∈ p.2) = (thru G x).offDiag := by
        ext p
        simp only [mem_filter, mem_offDiag, mem_thru]
        tauto
      rw [this, offDiag_card]
      simp only [hc, Nat.mul_sub, mul_one]
    have h2 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (x : Fin (n ^ 2 + n + 1))
        (p : Finset (Fin (n ^ 2 + n + 1)) × Finset (Fin (n ^ 2 + n + 1))) => x ∈ p.1 ∧ x ∈ p.2)
      (s := univ) (t := G.offDiag)
    simp only [bipartiteAbove, bipartiteBelow] at h2
    rw [sum_congr rfl fun x _ => h1 x, h2, sum_congr rfl (g := fun _ => 1), sum_const,
      smul_eq_mul, mul_one, offDiag_card, Nat.mul_sub, mul_one]
    intro p hp
    obtain ⟨hp1, hp2, hp12⟩ := mem_offDiag.1 hp
    obtain ⟨x, hx1, hx2⟩ := hmeet _ hp1 _ hp2
    have h4 := h.inter_le_one (hG hp1) (hG hp2) hp12
    refine le_antisymm (le_trans (card_le_card fun y hy => ?_) h4) (card_pos.2 ⟨x, ?_⟩)
    · exact mem_inter.2 (mem_filter.1 hy).2
    · exact mem_filter.2 ⟨mem_univ _, hx1, hx2⟩
  set D : ℤ := (n : ℤ) ^ 2 + n + 1 - G.card with hD
  have hV : ∑ _x : Fin (n ^ 2 + n + 1), (1 : ℤ) = (n : ℤ) ^ 2 + n + 1 := by simp
  have hS1 : ∑ x, (s x : ℤ) = (n + 1) * D := by
    have h1 : ∑ x, (c x : ℤ) = G.card * (n + 1) := by exact_mod_cast hsumc
    simp_rw [hcs]
    rw [sum_sub_distrib, h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hD]
    push_cast
    ring
  have hS2 : ∑ x, (s x : ℤ) * ((s x : ℤ) - 1) = D * (D - 1) := by
    have h1 : ∑ x, (c x : ℤ) = G.card * (n + 1) := by exact_mod_cast hsumc
    have hcast : ∀ m : ℕ, ((m * (m - 1) : ℕ) : ℤ) = (m : ℤ) * (m - 1) := by
      intro m
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      · push_cast [Nat.one_le_iff_ne_zero.2 h.ne']; ring
    have h2 : ∑ x, (c x : ℤ) * (c x - 1) = G.card * (G.card - 1) := by
      simp_rw [← hcast]
      exact_mod_cast hsumc2
    have h3 : ∀ x, (s x : ℤ) * ((s x : ℤ) - 1)
        = (c x : ℤ) * (c x - 1) - 2 * n * c x + n * (n + 1) * 1 := fun x => by rw [hcs]; ring
    simp_rw [h3]
    rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, h1, h2, hV, hD]
    ring
  have hD0 : 0 ≤ D := by
    have h1 : (0 : ℤ) ≤ (n + 1) * D := hS1 ▸ sum_nonneg fun x _ => Int.natCast_nonneg _
    exact nonneg_of_mul_nonneg_right h1 (by positivity)
  set H : Finset (Fin (n ^ 2 + n + 1)) := univ.filter fun x => x ∉ regular 𝓛 with hH
  have hspos : ∀ x, x ∈ H ↔ 0 < s x := by
    intro x
    rw [hH, mem_filter, ← hcreg]
    have := hcle x
    simp only [mem_univ, true_and, hs]
    omega
  -- the rank bound
  have hrank : H.card ≤ (𝓛 \ G).card := by
    refine card_le_of_injective H _ fun z hz hL x => ?_
    by_cases hx : x ∈ H
    swap
    · exact hz x hx
    have h1 := rest_form hn1 h hG hsize hmeet z
    rw [sum_eq_zero (s := 𝓛 \ G) fun L hL' => by rw [hL L hL']; ring] at h1
    have h0 : ∀ y ∈ univ, 0 ≤ (((thru 𝓛 y).card : ℝ) - (n + 1)) * z y ^ 2 := by
      intro y _
      have : ((n + 1 : ℕ) : ℝ) ≤ (thru 𝓛 y).card := by exact_mod_cast (hdeg y).1
      push_cast at this
      exact mul_nonneg (by linarith) (sq_nonneg _)
    have h2 := (sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h1 (sum_nonneg h0)) x (mem_univ x)
    have h3 : n + 1 < (thru 𝓛 x).card := by
      refine lt_of_le_of_ne (hdeg x).1 fun e => ?_
      exact (mem_filter.1 hx).2 ((hdeg x).2.1 e.symm)
    have : ((n + 1 : ℕ) : ℝ) < (thru 𝓛 x).card := by exact_mod_cast h3
    push_cast at this
    rcases mul_eq_zero.1 h2 with h4 | h4
    · linarith
    · exact pow_eq_zero_iff two_ne_zero |>.1 h4
  have hKcard : ((𝓛 \ G).card : ℤ) = 𝓛.card - G.card := by
    rw [card_sdiff_of_subset hG, Nat.cast_sub (card_le_card hG)]
  have hFK : (H.card : ℤ) ≤ D + 𝓛.card - (n ^ 2 + n + 1) := by
    have : (H.card : ℤ) ≤ ((𝓛 \ G).card : ℤ) := by exact_mod_cast hrank
    rw [hKcard] at this
    rw [hD]; omega
  have hbz : (𝓛.card : ℤ) ≤ n ^ 2 + 3 * n + 1 := by exact_mod_cast hb
  have hDn : D ≤ (n : ℤ) ^ 2 - 2 * n + 1 := by
    have : (3 * n : ℤ) ≤ G.card := by exact_mod_cast h3n
    rw [hD]; omega
  have hsH : ∑ x ∈ H, (s x : ℤ) = (n + 1) * D := by
    rw [← hS1]
    refine sum_subset (subset_univ _) fun x _ hx => ?_
    rw [hspos] at hx
    simp [show s x = 0 by omega]
  have hFCS : (n + 1 : ℤ) ^ 2 * D ^ 2 ≤ H.card * (D * (D + n)) := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := H) (f := fun x => (s x : ℤ))
    have h2 : ∑ x ∈ H, (s x : ℤ) ^ 2 = D * (D + n) := by
      have h3 : ∑ x, (s x : ℤ) ^ 2 = D * (D + n) := by
        have h4 : ∀ x, (s x : ℤ) ^ 2 = (s x : ℤ) * ((s x : ℤ) - 1) + s x := fun x => by ring
        simp_rw [h4]
        rw [sum_add_distrib, hS2, hS1]; ring
      rw [← h3]
      refine sum_subset (subset_univ _) fun x _ hx => ?_
      rw [hspos] at hx
      simp [show s x = 0 by omega]
    rw [hsH, h2, mul_pow] at h1
    exact h1
  have hFlin : (n + 1 : ℤ) * D * 2 - D * (D - 1) ≤ 2 * H.card := by
    have h1 : ∀ x, 2 * (s x : ℤ) - s x * ((s x : ℤ) - 1) ≤ 2 * if x ∈ H then 1 else 0 := by
      intro x
      simp only [hspos]
      rcases Nat.lt_or_ge (s x) 3 with h | h
      · interval_cases (s x) <;> simp
      · rw [ite_eq_left (by omega)]
        have : (3 : ℤ) ≤ s x := by exact_mod_cast h
        nlinarith
    have h2 := sum_le_sum (s := univ) fun x _ => h1 x
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hS1, hS2, sum_boole, filter_univ_mem] at h2
    linarith
  have hD2 : D ≤ 2 := by
    refine deficiency_le_two (n := n) (F := H.card) (b := 𝓛.card) (by exact_mod_cast hn) hFCS
      hFlin hFK hbz hDn (hstrict.imp (fun h => by exact_mod_cast h) fun h => by exact_mod_cast h)
  -- common facts for the reconstruction
  have hn2 : 2 ≤ n := by omega
  have hGsep : ∀ k : Finset (Fin (n ^ 2 + n + 1)),
      (∀ x ∈ k, ∀ y ∈ k, x ≠ y → y ∈ Mis x) → ∀ g ∈ G, (k ∩ g).card ≤ 1 := by
    intro k hk g hg
    refine card_le_one.2 fun x hx y hy => ?_
    rw [mem_inter] at hx hy
    by_contra hxy
    exact ((hMis x y).1 (hk x hx.1 y hy.1 hxy)).2 g hg hx.2 hy.2
  have hout : ∀ M ∈ 𝓛, M ∉ G → ∀ x ∈ M, ∀ y ∈ M, x ≠ y → y ∈ Mis x := by
    intro M hM hMG x hx y hy hxy
    refine (hMis x y).2 ⟨hxy.symm, fun g hg hxg hyg => hMG ?_⟩
    rwa [h.eq_of_mem hM (hG hg) hxy hx hy hxg hyg]
  have hMissym : ∀ x y, y ∈ Mis x → x ∈ Mis y := by
    intro x y hy
    rw [hMis] at hy ⊢
    exact ⟨hy.1.symm, fun g hg hyg hxg => hy.2 g hg hxg hyg⟩
  have hspos' : ∀ x y, y ∈ Mis x → 0 < s x := by
    intro x y hy
    have : 0 < (Mis x).card := card_pos.2 ⟨y, hy⟩
    rw [hMiscard] at this
    exact Nat.pos_of_mul_pos_left this
  -- a single full replacement line is impossible
  have htwo : ∀ (k : Finset (Fin (n ^ 2 + n + 1))) (x), x ∈ k → s x = 1 → k.card = n + 1 →
      IsTwoDesignOn k ((𝓛 \ G).filter fun M => M ⊆ k) →
      (∀ M ∈ 𝓛, M ∉ G → x ∈ M → M ⊆ k) →
      2 ≤ ((𝓛 \ G).filter fun M => M ⊆ k).card := by
    intro k x hxk hsx hkc hdes hinx
    set R := (𝓛 \ G).filter fun M => M ⊆ k with hR'
    have hne : R.Nonempty := by
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (show 1 < k.card by omega) x
      obtain ⟨M, hM, -⟩ := hdes.line hxk hy hyx.symm
      exact ⟨M, hM⟩
    by_contra hcon
    obtain ⟨M, hM⟩ := card_eq_one.1 (show R.card = 1 by have := hne.card_pos; omega)
    have hMk : M = k := by
      have hMR : M ∈ R := by rw [hM]; exact mem_singleton_self M
      refine Subset.antisymm (hdes.sub hMR) fun y hy => ?_
      by_cases hyx : y = x
      · obtain ⟨z, hz, hzx⟩ := exists_mem_ne (show 1 < k.card by omega) x
        obtain ⟨N, hN, hxN, -⟩ := hdes.line hxk hz hzx.symm
        rw [hM, mem_singleton] at hN
        rw [hyx, ← hN]; exact hxN
      · obtain ⟨N, hN, -, hyN⟩ := hdes.line hxk hy (Ne.symm hyx)
        rw [hM, mem_singleton] at hN
        rwa [← hN]
    have hxreg : x ∈ regular 𝓛 := by
      rw [mem_regular]
      intro N hN hxN
      by_cases hNG : N ∈ G
      · exact hsize N hNG
      have hNR : N ∈ R :=
        mem_filter.2 ⟨mem_sdiff.2 ⟨hN, hNG⟩, hinx N hN hNG hxN⟩
      rw [hM, mem_singleton] at hNR
      rw [hNR, hMk, hkc]
    have := (hspos x).2 (by omega)
    exact (mem_filter.1 this).2 hxreg
  have hsn : ∀ x, (s x : ℤ) * ((s x : ℤ) - 1) ≥ 0 := by
    intro x
    rcases Nat.eq_zero_or_pos (s x) with e | e
    · simp [e]
    · have : (1 : ℤ) ≤ s x := by exact_mod_cast e
      exact mul_nonneg (by omega) (by omega)
  have hDcases : D = 0 ∨ D = 1 ∨ D = 2 := by omega
  rcases hDcases with hD' | hD' | hD'
  · -- a plane
    left
    have hreg : ∀ x, x ∈ regular 𝓛 := by
      intro x
      have h1 : ∑ x, (s x : ℤ) = 0 := by rw [hS1, hD', mul_zero]
      have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => Int.natCast_nonneg (s x)).1 h1 x (mem_univ x)
      by_contra hx
      have := (hspos x).1 (mem_filter.2 ⟨mem_univ _, hx⟩)
      omega
    refine ⟨hn2, h, fun L hL => ?_⟩
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < L.card by have := h.two hL; omega)
    exact mem_regular.1 (hreg x) L hL hx
  · -- a broken plane
    right; left
    have h01 : ∀ x, s x = 0 ∨ s x = 1 := by
      intro x
      have h1 : ∑ x, (s x : ℤ) * ((s x : ℤ) - 1) = 0 := by rw [hS2, hD']; ring
      have h2 := (sum_eq_zero_iff_of_nonneg fun x _ => hsn x).1 h1 x (mem_univ x)
      rcases mul_eq_zero.1 h2 with h3 | h3 <;> omega
    set k := H with hk
    have hkc : k.card = n + 1 := by
      have h1 : ∑ x ∈ H, (s x : ℤ) = ∑ x ∈ H, 1 := sum_congr rfl fun x hx => by
        have := (hspos x).1 hx
        rcases h01 x with e | e <;> omega
      rw [hsH, hD', sum_const, nsmul_eq_mul, mul_one, mul_one] at h1
      exact_mod_cast h1.symm
    have hsk : ∀ x, s x = 1 → x ∈ k := fun x hx => (hspos x).2 (by omega)
    have hks : ∀ x ∈ k, s x = 1 := fun x hx => by
      have := (hspos x).1 hx
      rcases h01 x with e | e <;> omega
    have hMk : ∀ x y, y ∈ Mis x → x ∈ k := fun x y hy => (hspos x).2 (hspos' x y hy)
    have hMx : ∀ x ∈ k, Mis x = k.erase x := by
      intro x hx
      refine eq_of_subset_of_card_le (fun y hy => mem_erase.2 ⟨((hMis x y).1 hy).1,
        hMk y x (hMissym x y hy)⟩) ?_
      rw [card_erase_of_mem hx, hMiscard, hks x hx, hkc]; omega
    have hklq : ∀ x ∈ k, ∀ y ∈ k, x ≠ y → y ∈ Mis x := fun x hx y hy hxy => by
      rw [hMx x hx]; exact mem_erase.2 ⟨hxy.symm, hy⟩
    have hin : ∀ M ∈ 𝓛, M ∉ G → M ⊆ k := by
      intro M hM hMG x hx
      obtain ⟨y, hy, hyx⟩ := exists_mem_ne (h.two hM : 1 < M.card) x
      exact hMk x y (hout M hM hMG x hx y hy hyx.symm)
    have hR : ((𝓛 \ G).filter fun M => M ⊆ k) = 𝓛 \ G := by
      refine filter_true_of_mem fun M hM => ?_
      rw [mem_sdiff] at hM
      exact hin M hM.1 hM.2
    have hdes := restrict_design (G := G) (k := k) h (hGsep k hklq)
      (fun M hM hMG _ _ _ _ _ _ _ => hin M hM hMG)
    have hplane : IsTwoDesignOn univ (G ∪ {k}) := by
      refine merge_design h hG (fun k' hk' => ?_) (fun k' hk' => ?_) (fun a ha b hb' hab => ?_)
        (fun x y hxy hm => ⟨k, mem_singleton_self _, ?_⟩)
      · rw [mem_singleton.1 hk', hkc]; omega
      · rw [mem_singleton.1 hk']; exact hGsep k hklq
      · exact absurd (by rw [mem_singleton.1 ha, mem_singleton.1 hb']) hab
      · have hy : y ∈ Mis x := (hMis x y).2 ⟨hxy.symm, hm⟩
        exact ⟨hMk x y hy, hMk y x (hMissym x y hy)⟩
    have hkG : k ∉ G := by
      intro hkG
      have := hGsep k hklq k hkG
      rw [inter_self] at this
      omega
    obtain ⟨x, hx⟩ := card_pos.1 (show 0 < k.card by omega)
    refine ⟨G ∪ {k}, ⟨hn2, hplane, fun L hL => ?_⟩, k,
      mem_union_right _ (mem_singleton_self _), 𝓛 \ G, ?_, hR ▸ hdes, ?_⟩
    · rcases mem_union.1 hL with hL | hL
      · exact hsize L hL
      · rw [mem_singleton.1 hL, hkc]
    · have := htwo k x hx (hks x hx) hkc hdes (fun M hM hMG _ => hin M hM hMG)
      rwa [hR] at this
    · rw [union_comm G, ← insert_eq, erase_insert hkG, union_sdiff_of_subset hG]
  · -- two broken lines
    right; right
    have hsum2 : ∑ x, (s x : ℤ) * ((s x : ℤ) - 1) = 2 := by rw [hS2, hD']; ring
    have hle2 : ∀ x, s x ≤ 2 := by
      intro x
      have h1 := single_le_sum (fun x _ => hsn x) (mem_univ x)
      rw [hsum2] at h1
      by_contra hc'
      have : (3 : ℤ) ≤ s x := by exact_mod_cast (show 3 ≤ s x by omega)
      nlinarith
    obtain ⟨z, hz⟩ : ∃ z, s z = 2 := by
      by_contra hc'
      push Not at hc'
      have : ∑ x, (s x : ℤ) * ((s x : ℤ) - 1) = 0 := by
        refine sum_eq_zero fun x _ => ?_
        have h1 := hle2 x
        have h2 := hc' x
        rcases (show s x = 0 ∨ s x = 1 by omega) with e | e <;> simp [e]
      omega
    have h01 : ∀ x, x ≠ z → s x = 0 ∨ s x = 1 := by
      intro x hxz
      have h1 := sum_le_sum_of_subset_of_nonneg (subset_univ ({z, x} : Finset _))
        (fun y _ _ => hsn y)
      rw [hsum2, sum_pair hxz.symm, hz] at h1
      have := hle2 x
      by_contra hc'
      rw [show s x = 2 by omega] at h1
      omega
    set U := H.erase z with hU
    have hzH : z ∈ H := (hspos z).2 (by omega)
    have hUs : ∀ x ∈ U, s x = 1 := fun x hx => by
      obtain ⟨hxz, hxH⟩ := mem_erase.1 hx
      have := (hspos x).1 hxH
      rcases h01 x hxz with e | e <;> omega
    have hUc : U.card = 2 * n := by
      have h1 : ∑ x ∈ U, (s x : ℤ) = ∑ x ∈ U, 1 := sum_congr rfl fun x hx => by
        simp [hUs x hx]
      have h2 := add_sum_erase H (fun x => (s x : ℤ)) hzH
      rw [hsH, hD', ← hU, h1, hz, sum_const, nsmul_eq_mul] at h2
      omega
    have hMisU : ∀ x y, y ∈ Mis x → y ≠ z → y ∈ U := fun x y hy hyz =>
      mem_erase.2 ⟨hyz, (hspos y).2 (hspos' y x (hMissym x y hy))⟩
    have hMz : Mis z = U := by
      refine eq_of_subset_of_card_le (fun y hy => hMisU z y hy ((hMis z y).1 hy).1) ?_
      rw [hUc, hMiscard, hz, mul_comm]
    -- missing neighbours of a point with `s = 1` miss each other
    have hclq : ∀ x, s x = 1 → ∀ y ∈ Mis x, ∀ w ∈ Mis x, y ≠ w → w ∈ Mis y := by
      intro x hsx y hy w hw hyw
      refine (hMis y w).2 ⟨hyw.symm, fun g hg hyg hwg => ?_⟩
      have hxg : x ∉ g := fun hxg => ((hMis x y).1 hy).2 g hg hxg hyg
      have hcx : c x = n := by
        have := hcle x
        simp only [hs] at hsx; omega
      have hex : ∀ e : thru G x, ∃ u, u ∈ g ∧ u ∈ (e : Finset (Fin (n ^ 2 + n + 1))) := by
        intro e
        exact hmeet g hg e.1 (mem_thru.1 e.2).1
      choose f hf using hex
      have hinj : Function.Injective f := by
        intro a b hab
        by_contra hne
        have h1 := (hf a).2
        have h2 := (hf b).2
        rw [← hab] at h2
        have hfx : f a ≠ x := fun e => hxg (e ▸ (hf a).1)
        exact hne (Subtype.ext (h.eq_of_mem (hG (mem_thru.1 a.2).1) (hG (mem_thru.1 b.2).1) hfx h1
          (mem_thru.1 a.2).2 h2 (mem_thru.1 b.2).2))
      have hsub : univ.image f ⊆ (g.erase y).erase w := by
        intro u hu
        obtain ⟨e, -, rfl⟩ := mem_image.1 hu
        have key : ∀ t ∈ Mis x, f e ≠ t := by
          intro t ht e'
          have ht' := (hMis x t).1 ht
          exact ht'.2 e.1 (mem_thru.1 e.2).1 (mem_thru.1 e.2).2 (e' ▸ (hf e).2)
        exact mem_erase.2 ⟨key w hw, mem_erase.2 ⟨key y hy, (hf e).1⟩⟩
      have h1 := card_le_card hsub
      rw [card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
        card_erase_of_mem (mem_erase.2 ⟨hyw.symm, hwg⟩), card_erase_of_mem hyg, hsize g hg] at h1
      simp only [hc] at hcx
      omega
    set K : Fin (n ^ 2 + n + 1) → Finset (Fin (n ^ 2 + n + 1)) := fun x => insert x (Mis x) with hK
    have hxMis : ∀ x, x ∉ Mis x := fun x hx => ((hMis x x).1 hx).1 rfl
    have hKc : ∀ x ∈ U, (K x).card = n + 1 := fun x hx => by
      simp only [hK]
      rw [card_insert_of_notMem (hxMis x), hMiscard, hUs x hx, mul_one]
    have hKq : ∀ x ∈ U, ∀ a ∈ K x, ∀ b ∈ K x, a ≠ b → b ∈ Mis a := by
      intro x hx a ha b hb' hab
      simp only [hK, mem_insert] at ha hb'
      rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
      · exact absurd rfl hab
      · exact hb'
      · exact hMissym _ _ ha
      · exact hclq x (hUs x hx) a ha b hb' hab
    have hzK : ∀ x ∈ U, z ∈ K x := fun x hx =>
      mem_insert_of_mem (hMissym z x (hMz ▸ hx))
    have hKsame : ∀ x ∈ U, ∀ y ∈ U, y ∈ K x → K y = K x := by
      intro x hx y hy hyx
      refine (eq_of_subset_of_card_le (fun a ha => ?_) (by rw [hKc x hx, hKc y hy])).symm
      simp only [hK, mem_insert]
      rcases eq_or_ne a y with e | e
      · exact Or.inl e
      · exact Or.inr (hKq x hx y hyx a ha e.symm)
    obtain ⟨x1, hx1⟩ := card_pos.1 (show 0 < U.card by omega)
    have hxz1 : x1 ≠ z := (mem_erase.1 hx1).1
    obtain ⟨x2, hx2, hx21⟩ : ∃ x2 ∈ U, x2 ∉ K x1 := by
      by_contra hc'
      push Not at hc'
      have h1 := card_le_card (show U ⊆ (K x1).erase z from fun x hx =>
        mem_erase.2 ⟨(mem_erase.1 hx).1, hc' x hx⟩)
      rw [card_erase_of_mem (hzK x1 hx1), hKc x1 hx1, hUc] at h1
      omega
    have hinter : ∀ a, a ∈ K x1 → a ∈ K x2 → a = z := by
      intro a h1 h2
      by_contra haz
      have haU : a ∈ U := by
        simp only [hK, mem_insert] at h1
        rcases h1 with rfl | h1
        · exact hx1
        · exact hMisU _ _ h1 haz
      have e1 := hKsame x1 hx1 a haU h1
      have e2 := hKsame x2 hx2 a haU h2
      apply hx21
      rw [← e1, e2]
      exact mem_insert_self _ _
    have hinter1 : (K x1 ∩ K x2).card ≤ 1 := by
      refine card_le_one.2 fun a ha b hb' => ?_
      rw [mem_inter] at ha hb'
      rw [hinter a ha.1 ha.2, hinter b hb'.1 hb'.2]
    have hK12 : K x1 ≠ K x2 := by
      intro e
      exact hx21 (e ▸ mem_insert_self _ _)
    have hcover : ∀ x ∈ U, x ∈ K x1 ∨ x ∈ K x2 := by
      intro x hx
      by_contra hc'
      push Not at hc'
      have hsub : (K x1).erase z ∪ (K x2).erase z ⊆ U.erase x := by
        intro a ha
        rw [mem_union, mem_erase, mem_erase] at ha
        have key : ∀ x' ∈ U, x ∉ K x' → a ≠ z → a ∈ K x' → a ∈ U.erase x := by
          intro x' hx' hxx haz ha'
          refine mem_erase.2 ⟨fun e => hxx (e ▸ ha'), ?_⟩
          simp only [hK, mem_insert] at ha'
          rcases ha' with rfl | ha'
          · exact hx'
          · exact hMisU _ _ ha' haz
        rcases ha with ⟨haz, ha⟩ | ⟨haz, ha⟩
        exacts [key x1 hx1 hc'.1 haz ha, key x2 hx2 hc'.2 haz ha]
      have hdisj : Disjoint ((K x1).erase z) ((K x2).erase z) := by
        refine disjoint_left.2 fun a h1 h2 => ?_
        rw [mem_erase] at h1 h2
        exact h1.1 (hinter a h1.2 h2.2)
      have h1 := card_le_card hsub
      rw [card_union_of_disjoint hdisj, card_erase_of_mem (hzK x1 hx1),
        card_erase_of_mem (hzK x2 hx2), hKc x1 hx1, hKc x2 hx2, card_erase_of_mem hx, hUc] at h1
      omega
    have hmem12 : ∀ a b, b ∈ Mis a → (a ∈ K x1 ∧ b ∈ K x1) ∨ (a ∈ K x2 ∧ b ∈ K x2) := by
      have key : ∀ a b, b ∈ Mis a → a ≠ z →
          (a ∈ K x1 ∧ b ∈ K x1) ∨ (a ∈ K x2 ∧ b ∈ K x2) := by
        intro a b hab haz
        have haU : a ∈ U := mem_erase.2 ⟨haz, (hspos a).2 (hspos' a b hab)⟩
        have hbKa : b ∈ K a := mem_insert_of_mem hab
        have haKa : a ∈ K a := mem_insert_self _ _
        rcases hcover a haU with e | e
        · exact Or.inl ⟨e, hKsame x1 hx1 a haU e ▸ hbKa⟩
        · exact Or.inr ⟨e, hKsame x2 hx2 a haU e ▸ hbKa⟩
      intro a b hab
      rcases eq_or_ne a z with e | e
      · have hbz' : b ≠ z := e ▸ ((hMis a b).1 hab).1
        rcases key b a (hMissym a b hab) hbz' with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [Or.inl ⟨h2, h1⟩, Or.inr ⟨h2, h1⟩]
      · exact key a b hab e
    -- every other line lies in one of the two cliques
    have hinK : ∀ x ∈ U, ∀ x' ∈ U, (∀ a, a ∈ K x → a ∈ K x' → a = z) →
        (∀ a b, b ∈ Mis a → (a ∈ K x ∧ b ∈ K x) ∨ (a ∈ K x' ∧ b ∈ K x')) →
        ∀ M ∈ 𝓛, M ∉ G → ∀ a ∈ M, ∀ b ∈ M, a ≠ b → a ∈ K x → b ∈ K x → M ⊆ K x := by
      intro x hx x' hx' hint hm M hM hMG a ha b hb' hab haK hbK d hd
      obtain ⟨p, hpM, hpK, hpz⟩ : ∃ p ∈ M, p ∈ K x ∧ p ≠ z := by
        rcases eq_or_ne a z with e | e
        · exact ⟨b, hb', hbK, fun e' => hab (e.trans e'.symm)⟩
        · exact ⟨a, ha, haK, e⟩
      rcases eq_or_ne d p with e | e
      · exact e ▸ hpK
      rcases hm p d (hout M hM hMG p hpM d hd e.symm) with h1 | h1
      · exact h1.2
      · exact absurd (hint p hpK h1.1) hpz
    have hin1 := hinK x1 hx1 x2 hx2 hinter hmem12
    have hin2 := hinK x2 hx2 x1 hx1 (fun a h1 h2 => hinter a h2 h1)
      (fun a b hab => (hmem12 a b hab).symm)
    have hsep1 := hGsep (K x1) (hKq x1 hx1)
    have hsep2 := hGsep (K x2) (hKq x2 hx2)
    have hdes1 := restrict_design h hsep1 hin1
    have hdes2 := restrict_design h hsep2 hin2
    set R1 := (𝓛 \ G).filter fun M => M ⊆ K x1 with hR1
    set R2 := (𝓛 \ G).filter fun M => M ⊆ K x2 with hR2
    have hxU : ∀ x ∈ U, x ∈ K x := fun x _ => mem_insert_self _ _
    have honly : ∀ x ∈ U, ∀ M ∈ 𝓛, M ∉ G → x ∈ M → M ⊆ K x := by
      intro x hx M hM hMG hxM d hd
      rcases eq_or_ne d x with e | e
      · exact e ▸ hxU x hx
      exact mem_insert_of_mem (hout M hM hMG x hxM d hd e.symm)
    have hc1 := htwo (K x1) x1 (hxU x1 hx1) (hUs x1 hx1) (hKc x1 hx1) hdes1 (honly x1 hx1)
    have hc2 := htwo (K x2) x2 (hxU x2 hx2) (hUs x2 hx2) (hKc x2 hx2) hdes2 (honly x2 hx2)
    have hq1 : n + 1 ≤ R1.card := hKc x1 hx1 ▸ hdes1.card_le_lines hc1
    have hq2 : n + 1 ≤ R2.card := hKc x2 hx2 ▸ hdes2.card_le_lines hc2
    have hR12 : Disjoint R1 R2 := by
      refine disjoint_left.2 fun M h1 h2 => ?_
      have := card_le_card (subset_inter (hdes1.sub h1) (hdes2.sub h2))
      have := hdes1.two h1
      omega
    have hRsub : R1 ∪ R2 ⊆ 𝓛 \ G := union_subset (filter_subset _ _) (filter_subset _ _)
    have hRK := card_le_card hRsub
    rw [card_union_of_disjoint hR12] at hRK
    have hGc : (G.card : ℤ) = n ^ 2 + n - 1 := by omega
    have hKle : (𝓛 \ G).card ≤ 2 * n + 2 := by
      have : ((𝓛 \ G).card : ℤ) ≤ 2 * n + 2 := by rw [hKcard]; omega
      exact_mod_cast this
    have hR1c : R1.card = n + 1 := by omega
    have hR2c : R2.card = n + 1 := by omega
    have hReq : R1 ∪ R2 = 𝓛 \ G :=
      eq_of_subset_of_card_le hRsub (by rw [card_union_of_disjoint hR12]; omega)
    have hbeq : 𝓛.card = n ^ 2 + 3 * n + 1 := by
      have h1 : ((𝓛 \ G).card : ℤ) = 2 * n + 2 := by
        have : (𝓛 \ G).card = 2 * n + 2 := by omega
        exact_mod_cast this
      rw [hKcard, hGc] at h1
      have : (𝓛.card : ℤ) = n ^ 2 + 3 * n + 1 := by omega
      exact_mod_cast this
    have hplane : IsTwoDesignOn univ (G ∪ {K x1, K x2}) := by
      refine merge_design h hG (fun k hk => ?_) (fun k hk => ?_) (fun a ha b hb' hab => ?_)
        (fun x y hxy hm => ?_)
      · rcases mem_insert.1 hk with e | e
        · rw [e, hKc x1 hx1]; omega
        · rw [mem_singleton.1 e, hKc x2 hx2]; omega
      · rcases mem_insert.1 hk with e | e
        · rw [e]; exact hsep1
        · rw [mem_singleton.1 e]; exact hsep2
      · rw [mem_insert, mem_singleton] at ha hb'
        rcases ha with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hab
        · exact hinter1
        · rw [inter_comm]; exact hinter1
        · exact absurd rfl hab
      · have hy : y ∈ Mis x := (hMis x y).2 ⟨hxy.symm, hm⟩
        rcases hmem12 x y hy with h1 | h1
        · exact ⟨K x1, mem_insert_self _ _, h1⟩
        · exact ⟨K x2, mem_insert_of_mem (mem_singleton_self _), h1⟩
    have hKG : ∀ x ∈ U, (∀ g ∈ G, (K x ∩ g).card ≤ 1) → K x ∉ G := by
      intro x hx hsep hmem
      have := hsep _ hmem
      rw [inter_self, hKc x hx] at this
      omega
    have hk1G := hKG x1 hx1 hsep1
    have hk2G := hKG x2 hx2 hsep2
    refine ⟨⟨G ∪ {K x1, K x2}, ⟨hn2, hplane, fun L hL => ?_⟩, K x1, ?_, K x2, ?_, hK12,
      R1, R2, hR1c, hdes1, hR2c, hdes2, ?_⟩, hbeq⟩
    · rcases mem_union.1 hL with hL | hL
      · exact hsize L hL
      rcases mem_insert.1 hL with e | e
      · rw [e, hKc x1 hx1]
      · rw [mem_singleton.1 e, hKc x2 hx2]
    · exact mem_union_right _ (mem_insert_self _ _)
    · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
    · have h1 : ((G ∪ {K x1, K x2}).erase (K x1)).erase (K x2) = G := by
        ext M
        simp only [mem_erase, mem_union, mem_insert, mem_singleton]
        constructor
        · rintro ⟨h2, h1, h3 | rfl | rfl⟩
          exacts [h3, absurd rfl h1, absurd rfl h2]
        · intro hM
          exact ⟨fun e => hk2G (e ▸ hM), fun e => hk1G (e ▸ hM), Or.inl hM⟩
      rw [h1, union_assoc, hReq, union_sdiff_of_subset hG]

/-- **Theorem 1.** Outside near pencils, planes of order `n` and planes of order `n` with one
line broken, a linear space with at least two lines on `n² + n + 1` points, `n ≥ 3`, has at least
`n² + 3n + 1` lines. -/
theorem line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) (hb : 2 ≤ lines.card) (hnear : ¬ IsNearPencil lines)
    (hplane : ¬ IsProjectivePlane n lines) (hbreak : ¬ IsOneLineBreak n lines) :
    n ^ 2 + 3 * n + 1 ≤ lines.card := by
  by_contra hcon
  have hlt : lines.card < n ^ 2 + 3 * n + 1 := not_le.1 hcon
  have hmax : ∀ L ∈ lines, L.card ≤ n + 1 := by
    intro L hL
    have h1 := line_le hn hdesign hb hnear hlt.le hL
    by_contra hc
    have := (h1.2 (by omega)).1
    omega
  have hR : 3 ≤ (regular lines).card := by
    have hex := excess_le (by omega : 1 ≤ n) hdesign
    have hdeg := deg_ge (by omega : 1 ≤ n) hdesign hmax
    have h1 : ∀ x, (1 : ℝ) - (if x ∈ regular lines then 1 else 0)
        ≤ ((thru lines x).card : ℝ) - (n + 1) := by
      intro x
      split
      · next hx => rw [(hdeg x).2.2 hx]; push_cast; simp
      · next hx =>
        have h2 : n + 2 ≤ (thru lines x).card := by
          have h3 := (hdeg x).1
          have h4 : (thru lines x).card ≠ n + 1 := fun e => hx ((hdeg x).2.1 e)
          omega
        have : ((n + 2 : ℕ) : ℝ) ≤ (thru lines x).card := by exact_mod_cast h2
        push_cast at this
        linarith
    have h2 := sum_le_sum (s := univ) fun x _ => h1 x
    rw [sum_sub_distrib, sum_boole, filter_univ_mem, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h2
    have h3 : (lines.card : ℝ) ≤ (n : ℝ) ^ 2 + 3 * n := by
      exact_mod_cast (show lines.card ≤ n ^ 2 + 3 * n by omega)
    have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
    have h4 : (lines.card : ℝ) - ((n : ℝ) ^ 2 + n + 1) ≤ 2 * n - 1 := by linarith
    have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ n + 1 by linarith)
    push_cast at h2
    have h6 : (5 : ℝ) / 2 < (regular lines).card := by nlinarith
    have h7 : 2 < (regular lines).card := by
      exact_mod_cast (show ((2 : ℕ) : ℝ) < (regular lines).card by push_cast; linarith)
    omega
  rcases three_regular hn hdesign hlt.le (Or.inr hlt) hmax hR with h | h | h
  · exact hplane h
  · exact hbreak h
  · omega

end bound

/-! ## The remaining degree patterns -/

section patterns

variable {n : ℕ} {𝓛 : LineFamily n}

/-- One or two points of degree `n + 1`, all others of degree `n + 2`, and a line of size `n + 1`
avoiding the special points, such that no line disjoint from it has more than `n + 1` points. -/
def HasMarks (𝓛 : LineFamily n) : Prop :=
  ∃ P A : Finset (Fin (n ^ 2 + n + 1)), 1 ≤ P.card ∧ P.card ≤ 2 ∧
    (∀ x, (thru 𝓛 x).card = if x ∈ P then n + 1 else n + 2) ∧
    A ∈ 𝓛 ∧ A.card = n + 1 ∧ Disjoint A P ∧ ∀ M ∈ 𝓛, Disjoint M A → M.card ≤ n + 1

/-- A point on `n` lines of size `n + 2`, all other lines having size `n`. -/
def HasHub (𝓛 : LineFamily n) : Prop :=
  ∃ y, (thru 𝓛 y).card = n ∧ (∀ g ∈ thru 𝓛 y, g.card = n + 2) ∧ ∀ M ∈ 𝓛, y ∉ M → M.card = n

/-- If the deficits from `n + 1` at a point of degree `n + 2` add up to `n`, at least two lines
through it have size `n + 1`. -/
lemma two_full_lines (h : IsTwoDesignOn univ 𝓛) {x : Fin (n ^ 2 + n + 1)}
    (hdeg : (thru 𝓛 x).card = n + 2) (hmax : ∀ L ∈ thru 𝓛 x, L.card ≤ n + 1) :
    1 < ((thru 𝓛 x).filter fun L => L.card = n + 1).card := by
  have h1 := sum_deficit h x
  rw [hdeg] at h1
  have h2 : (((thru 𝓛 x).filter fun L => ¬ L.card = n + 1).card : ℤ)
      ≤ ∑ L ∈ thru 𝓛 x, ((n : ℤ) + 1 - L.card) := by
    rw [card_filter, Nat.cast_sum]
    refine sum_le_sum fun L hL => ?_
    have := hmax L hL
    split <;> push_cast <;> omega
  rw [h1] at h2
  have h3 : (((thru 𝓛 x).filter fun L => ¬ L.card = n + 1).card : ℤ) ≤ n :=
    h2.trans (le_of_eq (by push_cast; ring))
  have h4 := card_filter_add_card_filter_not (s := thru 𝓛 x) (fun L => L.card = n + 1)
  omega

/-- A line of size `n + 1` without marks, through a point with two such lines of which at most one
carries a mark. -/
lemma exists_unmarked {P : Finset (Fin (n ^ 2 + n + 1))} {x : Fin (n ^ 2 + n + 1)}
    (htwo : 1 < ((thru 𝓛 x).filter fun L => L.card = n + 1).card)
    (N : Finset (Fin (n ^ 2 + n + 1)))
    (hN : ∀ M ∈ thru 𝓛 x, M.card = n + 1 → ∀ p ∈ P, p ∈ M → M = N) :
    ∃ A ∈ 𝓛, x ∈ A ∧ A.card = n + 1 ∧ Disjoint A P := by
  obtain ⟨A, hA, hAN⟩ := exists_mem_ne htwo N
  rw [mem_filter] at hA
  exact ⟨A, (mem_thru.1 hA.1).1, (mem_thru.1 hA.1).2, hA.2,
    disjoint_left.2 fun p hpA hpP => hAN (hN A hA.1 hA.2 p hpP hpA)⟩

/-- Section 6 when all lines have size at most `n + 1` and there are at most two points of
degree `n + 1`. -/
lemma marks_of_few_regular (hn : 5 ≤ n) (h : IsTwoDesignOn univ 𝓛)
    (hb : 𝓛.card = n ^ 2 + 3 * n + 1) (hmax : ∀ L ∈ 𝓛, L.card ≤ n + 1)
    (hR : (regular 𝓛).card ≤ 2) : HasMarks 𝓛 := by
  have hn1 : 1 ≤ n := by omega
  have hdeg := deg_ge hn1 h hmax
  set P := regular 𝓛 with hP
  set e : Fin (n ^ 2 + n + 1) → ℕ := fun x => (thru 𝓛 x).card - (n + 1) with he
  have hecast : ∀ x, (e x : ℝ) = ((thru 𝓛 x).card : ℝ) - (n + 1) := fun x => by
    simp only [he]; rw [Nat.cast_sub (hdeg x).1]; push_cast; ring
  have hbr : (𝓛.card : ℝ) - ((n : ℝ) ^ 2 + n + 1) = 2 * n := by rw [hb]; push_cast; ring
  have hE : ∑ x, e x ≤ n * (n + 1) := by
    have h1 := excess_le hn1 h
    simp_rw [← hecast] at h1
    rw [hbr] at h1
    have : ((∑ x, e x : ℕ) : ℝ) ≤ ((n * (n + 1) : ℕ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hepos : ∀ x, x ∉ P → 1 ≤ e x := by
    intro x hx
    have h1 := (hdeg x).1
    have h2 : (thru 𝓛 x).card ≠ n + 1 := fun c => hx ((hdeg x).2.1 c)
    simp only [he]; omega
  have hPc : Pᶜ.card + P.card = n ^ 2 + n + 1 := by
    rw [card_compl, Fintype.card_fin, Nat.sub_add_cancel]
    exact (card_le_univ P).trans_eq (Fintype.card_fin _)
  have hcompl : Pᶜ.card ≤ ∑ x, e x := by
    rw [card_eq_sum_ones]
    exact (sum_le_sum fun x hx => hepos x (mem_compl.1 hx)).trans
      (sum_le_sum_of_subset (subset_univ _))
  have hsq : n * (n + 1) = n ^ 2 + n := by ring
  have hPpos : 1 ≤ P.card := by omega
  have hdegP : ∀ x, x ∈ P → (thru 𝓛 x).card = n + 1 := fun x hx => (hdeg x).2.2 hx
  -- all other points have degree `n + 2`
  have hdegQ : ∀ x, x ∉ P → (thru 𝓛 x).card = n + 2 := by
    intro x hx
    by_contra hne
    have h1 := (hdeg x).1
    have h2 : (thru 𝓛 x).card ≠ n + 1 := fun c => hx ((hdeg x).2.1 c)
    have hex : 2 ≤ e x := by simp only [he]; omega
    have h3 : Pᶜ.card + (e x - 1) ≤ ∑ y, e y := by
      have h4 : ∑ y ∈ Pᶜ, (1 + if y = x then e x - 1 else 0) ≤ ∑ y ∈ Pᶜ, e y := by
        refine sum_le_sum fun y hy => ?_
        split
        · next c => rw [c]; omega
        · exact hepos y (mem_compl.1 hy)
      rw [sum_add_distrib, sum_ite_eq' Pᶜ x (fun _ => e x - 1), ite_eq_left (mem_compl.2 hx),
        ← card_eq_sum_ones] at h4
      exact h4.trans (sum_le_sum_of_subset (subset_univ _))
    have hEeq : ∑ y, e y = n * (n + 1) := by
      rw [hsq] at hE ⊢
      omega
    have hex2 : (thru 𝓛 x).card = n + 3 := by
      have h6 : e x = 2 := by
        rw [hsq] at hEeq
        omega
      simp only [he] at h6
      omega
    have hid := degree_identity h
    simp_rw [← hecast] at hid
    rw [hbr, ← Nat.cast_sum, hEeq] at hid
    have h0 : ∀ L ∈ 𝓛, (0 : ℝ) ≤ ((L.card : ℝ) - n) * ((L.card : ℝ) - (n + 1)) := by
      intro L _
      rcases le_or_gt L.card n with hc | hc
      · have : (L.card : ℝ) ≤ n := by exact_mod_cast hc
        exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      · have : (n : ℝ) + 1 ≤ L.card := by exact_mod_cast hc
        exact mul_nonneg (by linarith) (by linarith)
    have hzero := (sum_eq_zero_iff_of_nonneg h0).1 (hid.trans (by push_cast; ring))
    have h5 : ∑ L ∈ thru 𝓛 x, ((n : ℤ) + 1 - L.card) ≤ ∑ L ∈ thru 𝓛 x, 1 := by
      refine sum_le_sum fun L hL => ?_
      have h6 := hzero L (mem_thru.1 hL).1
      rcases mul_eq_zero.1 h6 with h7 | h7
      · have : (L.card : ℝ) = n := by linarith
        have : L.card = n := by exact_mod_cast this
        omega
      · have : (L.card : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        have : L.card = n + 1 := by exact_mod_cast this
        omega
    rw [sum_deficit h, hex2, sum_const, nsmul_eq_mul, mul_one] at h5
    push_cast at h5
    have : (5 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hdegall : ∀ x, (thru 𝓛 x).card = if x ∈ P then n + 1 else n + 2 := by
    intro x
    split
    · next hx => exact hdegP x hx
    · next hx => exact hdegQ x hx
  -- the unmarked line
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < P.card by omega)
  obtain ⟨x, hxP, N, hPN⟩ : ∃ x, x ∉ P ∧ ∃ N ∈ 𝓛, x ∈ N ∧ P ⊆ N := by
    rcases (show P.card = 1 ∨ P.card = 2 by omega) with hc | hc
    · have h1 : 1 < n ^ 2 + n + 1 := by have := Nat.le_self_pow two_ne_zero n; omega
      obtain ⟨x, -, hx⟩ := exists_mem_ne (s := univ) (by simpa using h1) p
      obtain ⟨a, ha⟩ := card_eq_one.1 hc
      have hPp : P = {p} := by rw [ha] at hp ⊢; rw [mem_singleton.1 hp]
      obtain ⟨N, hN, hxN, hpN⟩ := h.line (mem_univ x) (mem_univ p) hx
      exact ⟨x, by rw [hPp]; simpa using hx, N, hN, hxN, by rw [hPp]; simpa using hpN⟩
    · obtain ⟨a, b, hab, hPab⟩ := card_eq_two.1 hc
      obtain ⟨N, hN, haN, hbN⟩ := h.line (mem_univ a) (mem_univ b) hab
      have haP : a ∈ P := by rw [hPab]; simp
      have hNc : N.card = n + 1 := mem_regular.1 haP N hN haN
      obtain ⟨x, hxN, hxP⟩ := not_subset.1 (show ¬ N ⊆ P from fun hsub => by
        have := card_le_card hsub
        omega)
      refine ⟨x, hxP, N, hN, hxN, ?_⟩
      rw [hPab]
      intro t ht
      rcases mem_insert.1 ht with rfl | ht
      · exact haN
      · rw [mem_singleton.1 ht]; exact hbN
  obtain ⟨hN, hxN, hPN⟩ := hPN
  have htwo := two_full_lines h (hdegQ x hxP) fun L hL => hmax L (mem_thru.1 hL).1
  obtain ⟨A, hA, -, hAc, hAP⟩ := exists_unmarked htwo N fun M hM _ q hq hqM =>
    h.eq_of_mem (mem_thru.1 hM).1 hN (show x ≠ q by rintro rfl; exact hxP hq)
      (mem_thru.1 hM).2 hqM hxN (hPN hq)
  exact ⟨P, A, hPpos, hR, hdegall, hA, hAc, hAP, fun M hM _ => hmax M hM⟩

/-- Section 6 when some line has size `n + 2`. -/
lemma hub_or_marks_of_long (hn : 5 ≤ n) (h : IsTwoDesignOn univ 𝓛)
    (hb : 𝓛.card = n ^ 2 + 3 * n + 1) (hnear : ¬ IsNearPencil 𝓛) {L} (hL : L ∈ 𝓛)
    (hLc : L.card = n + 2) : HasHub 𝓛 ∨ HasMarks 𝓛 := by
  have hn3 : 3 ≤ n := by omega
  have h25 : 5 * n ≤ n ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right n hn
  have hlen : ∀ M ∈ 𝓛, M.card ≤ n + 2 := fun M hM =>
    (line_le hn3 h (by omega) hnear hb.le hM).1
  have hmeet : ∀ M ∈ 𝓛, M ≠ L → ∃ z ∈ L, z ∈ M :=
    ((line_le hn3 h (by omega) hnear hb.le hL).2 hLc).2
  -- points outside `L`
  have hout : ∀ x, x ∉ L → (thru 𝓛 x).card = n + 2 := by
    intro x hx
    obtain ⟨f, hf, -, hsub, hfc⟩ := h.join hL (mem_univ x) hx
    have : L.image f = thru 𝓛 x := by
      refine Subset.antisymm hsub fun M hM => ?_
      rw [mem_thru] at hM
      obtain ⟨z, hzL, hzM⟩ := hmeet M hM.1 (fun e => hx (e ▸ hM.2))
      exact mem_image.2 ⟨z, hzL, h.eq_of_mem (hf z hzL).1 hM.1
        (show x ≠ z by rintro rfl; exact hx hzL) (hf z hzL).2.1 (hf z hzL).2.2 hM.2 hzM⟩
    rw [← this, hfc, hLc]
  set m : Fin (n ^ 2 + n + 1) → ℕ := fun y => ((thru 𝓛 y).erase L).card with hm
  have hLthru : ∀ y ∈ L, L ∈ thru 𝓛 y := fun y hy => mem_thru.2 ⟨hL, hy⟩
  have hmdeg : ∀ y ∈ L, (thru 𝓛 y).card = m y + 1 := fun y hy =>
    (card_erase_add_one (hLthru y hy)).symm
  have hmem : ∀ y M, M ∈ (thru 𝓛 y).erase L ↔ M ≠ L ∧ M ∈ 𝓛 ∧ y ∈ M := by
    intro y M; rw [mem_erase, mem_thru]
  have hparts : ∀ y ∈ L, ∑ M ∈ (thru 𝓛 y).erase L, ((M.card : ℤ) - 1) = (n : ℤ) ^ 2 - 1 := by
    intro y hy
    have h1 := h.sum_thru (mem_univ y)
    rw [card_univ, Fintype.card_fin, Nat.add_sub_cancel] at h1
    have h2 : ∑ M ∈ thru 𝓛 y, ((M.card : ℤ) - 1) = (n : ℤ) ^ 2 + n := by
      have h3 : ∀ M ∈ thru 𝓛 y, (M.card : ℤ) - 1 = ((M.card - 1 : ℕ) : ℤ) := fun M hM => by
        have := h.two (mem_thru.1 hM).1
        omega
      rw [sum_congr rfl h3]
      exact_mod_cast h1
    rw [sum_erase_eq_sub (hLthru y hy), h2, hLc]
    push_cast; ring
  have hsum : ∑ y ∈ L, m y = n ^ 2 + 3 * n := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (y : Fin (n ^ 2 + n + 1)) (M : Finset (Fin (n ^ 2 + n + 1))) => y ∈ M)
      (s := L) (t := 𝓛.erase L)
    have h2 : ∀ y ∈ L, m y = (bipartiteAbove (fun y M => y ∈ M) (𝓛.erase L) y).card := by
      intro y _
      refine congrArg card ?_
      ext M
      simp only [hmem, bipartiteAbove, mem_filter, mem_erase]
      tauto
    have h3 : ∀ M ∈ 𝓛.erase L, (bipartiteBelow (fun y M => y ∈ M) L M).card = 1 := by
      intro M hM
      rw [mem_erase] at hM
      obtain ⟨z, hzL, hzM⟩ := hmeet M hM.2 hM.1
      refine le_antisymm (le_trans (card_le_card fun w hw => ?_) (h.inter_le_one hL hM.2 hM.1.symm))
        (card_pos.2 ⟨z, mem_filter.2 ⟨hzL, hzM⟩⟩)
      exact mem_inter.2 (mem_filter.1 hw)
    rw [sum_congr rfl h2, h1, sum_congr rfl h3, sum_const, smul_eq_mul, mul_one,
      card_erase_of_mem hL]
    omega
  have hpart : ∀ y ∈ L, ∀ y' ∈ L, y ≠ y' → ∀ M ∈ (thru 𝓛 y).erase L, M.card ≤ m y' + 1 := by
    intro y hy y' hy' hne M hM
    rw [hmem] at hM
    rw [← hmdeg y' hy']
    refine h.card_le_thru hM.2.1 (mem_univ y') fun hy'M => hM.1 ?_
    exact h.eq_of_mem hM.2.1 hL hne hM.2.2 hy'M hy hy'
  -- a bound `c` on all parts of `y` gives `n² - 1 ≤ m y * c`
  have hprod : ∀ y ∈ L, ∀ c : ℤ, (∀ M ∈ (thru 𝓛 y).erase L, (M.card : ℤ) - 1 ≤ c) →
      (n : ℤ) ^ 2 - 1 ≤ m y * c := by
    intro y hy c hc
    rw [← hparts y hy]
    exact (sum_le_sum hc).trans_eq (by rw [sum_const, nsmul_eq_mul])
  have htight : ∀ y ∈ L, ∀ c : ℤ, (∀ M ∈ (thru 𝓛 y).erase L, (M.card : ℤ) - 1 ≤ c) →
      (m y : ℤ) * c = (n : ℤ) ^ 2 - 1 → ∀ M ∈ (thru 𝓛 y).erase L, (M.card : ℤ) - 1 = c := by
    intro y hy c hc heq
    refine (sum_eq_sum_iff_of_le hc).1 ?_
    rw [hparts y hy, sum_const, nsmul_eq_mul]
    exact heq.symm
  have hmge : ∀ y ∈ L, n - 1 ≤ m y := by
    intro y hy
    have h1 := hprod y hy (n + 1) fun M hM => by
      have := hlen M (by rw [hmem] at hM; exact hM.2.1)
      omega
    have h2 : (n : ℤ) - 1 ≤ m y :=
      le_of_mul_le_mul_right (a := (n : ℤ) + 1) (by nlinarith) (by positivity)
    omega
  have hother : ∀ y ∈ L, ∃ y' ∈ L, y' ≠ y := fun y _ => exists_mem_ne (by omega) y
  by_cases hmin : ∃ y ∈ L, m y = n - 1
  · left
    obtain ⟨y0, hy0, hm0⟩ := hmin
    have hm0z : (m y0 : ℤ) = n - 1 := by omega
    have hbig := htight y0 hy0 (n + 1) (fun M hM => by
      have := hlen M (by rw [hmem] at hM; exact hM.2.1)
      omega) (by rw [hm0z]; ring)
    have hsmall : ∀ y ∈ L, y ≠ y0 → ∀ M ∈ (thru 𝓛 y).erase L, (M.card : ℤ) - 1 ≤ n - 1 := by
      intro y hy hne M hM
      have := hpart y hy y0 hy0 hne M hM
      omega
    have hge : ∀ y ∈ L.erase y0, n + 1 ≤ m y := by
      intro y hy
      rw [mem_erase] at hy
      have h1 := hprod y hy.2 _ (hsmall y hy.2 hy.1)
      have h2 : (n : ℤ) + 1 ≤ m y :=
        le_of_mul_le_mul_right (a := (n : ℤ) - 1) (by nlinarith) (by omega)
      omega
    have heq : ∀ y ∈ L.erase y0, m y = n + 1 := by
      have h1 := add_sum_erase L m hy0
      have h2 : ∑ y ∈ L.erase y0, (n + 1) = ∑ y ∈ L.erase y0, m y := by
        have h3 := sum_le_sum hge
        rw [sum_const, card_erase_of_mem hy0, hLc, smul_eq_mul] at h3 ⊢
        have h4 : (n + 2 - 1) * (n + 1) = n ^ 2 + 2 * n + 1 := by
          rw [show n + 2 - 1 = n + 1 by omega]; ring
        omega
      exact fun y hy => ((sum_eq_sum_iff_of_le hge).1 h2 y hy).symm
    have hy0deg : (thru 𝓛 y0).card = n := by rw [hmdeg y0 hy0, hm0]; omega
    refine ⟨y0, hy0deg, fun g hg => ?_, fun M hM hyM => ?_⟩
    · rcases eq_or_ne g L with e | e
      · rw [e, hLc]
      · have := hbig g (mem_erase.2 ⟨e, hg⟩)
        omega
    · have hML : M ≠ L := fun e => hyM (e ▸ hy0)
      obtain ⟨y, hyL, hyM'⟩ := hmeet M hM hML
      have hne : y ≠ y0 := fun e => hyM (e ▸ hyM')
      have hmy := heq y (mem_erase.2 ⟨hne, hyL⟩)
      have := htight y hyL (n - 1) (hsmall y hyL hne) (by rw [hmy]; push_cast; ring) M
        ((hmem y M).2 ⟨hML, hM, hyM'⟩)
      omega
  · right
    push Not at hmin
    have hmn : ∀ y ∈ L, n ≤ m y := fun y hy => by
      have := hmge y hy
      have := hmin y hy
      omega
    set H := L.filter fun y => m y = n with hH
    have hHL : H ⊆ L := filter_subset _ _
    have hHm : ∀ y ∈ H, m y = n := fun y hy => (mem_filter.1 hy).2
    have hsumH : ∀ T ⊆ L, (∀ y ∈ T, m y = n) → (L \ T).card * (n + 1) ≤ (∑ y ∈ L \ T, m y) →
        ∑ y ∈ L \ T, m y + T.card * n = n ^ 2 + 3 * n := by
      intro T hT hTm _
      rw [← hsum, ← sum_sdiff hT, sum_congr rfl (g := fun _ => n) hTm, sum_const, smul_eq_mul]
    have hHge : ∀ y ∈ L \ H, n + 1 ≤ m y := by
      intro y hy
      rw [mem_sdiff] at hy
      have h1 := hmn y hy.1
      have h2 : m y ≠ n := fun c => hy.2 (mem_filter.2 ⟨hy.1, c⟩)
      omega
    have hLH : (L \ H).card * (n + 1) ≤ ∑ y ∈ L \ H, m y := by
      have := sum_le_sum hHge
      rwa [sum_const, smul_eq_mul] at this
    have hH2 : 2 ≤ H.card := by
      by_contra hc
      have h1 := hsumH H hHL hHm hLH
      rw [card_sdiff_of_subset hHL, hLc] at hLH
      rcases (show H.card = 0 ∨ H.card = 1 by omega) with e | e
      · rw [e] at h1 hLH
        have : (n + 2 - 0) * (n + 1) = n ^ 2 + 3 * n + 2 := by
          rw [Nat.sub_zero]; ring
        omega
      · rw [e] at h1 hLH
        have : (n + 2 - 1) * (n + 1) = n ^ 2 + 2 * n + 1 := by
          rw [show n + 2 - 1 = n + 1 by omega]; ring
        omega
    have hshort : ∀ M ∈ 𝓛, M ≠ L → M.card ≤ n + 1 := by
      intro M hM hML
      obtain ⟨y, hyL, hyM⟩ := hmeet M hM hML
      obtain ⟨y', hy', hne⟩ := exists_mem_ne (show 1 < H.card by omega) y
      have := hpart y hyL y' (hHL hy') hne.symm M ((hmem y M).2 ⟨hML, hM, hyM⟩)
      rwa [hHm y' hy'] at this
    have hpartsH : ∀ y ∈ H, ∀ M ∈ (thru 𝓛 y).erase L, (M.card : ℤ) - 1 ≤ n := by
      intro y _ M hM
      rw [hmem] at hM
      have := hshort M hM.2.1 hM.1
      omega
    -- every centre has one line of size `n` and `n - 1` lines of size `n + 1`
    have hcentre : ∀ y ∈ H, (((thru 𝓛 y).erase L).filter fun M => M.card = n + 1).card = n - 1 ∧
        ∃ M ∈ (thru 𝓛 y).erase L, M.card = n := by
      intro y hy
      have h1 := hparts y (hHL hy)
      set F := (thru 𝓛 y).erase L with hF
      have hFc : F.card = n := hHm y hy
      have h2 : ∑ M ∈ F, ((n : ℤ) + 1 - M.card) = 1 := by
        have h3 : ∀ M ∈ F, (n : ℤ) + 1 - M.card = n - ((M.card : ℤ) - 1) := fun _ _ => by ring
        rw [sum_congr rfl h3, sum_sub_distrib, h1, sum_const, hFc, nsmul_eq_mul]
        ring
      have h0 : ∀ M ∈ F, (0 : ℤ) ≤ (n : ℤ) + 1 - M.card := fun M hM => by
        have := hpartsH y hy M hM
        omega
      obtain ⟨M0, hM0, hM0c⟩ : ∃ M ∈ F, M.card ≠ n + 1 := by
        by_contra hc
        push Not at hc
        rw [sum_eq_zero fun M hM => by rw [hc M hM]; push_cast; ring] at h2
        exact zero_ne_one h2
      have h3 := single_le_sum h0 hM0
      rw [h2] at h3
      have h4 := h0 M0 hM0
      have hM0n : M0.card = n := by omega
      have hrest : ∀ M ∈ F, M ≠ M0 → M.card = n + 1 := by
        intro M hM hne
        have h5 := sum_le_sum_of_subset_of_nonneg
          (show ({M0, M} : Finset _) ⊆ F from by
            intro t ht
            rcases mem_insert.1 ht with rfl | ht
            exacts [hM0, (mem_singleton.1 ht) ▸ hM])
          (fun t ht _ => h0 t ht)
        rw [sum_pair hne.symm, h2, hM0n] at h5
        have := h0 M hM
        omega
      refine ⟨?_, M0, hM0, hM0n⟩
      have : F.filter (fun M => M.card = n + 1) = F.erase M0 := by
        ext M
        rw [mem_filter, mem_erase (s := F)]
        constructor
        · rintro ⟨hM, hc⟩
          exact ⟨fun e => by rw [e] at hc; omega, hM⟩
        · rintro ⟨hne, hM⟩
          exact ⟨hM, hrest M hM hne⟩
      rw [this, card_erase_of_mem hM0, hFc]
    -- the rank bound
    set G := H.biUnion fun y => ((thru 𝓛 y).erase L).filter fun M => M.card = n + 1 with hGdef
    have hGmem : ∀ g ∈ G, ∃ y ∈ H, g ≠ L ∧ g ∈ 𝓛 ∧ y ∈ g ∧ g.card = n + 1 := by
      intro g hg
      obtain ⟨y, hy, hg⟩ := mem_biUnion.1 hg
      rw [mem_filter, hmem] at hg
      exact ⟨y, hy, hg.1.1, hg.1.2.1, hg.1.2.2, hg.2⟩
    have hG : G ⊆ 𝓛 := fun g hg => by
      obtain ⟨_, _, _, h, _⟩ := hGmem g hg; exact h
    have hsize : ∀ g ∈ G, g.card = n + 1 := fun g hg => by
      obtain ⟨_, _, _, _, _, h⟩ := hGmem g hg; exact h
    have honecentre : ∀ g ∈ 𝓛, g ≠ L → ∀ y ∈ H, ∀ y' ∈ H, y ∈ g → y' ∈ g → y = y' := by
      intro g hg hgL y hy y' hy' h1 h2
      by_contra hne
      exact hgL (h.eq_of_mem hg hL hne h1 h2 (hHL hy) (hHL hy'))
    have hGdisj : (H : Set (Fin (n ^ 2 + n + 1))).PairwiseDisjoint
        fun y => ((thru 𝓛 y).erase L).filter fun M => M.card = n + 1 := by
      intro y hy y' hy' hne
      refine disjoint_left.2 fun g h1 h2 => hne ?_
      rw [mem_filter, hmem] at h1 h2
      exact honecentre g h1.1.2.1 h1.1.1 y hy y' hy' h1.1.2.2 h2.1.2.2
    have hGc : G.card = H.card * (n - 1) := by
      rw [hGdef, card_biUnion hGdisj, sum_congr rfl fun y hy => (hcentre y hy).1, sum_const,
        smul_eq_mul]
    have hGmeet : ∀ g ∈ G, ∀ k ∈ G, ∃ x ∈ g, x ∈ k := by
      intro g hg k hk
      obtain ⟨y, hy, hgL, hg𝓛, hyg, hgc⟩ := hGmem g hg
      obtain ⟨y', hy', hkL, hk𝓛, hyk, -⟩ := hGmem k hk
      by_cases hy'g : y' ∈ g
      · exact ⟨y', hy'g, hyk⟩
      have hd : (thru 𝓛 y').card ≤ g.card := by
        rw [hmdeg y' (hHL hy'), hHm y' hy', hgc]
      obtain ⟨z, hzg, hzk⟩ := h.meets hg𝓛 (mem_univ y') hy'g hd hk𝓛 hyk
      exact ⟨z, hzg, hzk⟩
    have hdegH : ∀ x, x ∈ H → (thru 𝓛 x).card = n + 1 := fun x hx => by
      rw [hmdeg x (hHL hx), hHm x hx]
    have hdegH' : ∀ x, x ∉ H → n + 2 ≤ (thru 𝓛 x).card := by
      intro x hx
      by_cases hxL : x ∈ L
      · rw [hmdeg x hxL]
        have := hHge x (mem_sdiff.2 ⟨hxL, hx⟩)
        omega
      · rw [hout x hxL]
    have hrank : (univ : Finset (Fin (n ^ 2 + n + 1))).card ≤ (𝓛 \ G).card := by
      refine card_le_of_injective univ _ fun z _ hz => ?_
      have h1 := rest_form (by omega) h hG hsize hGmeet z
      rw [sum_eq_zero (s := 𝓛 \ G) fun M hM => by rw [hz M hM]; ring] at h1
      have h0 : ∀ y ∈ univ, 0 ≤ (((thru 𝓛 y).card : ℝ) - (n + 1)) * z y ^ 2 := by
        intro y _
        refine mul_nonneg (sub_nonneg.2 ?_) (sq_nonneg _)
        have : n + 1 ≤ (thru 𝓛 y).card := by
          by_cases hy : y ∈ H
          · rw [hdegH y hy]
          · exact (Nat.le_succ _).trans (hdegH' y hy)
        exact_mod_cast this
      have hzero := (sum_eq_zero_iff_of_nonneg h0).1 (le_antisymm h1 (sum_nonneg h0))
      have hzH : ∀ x, x ∉ H → z x = 0 := by
        intro x hx
        have h2 : ((n + 2 : ℕ) : ℝ) ≤ (thru 𝓛 x).card := by exact_mod_cast hdegH' x hx
        push_cast at h2
        rcases mul_eq_zero.1 (hzero x (mem_univ x)) with h3 | h3
        · linarith
        · exact pow_eq_zero_iff two_ne_zero |>.1 h3
      have hsupp : ∀ f : Fin (n ^ 2 + n + 1) → ℝ, (∀ x, x ∉ H → f x = 0) →
          ∑ x, f x = ∑ x ∈ H, f x := fun f hf =>
        (sum_subset (subset_univ H) fun x _ hx => hf x hx).symm
      have h2 := sum_sq_lines h z
      rw [← sum_sdiff hG, sum_eq_zero (s := 𝓛 \ G) fun M hM => by rw [hz M hM]; ring, zero_add]
        at h2
      have h3 : ∑ g ∈ G, (∑ x ∈ g, z x) ^ 2 = ((n : ℝ) - 1) * ∑ x ∈ H, z x ^ 2 := by
        rw [hGdef, sum_biUnion hGdisj, mul_sum]
        refine sum_congr rfl fun y hy => ?_
        rw [sum_congr rfl (g := fun _ => z y ^ 2), sum_const, (hcentre y hy).1, nsmul_eq_mul,
          Nat.cast_sub (by omega), Nat.cast_one]
        intro g hg
        rw [mem_filter, hmem] at hg
        rw [sum_eq_single_of_mem y hg.1.2.2]
        intro x hx hxy
        exact hzH x fun hxH => hxy (honecentre g hg.1.2.1 hg.1.1 x hxH y hy hx hg.1.2.2)
      have h4 : ∑ x, (((thru 𝓛 x).card : ℝ) - 1) * z x ^ 2 = n * ∑ x ∈ H, z x ^ 2 := by
        rw [hsupp _ fun x hx => by rw [hzH x hx]; ring, mul_sum]
        refine sum_congr rfl fun x hx => ?_
        rw [hdegH x hx]; push_cast; ring
      rw [h3, h4] at h2
      have h5 : ∑ x ∈ H, z x ^ 2 = 0 := by
        have h6 : 0 ≤ ∑ x ∈ H, z x ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg (∑ x, z x)]
      intro x
      by_cases hx : x ∈ H
      · exact pow_eq_zero_iff two_ne_zero |>.1
          ((sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).1 h5 x hx)
      · exact hzH x hx
    have hHc : H.card = 2 := by
      rw [card_univ, Fintype.card_fin, card_sdiff_of_subset hG, hGc, hb] at hrank
      by_contra hc
      have h1 : 3 * (n - 1) ≤ H.card * (n - 1) := Nat.mul_le_mul_right _ (by omega)
      have h2 := card_le_card hG
      rw [hGc, hb] at h2
      omega
    have hrest : ∀ y ∈ L \ H, m y = n + 1 := by
      have h1 := hsumH H hHL hHm hLH
      have h2 : ∑ y ∈ L \ H, (n + 1) = ∑ y ∈ L \ H, m y := by
        rw [sum_const, smul_eq_mul]
        rw [card_sdiff_of_subset hHL, hLc, hHc] at hLH ⊢
        rw [hHc] at h1
        have h3 : (n + 2 - 2) * (n + 1) = n ^ 2 + n := by
          rw [show n + 2 - 2 = n by omega]; ring
        omega
      exact fun y hy => ((sum_eq_sum_iff_of_le hHge).1 h2 y hy).symm
    have hdegall : ∀ x, (thru 𝓛 x).card = if x ∈ H then n + 1 else n + 2 := by
      intro x
      split
      · next hx => exact hdegH x hx
      · next hx =>
        by_cases hxL : x ∈ L
        · rw [hmdeg x hxL, hrest x (mem_sdiff.2 ⟨hxL, hx⟩)]
        · exact hout x hxL
    -- the unmarked line, through a point of a short part
    obtain ⟨y1, y2, h12, hHy⟩ := card_eq_two.1 hHc
    have hy1 : y1 ∈ H := by rw [hHy]; simp
    have hy2 : y2 ∈ H := by rw [hHy]; simp
    obtain ⟨M0, hM0, hM0c⟩ := (hcentre y1 hy1).2
    rw [hmem] at hM0
    obtain ⟨x, hxM0, hxy1⟩ := exists_mem_ne (show 1 < M0.card by omega) y1
    have hxL : x ∉ L := fun hxL => hM0.1 (h.eq_of_mem hM0.2.1 hL hxy1 hxM0 hM0.2.2 hxL (hHL hy1))
    have htwo := two_full_lines h (hout x hxL) fun M hM => by
      rw [mem_thru] at hM
      exact hshort M hM.1 fun e => hxL (e ▸ hM.2)
    obtain ⟨N, hN, hxN, hy2N⟩ := h.line (mem_univ x) (mem_univ y2)
      (show x ≠ y2 from fun e => hxL (e ▸ hHL hy2))
    obtain ⟨A, hA, hxA, hAc, hAH⟩ := exists_unmarked (P := H) htwo N (fun M hM hMc p hp hpM => by
      rw [mem_thru] at hM
      rw [hHy, mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · have : M = M0 := h.eq_of_mem hM.1 hM0.2.1 hxy1 hM.2 hpM hxM0 hM0.2.2
        rw [this] at hMc
        omega
      · exact h.eq_of_mem hM.1 hN (show x ≠ p from fun e => hxL (e ▸ hHL hy2)) hM.2 hpM hxN hy2N)
    have hAL : A ≠ L := fun e => hxL (e ▸ hxA)
    refine ⟨H, A, by omega, by omega, hdegall, hA, hAc, hAH, fun M hM hMA => hshort M hM ?_⟩
    intro e
    obtain ⟨z, hzL, hzA⟩ := hmeet A hA hAL
    exact disjoint_left.1 hMA (e ▸ hzL) hzA

end patterns

/-! ## Completing the rows to a plane -/

/-- Two coordinates on `ρ` are orthogonal if together they determine the point. -/
def Orth {ι ρ κ : Type*} (F : ι → ρ → κ) : Prop :=
  ∀ g g', g ≠ g' → ∀ r r', F g r = F g r' → F g' r = F g' r' → r = r'

/-- A triangle-free `d`-regular graph on `2 d` vertices is complete bipartite. -/
lemma complete_bipartite {ρ : Type*} [DecidableEq ρ] (V : Finset ρ) (R : ρ → ρ → Prop)
    [DecidableRel R] (d : ℕ) (hd : 0 < d) (hsym : ∀ a b, R a b → R b a)
    (hdeg : ∀ a ∈ V, (V.filter (R a)).card = d) (hV : V.card = 2 * d)
    (htri : ∀ a ∈ V, ∀ b ∈ V, ∀ c ∈ V, R a b → R b c → R a c → False) :
    ∃ S ⊆ V, S.card = d ∧ ∀ a ∈ V, ∀ b ∈ V, (R a b ↔ (a ∈ S ↔ b ∉ S)) := by
  obtain ⟨a, ha⟩ := card_pos.1 (show 0 < V.card by omega)
  set S := V.filter (R a) with hS
  have hSc : S.card = d := hdeg a ha
  have hSV : S ⊆ V := filter_subset _ _
  obtain ⟨b, hb⟩ := card_pos.1 (show 0 < S.card by omega)
  have hbV := hSV hb
  have hab : R a b := (mem_filter.1 hb).2
  set T := V.filter (R b) with hT
  have hTc : T.card = d := hdeg b hbV
  have hTV : T ⊆ V := filter_subset _ _
  have hST : Disjoint S T := disjoint_left.2 fun c hc hc' =>
    htri a ha b hbV c (hSV hc) hab (mem_filter.1 hc').2 (mem_filter.1 hc).2
  have hU : S ∪ T = V := eq_of_subset_of_card_le (union_subset hSV hTV)
    (by rw [card_union_of_disjoint hST]; omega)
  have hSS : ∀ x ∈ S, ∀ y ∈ S, ¬ R x y := fun x hx y hy hxy =>
    htri a ha x (hSV hx) y (hSV hy) (mem_filter.1 hx).2 hxy (mem_filter.1 hy).2
  have hTT : ∀ x ∈ T, ∀ y ∈ T, ¬ R x y := fun x hx y hy hxy =>
    htri b hbV x (hTV hx) y (hTV hy) (mem_filter.1 hx).2 hxy (mem_filter.1 hy).2
  have hcross : ∀ x ∈ S, ∀ y ∈ T, R x y := by
    intro x hx y hy
    have : V.filter (R x) = T := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hdeg x (hSV hx), hTc])
      rw [mem_filter] at hz
      rcases mem_union.1 (hU.symm ▸ hz.1) with h | h
      · exact absurd hz.2 (hSS x hx z h)
      · exact h
    exact (mem_filter.1 (this.symm ▸ hy)).2
  refine ⟨S, hSV, hSc, fun x hx y hy => ?_⟩
  have hmemT : ∀ z ∈ V, z ∉ S → z ∈ T := fun z hz hzS =>
    (mem_union.1 (hU.symm ▸ hz)).resolve_left hzS
  by_cases h1 : x ∈ S <;> by_cases h2 : y ∈ S <;> simp only [h1, h2, not_true, not_false_eq_true,
    iff_true, iff_false]
  · exact hSS x h1 y h2
  · exact hcross x h1 y (hmemT y hy h2)
  · exact hsym _ _ (hcross y h2 x (hmemT x hx h1))
  · exact hTT x (hmemT x hx h1) y (hmemT y hy h2)

/-- Section 8: `n` mutually orthogonal coordinates with `n + 1` values on `(n + 1)²` points extend
to `n + 2`, and every set of `n + 1` points pairwise differing in all coordinates is a fibre of a
new one. -/
theorem completion {γ ρ : Type*} [Fintype γ] [DecidableEq γ] [Fintype ρ] [DecidableEq ρ] {n : ℕ}
    (hn : 5 ≤ n) (hγ : Fintype.card γ = n) (hρ : Fintype.card ρ = (n + 1) ^ 2)
    (f : γ → ρ → Fin (n + 1)) (hf : Orth f) :
    ∃ h : Fin 2 → ρ → Fin (n + 1), Orth (Sum.elim f h) ∧
      ∀ K : Finset ρ, K.card = n + 1 → (∀ r ∈ K, ∀ r' ∈ K, r ≠ r' → ∀ g, f g r ≠ f g r') →
        ∃ i s, K = univ.filter fun r => h i r = s := by
  set Adj : ρ → ρ → Prop := fun r r' => r ≠ r' ∧ ∀ g, f g r ≠ f g r' with hAdj
  have adjsym : ∀ r r', Adj r r' → Adj r' r := fun r r' h => ⟨h.1.symm, fun g => (h.2 g).symm⟩
  have hρ' : (univ : Finset ρ).card = (n + 1) ^ 2 := by rw [card_univ, hρ]
  have pair : ∀ g g', g ≠ g' → ∀ a b, ∃ t, f g t = a ∧ f g' t = b := by
    intro g g' hg a b
    have hinj : Function.Injective fun r => (f g r, f g' r) := fun r r' e =>
      hf g g' hg r r' (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hbij := (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [hρ, Fintype.card_prod, Fintype.card_fin, sq]⟩
    obtain ⟨t, ht⟩ := hbij.surjective (a, b)
    exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  set fib : γ → ρ → Finset ρ := fun g r => univ.filter fun t => f g t = f g r with hfib
  have hfibm : ∀ g r t, t ∈ fib g r ↔ f g t = f g r := fun g r t => by simp [hfib]
  have hfibc : ∀ g r, (fib g r).card = n + 1 := by
    intro g r
    obtain ⟨g', hg'⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card γ) g
    have himg : (fib g r).image (f g') = univ := by
      refine eq_univ_of_forall fun b => ?_
      obtain ⟨t, h1, h2⟩ := pair g g' hg'.symm (f g r) b
      exact mem_image.2 ⟨t, (hfibm _ _ _).2 h1, h2⟩
    have hinj : Set.InjOn (f g') (fib g r) := fun a ha b hb e =>
      hf g g' hg'.symm a b (((hfibm _ _ _).1 ha).trans ((hfibm _ _ _).1 hb).symm) e
    rw [← card_image_of_injOn hinj, himg, card_univ, Fintype.card_fin]
  set Ag : ρ → Finset ρ := fun r => univ.filter fun t => ∃ g, f g t = f g r with hAg
  have hAgm : ∀ r t, t ∈ Ag r ↔ ∃ g, f g t = f g r := fun r t => by simp [hAg]
  obtain ⟨g1⟩ : Nonempty γ := Fintype.card_pos_iff.1 (by omega)
  have hself : ∀ r, r ∈ Ag r := fun r => (hAgm r r).2 ⟨g1, rfl⟩
  have hAgc : ∀ r, (Ag r).card = n * n + 1 := by
    intro r
    have : Ag r = insert r (univ.biUnion fun g => (fib g r).erase r) := by
      ext t
      simp only [hAgm, mem_insert, mem_biUnion, mem_univ, true_and, mem_erase, hfibm]
      constructor
      · rintro ⟨g, hg⟩
        by_cases e : t = r
        exacts [Or.inl e, Or.inr ⟨g, e, hg⟩]
      · rintro (rfl | ⟨g, _, hg⟩)
        exacts [⟨g1, rfl⟩, ⟨g, hg⟩]
    rw [this, card_insert_of_notMem (by simp), card_biUnion, sum_congr rfl (g := fun _ => n),
      sum_const, card_univ, hγ, smul_eq_mul]
    · intro g _
      rw [card_erase_of_mem ((hfibm _ _ _).2 rfl), hfibc]; rfl
    · intro g _ g' _ hg
      refine disjoint_left.2 fun t h1 h2 => ?_
      rw [mem_erase, hfibm] at h1 h2
      exact h1.1 (hf g g' hg t r h1.2 h2.2)
  set N : ρ → Finset ρ := fun r => univ.filter fun t => Adj r t with hN
  have hNm : ∀ r t, t ∈ N r ↔ Adj r t := fun r t => by simp [hN]
  have hNc : ∀ r r', N r ∩ N r' = univ \ (Ag r ∪ Ag r') := by
    intro r r'
    ext t
    simp only [mem_inter, hNm, mem_sdiff, mem_univ, true_and, mem_union, hAgm, hAdj, not_or,
      not_exists]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun g => (h1.2 g).symm, fun g => (h2.2 g).symm⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨fun e => h1 g1 (by rw [e]), fun g => Ne.symm (h1 g)⟩,
        ⟨fun e => h2 g1 (by rw [e]), fun g => Ne.symm (h2 g)⟩⟩
  have hNcard : ∀ r, (N r).card = 2 * n := by
    intro r
    have h1 := hNc r r
    rw [inter_self, union_self] at h1
    rw [h1, card_sdiff_of_subset (subset_univ _), hρ', hAgc]
    have : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    omega
  have hcommon : ∀ r r', (N r ∩ N r').card + 2 * (n * n + 1)
      = (n + 1) ^ 2 + (Ag r ∩ Ag r').card := by
    intro r r'
    have h1 := card_union_add_card_inter (Ag r) (Ag r')
    have h2 := card_sdiff_add_card_eq_card (subset_univ (Ag r ∪ Ag r'))
    rw [hAgc, hAgc] at h1
    rw [hNc, ← hρ']
    omega
  -- the point agreeing with `r` in coordinate `g` and with `r'` in coordinate `g'`
  have hmix : ∀ r r' : ρ, ∀ T : Finset γ, (∀ g ∈ T, f g r ≠ f g r') →
      ∃ W : Finset ρ, W.card = T.card * T.card - T.card ∧
        ∀ t, t ∈ W ↔ ∃ g ∈ T, ∃ g' ∈ T, g ≠ g' ∧ f g t = f g r ∧ f g' t = f g' r' := by
    intro r r' T hT
    have hex : ∀ p : γ × γ, ∃ t, p.1 ≠ p.2 → f p.1 t = f p.1 r ∧ f p.2 t = f p.2 r' := by
      intro p
      by_cases hp : p.1 = p.2
      · exact ⟨r, fun h => absurd hp h⟩
      · obtain ⟨t, ht⟩ := pair p.1 p.2 hp (f p.1 r) (f p.2 r')
        exact ⟨t, fun _ => ht⟩
    choose t ht using hex
    refine ⟨T.offDiag.image t, ?_, fun u => ?_⟩
    · rw [card_image_of_injOn, offDiag_card]
      intro p hp q hq e
      rw [mem_coe, mem_offDiag] at hp hq
      have a := ht p hp.2.2
      have b := ht q hq.2.2
      rw [← e] at b
      have h1 : p.1 = q.1 := by
        by_contra hc
        have : t p = r := hf p.1 q.1 hc _ _ a.1 b.1
        exact hT p.2 hp.2.1 (by rw [← a.2, this])
      have h2 : p.2 = q.2 := by
        by_contra hc
        have : t p = r' := hf p.2 q.2 hc _ _ a.2 b.2
        exact hT p.1 hp.1 (by rw [← a.1, this])
      exact Prod.ext h1 h2
    · rw [mem_image]
      constructor
      · rintro ⟨p, hp, rfl⟩
        rw [mem_offDiag] at hp
        exact ⟨p.1, hp.1, p.2, hp.2.1, hp.2.2, ht p hp.2.2⟩
      · rintro ⟨g, hg, g', hg', hne, h1, h2⟩
        exact ⟨(g, g'), mem_offDiag.2 ⟨hg, hg', hne⟩,
          hf g g' hne _ _ ((ht (g, g') hne).1.trans h1.symm) ((ht (g, g') hne).2.trans h2.symm)⟩
  have hadjc : ∀ r r', Adj r r' → (N r ∩ N r').card = n - 1 := by
    intro r r' hr
    obtain ⟨W, hWc, hW⟩ := hmix r r' univ fun g _ => hr.2 g
    have : Ag r ∩ Ag r' = W := by
      ext t
      rw [mem_inter, hAgm, hAgm, hW]
      constructor
      · rintro ⟨⟨g, h1⟩, g', h2⟩
        exact ⟨g, mem_univ _, g', mem_univ _,
          fun e => hr.2 g (h1.symm.trans (e ▸ h2)), h1, h2⟩
      · rintro ⟨g, _, g', _, _, h1, h2⟩
        exact ⟨⟨g, h1⟩, g', h2⟩
    have h1 := hcommon r r'
    rw [this, hWc, card_univ, hγ] at h1
    have e : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  have hnonadj : ∀ r r', r ≠ r' → ¬ Adj r r' → (N r ∩ N r').card = 2 := by
    intro r r' hne hna
    obtain ⟨g0, hg0⟩ : ∃ g, f g r = f g r' := by
      by_contra hc
      push Not at hc
      exact hna ⟨hne, hc⟩
    have honly : ∀ g, g ≠ g0 → f g r ≠ f g r' := fun g hg e =>
      hne (hf g g0 hg r r' e hg0)
    obtain ⟨W, hWc, hW⟩ := hmix r r' (univ.erase g0) fun g hg => honly g (mem_erase.1 hg).1
    have : Ag r ∩ Ag r' = fib g0 r ∪ W := by
      ext t
      rw [mem_inter, hAgm, hAgm, mem_union, hfibm, hW]
      constructor
      · rintro ⟨⟨g, h1⟩, g', h2⟩
        by_cases h0 : f g0 t = f g0 r
        · exact Or.inl h0
        have hg : g ≠ g0 := fun e => h0 (e ▸ h1)
        have hg' : g' ≠ g0 := fun e => h0 ((e ▸ h2 : f g0 t = f g0 r').trans hg0.symm)
        exact Or.inr ⟨g, mem_erase.2 ⟨hg, mem_univ _⟩, g', mem_erase.2 ⟨hg', mem_univ _⟩,
          fun e => honly g hg (h1.symm.trans (e ▸ h2)), h1, h2⟩
      · rintro (h0 | ⟨g, _, g', _, _, h1, h2⟩)
        · exact ⟨⟨g0, h0⟩, g0, h0.trans hg0⟩
        · exact ⟨⟨g, h1⟩, g', h2⟩
    have hdisj : Disjoint (fib g0 r) W := by
      refine disjoint_left.2 fun t h0 ht => ?_
      rw [hfibm] at h0
      obtain ⟨g, hg, g', hg', _, h1, h2⟩ := (hW t).1 ht
      have : t = r := hf g g0 (mem_erase.1 hg).1 _ _ h1 h0
      exact honly g' (mem_erase.1 hg').1 (this ▸ h2)
    have h1 := hcommon r r'
    rw [this, card_union_of_disjoint hdisj, hfibc, hWc, card_erase_of_mem (mem_univ _), card_univ,
      hγ] at h1
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    rw [show m + 2 - 1 = m + 1 by omega] at h1
    have e1 : (m + 1) * (m + 1) - (m + 1) = m * m + m := by
      rw [show (m + 1) * (m + 1) = m * m + m + (m + 1) by ring, Nat.add_sub_cancel]
    have e2 : (m + 2 + 1) ^ 2 = m * m + 6 * m + 9 := by ring
    have e3 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by ring
    omega
  -- the neighbourhood of a point splits into two cliques
  have hsplit : ∀ v, ∃ S ⊆ N v, S.card = n ∧
      ∀ a ∈ N v, ∀ b ∈ N v, a ≠ b → (Adj a b ↔ (a ∈ S ↔ b ∈ S)) := by
    intro v
    have hdegc : ∀ a ∈ N v, ((N v).filter fun b => a ≠ b ∧ ¬ Adj a b).card = n := by
      intro a ha
      have h1 : (N v).filter (fun b => a ≠ b ∧ ¬ Adj a b) = (N v).erase a \ (N v ∩ N a) := by
        ext b
        simp only [mem_filter, mem_sdiff, mem_erase, mem_inter, hNm a]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨⟨h2.symm, h1⟩, fun h => h3 h.2⟩
        · rintro ⟨⟨h2, h1⟩, h3⟩
          exact ⟨h1, h2.symm, fun h => h3 ⟨h1, h⟩⟩
      have h2 : N v ∩ N a ⊆ (N v).erase a := by
        intro b hb
        rw [mem_inter, hNm a] at hb
        exact mem_erase.2 ⟨hb.2.1.symm, hb.1⟩
      rw [h1, card_sdiff_of_subset h2, card_erase_of_mem ha, hNcard,
        hadjc v a ((hNm _ _).1 ha)]
      omega
    obtain ⟨S, hS, hSc, hiff⟩ := complete_bipartite (N v) (fun a b => a ≠ b ∧ ¬ Adj a b) n
      (by omega) (fun a b h => ⟨h.1.symm, fun h' => h.2 (adjsym _ _ h')⟩) hdegc (hNcard v) (by
        intro a ha b hb c hc hab hbc hac
        set B : ρ → Finset ρ := fun x => insert x (N v ∩ N x) with hB
        have hBc : ∀ x ∈ N v, (B x).card = n := by
          intro x hx
          simp only [hB]
          rw [card_insert_of_notMem, hadjc v x ((hNm _ _).1 hx)]
          · omega
          · rw [mem_inter, hNm x]; exact fun h => h.2.1 rfl
        have hBsub : ∀ x ∈ N v, B x ⊆ N v := fun x hx =>
          insert_subset hx inter_subset_left
        have hBi : ∀ x ∈ N v, ∀ y ∈ N v, x ≠ y → ¬ Adj x y → (B x ∩ B y).card ≤ 1 := by
          intro x hx y hy hxy hna
          have h1 : B x ∩ B y ⊆ (N x ∩ N y).erase v := by
            intro t ht
            simp only [hB, mem_inter, mem_insert] at ht
            have htv : t ∈ N v := by
              rcases ht.1 with e | e
              exacts [e ▸ hx, e.1]
            refine mem_erase.2 ⟨fun e => ((hNm _ _).1 htv).1 e.symm, mem_inter.2 ?_⟩
            rcases ht with ⟨e1 | e1, e2 | e2⟩
            · exact absurd (e1.symm.trans e2) hxy
            · exact absurd (adjsym _ _ ((hNm _ _).1 (e1 ▸ e2.2))) hna
            · exact absurd ((hNm _ _).1 (e2 ▸ e1.2)) hna
            · exact ⟨e1.2, e2.2⟩
          have hv : v ∈ N x ∩ N y := mem_inter.2
            ⟨(hNm _ _).2 (adjsym _ _ ((hNm _ _).1 hx)),
              (hNm _ _).2 (adjsym _ _ ((hNm _ _).1 hy))⟩
          have h2 := card_le_card h1
          rw [card_erase_of_mem hv, hnonadj x y hxy hna] at h2
          exact h2
        have h1 := card_le_card
          (union_subset (union_subset (hBsub a ha) (hBsub b hb)) (hBsub c hc))
        have h2 := card_union_add_card_inter (B a) (B b)
        have h3 := card_union_add_card_inter (B a ∪ B b) (B c)
        have h4 : ((B a ∪ B b) ∩ B c).card ≤ 2 := by
          rw [union_inter_distrib_right]
          exact (card_union_le _ _).trans
            (add_le_add (hBi a ha c hc hac.1 hac.2) (hBi b hb c hc hbc.1 hbc.2))
        have h5 := hBi a ha b hb hab.1 hab.2
        rw [hBc a ha, hBc b hb] at h2
        rw [hBc c hc] at h3
        rw [hNcard] at h1
        omega)
    refine ⟨S, hS, hSc, fun a ha b hb hab => ?_⟩
    have h1 := hiff a ha b hb
    simp only [ne_eq, hab, not_false_eq_true, true_and] at h1
    by_cases h2 : a ∈ S <;> by_cases h3 : b ∈ S <;>
      simp only [h2, h3, not_true, not_false_eq_true, iff_true, iff_false, not_not] at h1 ⊢ <;>
      exact h1
  -- cliques of size `n + 1`
  set IsClq : Finset ρ → Prop := fun C => C.card = n + 1 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Adj a b
    with hIsClq
  have huniq : ∀ u v, Adj u v → ∀ C C', IsClq C → IsClq C' → u ∈ C → v ∈ C → u ∈ C' → v ∈ C' →
      C = C' := by
    intro u v huv C C' hC hC' hu hv hu' hv'
    have key : ∀ C, IsClq C → u ∈ C → v ∈ C → C = insert u (insert v (N u ∩ N v)) := by
      intro C hC hu hv
      have hvn : v ∉ N u ∩ N v := by
        rw [mem_inter, hNm v]; exact fun h => h.2.1 rfl
      have hun : u ∉ insert v (N u ∩ N v) := by
        rw [mem_insert, mem_inter, hNm u]
        rintro (e | h)
        exacts [huv.1 e, h.1.1 rfl]
      refine eq_of_subset_of_card_le (fun t ht => ?_) ?_
      · rw [mem_insert, mem_insert, mem_inter, hNm, hNm]
        by_cases e1 : t = u
        · exact Or.inl e1
        by_cases e2 : t = v
        · exact Or.inr (Or.inl e2)
        exact Or.inr (Or.inr ⟨hC.2 u hu t ht (Ne.symm e1), hC.2 v hv t ht (Ne.symm e2)⟩)
      · rw [card_insert_of_notMem hun, card_insert_of_notMem hvn, hadjc u v huv, hC.1]
        omega
    rw [key C hC hu hv, key C' hC' hu' hv']
  set 𝒞 : Finset (Finset ρ) := univ.filter IsClq with h𝒞
  have h𝒞m : ∀ C, C ∈ 𝒞 ↔ IsClq C := fun C => by simp [h𝒞]
  have htwo : ∀ v, (𝒞.filter fun C => v ∈ C).card = 2 := by
    intro v
    obtain ⟨S, hS, hSc, hiff⟩ := hsplit v
    have hclq : ∀ T ⊆ N v, T.card = n → (∀ a ∈ T, ∀ b ∈ T, a ≠ b → Adj a b) →
        IsClq (insert v T) := by
      intro T hT hTc hTa
      have hvT : v ∉ T := fun h => ((hNm _ _).1 (hT h)).1 rfl
      refine ⟨by rw [card_insert_of_notMem hvT, hTc], fun a ha b hb hab => ?_⟩
      rw [mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact (hNm _ _).1 (hT hb)
      · exact adjsym _ _ ((hNm _ _).1 (hT ha))
      · exact hTa a ha b hb hab
    have h1 : IsClq (insert v S) := hclq S hS hSc fun a ha b hb hab =>
      (hiff a (hS ha) b (hS hb) hab).2 (iff_of_true ha hb)
    have h2 : IsClq (insert v (N v \ S)) := by
      refine hclq _ sdiff_subset (by rw [card_sdiff_of_subset hS, hNcard, hSc]; omega)
        fun a ha b hb hab => ?_
      rw [mem_sdiff] at ha hb
      exact (hiff a ha.1 b hb.1 hab).2 (iff_of_false ha.2 hb.2)
    have : (𝒞.filter fun C => v ∈ C) = {insert v S, insert v (N v \ S)} := by
      ext C
      rw [mem_filter, h𝒞m, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hC, hvC⟩
        obtain ⟨u, hu, huv⟩ := exists_mem_ne (show 1 < C.card by have := hC.1; omega) v
        have hadj := hC.2 v hvC u hu huv.symm
        have huN : u ∈ N v := (hNm _ _).2 hadj
        by_cases huS : u ∈ S
        · exact Or.inl (huniq v u hadj C _ hC h1 hvC hu (mem_insert_self _ _)
            (mem_insert_of_mem huS))
        · exact Or.inr (huniq v u hadj C _ hC h2 hvC hu (mem_insert_self _ _)
            (mem_insert_of_mem (mem_sdiff.2 ⟨huN, huS⟩)))
      · rintro (rfl | rfl)
        exacts [⟨h1, mem_insert_self _ _⟩, ⟨h2, mem_insert_self _ _⟩]
    rw [this, card_pair]
    intro e
    obtain ⟨u, hu⟩ := card_pos.1 (show 0 < S.card by omega)
    have : u ∈ insert v (N v \ S) := e ▸ mem_insert_of_mem hu
    rcases mem_insert.1 this with h | h
    · exact ((hNm _ _).1 (hS hu)).1 h.symm
    · exact (mem_sdiff.1 h).2 hu
  have h𝒞c : 𝒞.card = 2 * (n + 1) := by
    have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      (fun (C : Finset ρ) (v : ρ) => v ∈ C) (s := 𝒞) (t := univ)
    have h2 : ∀ C ∈ 𝒞, (bipartiteAbove (fun C v => v ∈ C) univ C).card = n + 1 := by
      intro C hC
      rw [bipartiteAbove, filter_univ_mem]
      exact ((h𝒞m C).1 hC).1
    have h3 : ∀ v ∈ (univ : Finset ρ), (bipartiteBelow (fun C v => v ∈ C) 𝒞 v).card = 2 :=
      fun v _ => htwo v
    rw [sum_congr rfl h2, sum_congr rfl h3, sum_const, sum_const, hρ', smul_eq_mul,
      smul_eq_mul] at h1
    refine Nat.eq_of_mul_eq_mul_right (Nat.succ_pos n) ?_
    rw [Nat.succ_eq_add_one, h1]; ring
  have hmeet1 : ∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' → ∀ a b, a ∈ C → a ∈ C' → b ∈ C → b ∈ C' →
      a = b := by
    intro C hC C' hC' hne a b h1 h2 h3 h4
    by_contra hab
    rw [h𝒞m] at hC hC'
    exact hne (huniq a b (hC.2 a h1 b h3 hab) C C' hC hC' h1 h3 h2 h4)
  set R : Finset ρ → Finset ρ → Prop := fun C C' => C ≠ C' ∧ ¬ Disjoint C C' with hR
  have hRdeg : ∀ C ∈ 𝒞, (𝒞.filter (R C)).card = n + 1 := by
    intro C hC
    have h1 : 𝒞.filter (R C) = C.biUnion fun v => (𝒞.filter fun C' => v ∈ C').erase C := by
      ext C'
      simp only [mem_filter, mem_biUnion, mem_erase, hR, not_disjoint_iff]
      constructor
      · rintro ⟨h1, h2, v, hv, hv'⟩
        exact ⟨v, hv, h2.symm, h1, hv'⟩
      · rintro ⟨v, hv, h2, h1, hv'⟩
        exact ⟨h1, h2.symm, v, hv, hv'⟩
    rw [h1, card_biUnion, sum_congr rfl (g := fun _ => 1), sum_const, smul_eq_mul, mul_one]
    · exact ((h𝒞m C).1 hC).1
    · intro v hv
      rw [card_erase_of_mem (mem_filter.2 ⟨hC, hv⟩), htwo]
    · intro a ha b hb hab
      refine disjoint_left.2 fun C' h2 h3 => hab ?_
      rw [mem_erase, mem_filter] at h2 h3
      exact hmeet1 C hC C' h2.2.1 h2.1.symm a b ha h2.2.2 hb h3.2.2
  obtain ⟨𝒮, h𝒮, h𝒮c, hiff⟩ := complete_bipartite 𝒞 R (n + 1) (Nat.succ_pos n)
    (fun a b h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩) hRdeg h𝒞c (by
      intro a ha b hb c hc hab hbc hac
      obtain ⟨x, hxa, hxb⟩ := not_disjoint_iff.1 hab.2
      obtain ⟨y, hyb, hyc⟩ := not_disjoint_iff.1 hbc.2
      obtain ⟨z, hza, hzc⟩ := not_disjoint_iff.1 hac.2
      have hno : ∀ v, v ∈ a → v ∈ b → v ∈ c → False := by
        intro v h1 h2 h3
        have h4 := card_le_card (show ({a, b, c} : Finset (Finset ρ)) ⊆ 𝒞.filter fun C => v ∈ C by
          intro t ht
          simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl
          exacts [mem_filter.2 ⟨ha, h1⟩, mem_filter.2 ⟨hb, h2⟩, mem_filter.2 ⟨hc, h3⟩])
        rw [htwo, card_eq_three.2 ⟨a, b, c, hab.1, hac.1, hbc.1, rfl⟩] at h4
        omega
      have hxy : x ≠ y := fun e => hno x hxa hxb (e ▸ hyc)
      have hxz : x ≠ z := fun e => hno x hxa hxb (e ▸ hzc)
      have hyz : y ≠ z := fun e => hno y (e ▸ hza) hyb hyc
      have haC := (h𝒞m a).1 ha
      have hbC := (h𝒞m b).1 hb
      have hcC := (h𝒞m c).1 hc
      have e1 : Adj x y := hbC.2 x hxb y hyb hxy
      have e2 : Adj x z := haC.2 x hxa z hza hxz
      have e3 : Adj y z := hcC.2 y hyc z hzc hyz
      -- the clique on the edge `x y` contains `z`
      obtain ⟨S, hS, hSc, hiffx⟩ := hsplit x
      have hyN : y ∈ N x := (hNm _ _).2 e1
      have hzN : z ∈ N x := (hNm _ _).2 e2
      set T := (N x).filter fun t => (t ∈ S ↔ y ∈ S) with hT
      have hTa : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → Adj t u := by
        intro t ht u hu htu
        rw [mem_filter] at ht hu
        exact (hiffx t ht.1 u hu.1 htu).2 (ht.2.trans hu.2.symm)
      have hTc : T.card = n := by
        by_cases hyS : y ∈ S
        · have : T = S := by
            ext t
            simp only [hT, mem_filter, hyS, iff_true]
            exact ⟨fun h => h.2, fun h => ⟨hS h, h⟩⟩
          rw [this, hSc]
        · have : T = N x \ S := by
            ext t
            simp only [hT, mem_filter, mem_sdiff, hyS, iff_false]
          rw [this, card_sdiff_of_subset hS, hNcard, hSc]; omega
      have hyT : y ∈ T := mem_filter.2 ⟨hyN, Iff.rfl⟩
      have hzT : z ∈ T := mem_filter.2 ⟨hzN, ((hiffx y hyN z hzN hyz).1 e3).symm⟩
      have hxT : x ∉ T := fun h => ((hNm _ _).1 (mem_filter.1 h).1).1 rfl
      have hXc : IsClq (insert x T) := by
        refine ⟨by rw [card_insert_of_notMem hxT, hTc], fun t ht u hu htu => ?_⟩
        rw [mem_insert] at ht hu
        rcases ht with rfl | ht <;> rcases hu with rfl | hu
        · exact absurd rfl htu
        · exact (hNm _ _).1 (mem_filter.1 hu).1
        · exact adjsym _ _ ((hNm _ _).1 (mem_filter.1 ht).1)
        · exact hTa t ht u hu htu
      have hbX : b = insert x T :=
        huniq x y e1 b _ hbC hXc hxb hyb (mem_insert_self _ _) (mem_insert_of_mem hyT)
      exact hno z hza (hbX ▸ mem_insert_of_mem hzT) hzc)
  -- the two parallel classes
  set side : Fin 2 → Finset (Finset ρ) := fun i => if i = 0 then 𝒮 else 𝒞 \ 𝒮 with hside
  have hsub : ∀ i, side i ⊆ 𝒞 := fun i => by
    simp only [hside]; split
    exacts [h𝒮, sdiff_subset]
  have hsidec : ∀ i, (side i).card = n + 1 := fun i => by
    simp only [hside]; split
    · exact h𝒮c
    · rw [card_sdiff_of_subset h𝒮, h𝒞c, h𝒮c]; omega
  have hsame : ∀ i, ∀ C ∈ side i, ∀ C' ∈ side i, C ≠ C' → Disjoint C C' := by
    intro i C hC C' hC' hne
    by_contra hd
    have h1 := (hiff C (hsub i hC) C' (hsub i hC')).1 ⟨hne, hd⟩
    simp only [hside] at hC hC'
    split at hC
    · next e =>
      rw [ite_eq_left e] at hC'
      exact (h1.1 hC) hC'
    · next e =>
      rw [ite_eq_right e, mem_sdiff] at hC'
      rw [mem_sdiff] at hC
      exact hC.2 (h1.2 hC'.2)
  have hcover : ∀ i r, ∃ C ∈ side i, r ∈ C := by
    intro i r
    have h1 : (side i).biUnion id = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      change _ ≤ ((side i).biUnion fun C => C).card
      rw [card_biUnion (fun C hC C' hC' hne => hsame i C hC C' hC' hne),
        sum_congr rfl (g := fun _ => n + 1), sum_const, hsidec, smul_eq_mul, hρ', sq]
      intro C hC
      exact ((h𝒞m C).1 (hsub i hC)).1
    have h2 : r ∈ (side i).biUnion id := by rw [h1]; exact mem_univ r
    simpa using h2
  choose cl hcl hrcl using hcover
  have hcl_eq : ∀ i r, ∀ C ∈ side i, r ∈ C → cl i r = C := by
    intro i r C hC hr
    by_contra hne
    exact disjoint_left.1 (hsame i _ (hcl i r) C hC hne) (hrcl i r) hr
  have e : ∀ i, side i ≃ Fin (n + 1) := fun i => (side i).equivFinOfCardEq (hsidec i)
  set h : Fin 2 → ρ → Fin (n + 1) := fun i r => e i ⟨cl i r, hcl i r⟩ with hh
  have hfibh : ∀ i r r', h i r = h i r' → cl i r = cl i r' := fun i r r' eq =>
    congrArg Subtype.val ((e i).injective eq)
  have hfh : ∀ g i r r', f g r = f g r' → h i r = h i r' → r = r' := by
    intro g i r r' h1 h2
    by_contra hne
    have h3 : r' ∈ cl i r := hfibh i r r' h2 ▸ hrcl i r'
    exact (((h𝒞m _).1 (hsub i (hcl i r))).2 r (hrcl i r) r' h3 hne).2 g h1
  have h01 : ∀ r r', h 0 r = h 0 r' → h 1 r = h 1 r' → r = r' := by
    intro r r' h1 h2
    have h3 : r' ∈ cl 0 r := hfibh 0 r r' h1 ▸ hrcl 0 r'
    have h4 : r' ∈ cl 1 r := hfibh 1 r r' h2 ▸ hrcl 1 r'
    have hne : cl 0 r ≠ cl 1 r := by
      intro c
      have a : cl 0 r ∈ 𝒮 := by simpa [hside] using hcl 0 r
      have b : cl 1 r ∈ 𝒞 \ 𝒮 := by simpa [hside] using hcl 1 r
      exact (mem_sdiff.1 b).2 (c ▸ a)
    exact hmeet1 _ (hsub 0 (hcl 0 r)) _ (hsub 1 (hcl 1 r)) hne r r' (hrcl 0 r) (hrcl 1 r) h3 h4
  refine ⟨h, ?_, fun K hK hKa => ?_⟩
  · rintro (g | i) (g' | j) hne r r' h1 h2
    · exact hf g g' (fun c => hne (congrArg _ c)) r r' h1 h2
    · exact hfh g j r r' h1 h2
    · exact hfh g' i r r' h2 h1
    · have hij : i ≠ j := fun c => hne (congrArg _ c)
      rcases (show i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0 by omega) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [h01 r r' h1 h2, h01 r r' h2 h1]
  · have hKclq : IsClq K := ⟨hK, fun a ha b hb hab => ⟨hab, hKa a ha b hb hab⟩⟩
    have hK𝒞 : K ∈ 𝒞 := (h𝒞m K).2 hKclq
    obtain ⟨i, hi⟩ : ∃ i, K ∈ side i := by
      by_cases hKS : K ∈ 𝒮
      · exact ⟨0, by simpa [hside] using hKS⟩
      · exact ⟨1, by simp [hside, hK𝒞, hKS]⟩
    refine ⟨i, e i ⟨K, hi⟩, ?_⟩
    ext r
    rw [mem_filter]
    simp only [mem_univ, true_and, hh]
    rw [(e i).injective.eq_iff, Subtype.mk.injEq]
    exact ⟨fun hr => hcl_eq i r K hi hr, fun c => c ▸ hrcl i r⟩

/-! ## The dual plane and the two embeddings -/

section dual

variable {Γ ρ : Type*} [Fintype Γ] [DecidableEq Γ] [Fintype ρ] [DecidableEq ρ] {q : ℕ}

/-- Points: the values of the coordinates and one point at infinity. -/
abbrev DualPoint (Γ : Type*) (q : ℕ) := (Γ × Fin q) ⊕ Unit

def rowLine (F : Γ → ρ → Fin q) (r : ρ) : Finset (DualPoint Γ q) :=
  univ.image fun g => Sum.inl (g, F g r)

def coordLine (g : Γ) : Finset (DualPoint Γ q) :=
  insert (Sum.inr ()) (univ.image fun s => Sum.inl (g, s))

omit [Fintype ρ] [DecidableEq ρ] in
lemma inl_mem_rowLine {F : Γ → ρ → Fin q} {r g s} :
    Sum.inl (g, s) ∈ rowLine F r ↔ F g r = s := by
  simp [rowLine]

omit [Fintype ρ] [DecidableEq ρ] in
lemma inr_notMem_rowLine {F : Γ → ρ → Fin q} {r u} : Sum.inr u ∉ rowLine F r := by
  simp [rowLine]

omit [Fintype Γ] in
lemma inl_mem_coordLine {g g' : Γ} {s : Fin q} : Sum.inl (g', s) ∈ coordLine (q := q) g ↔
    g' = g := by
  simp [coordLine, eq_comm]

omit [Fintype Γ] in
lemma inr_mem_coordLine {g : Γ} {u} : Sum.inr u ∈ coordLine (q := q) g := by
  simp [coordLine]

omit [DecidableEq ρ] in
/-- The dual of the projective closure: `q + 1` orthogonal coordinates on `q²` points give a plane
of order `q`. -/
lemma dual_plane (hq : 2 ≤ q) (hΓ : Fintype.card Γ = q + 1) (hρ : Fintype.card ρ = q ^ 2)
    (F : Γ → ρ → Fin q) (hF : Orth F) :
    IsPlane q (univ.image (rowLine F) ∪ univ.image (coordLine (q := q))) := by
  have pair : ∀ g g', g ≠ g' → ∀ a b, ∃ r, F g r = a ∧ F g' r = b := by
    intro g g' hg a b
    have hinj : Function.Injective fun r => (F g r, F g' r) := fun r r' e =>
      hF g g' hg r r' (congrArg Prod.fst e) (congrArg Prod.snd e)
    have hbij := (Fintype.bijective_iff_injective_and_card _).2
      ⟨hinj, by rw [hρ, Fintype.card_prod, Fintype.card_fin, sq]⟩
    obtain ⟨t, ht⟩ := hbij.surjective (a, b)
    exact ⟨t, congrArg Prod.fst ht, congrArg Prod.snd ht⟩
  have hsize : ∀ L ∈ univ.image (rowLine F) ∪ univ.image (coordLine (q := q)),
      L.card = q + 1 := by
    intro L hL
    rcases mem_union.1 hL with hL | hL <;> obtain ⟨a, -, rfl⟩ := mem_image.1 hL
    · rw [rowLine, card_image_of_injective, card_univ, hΓ]
      intro g g' e
      exact congrArg Prod.fst (Sum.inl.inj e)
    · rw [coordLine, card_insert_of_notMem (by simp), card_image_of_injective, card_univ,
        Fintype.card_fin]
      intro s s' e
      exact congrArg Prod.snd (Sum.inl.inj e)
  refine ⟨hq, ?_, ⟨fun L hL => ⟨subset_univ _, by rw [hsize L hL]; omega⟩, ?_⟩, hsize⟩
  · rw [Fintype.card_sum, Fintype.card_prod, hΓ, Fintype.card_fin, Fintype.card_unit]; ring
  intro x _ y _ hxy
  have hcoord : ∀ g : Γ, coordLine g ∈ univ.image (rowLine F) ∪ univ.image (coordLine (q := q)) :=
    fun g => mem_union_right _ (mem_image_of_mem _ (mem_univ _))
  have hinf : ∀ (g : Γ) (s : Fin q), ∀ u,
      ∃! L, L ∈ univ.image (rowLine F) ∪ univ.image (coordLine (q := q)) ∧
        Sum.inl (g, s) ∈ L ∧ Sum.inr u ∈ L := by
    intro g s u
    refine ⟨coordLine g, ⟨hcoord g, inl_mem_coordLine.2 rfl, inr_mem_coordLine⟩, ?_⟩
    rintro L ⟨hL, h1, h2⟩
    rcases mem_union.1 hL with hL | hL <;> obtain ⟨a, -, rfl⟩ := mem_image.1 hL
    · exact absurd h2 inr_notMem_rowLine
    · rw [inl_mem_coordLine.1 h1]
  rcases x with ⟨g, s⟩ | u <;> rcases y with ⟨g', s'⟩ | u'
  · by_cases hg : g = g'
    · subst hg
      have hs : s ≠ s' := fun e => hxy (by rw [e])
      refine ⟨coordLine g, ⟨hcoord g, inl_mem_coordLine.2 rfl, inl_mem_coordLine.2 rfl⟩, ?_⟩
      rintro L ⟨hL, h1, h2⟩
      rcases mem_union.1 hL with hL | hL <;> obtain ⟨a, -, rfl⟩ := mem_image.1 hL
      · exact absurd ((inl_mem_rowLine.1 h1).symm.trans (inl_mem_rowLine.1 h2)) hs
      · rw [inl_mem_coordLine.1 h1]
    · obtain ⟨r, h1, h2⟩ := pair g g' hg s s'
      refine ⟨rowLine F r, ⟨mem_union_left _ (mem_image_of_mem _ (mem_univ _)),
        inl_mem_rowLine.2 h1, inl_mem_rowLine.2 h2⟩, ?_⟩
      rintro L ⟨hL, h3, h4⟩
      rcases mem_union.1 hL with hL | hL <;> obtain ⟨a, -, rfl⟩ := mem_image.1 hL
      · rw [hF g g' hg a r ((inl_mem_rowLine.1 h3).trans h1.symm)
          ((inl_mem_rowLine.1 h4).trans h2.symm)]
      · exact absurd ((inl_mem_coordLine.1 h3).trans (inl_mem_coordLine.1 h4).symm) hg
  · exact hinf g s u'
  · obtain ⟨L, ⟨h1, h2, h3⟩, h4⟩ := hinf g' s' u
    exact ⟨L, ⟨h1, h3, h2⟩, fun M hM => h4 M ⟨hM.1, hM.2.2, hM.2.1⟩⟩
  · exact absurd rfl hxy

end dual

section embed

variable {n : ℕ} {𝓛 : LineFamily n}

/-- Recognising a plane deletion from the coordinates of the lines. -/
lemma planeDeletion_of_coords (h𝓛 : IsTwoDesignOn univ 𝓛) (hn : 1 ≤ n) {γ ρ : Type*} [Fintype γ]
    [DecidableEq γ] [Fintype ρ] [DecidableEq ρ] (hγ : Fintype.card γ = n)
    (hρ : Fintype.card ρ = (n + 1) ^ 2) (F : γ ⊕ Fin 2 → ρ → Fin (n + 1)) (hF : Orth F)
    (φ : Fin (n ^ 2 + n + 1) → DualPoint (γ ⊕ Fin 2) (n + 1)) (hφ : Function.Injective φ)
    (hex : ∀ L ∈ 𝓛, (∃ g, trace φ (coordLine g) = L) ∨ ∃ r, trace φ (rowLine F r) = L)
    (hc : ∀ i : Fin 2, (trace φ (coordLine (Sum.inr i))).card ≤ 1) : IsPlaneDeletion n 𝓛 := by
  have hP := dual_plane (q := n + 1) (by omega)
    (by rw [Fintype.card_sum, hγ, Fintype.card_fin]) hρ F hF
  refine planeDeletion_of_embedding h𝓛 hP φ hφ (fun L hL => ?_)
    (M₁ := coordLine (Sum.inr 0)) (M₂ := coordLine (Sum.inr 1))
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _)))
    (mem_union_right _ (mem_image_of_mem _ (mem_univ _))) ?_ (hc 0) (hc 1)
  · rcases hex L hL with ⟨g, hg⟩ | ⟨r, hr⟩
    · exact ⟨_, mem_union_right _ (mem_image_of_mem _ (mem_univ g)), hg⟩
    · exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_univ r)), hr⟩
  · intro e
    have h1 : Sum.inl (Sum.inr 0, 0) ∈ coordLine (q := n + 1) (Sum.inr 1 : γ ⊕ Fin 2) :=
      e ▸ inl_mem_coordLine.2 rfl
    exact absurd (Sum.inr.inj (inl_mem_coordLine.1 h1)) (by decide)

/-- The pattern of construction B (`HasHub`) gives a plane deletion. -/
lemma planeDeletion_of_hub (hn : 5 ≤ n) (h : IsTwoDesignOn univ 𝓛)
    (hb : 𝓛.card = n ^ 2 + 3 * n + 1) (hhub : HasHub 𝓛) : IsPlaneDeletion n 𝓛 := by
  obtain ⟨y, hyc, hbig, hsmall⟩ := hhub
  set γ := thru 𝓛 y
  set ρ := 𝓛.filter fun M => y ∉ M with hρdef
  have hγ : Fintype.card γ = n := by rw [Fintype.card_coe, hyc]
  have hρ : Fintype.card ρ = (n + 1) ^ 2 := by
    rw [Fintype.card_coe]
    have h1 := card_filter_add_card_filter_not (s := 𝓛) (fun M => y ∈ M)
    change γ.card + ρ.card = _ at h1
    have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hg : ∀ g : γ, g.1 ∈ 𝓛 ∧ y ∈ g.1 := fun g => mem_thru.1 g.2
  have hr : ∀ r : ρ, r.1 ∈ 𝓛 ∧ y ∉ r.1 := fun r => mem_filter.1 r.2
  have hE : ∀ g : γ, (g.1.erase y).card = n + 1 := fun g => by
    rw [card_erase_of_mem (hg g).2, hbig g.1 g.2]; rfl
  have E : ∀ g : γ, (g.1.erase y : Finset _) ≃ Fin (n + 1) := fun g =>
    (g.1.erase y).equivFinOfCardEq (hE g)
  have hmeet : ∀ (r : ρ) (g : γ), ∃ x, x ∈ g.1.erase y ∧ x ∈ r.1 := by
    intro r g
    obtain ⟨x, hxr, hxg⟩ := h.meets (hr r).1 (mem_univ y) (hr r).2
      (show γ.card ≤ _ by rw [hyc, hsmall _ (hr r).1 (hr r).2]) (hg g).1 (hg g).2
    exact ⟨x, mem_erase.2 ⟨fun e => (hr r).2 (e ▸ hxr), hxg⟩, hxr⟩
  choose pt hpt hptr using hmeet
  have hpt_eq : ∀ (r : ρ) (g : γ) x, x ∈ g.1 → x ∈ r.1 → pt r g = x := by
    intro r g x hxg hxr
    by_contra hne
    have h1 := mem_erase.1 (hpt r g)
    have : g.1 = r.1 := h.eq_of_mem (hg g).1 (hr r).1 hne h1.2 hxg (hptr r g) hxr
    exact (hr r).2 (this ▸ (hg g).2)
  set f : γ → ρ → Fin (n + 1) := fun g r => E g ⟨pt r g, hpt r g⟩ with hf
  have hfpt : ∀ g r r', f g r = f g r' → pt r g = pt r' g := fun g r r' e =>
    congrArg Subtype.val ((E g).injective e)
  have horth : Orth f := by
    intro g g' hgg r r' h1 h2
    have e1 := hfpt g r r' h1
    have e2 := hfpt g' r r' h2
    have hne : pt r g ≠ pt r g' := by
      intro e
      have a := mem_erase.1 (hpt r g)
      have b := mem_erase.1 (hpt r g')
      exact hgg (Subtype.ext (h.eq_of_mem (hg g).1 (hg g').1 a.1.symm (hg g).2 a.2 (hg g').2
        (e ▸ b.2)))
    exact Subtype.ext (h.eq_of_mem (hr r).1 (hr r').1 hne (hptr r g) (hptr r g')
      (e1 ▸ hptr r' g) (e2 ▸ hptr r' g'))
  obtain ⟨hh, horth', -⟩ := completion hn hγ hρ f horth
  have hline : ∀ x, x ≠ y → ∃ g : γ, x ∈ g.1.erase y := by
    intro x hx
    obtain ⟨M, hM, hxM, hyM⟩ := h.line (mem_univ x) (mem_univ y) hx
    exact ⟨⟨M, mem_thru.2 ⟨hM, hyM⟩⟩, mem_erase.2 ⟨hx, hxM⟩⟩
  choose gr hgr using hline
  have hgr_eq : ∀ x hx (g : γ), x ∈ g.1 → gr x hx = g := by
    intro x hx g hxg
    have a := mem_erase.1 (hgr x hx)
    exact Subtype.ext (h.eq_of_mem (hg _).1 (hg g).1 hx a.2 (hg _).2 hxg (hg g).2)
  set φ : Fin (n ^ 2 + n + 1) → DualPoint (γ ⊕ Fin 2) (n + 1) := fun x =>
    if hx : x = y then Sum.inr ()
    else Sum.inl (Sum.inl (gr x hx), E (gr x hx) ⟨x, hgr x hx⟩) with hφdef
  have hφy : φ y = Sum.inr () := dite_eq_left rfl
  have hφx : ∀ x (hx : x ≠ y), φ x = Sum.inl (Sum.inl (gr x hx), E (gr x hx) ⟨x, hgr x hx⟩) :=
    fun x hx => dite_eq_right hx
  have hEval : ∀ x (g g' : γ) (a : x ∈ g.1.erase y) z (b : z ∈ g'.1.erase y), g = g' →
      E g ⟨x, a⟩ = E g' ⟨z, b⟩ → x = z := by
    intro x g g' a z b e1 e2
    subst e1
    exact congrArg Subtype.val ((E g).injective e2)
  have hφinj : Function.Injective φ := by
    intro x z e
    by_cases hx : x = y <;> by_cases hz : z = y
    · rw [hx, hz]
    · rw [hx, hφy, hφx z hz] at e; exact absurd e (by simp)
    · rw [hz, hφy, hφx x hx] at e; exact absurd e (by simp)
    · rw [hφx x hx, hφx z hz] at e
      have e' := Prod.mk.inj (Sum.inl.inj e)
      exact hEval _ _ _ _ _ _ (Sum.inl.inj e'.1) e'.2
  have htrm : ∀ x M, x ∈ trace φ M ↔ φ x ∈ M := fun x M => by simp [trace]
  refine planeDeletion_of_coords h (by omega) hγ hρ (Sum.elim f hh) horth' φ hφinj
    (fun L hL => ?_) (fun i => ?_)
  · by_cases hyL : y ∈ L
    · left
      set g : γ := ⟨L, mem_thru.2 ⟨hL, hyL⟩⟩ with hgL
      refine ⟨Sum.inl g, ?_⟩
      ext x
      rw [htrm]
      by_cases hx : x = y
      · rw [hx, hφy]; exact iff_of_true inr_mem_coordLine hyL
      rw [hφx x hx, inl_mem_coordLine, Sum.inl.injEq]
      constructor
      · intro e
        have := (mem_erase.1 (hgr x hx)).2
        rwa [e] at this
      · exact fun hxL => hgr_eq x hx g hxL
    · right
      set r : ρ := ⟨L, mem_filter.2 ⟨hL, hyL⟩⟩ with hrL
      refine ⟨r, ?_⟩
      ext x
      rw [htrm]
      by_cases hx : x = y
      · rw [hx, hφy]; exact iff_of_false inr_notMem_rowLine hyL
      rw [hφx x hx, inl_mem_rowLine]
      simp only [Sum.elim_inl, hf]
      rw [(E _).injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro e
        have := hptr r (gr x hx)
        rwa [e] at this
      · exact fun hxL => hpt_eq r _ x (mem_erase.1 (hgr x hx)).2 hxL
  · refine le_trans (card_le_card (t := {y}) fun x hx => ?_) (card_singleton y).le
    rw [htrm] at hx
    rw [mem_singleton]
    by_contra hxy
    rw [hφx x hxy, inl_mem_coordLine] at hx
    exact absurd hx (by simp)

/-- A line of size `n + 1` through points of degree `n + 2` is missed by `n - 1` lines. -/
lemma card_missing (hn : 1 ≤ n) (h : IsTwoDesignOn univ 𝓛) (hb : 𝓛.card = n ^ 2 + 3 * n + 1)
    {g} (hg : g ∈ 𝓛) (hgc : g.card = n + 1) (hdeg : ∀ x ∈ g, (thru 𝓛 x).card = n + 2) :
    (𝓛.filter fun M => Disjoint M g).card = n - 1 := by
  have h1 : (𝓛.filter fun M => ¬ Disjoint M g)
      = insert g (g.biUnion fun x => (thru 𝓛 x).erase g) := by
    ext M
    simp only [mem_filter, mem_insert, mem_biUnion, mem_erase, mem_thru, not_disjoint_iff]
    constructor
    · rintro ⟨hM, x, hxM, hxg⟩
      by_cases e : M = g
      exacts [Or.inl e, Or.inr ⟨x, hxg, e, hM, hxM⟩]
    · rintro (rfl | ⟨x, hxg, -, hM, hxM⟩)
      · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < M.card by omega)
        exact ⟨hg, x, hx, hx⟩
      · exact ⟨hM, x, hxM, hxg⟩
  have h2 : (g.biUnion fun x => (thru 𝓛 x).erase g).card = (n + 1) * (n + 1) := by
    rw [card_biUnion, sum_congr rfl (g := fun _ => n + 1), sum_const, hgc, smul_eq_mul]
    · intro x hx
      rw [card_erase_of_mem (mem_thru.2 ⟨hg, hx⟩), hdeg x hx]; rfl
    · intro x hx y hy hxy
      refine disjoint_left.2 fun M a b => ?_
      rw [mem_erase, mem_thru] at a b
      exact a.1 (h.eq_of_mem a.2.1 hg hxy a.2.2 b.2.2 hx hy)
  have h3 := card_filter_add_card_filter_not (s := 𝓛) (fun M => Disjoint M g)
  rw [h1, card_insert_of_notMem (by simp), h2, hb] at h3
  have e : (n + 1) * (n + 1) = n ^ 2 + 2 * n + 1 := by ring
  omega

/-- The pattern with one or two marked points (`HasMarks`) gives a plane deletion (Sections 7
and 8). -/
lemma planeDeletion_of_marks (hn : 5 ≤ n) (h : IsTwoDesignOn univ 𝓛)
    (hb : 𝓛.card = n ^ 2 + 3 * n + 1) (hmarks : HasMarks 𝓛) : IsPlaneDeletion n 𝓛 := by
  obtain ⟨P, A, hP1, hP2, hdeg, hA, hAc, hAP, hmiss⟩ := hmarks
  have hn1 : 1 ≤ n := by omega
  have hdegP : ∀ x ∈ P, (thru 𝓛 x).card = n + 1 := fun x hx => by rw [hdeg, ite_eq_left hx]
  have hdegQ : ∀ x, x ∉ P → (thru 𝓛 x).card = n + 2 := fun x hx => by
    rw [hdeg, ite_eq_right hx]
  set 𝓜 := 𝓛.filter fun M => Disjoint M A with h𝓜
  have h𝓜m : ∀ M, M ∈ 𝓜 ↔ M ∈ 𝓛 ∧ Disjoint M A := fun M => mem_filter
  have h𝓜c : 𝓜.card = n - 1 :=
    card_missing hn1 h hb hA hAc fun x hx => hdegQ x (disjoint_left.1 hAP hx)
  -- lines through a point outside `A` which miss `A`
  have hthru : ∀ x, x ∉ A → (thru 𝓜 x).card + (n + 1) = (thru 𝓛 x).card := by
    intro x hx
    obtain ⟨f, hf, -, hsub, hfc⟩ := h.join hA (mem_univ x) hx
    have h1 : (thru 𝓛 x).filter (fun M => ¬ Disjoint M A) = A.image f := by
      refine Subset.antisymm (fun M hM => ?_) fun M hM => ?_
      · rw [mem_filter, mem_thru, not_disjoint_iff] at hM
        obtain ⟨⟨hM, hxM⟩, z, hzM, hzA⟩ := hM
        exact mem_image.2 ⟨z, hzA, h.eq_of_mem (hf z hzA).1 hM
          (show x ≠ z by rintro rfl; exact hx hzA) (hf z hzA).2.1 (hf z hzA).2.2 hxM hzM⟩
      · refine mem_filter.2 ⟨hsub hM, ?_⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hM
        exact not_disjoint_iff.2 ⟨z, (hf z hz).2.2, hz⟩
    have h2 : (thru 𝓛 x).filter (fun M => Disjoint M A) = thru 𝓜 x := filter_comm _ _ _
    have h3 := card_filter_add_card_filter_not (s := thru 𝓛 x) (fun M => Disjoint M A)
    rw [h1, h2, hfc, hAc] at h3
    exact h3
  have h𝓜P : ∀ M ∈ 𝓜, ∀ p ∈ P, p ∉ M := by
    intro M hM p hp hpM
    have h1 := hthru p (fun hpA => disjoint_left.1 hAP hpA hp)
    have : 0 < (thru 𝓜 p).card := card_pos.2 ⟨M, mem_thru.2 ⟨hM, hpM⟩⟩
    rw [hdegP p hp] at h1
    omega
  have hone : ∀ x, x ∉ A → x ∉ P → (thru 𝓜 x).card = 1 := fun x hxA hxP => by
    have := hthru x hxA
    rw [hdegQ x hxP] at this
    omega
  set 𝒢 := insert A 𝓜 with h𝒢
  have hA𝓜 : A ∉ 𝓜 := by
    intro c
    have := disjoint_self.1 ((h𝓜m A).1 c).2
    rw [bot_eq_empty] at this
    rw [this, card_empty] at hAc
    omega
  have h𝒢c : 𝒢.card = n := by rw [h𝒢, card_insert_of_notMem hA𝓜, h𝓜c]; omega
  have h𝒢sub : 𝒢 ⊆ 𝓛 := insert_subset hA (filter_subset _ _)
  have h𝒢P : ∀ g ∈ 𝒢, ∀ p ∈ P, p ∉ g := by
    intro g hg p hp
    rcases mem_insert.1 hg with rfl | hg
    exacts [fun hpA => disjoint_left.1 hAP hpA hp, h𝓜P g hg p hp]
  have h𝒢disj : ∀ g ∈ 𝒢, ∀ g' ∈ 𝒢, ∀ x, x ∈ g → x ∈ g' → g = g' := by
    intro g hg g' hg' x hxg hxg'
    rcases mem_insert.1 hg with e | hg <;> rcases mem_insert.1 hg' with e' | hg'
    · rw [e, e']
    · exact absurd (e ▸ hxg) (disjoint_left.1 ((h𝓜m _).1 hg').2 hxg')
    · exact absurd (e' ▸ hxg') (disjoint_left.1 ((h𝓜m _).1 hg).2 hxg)
    · have hxA : x ∉ A := disjoint_left.1 ((h𝓜m _).1 hg).2 hxg
      have hxP : x ∉ P := fun hx => h𝓜P g hg x hx hxg
      exact card_le_one.1 (hone x hxA hxP).le g (mem_thru.2 ⟨hg, hxg⟩) g'
        (mem_thru.2 ⟨hg', hxg'⟩)
  have h𝒢cover : ∀ x, x ∉ P → ∃ g ∈ 𝒢, x ∈ g := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact ⟨A, mem_insert_self _ _, hxA⟩
    obtain ⟨M, hM⟩ := card_pos.1 (show 0 < (thru 𝓜 x).card by rw [hone x hxA hx]; omega)
    rw [mem_thru] at hM
    exact ⟨M, mem_insert_of_mem hM.1, hM.2⟩
  have h𝒢le : ∀ g ∈ 𝒢, g.card ≤ n + 1 := by
    intro g hg
    rcases mem_insert.1 hg with e | hg
    · rw [e, hAc]
    · exact hmiss g ((h𝓜m _).1 hg).1 ((h𝓜m _).1 hg).2
  have h𝒢sum : ∑ g ∈ 𝒢, g.card + P.card = n ^ 2 + n + 1 := by
    have h1 : 𝒢.biUnion id = Pᶜ := by
      ext x
      rw [mem_biUnion, mem_compl]
      constructor
      · rintro ⟨g, hg, hxg⟩ hxP
        exact h𝒢P g hg x hxP hxg
      · exact h𝒢cover x
    have h2 : (𝒢.biUnion id).card = ∑ g ∈ 𝒢, g.card := by
      refine card_biUnion fun g hg g' hg' hne => disjoint_left.2 fun x a b => ?_
      exact hne (h𝒢disj g hg g' hg' x a b)
    rw [← h2, h1, card_compl, Fintype.card_fin, Nat.sub_add_cancel]
    exact (card_le_univ P).trans_eq (Fintype.card_fin _)
  have hdefic : ∑ g ∈ 𝒢, (n + 1 - g.card) + 1 = P.card := by
    have h1 : ∑ g ∈ 𝒢, (n + 1 - g.card) + ∑ g ∈ 𝒢, g.card = n * (n + 1) := by
      rw [← sum_add_distrib, sum_congr rfl (g := fun _ => n + 1), sum_const, h𝒢c, smul_eq_mul]
      intro g hg
      exact Nat.sub_add_cancel (h𝒢le g hg)
    have e : n * (n + 1) = n ^ 2 + n := by ring
    omega
  have hshort : ∀ g ∈ 𝒢, g.card ≠ n + 1 →
      g.card = n ∧ ∀ g' ∈ 𝒢, g' ≠ g → g'.card = n + 1 := by
    intro g hg hne
    have h1 := add_sum_erase 𝒢 (fun g => n + 1 - g.card) hg
    have h2 := h𝒢le g hg
    refine ⟨by omega, fun g' hg' hne' => ?_⟩
    have h3 := single_le_sum (f := fun g => n + 1 - g.card) (fun _ _ => Nat.zero_le _)
      (mem_erase.2 ⟨hne', hg'⟩)
    have h4 := h𝒢le g' hg'
    omega
  set ρ := 𝓛 \ 𝒢 with hρdef
  have hρc : ρ.card = (n + 1) ^ 2 := by
    rw [hρdef, card_sdiff_of_subset h𝒢sub, h𝒢c, hb]
    have e : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by ring
    omega
  have hρm : ∀ r ∈ ρ, r ∈ 𝓛 ∧ r ∉ 𝒢 := fun r hr => mem_sdiff.1 hr
  -- an intact group meets every other line
  have hintact : ∀ g ∈ 𝒢, g.card = n + 1 → ∀ r ∈ ρ, ∃ x, x ∈ g ∧ x ∈ r := by
    intro g hg hgc r hr
    have h1 := card_missing hn1 h hb (h𝒢sub hg) hgc fun x hx =>
      hdegQ x fun hxP => h𝒢P g hg x hxP hx
    have h2 : 𝒢.erase g = 𝓛.filter fun M => Disjoint M g := by
      refine eq_of_subset_of_card_le (fun g' hg' => ?_)
        (by rw [h1, card_erase_of_mem hg, h𝒢c])
      rw [mem_erase] at hg'
      exact mem_filter.2 ⟨h𝒢sub hg'.2, disjoint_left.2 fun x a b =>
        hg'.1 (h𝒢disj g' hg'.2 g hg x a b)⟩
    by_contra hc
    have : r ∈ 𝒢.erase g := by
      rw [h2]
      exact mem_filter.2 ⟨(hρm r hr).1, disjoint_left.2 fun x a b => hc ⟨x, b, a⟩⟩
    exact (hρm r hr).2 (mem_erase.1 this).2
  -- joins of a point to the short group are rows
  have hjoin : ∀ g ∈ 𝒢, ∀ x, x ∉ g → ∀ M ∈ 𝓛, x ∈ M → (∃ z ∈ g, z ∈ M) → (x ∈ P ∨
      ∃ g' ∈ 𝒢, x ∈ g' ∧ M ≠ g') → M ∈ ρ := by
    intro g hg x hxg M hM hxM ⟨z, hzg, hzM⟩ hx
    refine mem_sdiff.2 ⟨hM, fun hM𝒢 => ?_⟩
    rcases hx with hx | ⟨g', hg', hxg', hne⟩
    · exact h𝒢P M hM𝒢 x hx hxM
    · exact hne (h𝒢disj M hM𝒢 g' hg' x hxM hxg')
  -- exactly one row through a point off the short group misses it
  have honerow : ∀ g ∈ 𝒢, g.card ≠ n + 1 → ∀ x, x ∉ g →
      ((thru ρ x).filter fun r => Disjoint r g).card ≤ 1 := by
    intro g hg hgc x hxg
    have hgn := (hshort g hg hgc).1
    obtain ⟨f, hf, -, hsub, hfc⟩ := h.join (h𝒢sub hg) (mem_univ x) hxg
    have himg : g.image f ⊆ (thru ρ x).filter fun r => ¬ Disjoint r g := by
      intro M hM
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hM
      have hz' := hf z hz
      have hnd : ¬ Disjoint (f z) g := not_disjoint_iff.2 ⟨z, hz'.2.2, hz⟩
      refine mem_filter.2 ⟨mem_thru.2 ⟨?_, hz'.2.1⟩, hnd⟩
      refine hjoin g hg x hxg _ hz'.1 hz'.2.1 ⟨z, hz, hz'.2.2⟩ ?_
      by_cases hxP : x ∈ P
      · exact Or.inl hxP
      obtain ⟨g', hg', hxg'⟩ := h𝒢cover x hxP
      refine Or.inr ⟨g', hg', hxg', fun e => ?_⟩
      have : g = g' := h𝒢disj g hg g' hg' z hz (e ▸ hz'.2.2)
      exact hxg (this ▸ hxg')
    have h1 := card_le_card himg
    rw [hfc, hgn] at h1
    have h2 := card_filter_add_card_filter_not (s := thru ρ x) (fun r => Disjoint r g)
    have h3 : (thru ρ x).card ≤ n + 1 := by
      by_cases hxP : x ∈ P
      · rw [← hdegP x hxP]
        exact card_le_card (filter_subset_filter _ sdiff_subset)
      obtain ⟨g', hg', hxg'⟩ := h𝒢cover x hxP
      have : thru ρ x ⊆ (thru 𝓛 x).erase g' := by
        intro M hM
        rw [mem_thru] at hM
        refine mem_erase.2 ⟨fun e => (hρm M hM.1).2 (e ▸ hg'), mem_thru.2 ⟨(hρm M hM.1).1, hM.2⟩⟩
      have h4 := card_le_card this
      rw [card_erase_of_mem (mem_thru.2 ⟨h𝒢sub hg', hxg'⟩), hdegQ x hxP] at h4
      exact h4
    omega
  -- the coordinates of a row
  set ext : Finset (Fin (n ^ 2 + n + 1)) → Finset (Option (Fin (n ^ 2 + n + 1))) := fun g =>
    g.image some ∪ (if g.card = n + 1 then ∅ else {none}) with hext
  have hextc : ∀ g : 𝒢, (ext g.1).card = n + 1 := by
    intro g
    simp only [hext]
    rw [card_union_of_disjoint, card_image_of_injective _ (Option.some_injective _)]
    · split
      · next c => rw [card_empty, c]
      · next c => rw [card_singleton, (hshort g.1 g.2 c).1]
    · split <;> simp
  have E : ∀ g : 𝒢, ext g.1 ≃ Fin (n + 1) := fun g => (ext g.1).equivFinOfCardEq (hextc g)
  have hval : ∀ (g : 𝒢) (r : ρ), ∃ o ∈ ext g.1,
      (∀ x, o = some x → x ∈ g.1 ∧ x ∈ r.1) ∧ (o = none → Disjoint r.1 g.1) ∧
      ∀ x, x ∈ g.1 → x ∈ r.1 → o = some x := by
    intro g r
    by_cases hd : Disjoint r.1 g.1
    · have hgc : g.1.card ≠ n + 1 := by
        intro c
        obtain ⟨x, a, b⟩ := hintact g.1 g.2 c r.1 r.2
        exact disjoint_left.1 hd b a
      refine ⟨none, ?_, fun x c => by simp at c, fun _ => hd, fun x a b => ?_⟩
      · simp only [hext]
        rw [ite_eq_right hgc]
        exact mem_union_right _ (mem_singleton_self _)
      · exact absurd a (disjoint_left.1 hd b)
    · obtain ⟨x, hxr, hxg⟩ := not_disjoint_iff.1 hd
      refine ⟨some x, mem_union_left _ (mem_image_of_mem _ hxg), fun z c => ?_,
        fun c => by simp at c, fun z a b => ?_⟩
      · rw [Option.some.injEq] at c
        exact c ▸ ⟨hxg, hxr⟩
      · have hne : r.1 ≠ g.1 := fun e => (hρm r.1 r.2).2 (e ▸ g.2)
        rw [card_le_one.1 (h.inter_le_one (hρm r.1 r.2).1 (h𝒢sub g.2) hne) x
          (mem_inter.2 ⟨hxr, hxg⟩) z (mem_inter.2 ⟨b, a⟩)]
  choose val hvalm hvsome hvnone hvpt using hval
  set f : 𝒢 → ρ → Fin (n + 1) := fun g r => E g ⟨val g r, hvalm g r⟩ with hf
  have hfval : ∀ g r r', f g r = f g r' → val g r = val g r' := fun g r r' e =>
    congrArg Subtype.val ((E g).injective e)
  have hrows : ∀ r r' : ρ, ∀ x y, x ≠ y → x ∈ r.1 → y ∈ r.1 → x ∈ r'.1 → y ∈ r'.1 → r = r' :=
    fun r r' x y hxy a b c d =>
      Subtype.ext (h.eq_of_mem (hρm _ r.2).1 (hρm _ r'.2).1 hxy a b c d)
  have hmissrow : ∀ (g : 𝒢) (r r' : ρ) (x), x ∉ g.1 → x ∈ r.1 → x ∈ r'.1 →
      val g r = none → val g r' = none → r = r' := by
    intro g r r' x hxg a b c d
    have d1 := hvnone g r c
    have d2 := hvnone g r' d
    have hgc : g.1.card ≠ n + 1 := by
      intro c'
      obtain ⟨z, u, v⟩ := hintact g.1 g.2 c' r.1 r.2
      exact disjoint_left.1 d1 v u
    exact Subtype.ext (card_le_one.1 (honerow g.1 g.2 hgc x hxg) r.1
      (mem_filter.2 ⟨mem_thru.2 ⟨r.2, a⟩, d1⟩) r'.1 (mem_filter.2 ⟨mem_thru.2 ⟨r'.2, b⟩, d2⟩))
  have hcase : ∀ (g g' : 𝒢), g ≠ g' → ∀ r r' : ρ, val g r = none → val g r' = none →
      val g' r = val g' r' → r = r' := by
    intro g g' hgg r r' c d e
    have hgc : g.1.card ≠ n + 1 := by
      intro c'
      obtain ⟨z, u, v⟩ := hintact g.1 g.2 c' r.1 r.2
      exact disjoint_left.1 (hvnone g r c) v u
    have hg'c : g'.1.card = n + 1 :=
      (hshort g.1 g.2 hgc).2 g'.1 g'.2 fun e => hgg (Subtype.ext e.symm)
    obtain ⟨x, hxg', hxr⟩ := hintact g'.1 g'.2 hg'c r.1 r.2
    have hx' : x ∈ r'.1 := (hvsome g' r' x (e ▸ hvpt g' r x hxg' hxr)).2
    have hxg : x ∉ g.1 := fun hxg =>
      hgg (Subtype.ext (h𝒢disj g.1 g.2 g'.1 g'.2 x hxg hxg'))
    exact hmissrow g r r' x hxg hxr hx' c d
  have horth : Orth f := by
    intro g g' hgg r r' h1 h2
    have e1 := hfval g r r' h1
    have e2 := hfval g' r r' h2
    rcases h3 : val g r with - | x
    · exact hcase g g' hgg r r' h3 (e1 ▸ h3) e2
    rcases h4 : val g' r with - | y
    · exact hcase g' g hgg.symm r r' h4 (e2 ▸ h4) e1
    have a := hvsome g r x h3
    have b := hvsome g' r y h4
    have c := hvsome g r' x (e1 ▸ h3)
    have d := hvsome g' r' y (e2 ▸ h4)
    refine hrows r r' x y (fun e => hgg (Subtype.ext ?_)) a.2 b.2 c.2 d.2
    exact h𝒢disj g.1 g.2 g'.1 g'.2 x a.1 (e ▸ b.1)
  have hγ : Fintype.card 𝒢 = n := by rw [Fintype.card_coe, h𝒢c]
  have hρ : Fintype.card ρ = (n + 1) ^ 2 := by rw [Fintype.card_coe, hρc]
  obtain ⟨hh, horth', hfam⟩ := completion hn hγ hρ f horth
  -- the rows through a mark
  set K : Fin (n ^ 2 + n + 1) → Finset ρ := fun p => univ.filter fun r => p ∈ r.1 with hKdef
  have hKm : ∀ p r, r ∈ K p ↔ p ∈ r.1 := fun p r => by simp [hKdef]
  have hKc : ∀ p ∈ P, (K p).card = n + 1 := by
    intro p hp
    have h1 : (K p).image Subtype.val = thru 𝓛 p := by
      ext M
      rw [mem_image, mem_thru]
      constructor
      · rintro ⟨r, hr, rfl⟩
        exact ⟨(hρm _ r.2).1, (hKm _ _).1 hr⟩
      · rintro ⟨hM, hpM⟩
        have : M ∈ ρ := mem_sdiff.2 ⟨hM, fun hM𝒢 => h𝒢P M hM𝒢 p hp hpM⟩
        exact ⟨⟨M, this⟩, (hKm _ _).2 hpM, rfl⟩
    rw [← card_image_of_injective _ Subtype.val_injective, h1, hdegP p hp]
  have hfamp : ∀ p, p ∈ P → ∃ i s, K p = univ.filter fun r => hh i r = s := by
    intro p hp
    refine hfam (K p) (hKc p hp) fun r hr r' hr' hne g e => hne ?_
    rw [hKm] at hr hr'
    have e' := hfval g r r' e
    have hpg : p ∉ g.1 := h𝒢P g.1 g.2 p hp
    rcases h3 : val g r with - | x
    · exact hmissrow g r r' p hpg hr hr' h3 (e' ▸ h3)
    have a := hvsome g r x h3
    have c := hvsome g r' x (e' ▸ h3)
    exact hrows r r' x p (fun c' => hpg (c' ▸ a.1)) a.2 hr c.2 hr'
  choose side sv hsv using hfamp
  have hside : ∀ p (hp : p ∈ P) q (hq : q ∈ P), side p hp = side q hq → p = q := by
    intro p hp q hq e
    by_contra hne
    obtain ⟨M, hM, hpM, hqM⟩ := h.line (mem_univ p) (mem_univ q) hne
    have hMρ : M ∈ ρ := mem_sdiff.2 ⟨hM, fun hM𝒢 => h𝒢P M hM𝒢 p hp hpM⟩
    have h1 : (⟨M, hMρ⟩ : ρ) ∈ K p := (hKm _ _).2 hpM
    have h2 : (⟨M, hMρ⟩ : ρ) ∈ K q := (hKm _ _).2 hqM
    rw [hsv p hp, mem_filter] at h1
    rw [hsv q hq, mem_filter, ← e] at h2
    have hKK : K p = K q := by
      rw [hsv p hp, hsv q hq, ← e, ← h1.2, h2.2]
    obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.1 (show 1 < (K p).card by rw [hKc p hp]; omega)
    exact hab (hrows a b p q hne ((hKm _ _).1 ha) ((hKm _ _).1 (hKK ▸ ha)) ((hKm _ _).1 hb')
      ((hKm _ _).1 (hKK ▸ hb')))
  -- the embedding
  have hgr : ∀ x, x ∉ P → ∃ g : 𝒢, x ∈ g.1 := fun x hx => by
    obtain ⟨g, hg, hxg⟩ := h𝒢cover x hx
    exact ⟨⟨g, hg⟩, hxg⟩
  choose gr hgr using hgr
  have hsome : ∀ x (g : 𝒢), x ∈ g.1 → some x ∈ ext g.1 := fun x g hx =>
    mem_union_left _ (mem_image_of_mem _ hx)
  set φ : Fin (n ^ 2 + n + 1) → DualPoint (𝒢 ⊕ Fin 2) (n + 1) := fun x =>
    if hx : x ∈ P then Sum.inl (Sum.inr (side x hx), sv x hx)
    else Sum.inl (Sum.inl (gr x hx), E (gr x hx) ⟨some x, hsome x _ (hgr x hx)⟩) with hφdef
  have hφP : ∀ x (hx : x ∈ P), φ x = Sum.inl (Sum.inr (side x hx), sv x hx) :=
    fun x hx => dite_eq_left hx
  have hφQ : ∀ x (hx : x ∉ P), φ x
      = Sum.inl (Sum.inl (gr x hx), E (gr x hx) ⟨some x, hsome x _ (hgr x hx)⟩) :=
    fun x hx => dite_eq_right hx
  have hEval : ∀ (g g' : 𝒢) x z (a : some x ∈ ext g.1) (b : some z ∈ ext g'.1), g = g' →
      E g ⟨some x, a⟩ = E g' ⟨some z, b⟩ → x = z := by
    intro g g' x z a b e1 e2
    subst e1
    exact Option.some.inj (congrArg Subtype.val ((E g).injective e2))
  have hsvside : ∀ p (hp : p ∈ P) q (hq : q ∈ P), side p hp = side q hq → sv p hp = sv q hq →
      p = q := fun p hp q hq e _ => hside p hp q hq e
  have hφinj : Function.Injective φ := by
    intro x z e
    by_cases hx : x ∈ P <;> by_cases hz : z ∈ P
    · rw [hφP x hx, hφP z hz] at e
      have e' := Prod.mk.inj (Sum.inl.inj e)
      exact hsvside x hx z hz (Sum.inr.inj e'.1) e'.2
    · rw [hφP x hx, hφQ z hz] at e
      exact absurd (Prod.mk.inj (Sum.inl.inj e)).1 (by simp)
    · rw [hφQ x hx, hφP z hz] at e
      exact absurd (Prod.mk.inj (Sum.inl.inj e)).1 (by simp)
    · rw [hφQ x hx, hφQ z hz] at e
      have e' := Prod.mk.inj (Sum.inl.inj e)
      exact hEval _ _ _ _ _ _ (Sum.inl.inj e'.1) e'.2
  have htrm : ∀ x M, x ∈ trace φ M ↔ φ x ∈ M := fun x M => by simp [trace]
  refine planeDeletion_of_coords h hn1 hγ hρ (Sum.elim f hh) horth' φ hφinj
    (fun L hL => ?_) (fun i => ?_)
  · by_cases hL𝒢 : L ∈ 𝒢
    · left
      refine ⟨Sum.inl ⟨L, hL𝒢⟩, ?_⟩
      ext x
      rw [htrm]
      by_cases hx : x ∈ P
      · rw [hφP x hx, inl_mem_coordLine]
        exact iff_of_false (by simp) (h𝒢P L hL𝒢 x hx)
      rw [hφQ x hx, inl_mem_coordLine, Sum.inl.injEq]
      constructor
      · intro e
        have := hgr x hx
        rwa [e] at this
      · intro hxL
        exact Subtype.ext (h𝒢disj _ (gr x hx).2 L hL𝒢 x (hgr x hx) hxL)
    · right
      set r : ρ := ⟨L, mem_sdiff.2 ⟨hL, hL𝒢⟩⟩ with hrL
      refine ⟨r, ?_⟩
      ext x
      rw [htrm]
      by_cases hx : x ∈ P
      · rw [hφP x hx, inl_mem_rowLine]
        simp only [Sum.elim_inr]
        have h1 : r ∈ K x ↔ hh (side x hx) r = sv x hx := by
          rw [hsv x hx, mem_filter]; simp
        rw [← h1, hKm]
      rw [hφQ x hx, inl_mem_rowLine]
      simp only [Sum.elim_inl, hf]
      rw [(E _).injective.eq_iff, Subtype.mk.injEq]
      constructor
      · intro e
        exact (hvsome _ _ x e).2
      · exact fun hxL => hvpt _ r x (hgr x hx) hxL
  · refine card_le_one.2 fun x hx z hz => ?_
    have key : ∀ x ∈ trace φ (coordLine (Sum.inr i)), ∃ hx : x ∈ P, side x hx = i := by
      intro x hx
      rw [htrm] at hx
      by_cases hxP : x ∈ P
      · rw [hφP x hxP, inl_mem_coordLine, Sum.inr.injEq] at hx
        exact ⟨hxP, hx⟩
      · rw [hφQ x hxP, inl_mem_coordLine] at hx
        exact absurd hx (by simp)
    obtain ⟨hxP, e1⟩ := key x hx
    obtain ⟨hzP, e2⟩ := key z hz
    exact hside x hxP z hzP (e1.trans e2.symm)

end embed

/-! ## The classification -/

section main

variable {n : ℕ}

/-- A replacement with at least two lines has only proper subsets as lines. -/
lemma card_lt_of_replacement {S : Finset (Fin (n ^ 2 + n + 1))} {R : LineFamily n}
    (hR : IsTwoDesignOn S R) (h2 : 2 ≤ R.card) {M} (hM : M ∈ R) : M.card < S.card := by
  refine card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hR.sub hM, fun e => ?_⟩)
  obtain ⟨N, hN, hNM⟩ := exists_mem_ne (by omega : 1 < R.card) M
  obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (hR.two hN)
  exact hNM (hR.eq_of_mem hN hM hxy hx hy (e ▸ hR.sub hN hx) (e ▸ hR.sub hN hy))

lemma IsProjectivePlane.isPlane {P : LineFamily n} (h : IsProjectivePlane n P) : IsPlane n P :=
  ⟨h.1, Fintype.card_fin _, h.2.1, h.2.2⟩

/-- In a one-line break no line is longer than `n + 1`, and two lines of size `n + 1` meet. -/
lemma oneLineBreak_lines {𝓛 : LineFamily n} (h : IsOneLineBreak n 𝓛) :
    (∀ L ∈ 𝓛, L.card ≤ n + 1) ∧
      ∀ L ∈ 𝓛, ∀ M ∈ 𝓛, L.card = n + 1 → M.card = n + 1 → ∃ x ∈ L, x ∈ M := by
  obtain ⟨P, hP, L0, hL0, R, hR2, hR, rfl⟩ := h
  have hlt : ∀ M ∈ R, M.card < n + 1 := fun M hM =>
    hP.2.2 L0 hL0 ▸ card_lt_of_replacement hR hR2 hM
  have hold : ∀ M ∈ P.erase L0 ∪ R, M.card = n + 1 → M ∈ P := by
    intro M hM hc
    rcases mem_union.1 hM with hM | hM
    · exact (mem_erase.1 hM).2
    · have := hlt M hM
      omega
  refine ⟨fun L hL => ?_, fun L hL M hM a b => hP.isPlane.meet (hold L hL a) (hold M hM b)⟩
  rcases mem_union.1 hL with hL | hL
  · exact (hP.2.2 L (mem_erase.1 hL).2).le
  · exact (hlt L hL).le

/-- A linear space with a line containing all points but one has no two disjoint lines with three
points. -/
lemma nearPencil_meet {v : ℕ} {𝓛 : Finset (Finset (Fin v))} (h : IsNearPencil 𝓛) {A B} (hA : A ∈ 𝓛)
    (hB : B ∈ 𝓛) (hA3 : 3 ≤ A.card) (hB3 : 3 ≤ B.card) : ∃ x ∈ A, x ∈ B := by
  obtain ⟨h, L, hL, hLc⟩ := h
  have key : ∀ M ∈ 𝓛, 3 ≤ M.card → M = L := by
    intro M hM hM3
    by_contra hne
    have h1 := h.inter_le_one hM hL hne
    have h2 := card_sdiff_add_card_inter M L
    have h3 : (M \ L).card ≤ 1 := by
      refine (card_le_card fun x hx => mem_compl.2 (mem_sdiff.1 hx).2).trans ?_
      rw [card_compl, Fintype.card_fin]; omega
    omega
  obtain ⟨x, hx⟩ := card_pos.1 (show 0 < A.card by omega)
  exact ⟨x, hx, by rwa [key B hB hB3, ← key A hA hA3]⟩

/-- Construction A is a linear space with `n² + 3n + 1` lines which is not exceptional. -/
lemma twoLineBreak_spec {𝓛 : LineFamily n} (hn : 3 ≤ n) (h : IsTwoLineBreak n 𝓛) :
    IsTwoDesignOn univ 𝓛 ∧ 𝓛.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil 𝓛 ∧
      ¬ IsProjectivePlane n 𝓛 ∧ ¬ IsOneLineBreak n 𝓛 ∧
      ∀ A ∈ 𝓛, ∀ B ∈ 𝓛, A.card = n + 1 → B.card = n + 1 → ∃ x ∈ A, x ∈ B := by
  obtain ⟨P, hP, L1, h1, L2, h2, h12, R1, R2, hc1, hd1, hc2, hd2, rfl⟩ := h
  set 𝓛 := (P.erase L1).erase L2 ∪ R1 ∪ R2 with h𝓛
  have hPd := hP.2.1
  have hmem : ∀ M, M ∈ 𝓛 ↔ (M ≠ L2 ∧ M ≠ L1 ∧ M ∈ P) ∨ M ∈ R1 ∨ M ∈ R2 := by
    intro M
    simp only [h𝓛, mem_union, mem_erase, or_assoc]
  have hlt1 : ∀ M ∈ R1, M.card < n + 1 := fun M hM =>
    hP.2.2 L1 h1 ▸ card_lt_of_replacement hd1 (by omega) hM
  have hlt2 : ∀ M ∈ R2, M.card < n + 1 := fun M hM =>
    hP.2.2 L2 h2 ▸ card_lt_of_replacement hd2 (by omega) hM
  have hdes : IsTwoDesignOn univ 𝓛 := by
    refine ⟨fun M hM => ⟨subset_univ _, ?_⟩, fun x _ y _ hxy => ?_⟩
    · rcases (hmem M).1 hM with hM | hM | hM
      exacts [hPd.two hM.2.2, hd1.two hM, hd2.two hM]
    obtain ⟨l, hl, hx, hy⟩ := hPd.line (mem_univ x) (mem_univ y) hxy
    -- a replacement line through `x` and `y` forces `l` to be the broken line
    have hrep : ∀ L ∈ P, ∀ R : LineFamily n, IsTwoDesignOn L R → ∀ M ∈ R, x ∈ M → y ∈ M →
        l = L := fun L hL R hR M hM a b =>
      hPd.eq_of_mem hl hL hxy hx hy (hR.sub hM a) (hR.sub hM b)
    have hbroken : ∀ L ∈ P, ∀ L' ∈ P, L ≠ L' → ∀ R R' : LineFamily n, IsTwoDesignOn L R →
        IsTwoDesignOn L' R' → l = L → (∀ M, M ∈ R → M ∈ 𝓛) → (L = L1 ∨ L = L2) →
        (∀ M ∈ 𝓛, M ∈ R ∨ M ∈ R' ∨ (M ∈ P ∧ M ≠ L)) →
        ∃! M, M ∈ 𝓛 ∧ x ∈ M ∧ y ∈ M := by
      intro L hL L' hL' hne R R' hR hR' e hsub _ hsplit
      obtain ⟨M, hM, a, b⟩ := hR.line (e ▸ hx) (e ▸ hy) hxy
      refine ⟨M, ⟨hsub M hM, a, b⟩, ?_⟩
      rintro N ⟨hN, c, d⟩
      rcases hsplit N hN with hN | hN | ⟨hN, hNL⟩
      · exact hR.eq_of_mem hN hM hxy c d a b
      · exact absurd (e.symm.trans (hrep L' hL' R' hR' N hN c d)) hne
      · exact absurd ((hPd.eq_of_mem hN hl hxy c d hx hy).trans e) hNL
    by_cases e1 : l = L1
    · refine hbroken L1 h1 L2 h2 h12 R1 R2 hd1 hd2 e1
        (fun M hM => (hmem M).2 (Or.inr (Or.inl hM))) (Or.inl rfl) fun M hM => ?_
      rcases (hmem M).1 hM with hM | hM | hM
      exacts [Or.inr (Or.inr ⟨hM.2.2, hM.2.1⟩), Or.inl hM, Or.inr (Or.inl hM)]
    by_cases e2 : l = L2
    · refine hbroken L2 h2 L1 h1 h12.symm R2 R1 hd2 hd1 e2
        (fun M hM => (hmem M).2 (Or.inr (Or.inr hM))) (Or.inr rfl) fun M hM => ?_
      rcases (hmem M).1 hM with hM | hM | hM
      exacts [Or.inr (Or.inr ⟨hM.2.2, hM.1⟩), Or.inr (Or.inl hM), Or.inl hM]
    refine ⟨l, ⟨(hmem l).2 (Or.inl ⟨e2, e1, hl⟩), hx, hy⟩, ?_⟩
    rintro N ⟨hN, c, d⟩
    rcases (hmem N).1 hN with hN | hN | hN
    · exact hPd.eq_of_mem hN.2.2 hl hxy c d hx hy
    · exact absurd (hrep L1 h1 R1 hd1 N hN c d) e1
    · exact absurd (hrep L2 h2 R2 hd2 N hN c d) e2
  have hPc := hP.isPlane.card_lines
  have hfull : ∀ M ∈ 𝓛, M.card = n + 1 → M ∈ (P.erase L1).erase L2 := by
    intro M hM hc
    rcases (hmem M).1 hM with hM | hM | hM
    · exact mem_erase.2 ⟨hM.1, mem_erase.2 ⟨hM.2.1, hM.2.2⟩⟩
    · have := hlt1 M hM
      omega
    · have := hlt2 M hM
      omega
  have hfilter : 𝓛.filter (fun M => M.card = n + 1) = (P.erase L1).erase L2 := by
    refine Subset.antisymm (fun M hM => ?_) fun M hM => ?_
    · exact hfull M (mem_filter.1 hM).1 (mem_filter.1 hM).2
    · have hM' := mem_erase.1 hM
      have hM'' := mem_erase.1 hM'.2
      exact mem_filter.2 ⟨(hmem M).2 (Or.inl ⟨hM'.1, hM''.1, hM''.2⟩), hP.2.2 M hM''.2⟩
  have herase : ((P.erase L1).erase L2).card + 2 = n ^ 2 + n + 1 := by
    have h3 : L2 ∈ P.erase L1 := mem_erase.2 ⟨h12.symm, h2⟩
    have := card_erase_add_one h3
    have := card_erase_add_one h1
    omega
  have hcard : 𝓛.card = n ^ 2 + 3 * n + 1 := by
    have d1 : Disjoint ((P.erase L1).erase L2) R1 := by
      refine disjoint_left.2 fun M hM hR => ?_
      have := hlt1 M hR
      have := hP.2.2 M (mem_erase.1 (mem_erase.1 hM).2).2
      omega
    have d2 : Disjoint ((P.erase L1).erase L2 ∪ R1) R2 := by
      refine disjoint_left.2 fun M hM hR => ?_
      rcases mem_union.1 hM with hM | hM
      · have := hlt2 M hR
        have := hP.2.2 M (mem_erase.1 (mem_erase.1 hM).2).2
        omega
      · have h3 := card_le_card (subset_inter (hd1.sub hM) (hd2.sub hR))
        have h4 := hPd.inter_le_one h1 h2 h12
        have := hd1.two hM
        omega
    rw [h𝓛, card_union_of_disjoint d2, card_union_of_disjoint d1, hc1, hc2]
    omega
  have hmax : ∀ M ∈ 𝓛, M.card ≤ n + 1 := by
    intro M hM
    rcases (hmem M).1 hM with hM | hM | hM
    exacts [(hP.2.2 M hM.2.2).le, (hlt1 M hM).le, (hlt2 M hM).le]
  have hsq : n + 3 ≤ n ^ 2 + n := by
    have : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
    rw [sq]; omega
  refine ⟨hdes, hcard, ?_, ?_, ?_, fun A hA B hB a b => ?_⟩
  · rintro ⟨-, L, hL, hLc⟩
    have := hmax L hL
    omega
  · rintro ⟨-, -, hall⟩
    obtain ⟨M, hM⟩ := card_pos.1 (show 0 < R1.card by omega)
    have := hall M ((hmem M).2 (Or.inr (Or.inl hM)))
    have := hlt1 M hM
    omega
  · rintro ⟨P', hP', L', hL', R, -, -, e⟩
    have h3 : P'.erase L' ⊆ 𝓛.filter fun M => M.card = n + 1 := fun M hM =>
      mem_filter.2 ⟨by rw [e]; exact mem_union_left _ hM, hP'.2.2 M (mem_erase.1 hM).2⟩
    have h4 := card_le_card h3
    rw [hfilter, card_erase_of_mem hL', hP'.isPlane.card_lines] at h4
    omega
  · exact hP.isPlane.meet (mem_erase.1 (mem_erase.1 (hfull A hA a)).2).2
      (mem_erase.1 (mem_erase.1 (hfull B hB b)).2).2

/-- A plane deletion is a linear space with `n² + 3n + 1` lines which is not exceptional. -/
lemma planeDeletion_spec {𝓛 : LineFamily n} (hn : 3 ≤ n) (h : IsPlaneDeletion n 𝓛) :
    IsTwoDesignOn univ 𝓛 ∧ 𝓛.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil 𝓛 ∧
      ¬ IsProjectivePlane n 𝓛 ∧ ¬ IsOneLineBreak n 𝓛 := by
  obtain ⟨P, hP, φ, M1, h1, M2, h2, h12, c1, c2, rfl⟩ := h
  have hPl := hP.isPlane
  have hPd := hP.2.1
  set 𝓛 := (P.image (trace φ)).filter fun L => 2 ≤ L.card with h𝓛
  have hdes : IsTwoDesignOn univ 𝓛 := trace_design hPd φ φ.injective
  set D : Finset (Fin ((n + 1) ^ 2 + (n + 1) + 1)) := (univ.image φ)ᶜ with hD
  have hDc : D.card = 2 * (n + 1) := by
    rw [hD, card_compl, card_image_of_injective _ φ.injective, card_univ, Fintype.card_fin,
      Fintype.card_fin]
    have e : (n + 1) ^ 2 + (n + 1) + 1 = n ^ 2 + n + 1 + 2 * (n + 1) := by ring
    omega
  -- the trace of a line loses its deleted points
  have htr : ∀ M : Finset (Fin ((n + 1) ^ 2 + (n + 1) + 1)),
      (trace φ M).card + (M ∩ D).card = M.card := by
    intro M
    have e1 : (trace φ M).image φ = M \ D := by
      ext p
      simp only [mem_image, trace, mem_filter, mem_univ, true_and, mem_sdiff, hD, mem_compl,
        not_not]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨hx, x, rfl⟩
      · rintro ⟨hp, x, rfl⟩
        exact ⟨x, hp, rfl⟩
    rw [← card_image_of_injective _ φ.injective, e1, card_sdiff_add_card_inter]
  obtain ⟨c, hc1, hc2⟩ := hPl.meet h1 h2
  have hinter : M1 ∩ M2 = {c} := by
    have := hPd.inter_le_one h1 h2 h12
    exact eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hc1, hc2⟩,
      fun x hx => card_le_one.1 this x hx c (mem_inter.2 ⟨hc1, hc2⟩)⟩
  set E := D \ (M1 ∪ M2) with hE
  have hU : ((M1 ∪ M2) ∩ D).card + E.card = 2 * (n + 1) := by
    rw [hE, inter_comm, add_comm, card_sdiff_add_card_inter, hDc]
  have hUc : (M1 ∪ M2).card = 2 * (n + 1) + 1 := by
    have := card_union_add_card_inter M1 M2
    rw [hinter, card_singleton, hPl.size M1 h1, hPl.size M2 h2] at this
    omega
  have hUtr : (trace φ (M1 ∪ M2)).card ≤ 2 := by
    have : trace φ (M1 ∪ M2) = trace φ M1 ∪ trace φ M2 := by
      ext x; simp [trace]
    rw [this]
    exact (card_union_le _ _).trans (add_le_add c1 c2)
  have hE1 : E.card ≤ 1 := by
    have := htr (M1 ∪ M2)
    omega
  have hND : ∀ N : Finset _, N ∩ D ⊆ (N ∩ M1) ∪ (N ∩ M2) ∪ (N ∩ E) := by
    intro N p hp
    rw [mem_inter] at hp
    simp only [mem_union, mem_inter, hE, mem_sdiff, hp.1, hp.2, true_and]
    tauto
  have hlong : ∀ N ∈ P, N ≠ M1 → N ≠ M2 → 2 ≤ (trace φ N).card := by
    intro N hN hN1 hN2
    have h3 := card_le_card (hND N)
    have h4 := card_union_le ((N ∩ M1) ∪ (N ∩ M2)) (N ∩ E)
    have h5 := card_union_le (N ∩ M1) (N ∩ M2)
    have h6 := hPd.inter_le_one hN h1 hN1
    have h7 := hPd.inter_le_one hN h2 hN2
    have h8 := (card_le_card (inter_subset_right : N ∩ E ⊆ E)).trans hE1
    have h9 := htr N
    rw [hPl.size N hN] at h9
    omega
  have h𝓛eq : 𝓛 = ((P.erase M1).erase M2).image (trace φ) := by
    ext L
    rw [h𝓛, mem_filter, mem_image, mem_image]
    constructor
    · rintro ⟨⟨N, hN, rfl⟩, h2'⟩
      refine ⟨N, mem_erase.2 ⟨fun e => ?_, mem_erase.2 ⟨fun e => ?_, hN⟩⟩, rfl⟩
      · rw [e] at h2'; omega
      · rw [e] at h2'; omega
    · rintro ⟨N, hN, rfl⟩
      rw [mem_erase, mem_erase] at hN
      exact ⟨⟨N, hN.2.2, rfl⟩, hlong N hN.2.2 hN.2.1 hN.1⟩
  have hcard : 𝓛.card = n ^ 2 + 3 * n + 1 := by
    rw [h𝓛eq, card_image_of_injOn]
    · have h3 : M2 ∈ P.erase M1 := mem_erase.2 ⟨h12.symm, h2⟩
      have := card_erase_add_one h3
      have := card_erase_add_one h1
      have := hPl.card_lines
      have e : (n + 1) ^ 2 + (n + 1) + 1 = n ^ 2 + 3 * n + 1 + 2 := by ring
      omega
    · intro N hN N' hN' e
      rw [mem_coe, mem_erase, mem_erase] at hN hN'
      obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 (hlong N hN.2.2 hN.2.1 hN.1)
      have hx' := e ▸ hx
      have hy' := e ▸ hy
      exact hPd.eq_of_mem hN.2.2 hN'.2.2 (φ.injective.ne hxy) (mem_filter.1 hx).2
        (mem_filter.1 hy).2 (mem_filter.1 hx').2 (mem_filter.1 hy').2
  have hsize : ∀ L ∈ 𝓛, L.card ≤ n + 2 := by
    intro L hL
    obtain ⟨N, hN, rfl⟩ := mem_image.1 (mem_filter.1 hL).1
    have := htr N
    rw [hPl.size N hN] at this
    omega
  have hsq : n + 3 ≤ n ^ 2 + n := by
    have : 3 * 3 ≤ n * n := Nat.mul_le_mul hn hn
    rw [sq]; omega
  refine ⟨hdes, hcard, ?_, ?_, fun hbreak => ?_⟩
  · rintro ⟨-, L, hL, hLc⟩
    have := hsize L hL
    omega
  · intro hpl
    have := hpl.isPlane.card_lines
    omega
  · obtain ⟨hmax, hmeet⟩ := oneLineBreak_lines hbreak
    have hmemL : ∀ N ∈ P, N ≠ M1 → N ≠ M2 → trace φ N ∈ 𝓛 := fun N hN a b =>
      mem_filter.2 ⟨mem_image_of_mem _ hN, hlong N hN a b⟩
    set T := ((thru P c).erase M1).erase M2 with hT
    have hTc : T.card = n := by
      have a : M1 ∈ thru P c := mem_thru.2 ⟨h1, hc1⟩
      have b : M2 ∈ (thru P c).erase M1 := mem_erase.2 ⟨h12.symm, mem_thru.2 ⟨h2, hc2⟩⟩
      have := card_erase_add_one b
      have := card_erase_add_one a
      have := hPl.deg c
      rw [hT]; omega
    have hTm : ∀ N ∈ T, N ∈ P ∧ c ∈ N ∧ N ≠ M1 ∧ N ≠ M2 := by
      intro N hN
      rw [hT, mem_erase, mem_erase, mem_thru] at hN
      exact ⟨hN.2.2.1, hN.2.2.2, hN.2.1, hN.1⟩
    -- away from `c` a line through `c` meets neither `M1` nor `M2`
    have hsmall : ∀ N ∈ T, N ∩ D ⊆ {c} ∪ (N ∩ E) := by
      intro N hN p hp
      obtain ⟨hNP, hcN, hN1, hN2⟩ := hTm N hN
      have key : ∀ M ∈ P, N ≠ M → c ∈ M → p ∈ N → p ∈ M → p = c := fun M hM hne hcM a b =>
        card_le_one.1 (hPd.inter_le_one hNP hM hne) p (mem_inter.2 ⟨a, b⟩) c
          (mem_inter.2 ⟨hcN, hcM⟩)
      have hpN := (mem_inter.1 hp).1
      rcases mem_union.1 (hND N hp) with h3 | h3
      · rcases mem_union.1 h3 with h3 | h3
        · exact mem_union_left _ (mem_singleton.2 (key M1 h1 hN1 hc1 hpN (mem_inter.1 h3).2))
        · exact mem_union_left _ (mem_singleton.2 (key M2 h2 hN2 hc2 hpN (mem_inter.1 h3).2))
      · exact mem_union_right _ h3
    by_cases hcD : c ∈ D
    swap
    · -- `c` survives: the lines through it are complete
      have hE0 : E = ∅ := by
        have h3 : (trace φ (M1 ∪ M2)).card ≤ 1 := by
          have key : ∀ M, c ∈ M → (trace φ M).card ≤ 1 → ∀ x ∈ trace φ M, φ x = c := by
            intro M hcM hM x hx
            obtain ⟨y, hy⟩ : ∃ y, φ y = c := by
              rw [hD, mem_compl, not_not, mem_image] at hcD
              obtain ⟨y, -, hy⟩ := hcD
              exact ⟨y, hy⟩
            have hym : y ∈ trace φ M := mem_filter.2 ⟨mem_univ _, hy ▸ hcM⟩
            rw [card_le_one.1 hM x hx y hym, hy]
          refine card_le_one.2 fun x hx z hz => φ.injective ?_
          have val : ∀ x ∈ trace φ (M1 ∪ M2), φ x = c := by
            intro x hx
            rcases mem_union.1 (mem_filter.1 hx).2 with h | h
            · exact key M1 hc1 c1 x (mem_filter.2 ⟨mem_univ _, h⟩)
            · exact key M2 hc2 c2 x (mem_filter.2 ⟨mem_univ _, h⟩)
          rw [val x hx, val z hz]
        have := htr (M1 ∪ M2)
        have : E.card = 0 := by
          have h4 : ((M1 ∪ M2) ∩ D).card ≤ 2 * (n + 1) := by omega
          omega
        exact card_eq_zero.1 this
      obtain ⟨N, hN⟩ := card_pos.1 (show 0 < T.card by omega)
      obtain ⟨hNP, hcN, hN1, hN2⟩ := hTm N hN
      have h3 : N ∩ D = ∅ := by
        refine eq_empty_of_forall_notMem fun p hp => ?_
        have h4 := hsmall N hN hp
        rw [hE0, inter_empty, union_empty, mem_singleton] at h4
        exact hcD (h4 ▸ (mem_inter.1 hp).2)
      have h5 := htr N
      rw [h3, card_empty, hPl.size N hNP] at h5
      have := hmax _ (hmemL N hNP hN1 hN2)
      omega
    · -- `c` is deleted: two disjoint lines of size `n + 1`
      have hge : ∀ N ∈ T, n + 1 - (N ∩ E).card ≤ (trace φ N).card := by
        intro N hN
        have h3 := (card_le_card (hsmall N hN)).trans (card_union_le _ _)
        rw [card_singleton] at h3
        have h4 := htr N
        rw [hPl.size N (hTm N hN).1] at h4
        omega
      have hle : ∀ N ∈ T, (trace φ N).card ≤ n + 1 := by
        intro N hN
        have h4 := htr N
        rw [hPl.size N (hTm N hN).1] at h4
        have : 0 < (N ∩ D).card := card_pos.2 ⟨c, mem_inter.2 ⟨(hTm N hN).2.1, hcD⟩⟩
        omega
      have hcE : c ∉ E := fun h => (mem_sdiff.1 h).2 (mem_union_left _ hc1)
      have hTE : (T.filter fun N => ¬ Disjoint N E).card ≤ 1 := by
        refine card_le_one.2 fun N hN N' hN' => ?_
        rw [mem_filter, not_disjoint_iff] at hN hN'
        obtain ⟨hNT, e, heN, heE⟩ := hN
        obtain ⟨hNT', e', heN', heE'⟩ := hN'
        rw [card_le_one.1 hE1 e' heE' e heE] at heN'
        exact hPd.eq_of_mem (hTm N hNT).1 (hTm N' hNT').1 (show c ≠ e from fun a => hcE (a ▸ heE))
          (hTm N hNT).2.1 heN (hTm N' hNT').2.1 heN'
      have h2T : 1 < (T.filter fun N => Disjoint N E).card := by
        have := card_filter_add_card_filter_not (s := T) (fun N => Disjoint N E)
        omega
      obtain ⟨N, hN, N', hN', hne⟩ := one_lt_card.1 h2T
      rw [mem_filter] at hN hN'
      have hfull : ∀ N ∈ T, Disjoint N E → (trace φ N).card = n + 1 := by
        intro N hN hd
        have h3 := hge N hN
        rw [disjoint_iff_inter_eq_empty.1 hd, card_empty] at h3
        have := hle N hN
        omega
      obtain ⟨x, hx, hx'⟩ := hmeet _ (hmemL N (hTm N hN.1).1 (hTm N hN.1).2.2.1
        (hTm N hN.1).2.2.2) _ (hmemL N' (hTm N' hN'.1).1 (hTm N' hN'.1).2.2.1
        (hTm N' hN'.1).2.2.2) (hfull N hN.1 hN.2) (hfull N' hN'.1 hN'.2)
      have h3 : φ x = c := card_le_one.1
        (hPd.inter_le_one (hTm N hN.1).1 (hTm N' hN'.1).1 hne) _
        (mem_inter.2 ⟨(mem_filter.1 hx).2, (mem_filter.1 hx').2⟩) _
        (mem_inter.2 ⟨(hTm N hN.1).2.1, (hTm N' hN'.1).2.1⟩)
      rw [hD, mem_compl] at hcD
      exact hcD (mem_image.2 ⟨x, mem_univ _, h3⟩)

/-- A projective plane of order `n + 1` gives a deletion with two disjoint lines of size
`n + 1`. -/
lemma exists_deletion (hn : 3 ≤ n) {P : LineFamily (n + 1)} (hP : IsProjectivePlane (n + 1) P) :
    ∃ 𝓛 : LineFamily n, IsPlaneDeletion n 𝓛 ∧
      ∃ A ∈ 𝓛, ∃ B ∈ 𝓛, A ≠ B ∧ A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B := by
  have hPl := hP.isPlane
  have hPd := hP.2.1
  have hPc : 2 ≤ P.card := by
    rw [hPl.card_lines]
    have : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    omega
  obtain ⟨M1, h1, M2, h2, h12⟩ := one_lt_card.1 hPc
  obtain ⟨c, hc1, hc2⟩ := hPl.meet h1 h2
  obtain ⟨e, he2, hec⟩ := exists_mem_ne (show 1 < M2.card by rw [hPl.size M2 h2]; omega) c
  have he1 : e ∉ M1 := fun he => h12 (hPd.eq_of_mem h1 h2 hec he hc1 he2 hc2)
  set D := M1 ∪ M2.erase e with hD
  have hDc : D.card = 2 * (n + 1) := by
    have h3 : M1 ∩ M2.erase e = {c} := by
      refine eq_singleton_iff_unique_mem.2 ⟨mem_inter.2 ⟨hc1, mem_erase.2 ⟨hec.symm, hc2⟩⟩,
        fun x hx => ?_⟩
      rw [mem_inter, mem_erase] at hx
      exact card_le_one.1 (hPd.inter_le_one h1 h2 h12) x (mem_inter.2 ⟨hx.1, hx.2.2⟩) c
        (mem_inter.2 ⟨hc1, hc2⟩)
    have h4 := card_union_add_card_inter M1 (M2.erase e)
    rw [h3, card_singleton, card_erase_of_mem he2, hPl.size M1 h1, hPl.size M2 h2, ← hD] at h4
    omega
  have hcompl : Dᶜ.card = n ^ 2 + n + 1 := by
    rw [card_compl, hDc, Fintype.card_fin]
    have e : (n + 1) ^ 2 + (n + 1) + 1 = n ^ 2 + n + 1 + 2 * (n + 1) := by ring
    omega
  let g := Dᶜ.equivFinOfCardEq hcompl
  set φ : Fin (n ^ 2 + n + 1) ↪ Fin ((n + 1) ^ 2 + (n + 1) + 1) :=
    ⟨fun i => (g.symm i).1, fun i j h => g.symm.injective (Subtype.ext h)⟩ with hφ
  have hφD : ∀ x, φ x ∉ D := fun x => mem_compl.1 (g.symm x).2
  have hsurj : ∀ p, p ∉ D → ∃ x, φ x = p := fun p hp =>
    ⟨g ⟨p, mem_compl.2 hp⟩, congrArg Subtype.val (g.symm_apply_apply _)⟩
  have htr1 : (trace φ M1).card ≤ 1 := by
    have : trace φ M1 = ∅ := filter_eq_empty_iff.2 fun x _ hx =>
      hφD x (mem_union_left _ hx)
    simp [this]
  have htr2 : (trace φ M2).card ≤ 1 := by
    refine card_le_one.2 fun x hx y hy => φ.injective ?_
    have key : ∀ x ∈ trace φ M2, φ x = e := by
      intro x hx
      by_contra hne
      exact hφD x (mem_union_right _ (mem_erase.2 ⟨hne, (mem_filter.1 hx).2⟩))
    rw [key x hx, key y hy]
  refine ⟨(P.image (trace φ)).filter fun L => 2 ≤ L.card,
    ⟨P, hP, φ, M1, h1, M2, h2, h12, htr1, htr2, rfl⟩, ?_⟩
  -- the other lines through `c` lose exactly `c`
  set T := ((thru P c).erase M1).erase M2 with hT
  have hTc : 1 < T.card := by
    have a : M1 ∈ thru P c := mem_thru.2 ⟨h1, hc1⟩
    have b : M2 ∈ (thru P c).erase M1 := mem_erase.2 ⟨h12.symm, mem_thru.2 ⟨h2, hc2⟩⟩
    have := card_erase_add_one b
    have := card_erase_add_one a
    have := hPl.deg c
    rw [hT]; omega
  have hTm : ∀ N ∈ T, N ∈ P ∧ c ∈ N ∧ N ≠ M1 ∧ N ≠ M2 := by
    intro N hN
    rw [hT, mem_erase, mem_erase, mem_thru] at hN
    exact ⟨hN.2.2.1, hN.2.2.2, hN.2.1, hN.1⟩
  have hfull : ∀ N ∈ T, (trace φ N).card = n + 1 := by
    intro N hN
    obtain ⟨hNP, hcN, hN1, hN2⟩ := hTm N hN
    have e1 : (trace φ N).image φ = N.erase c := by
      ext p
      rw [mem_image, mem_erase]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨fun a => hφD x (a ▸ mem_union_left _ hc1), (mem_filter.1 hx).2⟩
      · rintro ⟨hpc, hpN⟩
        have key : ∀ M ∈ P, N ≠ M → c ∈ M → p ∉ M := fun M hM hne hcM hpM =>
          hne (hPd.eq_of_mem hNP hM hpc hpN hcN hpM hcM)
        have hpD : p ∉ D := by
          rw [hD, mem_union, mem_erase, not_or]
          exact ⟨key M1 h1 hN1 hc1, fun a => key M2 h2 hN2 hc2 a.2⟩
        obtain ⟨x, hx⟩ := hsurj p hpD
        exact ⟨x, mem_filter.2 ⟨mem_univ _, hx ▸ hpN⟩, hx⟩
    rw [← card_image_of_injective _ φ.injective, e1, card_erase_of_mem hcN, hPl.size N hNP]
    rfl
  have hmemL : ∀ N ∈ T, trace φ N ∈ (P.image (trace φ)).filter fun L => 2 ≤ L.card := by
    intro N hN
    refine mem_filter.2 ⟨mem_image_of_mem _ (hTm N hN).1, ?_⟩
    rw [hfull N hN]; omega
  obtain ⟨N, hN, N', hN', hne⟩ := one_lt_card.1 hTc
  have hdisj : Disjoint (trace φ N) (trace φ N') := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have h3 : φ x = c := card_le_one.1
      (hPd.inter_le_one (hTm N hN).1 (hTm N' hN').1 hne) _
      (mem_inter.2 ⟨(mem_filter.1 hx).2, (mem_filter.1 hx').2⟩) _
      (mem_inter.2 ⟨(hTm N hN).2.1, (hTm N' hN').2.1⟩)
    exact hφD x (h3 ▸ mem_union_left _ hc1)
  refine ⟨_, hmemL N hN, _, hmemL N' hN', fun a => ?_, hfull N hN, hfull N' hN', hdisj⟩
  rw [a, disjoint_self, bot_eq_empty] at hdisj
  have := hfull N' hN'
  rw [hdisj, card_empty] at this
  omega

/-- A near pencil on a set of at least three points, with as many lines as points. -/
lemma exists_nearPencil {S : Finset (Fin (n ^ 2 + n + 1))} (hS : 3 ≤ S.card) :
    ∃ R : LineFamily n, R.card = S.card ∧ IsTwoDesignOn S R := by
  obtain ⟨p, hp⟩ := card_pos.1 (show 0 < S.card by omega)
  have hTc : (S.erase p).card + 1 = S.card := card_erase_add_one hp
  set T := S.erase p with hT
  have hpT : p ∉ T := notMem_erase _ _
  have hTm : ∀ x, x ∈ S → x ≠ p → x ∈ T := fun x hx hxp => mem_erase.2 ⟨hxp, hx⟩
  have hTS : T ⊆ S := erase_subset _ _
  set R : LineFamily n := insert T (T.image fun x => {p, x}) with hR
  have hmem : ∀ M, M ∈ R ↔ M = T ∨ ∃ x ∈ T, {p, x} = M := by
    intro M; rw [hR, mem_insert, mem_image]
  have hne : ∀ x ∈ T, p ≠ x := fun x hx e => hpT (e ▸ hx)
  have hTn : T ∉ T.image fun x => ({p, x} : Finset _) := by
    intro h
    obtain ⟨x, hx, e⟩ := mem_image.1 h
    exact hpT (e ▸ mem_insert_self _ _)
  refine ⟨R, ?_, ⟨fun M hM => ?_, fun x hx y hy hxy => ?_⟩⟩
  · rw [hR, card_insert_of_notMem hTn, card_image_of_injOn, hTc]
    intro x hx y _ e
    have : x ∈ ({p, y} : Finset _) := by
      rw [← show ({p, x} : Finset _) = {p, y} from e]
      exact mem_insert_of_mem (mem_singleton_self x)
    rcases mem_insert.1 this with h | h
    exacts [absurd h.symm (hne x hx), mem_singleton.1 h]
  · rcases (hmem M).1 hM with rfl | ⟨x, hx, rfl⟩
    · exact ⟨hTS, by omega⟩
    · exact ⟨insert_subset hp (singleton_subset_iff.2 (hTS hx)),
        by rw [card_pair (hne x hx)]⟩
  have hpair : ∀ z ∈ S, z ≠ p → ∃! M, M ∈ R ∧ p ∈ M ∧ z ∈ M := by
    intro z hz hzp
    refine ⟨{p, z}, ⟨(hmem _).2 (Or.inr ⟨z, hTm z hz hzp, rfl⟩), mem_insert_self _ _,
      mem_insert_of_mem (mem_singleton_self _)⟩, ?_⟩
    rintro M ⟨hM, hpM, hzM⟩
    rcases (hmem M).1 hM with rfl | ⟨w, -, rfl⟩
    · exact absurd hpM hpT
    · rw [mem_insert, mem_singleton] at hzM
      rw [hzM.resolve_left hzp]
  by_cases hxp : x = p
  · subst hxp
    exact hpair y hy (Ne.symm hxy)
  by_cases hyp : y = p
  · subst hyp
    obtain ⟨M, ⟨h1, h2, h3⟩, h4⟩ := hpair x hx hxp
    exact ⟨M, ⟨h1, h3, h2⟩, fun N hN => h4 N ⟨hN.1, hN.2.2, hN.2.1⟩⟩
  refine ⟨T, ⟨(hmem _).2 (Or.inl rfl), hTm x hx hxp, hTm y hy hyp⟩, ?_⟩
  rintro M ⟨hM, hxM, hyM⟩
  rcases (hmem M).1 hM with rfl | ⟨w, -, rfl⟩
  · rfl
  rw [mem_insert, mem_singleton] at hxM hyM
  exact absurd ((hxM.resolve_left hxp).trans (hyM.resolve_left hyp).symm) hxy

/-- **Theorem 2.** For `n ≥ 5` the linear spaces with `n² + 3n + 1` lines outside the three
exceptions are exactly construction A (`IsTwoLineBreak`) and the plane deletions
(`IsPlaneDeletion`), the form taken here by constructions B and C. -/
theorem equality_iff (n : ℕ) (hn : 5 ≤ n) (lines : LineFamily n) :
    (IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧ ¬ IsNearPencil lines ∧
        ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      IsTwoLineBreak n lines ∨ IsPlaneDeletion n lines := by
  constructor
  · rintro ⟨h, hb, hnear, hplane, hbreak⟩
    have hmarks : HasMarks lines → IsTwoLineBreak n lines ∨ IsPlaneDeletion n lines :=
      fun hm => Or.inr (planeDeletion_of_marks hn h hb hm)
    by_cases hlong : ∃ L ∈ lines, L.card = n + 2
    · obtain ⟨L, hL, hLc⟩ := hlong
      rcases hub_or_marks_of_long hn h hb hnear hL hLc with hh | hm
      exacts [Or.inr (planeDeletion_of_hub hn h hb hh), hmarks hm]
    have hmax : ∀ L ∈ lines, L.card ≤ n + 1 := by
      intro L hL
      have h1 := (line_le (by omega) h (by omega) hnear hb.le hL).1
      have h2 : L.card ≠ n + 2 := fun c => hlong ⟨L, hL, c⟩
      omega
    by_cases hR : (regular lines).card ≤ 2
    · exact hmarks (marks_of_few_regular hn h hb hmax hR)
    rcases three_regular (by omega) h hb.le (Or.inl (by omega)) hmax (by omega) with c | c | c
    exacts [absurd c hplane, absurd c hbreak, Or.inl c.1]
  · rintro (h | h)
    · obtain ⟨a, b, c, d, e, -⟩ := twoLineBreak_spec (by omega) h
      exact ⟨a, b, c, d, e⟩
    · exact planeDeletion_spec (by omega) h

/-- For `n ≥ 5`, the bound is attained outside the three exceptions if and only if there is a
projective plane of order `n` or `n + 1`. -/
theorem equality_possible_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧ lines.card = n ^ 2 + 3 * n + 1 ∧
        ¬ IsNearPencil lines ∧ ¬ IsProjectivePlane n lines ∧ ¬ IsOneLineBreak n lines) ↔
      (∃ plane : LineFamily n, IsProjectivePlane n plane) ∨
        ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane := by
  constructor
  · rintro ⟨lines, h⟩
    rcases (equality_iff n hn lines).1 h with ⟨P, hP, -⟩ | ⟨P, hP, -⟩
    exacts [Or.inl ⟨P, hP⟩, Or.inr ⟨P, hP⟩]
  · rintro (⟨P, hP⟩ | ⟨P, hP⟩)
    · have hPc : 2 ≤ P.card := by rw [hP.isPlane.card_lines]; omega
      obtain ⟨L1, h1, L2, h2, h12⟩ := one_lt_card.1 hPc
      obtain ⟨R1, c1, d1⟩ := exists_nearPencil (S := L1) (by rw [hP.2.2 L1 h1]; omega)
      obtain ⟨R2, c2, d2⟩ := exists_nearPencil (S := L2) (by rw [hP.2.2 L2 h2]; omega)
      refine ⟨_, (equality_iff n hn _).2 (Or.inl ⟨P, hP, L1, h1, L2, h2, h12, R1, R2,
        c1.trans (hP.2.2 L1 h1), d1, c2.trans (hP.2.2 L2 h2), d2, rfl⟩)⟩
    · obtain ⟨𝓛, h, -⟩ := exists_deletion (by omega) hP
      exact ⟨𝓛, (equality_iff n hn 𝓛).2 (Or.inr h)⟩

/-! ## Two disjoint lines of size `n + 1` -/

/-- With two disjoint lines of size `n + 1` the bound of Theorem 1 holds for every `n ≥ 3`. -/
theorem disjoint_line_bound (n : ℕ) (hn : 3 ≤ n) (lines : LineFamily n)
    (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines) (hB : B ∈ lines)
    (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 1 ≤ lines.card := by
  have hno : ¬ ∃ x ∈ A, x ∈ B := fun ⟨x, a, b⟩ => disjoint_left.1 hAB a b
  have hne : A ≠ B := by
    rintro rfl
    rw [disjoint_self, bot_eq_empty] at hAB
    rw [hAB, card_empty] at hAc
    omega
  refine line_bound n hn lines hdesign (one_lt_card.2 ⟨A, hA, B, hB, hne⟩) ?_ ?_ ?_
  · exact fun h => hno (nearPencil_meet h hA hB (by omega) (by omega))
  · exact fun h => hno (h.isPlane.meet hA hB)
  · exact fun h => hno ((oneLineBreak_lines h).2 A hA B hB hAc hBc)

/-- For `n ≥ 5`, the disjoint-line minimum equals `n² + 3n + 1` exactly when there is a
projective plane of order `n + 1`. -/
theorem disjoint_equality_iff (n : ℕ) (hn : 5 ≤ n) :
    (∃ lines : LineFamily n, IsTwoDesignOn univ lines ∧
      lines.card = n ^ 2 + 3 * n + 1 ∧
      ∃ A ∈ lines, ∃ B ∈ lines,
        A ≠ B ∧ A.card = n + 1 ∧ B.card = n + 1 ∧ Disjoint A B) ↔
    (∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane) := by
  constructor
  · rintro ⟨lines, h, hb, A, hA, B, hB, hne, hAc, hBc, hAB⟩
    have hno : ¬ ∃ x ∈ A, x ∈ B := fun ⟨x, a, b⟩ => disjoint_left.1 hAB a b
    have hex := (equality_iff n hn lines).1 ⟨h, hb,
      fun c => hno (nearPencil_meet c hA hB (by omega) (by omega)),
      fun c => hno (c.isPlane.meet hA hB),
      fun c => hno ((oneLineBreak_lines c).2 A hA B hB hAc hBc)⟩
    rcases hex with c | ⟨P, hP, -⟩
    · exact absurd ((twoLineBreak_spec (by omega) c).2.2.2.2.2 A hA B hB hAc hBc) hno
    · exact ⟨P, hP⟩
  · rintro ⟨P, hP⟩
    obtain ⟨𝓛, h, hAB⟩ := exists_deletion (by omega) hP
    obtain ⟨a, b, -⟩ := planeDeletion_spec (by omega) h
    exact ⟨𝓛, a, b, hAB⟩

/-- Without a projective plane of order `n + 1`, `n ≥ 5`, two disjoint lines of size `n + 1`
force at least `n² + 3n + 2` lines. -/
theorem disjoint_line_bound_of_no_plane (n : ℕ) (hn : 5 ≤ n)
    (hno : ¬ ∃ plane : LineFamily (n + 1), IsProjectivePlane (n + 1) plane)
    (lines : LineFamily n) (hdesign : IsTwoDesignOn univ lines) {A B} (hA : A ∈ lines)
    (hB : B ∈ lines) (hAc : A.card = n + 1) (hBc : B.card = n + 1) (hAB : Disjoint A B) :
    n ^ 2 + 3 * n + 2 ≤ lines.card := by
  have h1 := disjoint_line_bound n (by omega) lines hdesign hA hB hAc hBc hAB
  have h2 : lines.card ≠ n ^ 2 + 3 * n + 1 := fun c => by
    refine hno ((disjoint_equality_iff n hn).1 ⟨lines, hdesign, c, A, hA, B, hB, ?_, hAc, hBc,
      hAB⟩)
    rintro rfl
    rw [disjoint_self, bot_eq_empty] at hAB
    rw [hAB, card_empty] at hAc
    omega
  omega

end main

end ErdosFowlerSosWilsonLines
