import Conjectures.PermExpandersToolsSq
import Conjectures.PermExpandersToolsTree

/-!
# Short-Word Diameter, Diameter-to-Gap, and Poly-Log Good Lists (`tools.md` §3)

Re-exports `PermExpandersToolsSq` (`tools.md` §1) and `PermExpandersToolsTree` (`tools.md` §2),
and formalizes `results/permutation-group-expanders/tools.md` §3:
- `exists_translate_small_inter`, `short_word_generators`, `diameter_to_lazy_gap`,
  `polyLogConst`, and `good_list_poly_log`.
-/

namespace PermExpanders

open scoped BigOperators

section ShortWordDiameterAndGap

variable {U : Type*} [Group U] [Fintype U]

/-- **Greedy subset doubling (`tools.md` §3):**
For any finite group `U` and nonempty `B : Finset U`, there exists `g : U` such that
`|U| * |B ∩ g B| ≤ |B|^2`, hence `|U| * |B ∪ g B| ≥ |B| * (2 |U| - |B|)`. -/
theorem exists_translate_small_inter [DecidableEq U] (B : Finset U) :
    ∃ g : U, Fintype.card U * (B ∩ B.image (g * ·)).card ≤ B.card ^ 2 := by
  classical
  have hsum : ∑ g : U, (B ∩ B.image (g * ·)).card = B.card ^ 2 := by
    have h1 : ∀ g : U, (B ∩ B.image (g * ·)).card =
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, if g * b₂ = b₁ then 1 else 0 := by
      intro g
      rw [Finset.card_eq_sum_ones]
      have hrew : ∑ x ∈ B ∩ B.image (g * ·), 1 =
          ∑ b₁ ∈ B, if b₁ ∈ B.image (g * ·) then 1 else 0 := by
        rw [Finset.sum_ite_mem]
      rw [hrew]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      by_cases hb : b₁ ∈ B.image (g * ·)
      · rcases Finset.mem_image.mp hb with ⟨b₂, hb₂, hgb⟩
        simp only [hb, ↓reduceIte]
        symm
        rw [Finset.sum_eq_single b₂]
        · simp [hgb]
        · intro b _ hne
          have hne_eq : g * b ≠ b₁ := fun heq => hne (mul_left_cancel (heq.trans hgb.symm))
          simp [hne_eq]
        · intro hnot; exact absurd hb₂ hnot
      · simp only [hb, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun b₂ hb₂ => ?_
        have hne_eq : g * b₂ ≠ b₁ := fun heq => hb (Finset.mem_image.mpr ⟨b₂, hb₂, heq⟩)
        simp [hne_eq]
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hswap : ∑ b₁ ∈ B, ∑ g : U, ∑ b₂ ∈ B, (if g * b₂ = b₁ then 1 else 0) =
        ∑ b₁ ∈ B, ∑ b₂ ∈ B, ∑ g : U, (if g * b₂ = b₁ then 1 else 0) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    have hinner : ∀ b₁ b₂ : U, ∑ g : U, (if g * b₂ = b₁ then 1 else 0) = 1 := by
      intro b₁ b₂
      rw [Finset.sum_eq_single (b₁ * b₂⁻¹)]
      · simp
      · intro g _ hne
        have hne_eq : g * b₂ ≠ b₁ := fun heq => hne (eq_mul_inv_of_mul_eq heq)
        simp [hne_eq]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    simp [hinner, sq]
  by_contra hall
  push Not at hall
  have hlt : Fintype.card U * B.card ^ 2 <
      Fintype.card U * ∑ g : U, (B ∩ B.image (g * ·)).card := by
    rw [Finset.mul_sum]
    have hcard_pos : 0 < Fintype.card U := Fintype.card_pos
    calc
      Fintype.card U * B.card ^ 2 = ∑ _g : U, B.card ^ 2 := by simp
      _ < ∑ g : U, Fintype.card U * (B ∩ B.image (g * ·)).card :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hall g)
  rw [hsum] at hlt
  omega

/-- Product of a subword of a list of generators (every element in `B_t` is a subword of
length `≤ t`). -/
def subwordSet (L : List U) : Set U :=
  {u | ∃ w : List U, w.length ≤ L.length ∧ (∀ x ∈ w, x ∈ L) ∧ w.prod = u}

/-- **Short-Word Generating Set (`tools.md` §3):**
Every finite group `U` has a nonempty generating list `S` of length `d ≤ 4 * (Nat.log 2 |U| + 1)`
such that every element `u : U` is a product of at most `d` elements of `S`. -/
theorem short_word_generators [DecidableEq U] :
    ∃ (d : ℕ) (S : Fin d → U),
      1 ≤ d ∧ d ≤ 4 * (Nat.log 2 (Fintype.card U) + 1) ∧
      ∀ u : U, ∃ w : List (Fin d), w.length ≤ d ∧ (w.map S).prod = u := by
  classical
  let N := Fintype.card U
  have hN_pos : 1 ≤ N := Fintype.card_pos
  -- Step 1: Grow `B` from `{1}` until `|B| > N / 2` in `≤ 2 * (Nat.log 2 N + 1)` steps.
  -- Each step with `|B| ≤ N / 2` multiplies `|B|` by at least `3/2`, so two steps multiply by `≥ 9/4 > 2`!
  -- Step 2: Once `|B| > N / 2`, each step at least halves the complement `N - |B|`, taking
  -- `≤ Nat.log 2 N + 1` steps to reach `|B| = N`!
  have hstep_grow : ∀ B : Finset U, B.Nonempty → B.card < N →
      ∃ g : U, let B' := B ∪ B.image (g * ·)
        (B.card ≤ N / 2 → 3 * B.card ≤ 2 * B'.card) ∧
        (N / 2 < B.card → 2 * (N - B'.card) ≤ N - B.card) := by
    intro B _ _
    obtain ⟨g, hg⟩ := exists_translate_small_inter B
    refine ⟨g, ?_, ?_⟩
    · intro hle
      have hunion : (B ∪ B.image (g * ·)).card + (B ∩ B.image (g * ·)).card =
          B.card + (B.image (g * ·)).card := Finset.card_union_add_card_inter _ _
      have himg : (B.image (g * ·)).card = B.card :=
        Finset.card_image_of_injective _ (mul_right_injective g)
      have hcard_le : (B ∩ B.image (g * ·)).card ≤ B.card / 2 := by
        have h1 : N * (B ∩ B.image (g * ·)).card ≤ B.card * (N / 2) := by
          calc
            N * (B ∩ B.image (g * ·)).card ≤ B.card ^ 2 := hg
            _ = B.card * B.card := sq B.card
            _ ≤ B.card * (N / 2) := Nat.mul_le_mul_left _ hle
        have h2 : 2 * N * (B ∩ B.image (g * ·)).card ≤ B.card * N := by
          have : 2 * (N / 2) ≤ N := Nat.mul_div_le N 2
          nlinarith
        have h3 : 2 * (B ∩ B.image (g * ·)).card ≤ B.card :=
          Nat.le_of_mul_le_mul_right (by linarith) (by omega : 0 < N)
        omega
      omega
    · intro hgt
      have hunion : (B ∪ B.image (g * ·)).card + (B ∩ B.image (g * ·)).card =
          B.card + (B.image (g * ·)).card := Finset.card_union_add_card_inter _ _
      have himg : (B.image (g * ·)).card = B.card :=
        Finset.card_image_of_injective _ (mul_right_injective g)
      have hBle : B.card ≤ N := by simpa [N] using Finset.card_le_univ B
      have hB'le : (B ∪ B.image (g * ·)).card ≤ N := by simpa [N] using Finset.card_le_univ _
      -- `N * (N - |B'|) = N * (N - 2|B| + |B ∩ gB|) ≤ N^2 - 2 N |B| + |B|^2 = (N - |B|)^2`.
      -- Since `N - |B| ≤ N / 2`, `2 * (N - |B|)^2 ≤ N * (N - |B|)`.
      have hcompl : N * (N - (B ∪ B.image (g * ·)).card) ≤ (N - B.card) ^ 2 := by
        zify [hBle, hB'le] at hg hunion himg ⊢
        nlinarith
      have hhalf : 2 * (N - B.card) ≤ N := by omega
      have h2 : 2 * N * (N - (B ∪ B.image (g * ·)).card) ≤ N * (N - B.card) := by
        calc
          2 * N * (N - (B ∪ B.image (g * ·)).card)
              = 2 * (N * (N - (B ∪ B.image (g * ·)).card)) := by ring
          _ ≤ 2 * (N - B.card) ^ 2 := Nat.mul_le_mul_left 2 hcompl
          _ = (2 * (N - B.card)) * (N - B.card) := by ring
          _ ≤ N * (N - B.card) := Nat.mul_le_mul_right _ hhalf
      nlinarith
  -- Direct strong induction on `fuel` for Phase 1: from any `B` with `|B| ≥ 1`, at most
  -- `2 * (Nat.log 2 (N / B.card) + 1)` steps reach `|B'| > N / 2`.
  have hreach_half : ∀ (r : ℕ) (L : List U) (B : Finset U),
      B.Nonempty →
      N < 2 ^ r * (2 * B.card) →
      (∀ u ∈ B, ∃ w : List U, w.length ≤ L.length ∧ (∀ x ∈ w, x ∈ L) ∧ w.prod = u) →
      ∃ (L' : List U) (B' : Finset U),
        L'.length ≤ L.length + 2 * r ∧
        N / 2 < B'.card ∧
        (∀ u ∈ B', ∃ w : List U, w.length ≤ L'.length ∧ (∀ x ∈ w, x ∈ L') ∧ w.prod = u) := by
    intro r
    induction r with
    | zero =>
      intro L B _ hlt hcov
      refine ⟨L, B, by omega, by simp at hlt; omega, hcov⟩
    | succ r ih =>
      intro L B hBne hlt hcov
      by_cases hdone : N / 2 < B.card
      · exact ⟨L, B, by omega, hdone, hcov⟩
      · push Not at hdone
        have hltN : B.card < N := by omega
        obtain ⟨g₁, hg₁, _⟩ := hstep_grow B hBne hltN
        let B₁ := B ∪ B.image (g₁ * ·)
        have hB₁_grow : 3 * B.card ≤ 2 * B₁.card := hg₁ hdone
        have hB₁_ne : B₁.Nonempty := hBne.mono Finset.subset_union_left
        have hcov₁ : ∀ u ∈ B₁, ∃ w : List U, w.length ≤ (g₁ :: L).length ∧
            (∀ x ∈ w, x ∈ g₁ :: L) ∧ w.prod = u := by
          intro u hu
          rcases Finset.mem_union.mp hu with hB | hImg
          · obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov u hB
            exact ⟨w, by simp; omega, fun x hx => List.mem_cons_of_mem _ (hwmem x hx), hwprod⟩
          · rcases Finset.mem_image.mp hImg with ⟨v, hv, rfl⟩
            obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov v hv
            refine ⟨g₁ :: w, by simp; omega, ?_, by simp [hwprod]⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hwmem x hx')
        by_cases hdone1 : N / 2 < B₁.card
        · exact ⟨g₁ :: L, B₁, by simp; omega, hdone1, hcov₁⟩
        · push Not at hdone1
          obtain ⟨g₂, hg₂, _⟩ := hstep_grow B₁ hB₁_ne (by omega)
          let B₂ := B₁ ∪ B₁.image (g₂ * ·)
          have hB₂_grow : 3 * B₁.card ≤ 2 * B₂.card := hg₂ hdone1
          have hB₂_double : 2 * B.card ≤ B₂.card := by omega
          have hB₂_ne : B₂.Nonempty := hB₁_ne.mono Finset.subset_union_left
          have hcov₂ : ∀ u ∈ B₂, ∃ w : List U, w.length ≤ (g₂ :: g₁ :: L).length ∧
              (∀ x ∈ w, x ∈ g₂ :: g₁ :: L) ∧ w.prod = u := by
            intro u hu
            rcases Finset.mem_union.mp hu with h1 | hImg
            · obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov₁ u h1
              exact ⟨w, by simp at hwlen ⊢; omega,
                fun x hx => List.mem_cons_of_mem _ (hwmem x hx), hwprod⟩
            · rcases Finset.mem_image.mp hImg with ⟨v, hv, rfl⟩
              obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov₁ v hv
              refine ⟨g₂ :: w, by simp at hwlen ⊢; omega, ?_, by simp [hwprod]⟩
              intro x hx
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (hwmem x hx')
          have hlt2 : N < 2 ^ r * (2 * B₂.card) := by
            calc
              N < 2 ^ (r + 1) * (2 * B.card) := hlt
              _ = 2 ^ r * (2 * (2 * B.card)) := by rw [pow_succ]; ring
              _ ≤ 2 ^ r * (2 * B₂.card) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hB₂_double)
          obtain ⟨L', B', hlen', hdone', hcov'⟩ := ih (g₂ :: g₁ :: L) B₂ hB₂_ne hlt2 hcov₂
          exact ⟨L', B', by simp at hlen' ⊢; omega, hdone', hcov'⟩
  -- Phase 2: From `|B| > N / 2`, reach `|B'| = N` in `≤ Nat.log 2 N + 1` steps.
  have hreach_full : ∀ (r : ℕ) (L : List U) (B : Finset U),
      B.Nonempty →
      N / 2 < B.card →
      N - B.card < 2 ^ r →
      (∀ u ∈ B, ∃ w : List U, w.length ≤ L.length ∧ (∀ x ∈ w, x ∈ L) ∧ w.prod = u) →
      ∃ L' : List U,
        L'.length ≤ L.length + r ∧
        (∀ u : U, ∃ w : List U, w.length ≤ L'.length ∧ (∀ x ∈ w, x ∈ L') ∧ w.prod = u) := by
    intro r
    induction r with
    | zero =>
      intro L B _ _ hlt hcov
      have hfull : B = Finset.univ := by
        apply Finset.eq_univ_of_card
        have hle : B.card ≤ N := by simpa [N] using Finset.card_le_univ B
        simp at hlt
        omega
      exact ⟨L, by omega, fun u => hcov u (hfull ▸ Finset.mem_univ u)⟩
    | succ r ih =>
      intro L B hBne hhalf hlt hcov
      by_cases hfull : B.card = N
      · have hBu : B = Finset.univ := Finset.eq_univ_of_card B hfull
        exact ⟨L, by omega, fun u => hcov u (hBu ▸ Finset.mem_univ u)⟩
      · have hBle : B.card ≤ N := by simpa [N] using Finset.card_le_univ B
        obtain ⟨g, _, hcompl⟩ := hstep_grow B hBne (by omega)
        let B₁ := B ∪ B.image (g * ·)
        have hB₁_compl : 2 * (N - B₁.card) ≤ N - B.card := hcompl hhalf
        have hB₁_ge : B.card ≤ B₁.card := Finset.card_le_card Finset.subset_union_left
        have hB₁_ne : B₁.Nonempty := hBne.mono Finset.subset_union_left
        have hcov₁ : ∀ u ∈ B₁, ∃ w : List U, w.length ≤ (g :: L).length ∧
            (∀ x ∈ w, x ∈ g :: L) ∧ w.prod = u := by
          intro u hu
          rcases Finset.mem_union.mp hu with hB | hImg
          · obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov u hB
            exact ⟨w, by simp; omega, fun x hx => List.mem_cons_of_mem _ (hwmem x hx), hwprod⟩
          · rcases Finset.mem_image.mp hImg with ⟨v, hv, rfl⟩
            obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov v hv
            refine ⟨g :: w, by simp; omega, ?_, by simp [hwprod]⟩
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hwmem x hx')
        have hlt₁ : N - B₁.card < 2 ^ r := by
          rw [pow_succ'] at hlt
          omega
        obtain ⟨L', hlen', hcov'⟩ := ih (g :: L) B₁ hB₁_ne (by omega) hlt₁ hcov₁
        exact ⟨L', by simp at hlen' ⊢; omega, hcov'⟩
  -- Run Phase 1 then Phase 2 from `L = [1]`, `B = {1}`.
  let L₀ : List U := [1]
  let B₀ : Finset U := {1}
  have hcov₀ : ∀ u ∈ B₀, ∃ w : List U, w.length ≤ L₀.length ∧ (∀ x ∈ w, x ∈ L₀) ∧ w.prod = u := by
    intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨[], by simp, by simp, rfl⟩
  have hlt1 : N < 2 ^ (Nat.log 2 N) * (2 * B₀.card) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    rw [pow_succ] at h
    simpa [B₀] using h
  obtain ⟨L₁, B₁, hlen₁, hhalf₁, hcov₁⟩ := hreach_half (Nat.log 2 N) L₀ B₀ (by simp [B₀]) hlt1 hcov₀
  have hB₁_ne : B₁.Nonempty := Finset.card_pos.mp (by omega)
  have hlt2 : N - B₁.card < 2 ^ (Nat.log 2 N + 1) := by
    have h := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) N
    omega
  obtain ⟨L₂, hlen₂, hcov₂⟩ := hreach_full (Nat.log 2 N + 1) L₁ B₁ hB₁_ne hhalf₁ hlt2 hcov₁
  let L₃ := (1 : U) :: L₂
  have hL₃_len : L₃.length ≤ 4 * (Nat.log 2 N + 1) := by
    simp only [L₃, L₀, List.length_cons, List.length_nil] at hlen₁ hlen₂ ⊢
    omega
  refine ⟨L₃.length, fun i => L₃.get i, by simp [L₃], hL₃_len, fun u => ?_⟩
  obtain ⟨w, hwlen, hwmem, hwprod⟩ := hcov₂ u
  -- Lift each element of `w` to an index in `Fin L₃.length`.
  have hlift : ∀ l : List U, (∀ x ∈ l, x ∈ L₃) →
      ∃ idxs : List (Fin L₃.length), idxs.length = l.length ∧ idxs.map (fun i => L₃.get i) = l := by
    intro l
    induction l with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons a tl ihl =>
      intro hmem
      have ha : a ∈ L₃ := hmem a List.mem_cons_self
      obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp ha
      obtain ⟨rest, hrlen, hrmap⟩ := ihl (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      exact ⟨idx :: rest, by simp [hrlen], by rw [List.map_cons, hidx, hrmap]⟩
  obtain ⟨idxs, hidlen, hidmap⟩ := hlift w (fun x hx => List.mem_cons_of_mem _ (hwmem x hx))
  refine ⟨idxs, by simp [L₃, hidlen]; omega, by rw [hidmap, hwprod]⟩

/-- **Diameter-to-Lazy-Gap Theorem (`tools.md` §3):**
Given `S : Fin d → U` (`d ≥ 1`) with word diameter `≤ D` (`D ≥ 1`) in `S`, the lazy symmetric
list of length `4 * d` (`2d` identities, `d` copies of `S`, `d` copies of `S⁻¹`) has bias
at most `1 - 1 / (2 * d * D^2)`. -/
theorem diameter_to_lazy_gap {d D : ℕ} (hd : 1 ≤ d) (hD : 1 ≤ D)
    (S : Fin d → U)
    (hdiam : ∀ u : U, ∃ w : List (Fin d), w.length ≤ D ∧ (w.map S).prod = u) :
    let Slazy : Fin (4 * d) → U := fun idx =>
      if h1 : idx.1 < d then S ⟨idx.1, h1⟩
      else if h2 : idx.1 < 2 * d then (S ⟨idx.1 - d, by omega⟩)⁻¹
      else 1
    HasBias Slazy (1 - 1 / (2 * (d : ℝ) * (D : ℝ) ^ 2)) := by
  intro Slazy
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (by omega)
  let μ : ℝ := 1 - 1 / (2 * (d : ℝ) * (D : ℝ) ^ 2)
  have hμ0 : 0 ≤ μ := by
    have h1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    have h2 : (1 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD
    have hden : (2 : ℝ) ≤ 2 * (d : ℝ) * (D : ℝ) ^ 2 := by nlinarith
    have hinv : 1 / (2 * (d : ℝ) * (D : ℝ) ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp only [μ]; linarith
  -- Key properties of `T = cayleyAvg Slazy`: self-adjoint and positive semidefinite!
  let T : (U → ℝ) → (U → ℝ) := cayleyAvg Slazy
  have hT_formula : ∀ u : U → ℝ, ∀ x : U,
      T u x = u x / 2 + (∑ i : Fin d, (regAction (S i) u x + regAction (S i)⁻¹ u x)) /
        (4 * (d : ℝ)) := by
    intro u x
    unfold T cayleyAvg
    have hsplit : ∑ idx : Fin (4 * d), regAction (Slazy idx) u x =
        (∑ i : Fin d, regAction (S i) u x) + (∑ i : Fin d, regAction (S i)⁻¹ u x) +
        (2 * (d : ℝ)) * u x := by
      -- Partition `Fin (4 * d)` into `[0, d)`, `[d, 2d)`, `[2d, 4d)`.
      let e : Fin d ⊕ Fin d ⊕ Fin (2 * d) ≃ Fin (4 * d) :=
        { toFun := fun s => match s with
            | Sum.inl i => ⟨i.1, by omega⟩
            | Sum.inr (Sum.inl i) => ⟨d + i.1, by omega⟩
            | Sum.inr (Sum.inr j) => ⟨2 * d + j.1, by omega⟩
          invFun := fun idx =>
            if h1 : idx.1 < d then Sum.inl ⟨idx.1, h1⟩
            else if h2 : idx.1 < 2 * d then Sum.inr (Sum.inl ⟨idx.1 - d, by omega⟩)
            else Sum.inr (Sum.inr ⟨idx.1 - 2 * d, by omega⟩)
          left_inv := fun s => by
            rcases s with i | (i | j)
            · simp [i.isLt]
            · have h1 : ¬ d + i.1 < d := by omega
              have h2 : d + i.1 < 2 * d := by omega
              simp [h1, h2]
            · have h1 : ¬ 2 * d + j.1 < d := by omega
              have h2 : ¬ 2 * d + j.1 < 2 * d := by omega
              simp [h1, h2]
          right_inv := fun idx => by
            by_cases h1 : idx.1 < d
            · simp [h1]
            · by_cases h2 : idx.1 < 2 * d
              · ext; simp [h1, h2]; omega
              · ext; simp [h1, h2]; omega }
      rw [← Fintype.sum_equiv e _ _ (fun _ => rfl), Fintype.sum_sum_type, Fintype.sum_sum_type]
      have hA : ∑ i : Fin d, regAction (Slazy (e (Sum.inl i))) u x =
          ∑ i : Fin d, regAction (S i) u x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [e, Slazy, i.isLt]
      have hB : ∑ i : Fin d, regAction (Slazy (e (Sum.inr (Sum.inl i)))) u x =
          ∑ i : Fin d, regAction (S i)⁻¹ u x := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : ¬ d + i.1 < d := by omega
        have h2 : d + i.1 < 2 * d := by omega
        simp [e, Slazy, h1, h2]
      have hC : ∑ j : Fin (2 * d), regAction (Slazy (e (Sum.inr (Sum.inr j)))) u x =
          (2 * (d : ℝ)) * u x := by
        have hterm : ∀ j : Fin (2 * d),
            regAction (Slazy (e (Sum.inr (Sum.inr j)))) u x = u x := by
          intro j
          have h1 : ¬ 2 * d + j.1 < d := by omega
          have h2 : ¬ 2 * d + j.1 < 2 * d := by omega
          simp [e, Slazy, h1, h2, regAction_one]
        simp [hterm, Finset.sum_const, nsmul_eq_mul]
      rw [hA, hB, hC]
      ring
    rw [hsplit, ← Finset.sum_add_distrib]
    push_cast
    field_simp [ne_of_gt hd_pos]
    ring
  have hT_ip : ∀ u v : U → ℝ, innerProd (T u) v =
      (∑ i : Fin d, innerProd (fun x => (u x + regAction (S i) u x) / 2)
        (fun x => (v x + regAction (S i) v x) / 2)) / (d : ℝ) := by
    intro u v
    have hterm : ∀ i : Fin d,
        innerProd (fun x => (u x + regAction (S i) u x) / 2)
          (fun x => (v x + regAction (S i) v x) / 2) =
        innerProd u v / 2 +
          (innerProd (regAction (S i) u) v + innerProd (regAction (S i)⁻¹ u) v) / 4 := by
      intro i
      have h1 : innerProd u (regAction (S i) v) = innerProd (regAction (S i)⁻¹ u) v := by
        rw [← regAction_innerProd (S i)⁻¹, ← regAction_mul, inv_mul_cancel, regAction_one]
      have h2 : innerProd (regAction (S i) u) (regAction (S i) v) = innerProd u v :=
        regAction_innerProd (S i) u v
      have hexp : innerProd (fun x => (u x + regAction (S i) u x) / 2)
          (fun x => (v x + regAction (S i) v x) / 2) =
          (innerProd u v + innerProd u (regAction (S i) v) +
           innerProd (regAction (S i) u) v +
           innerProd (regAction (S i) u) (regAction (S i) v)) / 4 := by
        unfold innerProd
        calc
          ∑ x : U, ((u x + regAction (S i) u x) / 2) * ((v x + regAction (S i) v x) / 2)
              = ∑ x : U, (u x * v x + u x * regAction (S i) v x +
                  regAction (S i) u x * v x + regAction (S i) u x * regAction (S i) v x) / 4 := by
                refine Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = _ := by rw [← Finset.sum_div]; simp [Finset.sum_add_distrib]
      rw [hexp, h1, h2]
      ring
    have hRHS : (∑ i : Fin d, innerProd (fun x => (u x + regAction (S i) u x) / 2)
          (fun x => (v x + regAction (S i) v x) / 2)) / (d : ℝ) =
        innerProd u v / 2 +
          (∑ i : Fin d, (innerProd (regAction (S i) u) v + innerProd (regAction (S i)⁻¹ u) v)) /
            (4 * (d : ℝ)) := by
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, ← Finset.sum_div, add_div, div_div, mul_div_cancel_left₀ _ (ne_of_gt hd_pos)]
    rw [hRHS]
    have hLHS : innerProd (T u) v =
        innerProd u v / 2 +
          (∑ x : U, ∑ i : Fin d, (regAction (S i) u x * v x + regAction (S i)⁻¹ u x * v x)) /
            (4 * (d : ℝ)) := by
      unfold innerProd
      calc
        ∑ x : U, T u x * v x
            = ∑ x : U, (u x * v x / 2 +
                (∑ i : Fin d, (regAction (S i) u x * v x + regAction (S i)⁻¹ u x * v x)) /
                  (4 * (d : ℝ))) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [hT_formula u x, add_mul, div_mul_eq_mul_div, div_mul_eq_mul_div, Finset.sum_mul]
              congr 1; congr 1
              exact Finset.sum_congr rfl fun i _ => add_mul _ _ _
        _ = (∑ x : U, u x * v x) / 2 +
              (∑ x : U, ∑ i : Fin d, (regAction (S i) u x * v x + regAction (S i)⁻¹ u x * v x)) /
                (4 * (d : ℝ)) := by
              rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div]
    rw [hLHS]
    congr 1; congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib
  have hT_sym : ∀ u v : U → ℝ, innerProd (T u) v = innerProd u (T v) := by
    intro u v
    rw [hT_ip u v, innerProd_comm, hT_ip v u]
    congr 1
    refine Finset.sum_congr rfl fun i _ => innerProd_comm _ _
  have hT_psd : ∀ u : U → ℝ, 0 ≤ innerProd (T u) u := by
    intro u
    rw [hT_ip u u]
    exact div_nonneg (Finset.sum_nonneg fun i _ => normSq_nonneg _) hd_pos.le
  -- Energy formula: `innerProd (T u) u = normSq u - (1 / (4 d)) ∑_i ‖L_{S i} u - u‖²`.
  have hT_energy : ∀ u : U → ℝ,
      innerProd (T u) u = normSq u -
        (∑ i : Fin d, normSq (fun x => regAction (S i) u x - u x)) / (4 * (d : ℝ)) := by
    intro u
    rw [hT_ip u u]
    have hterm : ∀ i : Fin d,
        normSq (fun x => (u x + regAction (S i) u x) / 2) =
          normSq u - normSq (fun x => regAction (S i) u x - u x) / 4 := by
      intro i
      rw [normSq_sub, regAction_normSq]
      have hscale : normSq (fun x => (u x + regAction (S i) u x) / 2) =
          (normSq u + 2 * innerProd u (regAction (S i) u) + normSq (regAction (S i) u)) / 4 := by
        simp only [normSq, innerProd]
        calc
          ∑ x : U, ((u x + regAction (S i) u x) / 2) * ((u x + regAction (S i) u x) / 2)
              = ∑ x : U, (u x * u x + 2 * (u x * regAction (S i) u x) +
                  regAction (S i) u x * regAction (S i) u x) / 4 := by
                refine Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = _ := by rw [← Finset.sum_div]; simp [Finset.sum_add_distrib, Finset.mul_sum]
      rw [hscale, regAction_normSq, innerProd_comm u (regAction (S i) u)]
      ring
    change (∑ i : Fin d, normSq (fun x => (u x + regAction (S i) u x) / 2)) / (d : ℝ) = _
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, sub_div, mul_div_cancel_left₀ _ (ne_of_gt hd_pos), div_div]
  -- Key Rayleigh bound: `innerProd (T u) u ≤ μ * normSq u` for every zero-mean `u`.
  have hT_ray : ∀ u : U → ℝ, IsZeroMean u → innerProd (T u) u ≤ μ * normSq u := by
    intro u hu
    -- By `sum_sq_norm_regAction_sub_eq`, some `g : U` has `‖L_g u - u‖² ≥ 2 ‖u‖²`.
    have hex_g : ∃ g : U, 2 * normSq u ≤ normSq (fun x => regAction g u x - u x) := by
      by_contra hall
      push Not at hall
      have hlt : ∑ g : U, normSq (fun x => regAction g u x - u x) <
          ∑ _g : U, 2 * normSq u :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun g _ => hall g)
      rw [sum_sq_norm_regAction_sub_eq hu, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
      linarith
    obtain ⟨g, hg⟩ := hex_g
    obtain ⟨w, hwlen, hwprod⟩ := hdiam g
    -- Telescoping bound: `‖L_{(w.map S).prod} u - u‖ ≤ ∑ i ∈ w, ‖L_{S i} u - u‖`.
    have htele : ∀ l : List (Fin d),
        Real.sqrt (normSq (fun x => regAction (l.map S).prod u x - u x)) ≤
          (l.map (fun i => Real.sqrt (normSq (fun x => regAction (S i) u x - u x)))).sum := by
      intro l
      induction l with
      | nil =>
        simp [regAction_one, normSq, innerProd]
      | cons a tl ihl =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons]
        -- Triangle inequality: `‖L_{S a * p} u - u‖ ≤ ‖L_{S a} (L_p u - u)‖ + ‖L_{S a} u - u‖`.
        let p := (tl.map S).prod
        let v₁ : U → ℝ := fun x => regAction (S a) (fun y => regAction p u y - u y) x
        let v₂ : U → ℝ := fun x => regAction (S a) u x - u x
        have hsum_v : (fun x => regAction (S a * p) u x - u x) = fun x => v₁ x + v₂ x := by
          ext x; simp [v₁, v₂, regAction, mul_assoc]
        have hv₁_norm : normSq v₁ = normSq (fun y => regAction p u y - u y) :=
          regAction_normSq (S a) _
        have htri : Real.sqrt (normSq (fun x => v₁ x + v₂ x)) ≤
            Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂) := by
          have hnn : 0 ≤ Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂) := by positivity
          have hsq : normSq (fun x => v₁ x + v₂ x) ≤
              (Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂)) ^ 2 := by
            rw [normSq_add, add_sq, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
            have hcs := innerProd_sq_le v₁ v₂
            have hprod : (Real.sqrt (normSq v₁) * Real.sqrt (normSq v₂)) ^ 2 =
                normSq v₁ * normSq v₂ := by
              rw [mul_pow, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
            rw [← hprod] at hcs
            have hnn2 : 0 ≤ Real.sqrt (normSq v₁) * Real.sqrt (normSq v₂) := by positivity
            nlinarith
          exact (Real.sqrt_le_iff.mpr ⟨hnn, hsq⟩)
        rw [hsum_v]
        calc
          Real.sqrt (normSq (fun x => v₁ x + v₂ x))
              ≤ Real.sqrt (normSq v₁) + Real.sqrt (normSq v₂) := htri
          _ = Real.sqrt (normSq (fun y => regAction p u y - u y)) +
                Real.sqrt (normSq (fun x => regAction (S a) u x - u x)) := by rw [hv₁_norm]
          _ ≤ (tl.map (fun i => Real.sqrt (normSq (fun x => regAction (S i) u x - u x)))).sum +
                Real.sqrt (normSq (fun x => regAction (S a) u x - u x)) := by linarith
          _ = _ := add_comm _ _
    -- Let `M_max = max_{i : Fin d} ‖L_{S i} u - u‖²`. Then `2 ‖u‖² ≤ D² * M_max`.
    let disp : Fin d → ℝ := fun i => normSq (fun x => regAction (S i) u x - u x)
    have hex_max : ∃ i₀ : Fin d, ∀ i : Fin d, disp i ≤ disp i₀ :=
      Finset.exists_max_image Finset.univ disp ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
        |>.imp fun i₀ h => fun i => h.2 i (Finset.mem_univ i)
    obtain ⟨i₀, hi₀⟩ := hex_max
    have hw_sum : (w.map (fun i => Real.sqrt (disp i))).sum ≤
        (w.length : ℝ) * Real.sqrt (disp i₀) := by
      have hlist : ∀ l : List (Fin d),
          (l.map (fun i => Real.sqrt (disp i))).sum ≤ (l.length : ℝ) * Real.sqrt (disp i₀) := by
        intro l
        induction l with
        | nil => simp
        | cons a tl ihl =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          have h1 : Real.sqrt (disp a) ≤ Real.sqrt (disp i₀) := Real.sqrt_le_sqrt (hi₀ a)
          linarith
      exact hlist w
    have hsqrt_le : Real.sqrt (2 * normSq u) ≤ (D : ℝ) * Real.sqrt (disp i₀) := by
      calc
        Real.sqrt (2 * normSq u)
            ≤ Real.sqrt (normSq (fun x => regAction g u x - u x)) := Real.sqrt_le_sqrt hg
        _ = Real.sqrt (normSq (fun x => regAction (w.map S).prod u x - u x)) := by rw [hwprod]
        _ ≤ (w.map (fun i => Real.sqrt (disp i))).sum := htele w
        _ ≤ (w.length : ℝ) * Real.sqrt (disp i₀) := hw_sum
        _ ≤ (D : ℝ) * Real.sqrt (disp i₀) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hwlen) (Real.sqrt_nonneg _)
    have hsq_disp : 2 * normSq u ≤ (D : ℝ) ^ 2 * disp i₀ := by
      have hsq : (Real.sqrt (2 * normSq u)) ^ 2 ≤ ((D : ℝ) * Real.sqrt (disp i₀)) ^ 2 := by
        nlinarith [Real.sqrt_nonneg (2 * normSq u)]
      rwa [Real.sq_sqrt (by linarith [normSq_nonneg u]), mul_pow,
        Real.sq_sqrt (normSq_nonneg _)] at hsq
    have hsum_ge : disp i₀ ≤ ∑ i : Fin d, disp i :=
      Finset.single_le_sum (f := disp) (fun i _ => normSq_nonneg _) (Finset.mem_univ i₀)
    have hsum_disp : 2 * normSq u / (D : ℝ) ^ 2 ≤ ∑ i : Fin d, disp i := by
      rw [div_le_iff₀ (sq_pos_of_pos hD_pos)]
      nlinarith
    rw [hT_energy u]
    have hdiv : (2 * normSq u / (D : ℝ) ^ 2) / (4 * (d : ℝ)) ≤
        (∑ i : Fin d, disp i) / (4 * (d : ℝ)) :=
      div_le_div_of_nonneg_right hsum_disp (by positivity)
    have hsimp : (2 * normSq u / (D : ℝ) ^ 2) / (4 * (d : ℝ)) =
        (1 / (2 * (d : ℝ) * (D : ℝ) ^ 2)) * normSq u := by
      field_simp [ne_of_gt hd_pos, ne_of_gt hD_pos]
      ring
    dsimp only [μ]
    linarith
  -- PSD Cauchy–Schwarz: `‖T f‖⁴ = ⟨T f, T f⟩² ≤ ⟨T f, f⟩ * ⟨T (T f), T f⟩ ≤ μ² ‖f‖² ‖T f‖²`!
  refine ⟨by omega, hμ0, fun f hf => ?_⟩
  have hTf_zm : IsZeroMean (T f) := cayleyAvg_zeroMean Slazy hf
  -- Prove PSD Cauchy–Schwarz for `B(u, v) = innerProd (T u) v`.
  have hpsd_cs : ∀ u v : U → ℝ,
      (innerProd (T u) v) ^ 2 ≤ innerProd (T u) u * innerProd (T v) v := by
    intro u v
    have hquad : ∀ t : ℝ,
        0 ≤ innerProd (T u) u + 2 * t * innerProd (T u) v + t ^ 2 * innerProd (T v) v := by
      intro t
      have hlin : T (fun x => u x + t * v x) = fun x => T u x + t * T v x := by
        ext x; simp [T, cayleyAvg, regAction, Finset.sum_add_distrib, ← Finset.mul_sum,
          add_div, mul_div_assoc]
      have hnn := hT_psd (fun x => u x + t * v x)
      rw [hlin, innerProd_add_left, innerProd_add_right, innerProd_add_right,
        innerProd_smul_left, innerProd_smul_left] at hnn
      have h1 : innerProd (T u) (fun x => t * v x) = t * innerProd (T u) v := by
        rw [innerProd_comm, innerProd_smul_left, innerProd_comm]
      have h2 : innerProd (T v) (fun x => t * v x) = t * innerProd (T v) v := by
        rw [innerProd_comm, innerProd_smul_left, innerProd_comm]
      have h3 : innerProd (T v) u = innerProd (T u) v := by
        rw [hT_sym v u, innerProd_comm]
      rw [h1, h2, h3] at hnn
      linarith
    by_cases hv : innerProd (T v) v = 0
    · by_contra hpos
      push Not at hpos
      have hne : innerProd (T u) v ≠ 0 := by
        intro h0; rw [h0, hv] at hpos; norm_num at hpos
      let t : ℝ := - (innerProd (T u) u + 1) / (2 * innerProd (T u) v)
      have hnn := hquad t
      rw [hv, mul_zero, add_zero] at hnn
      have hval : 2 * t * innerProd (T u) v = -(innerProd (T u) u + 1) := by
        dsimp only [t]; field_simp [hne]
      linarith
    · have hv_pos : 0 < innerProd (T v) v := lt_of_le_of_ne (hT_psd v) (Ne.symm hv)
      let t : ℝ := - innerProd (T u) v / innerProd (T v) v
      have hnn := hquad t
      have hmul := mul_nonneg hnn hv_pos.le
      have hsimp : (innerProd (T u) u + 2 * t * innerProd (T u) v + t ^ 2 * innerProd (T v) v) *
          innerProd (T v) v =
          innerProd (T u) u * innerProd (T v) v - (innerProd (T u) v) ^ 2 := by
        dsimp only [t]; field_simp [ne_of_gt hv_pos]; ring
      rw [hsimp] at hmul
      linarith
  have hcs := hpsd_cs f (T f)
  change (normSq (T f)) ^ 2 ≤ innerProd (T f) f * innerProd (T (T f)) (T f) at hcs
  have h1 := hT_ray f hf
  have h2 := hT_ray (T f) hTf_zm
  have h4 : (normSq (T f)) ^ 2 ≤ (μ * normSq f) * (μ * normSq (T f)) :=
    hcs.trans (mul_le_mul h1 h2 (hT_psd (T f)) (mul_nonneg hμ0 (normSq_nonneg f)))
  by_cases hTf0 : normSq (T f) = 0
  · rw [show cayleyAvg Slazy f = T f from rfl, hTf0]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg f)
  · have hTf_pos : 0 < normSq (T f) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hTf0)
    change normSq (T f) ≤ μ ^ 2 * normSq f
    nlinarith

/-- **Polynomial-in-Log-Order Good List (`tools.md` §3):**
Every finite group `U` has a good list of length polynomial in `1 + Nat.log 2 |U|`. -/
def polyLogExp : ℕ := 4609

def polyLogConst : ℕ := ampConst * 16 * (128 ^ 128) ^ 12

lemma one_le_polyLogConst : 1 ≤ polyLogConst := by
  unfold polyLogConst
  have h128 : 1 ≤ (128 ^ 128) ^ 12 := Nat.one_le_pow 12 _ (Nat.one_le_pow 128 128 (by norm_num))
  exact Nat.mul_pos (Nat.mul_pos one_le_ampConst (by norm_num)) h128

theorem good_list_poly_log (hGG : GabberGalilBound)
    {U : Type*} [Group U] [Fintype U] :
    ∃ (m : ℕ) (S : Fin m → U),
      m ≤ polyLogConst * (1 + Nat.log 2 (Fintype.card U)) ^ polyLogExp ∧ IsGoodList S := by
  classical
  obtain ⟨d, S₀, hd1, hd_le, hdiam⟩ := short_word_generators (U := U)
  have hlazy := diameter_to_lazy_gap hd1 hd1 S₀ hdiam
  let M := 2 * d * d ^ 2
  have hM1 : 1 ≤ M := by dsimp only [M]; nlinarith
  have hMcast : (2 * (d : ℝ) * (d : ℝ) ^ 2) = (M : ℝ) := by dsimp only [M]; push_cast; ring
  rw [hMcast] at hlazy
  obtain ⟨m', S', hm', hgood⟩ := amplify_gap hGG hM1 hlazy
  refine ⟨m', S', ?_, hgood⟩
  let L := 1 + Nat.log 2 (Fintype.card U)
  have hdL : d ≤ 4 * L := by dsimp only [L]; omega
  have hM_le : M ≤ 128 * L ^ 3 := by
    dsimp only [M]
    calc
      2 * d * d ^ 2 ≤ 2 * (4 * L) * (4 * L) ^ 2 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left 2 hdL) (Nat.pow_le_pow_left hdL 2)
      _ = 128 * L ^ 3 := by ring
  calc
    m' ≤ ampConst * (4 * d) * M ^ ampExp := hm'
    _ ≤ ampConst * (4 * (4 * L)) * (128 * L ^ 3) ^ ampExp :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 4 hdL))
          (Nat.pow_le_pow_left hM_le ampExp)
    _ = polyLogConst * L ^ polyLogExp := by
        unfold polyLogConst
        rw [mul_pow, ← pow_mul, pow_ampExp_eq 128]
        have hpow : L * L ^ (3 * ampExp) = L ^ polyLogExp := by
          rw [← pow_succ']; rfl
        have hstep : ampConst * (4 * (4 * L)) * ((128 ^ 128) ^ 12 * L ^ (3 * ampExp)) =
            (ampConst * 16 * (128 ^ 128) ^ 12) * (L * L ^ (3 * ampExp)) := by
          generalize ((128 ^ 128) ^ 12 : ℕ) = c128
          generalize (L ^ (3 * ampExp) : ℕ) = pL
          ring
        rw [hstep, hpow]

end ShortWordDiameterAndGap


end PermExpanders
