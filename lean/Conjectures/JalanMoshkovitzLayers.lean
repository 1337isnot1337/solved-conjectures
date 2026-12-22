import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzMargulis

/-!
# Jalan–Moshkovitz: Outer Walk Layers, Translation-Robust Blocks, and Conflict-Free Partitions

Unconditional Lean 4 formalization of the core combinatorial and spectral lemmas of
`results/jalan-moshkovitz-abelian-bias/layers.md`:
1. Independent-block partition lemma (`exists_independent_block_partition`): any symmetric
   irreflexive graph on `m * h` vertices of maximum degree `Δ` with `(2 Δ + 1) h < m * h`
   admits a partition into `m` independent blocks of size `h` (proved via greedy swaps reducing
   internal edges).
2. Translation-robust block bias (`layers_block_translation_bias`): averaging a character over
   `h = 16^s` Margulis walk neighbors per vertex on `(ZMod a)²` yields mean block bias at most
   `3 θ` whenever `‖mean(χ ∘ lab)‖ ≤ 2 θ` and `lazyMargulisRate ^ s ≤ θ`, invariant under
   arbitrary per-block translations `tr : Torus a → H`.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Independent-block partition via greedy swaps (`layers.md` §"Choosing the partitions") -/

/-- A balanced partition of `V` into `m` pairwise-disjoint blocks of size `h`. -/
structure BlockPartition (V : Type*) [Fintype V] [DecidableEq V] (m h : ℕ) where
  block : Fin m → Finset V
  card_eq : ∀ i, (block i).card = h
  disjoint : ∀ i j, i ≠ j → Disjoint (block i) (block j)
  cover : Finset.univ.biUnion block = Finset.univ

/-- Number of ordered internal edges inside all blocks of a partition. -/
def internalEdges {V : Type*} [Fintype V] [DecidableEq V] {m h : ℕ}
    (adj : V → Finset V) (P : BlockPartition V m h) : ℕ :=
  ∑ i : Fin m, ((P.block i ×ˢ P.block i).filter (fun p => p.2 ∈ adj p.1)).card

/-- **Greedy independent-block partition theorem** (`layers.md` §"Choosing the partitions"):
    on a symmetric irreflexive graph of maximum degree `Δ` with `m * h` vertices and
    `(2 * Δ + 1) * h < m * h`, there exists a partition into `m` independent blocks of size `h`. -/
theorem exists_independent_block_partition {V : Type*} [Fintype V] [DecidableEq V]
    {m h Δ : ℕ} (hh : 1 ≤ h) (hcard : Fintype.card V = m * h) (hbig : (2 * Δ + 1) * h < m * h)
    (adj : V → Finset V) (hirrefl : ∀ u, u ∉ adj u)
    (hsym : ∀ u v, v ∈ adj u → u ∈ adj v) (hdeg : ∀ u, (adj u).card ≤ Δ) :
    ∃ P : BlockPartition V m h,
      ∀ (i : Fin m), ∀ u ∈ P.block i, ∀ v ∈ P.block i, v ∉ adj u := by
  -- Initial balanced partition from `Fintype.equivFinOfCardEq hcard`
  let e : Fin (m * h) ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let initBlock (i : Fin m) : Finset V :=
    (Finset.univ : Finset (Fin h)).image (fun j => e ⟨i.val * h + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt; have hj := j.isLt; nlinarith⟩)
  let P₀ : BlockPartition V m h :=
    { block := initBlock
      card_eq := fun i => by
        rw [Finset.card_image_of_injective]
        · simp
        · intro j₁ j₂ heq
          have h1 := congrArg Fin.val (e.injective heq)
          dsimp at h1; exact Fin.ext (by omega)
      disjoint := fun i₁ i₂ hne => by
        rw [Finset.disjoint_left]; intro v hv1 hv2
        rcases Finset.mem_image.mp hv1 with ⟨j₁, _, rfl⟩
        rcases Finset.mem_image.mp hv2 with ⟨j₂, _, heq⟩
        have h1 := congrArg Fin.val (e.injective heq)
        dsimp at h1
        have hdiv1 : (i₁.val * h + j₁.val) / h = i₁.val := by
          rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt j₁.isLt, add_zero]
        have hdiv2 : (i₂.val * h + j₂.val) / h = i₂.val := by
          rw [mul_comm, Nat.mul_add_div hh, Nat.div_eq_of_lt j₂.isLt, add_zero]
        exact hne (Fin.ext (by rw [← hdiv1, ← hdiv2, h1]))
      cover := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, initBlock, Finset.mem_image]
        set idx := (e.symm v).val
        have hidx : idx < m * h := (e.symm v).isLt
        refine ⟨⟨idx / h, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hidx)⟩,
          ⟨idx % h, Nat.mod_lt _ hh⟩, ?_⟩
        have hdiv : idx / h * h + idx % h = idx := by
          have := Nat.div_add_mod idx h; linarith
        change e ⟨idx / h * h + idx % h, _⟩ = v
        have heq : (⟨idx / h * h + idx % h, by omega⟩ : Fin (m * h)) = e.symm v := Fin.ext hdiv
        rw [heq, e.apply_symm_apply] }
  -- Strong induction on `internalEdges adj P`
  suffices hstep : ∀ k : ℕ, ∀ P : BlockPartition V m h, internalEdges adj P = k →
      ∃ Q : BlockPartition V m h, internalEdges adj Q = 0 by
    obtain ⟨Q, hQ0⟩ := hstep (internalEdges adj P₀) P₀ rfl
    refine ⟨Q, fun i u hu v hv huv => ?_⟩
    have hpos : 0 < internalEdges adj Q := by
      unfold internalEdges
      have h1 : 0 < ((Q.block i ×ˢ Q.block i).filter (fun p => p.2 ∈ adj p.1)).card :=
        Finset.card_pos.mpr ⟨(u, v), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huv⟩⟩
      have h2 := Finset.single_le_sum (f := fun j => ((Q.block j ×ˢ Q.block j).filter (fun p => p.2 ∈ adj p.1)).card)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      omega
    omega
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro P hk
    by_cases hk0 : k = 0
    · exact ⟨P, hk.trans hk0⟩
    -- Find a block `i₀` and internal edge `(u, w)` inside `P.block i₀`
    have hex_edge : ∃ i₀ : Fin m, ∃ u ∈ P.block i₀, ∃ w ∈ P.block i₀, w ∈ adj u := by
      by_contra hnone
      push Not at hnone
      have h0 : internalEdges adj P = 0 := by
        unfold internalEdges
        apply Finset.sum_eq_zero; intro i _
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        rintro ⟨u, w⟩ huw
        rw [Finset.mem_product] at huw
        exact hnone i u huw.1 w huw.2
      omega
    obtain ⟨i₀, u, hu, w, hw, huw⟩ := hex_edge
    -- Forbidden vertices for swapping with `u`:
    -- 1. `P.block i₀` (size `h`)
    -- 2. blocks containing a neighbor of `u` (`≤ Δ * h`)
    -- 3. neighbors of vertices in `P.block i₀` (`≤ Δ * h`)
    let badBlocks : Finset (Fin m) :=
      Finset.univ.filter (fun j => ∃ x ∈ P.block j, x ∈ adj u)
    have hbadBlocks_card : badBlocks.card ≤ Δ := by
      have h1 : badBlocks.card ≤ (adj u).card := by
        -- Each `j ∈ badBlocks` picks a distinct neighbor in `adj u` (since blocks are disjoint!)
        choose pick hpick_mem hpick_adj using fun (j : {j // j ∈ badBlocks}) =>
          (Finset.mem_filter.mp j.2).2
        have hpick_inj : Function.Injective pick := by
          intro j₁ j₂ heq
          by_contra hne
          have hdisj := P.disjoint j₁.1 j₂.1 (fun h => hne (Subtype.ext h))
          exact Finset.disjoint_left.mp hdisj (hpick_mem j₁) (heq ▸ hpick_mem j₂)
        have hsub : (Finset.univ.image pick) ⊆ adj u := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨j, _, rfl⟩
          exact hpick_adj j
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hpick_inj, Finset.card_univ, Fintype.card_coe] at hle
        exact hle
      exact h1.trans (hdeg u)
    let forbidden : Finset V :=
      P.block i₀ ∪ (badBlocks.biUnion P.block) ∪ ((P.block i₀).biUnion adj)
    have hforb_card : forbidden.card ≤ (2 * Δ + 1) * h := by
      have h1 : (badBlocks.biUnion P.block).card ≤ Δ * h := by
        calc
          (badBlocks.biUnion P.block).card ≤ ∑ j ∈ badBlocks, (P.block j).card := Finset.card_biUnion_le
          _ = badBlocks.card * h := by simp [P.card_eq]
          _ ≤ Δ * h := Nat.mul_le_mul_right h hbadBlocks_card
      have h2 : ((P.block i₀).biUnion adj).card ≤ Δ * h := by
        calc
          ((P.block i₀).biUnion adj).card ≤ ∑ x ∈ P.block i₀, (adj x).card := Finset.card_biUnion_le
          _ ≤ ∑ _x ∈ P.block i₀, Δ := Finset.sum_le_sum (fun x _ => hdeg x)
          _ = h * Δ := by simp [P.card_eq]
          _ = Δ * h := mul_comm _ _
      have h3 := Finset.card_union_le (P.block i₀ ∪ badBlocks.biUnion P.block) ((P.block i₀).biUnion adj)
      have h4 := Finset.card_union_le (P.block i₀) (badBlocks.biUnion P.block)
      rw [P.card_eq i₀] at h4
      nlinarith
    have hlt : forbidden.card < (Finset.univ : Finset V).card := by
      rw [Finset.card_univ, hcard]; omega
    obtain ⟨v, -, hv_not_forb⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hv_not_i0 : v ∉ P.block i₀ := fun h =>
      hv_not_forb (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hv_no_nbr_i0 : ∀ x ∈ P.block i₀, v ∉ adj x := fun x hx hvx =>
      hv_not_forb (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨x, hx, hvx⟩))
    -- Find the block `j₀` containing `v`
    have hv_cov : v ∈ Finset.univ.biUnion P.block := P.cover ▸ Finset.mem_univ v
    rcases Finset.mem_biUnion.mp hv_cov with ⟨j₀, -, hv_j0⟩
    have hj0_ne : j₀ ≠ i₀ := fun h => hv_not_i0 (h ▸ hv_j0)
    have hu_no_nbr_j0 : ∀ y ∈ P.block j₀, y ∉ adj u := by
      intro y hy hyu
      apply hv_not_forb
      apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨y, hy, hyu⟩⟩, hv_j0⟩
    -- Swap `u ∈ P.block i₀` and `v ∈ P.block j₀`!
    let newBlock (i : Fin m) : Finset V :=
      if i = i₀ then insert v ((P.block i₀).erase u)
      else if i = j₀ then insert u ((P.block j₀).erase v)
      else P.block i
    have hv_not_erase : v ∉ (P.block i₀).erase u := fun h => hv_not_i0 (Finset.mem_of_mem_erase h)
    have hu_not_j0 : u ∉ P.block j₀ := Finset.disjoint_left.mp (P.disjoint i₀ j₀ hj0_ne.symm) hu
    have hu_not_erase : u ∉ (P.block j₀).erase v := fun h => hu_not_j0 (Finset.mem_of_mem_erase h)
    let P' : BlockPartition V m h :=
      { block := newBlock
        card_eq := fun i => by
          dsimp [newBlock]
          split_ifs with h1 h2
          · rw [Finset.card_insert_of_notMem hv_not_erase, Finset.card_erase_of_mem hu, P.card_eq i₀]
            omega
          · rw [Finset.card_insert_of_notMem hu_not_erase, Finset.card_erase_of_mem hv_j0, P.card_eq j₀]
            omega
          · exact P.card_eq i
        disjoint := fun i₁ i₂ hne => by
          rw [Finset.disjoint_left]; intro z hz1 hz2
          by_cases hzv : z = v
          · rw [hzv] at hz1 hz2
            have honly : ∀ i : Fin m, v ∈ newBlock i → i = i₀ := by
              intro i hvi
              dsimp [newBlock] at hvi
              by_cases hi1 : i = i₀
              · exact hi1
              · by_cases hi2 : i = j₀
                · simp only [hi2, hj0_ne, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hvi
                  rcases hvi with hvu | ⟨hvv, _⟩
                  · exact absurd hvu (fun h => hv_not_i0 (h ▸ hu))
                  · exact absurd rfl hvv
                · simp only [hi1, hi2, ↓reduceIte] at hvi
                  exact absurd hvi (Finset.disjoint_left.mp (P.disjoint j₀ i (Ne.symm hi2)) hv_j0)
            exact hne ((honly i₁ hz1).trans (honly i₂ hz2).symm)
          · by_cases hzu : z = u
            · rw [hzu] at hz1 hz2
              have honly : ∀ i : Fin m, u ∈ newBlock i → i = j₀ := by
                intro i hui
                dsimp [newBlock] at hui
                by_cases hi1 : i = i₀
                · simp only [hi1, ↓reduceIte, Finset.mem_insert, Finset.mem_erase] at hui
                  rcases hui with huv | ⟨huu, _⟩
                  · exact absurd huv (fun h => hu_not_j0 (h ▸ hv_j0))
                  · exact absurd rfl huu
                · by_cases hi2 : i = j₀
                  · exact hi2
                  · simp only [hi1, hi2, ↓reduceIte] at hui
                    exact absurd hui (Finset.disjoint_left.mp (P.disjoint i₀ i (Ne.symm hi1)) hu)
              exact hne ((honly i₁ hz1).trans (honly i₂ hz2).symm)
            · have hsub : ∀ i : Fin m, z ∈ newBlock i → z ∈ P.block i := by
                intro i hzi
                dsimp [newBlock] at hzi
                split_ifs at hzi with hi1 hi2
                · subst hi1
                  rcases Finset.mem_insert.mp hzi with h | h
                  · exact absurd h hzv
                  · exact Finset.mem_of_mem_erase h
                · subst hi2
                  rcases Finset.mem_insert.mp hzi with h | h
                  · exact absurd h hzu
                  · exact Finset.mem_of_mem_erase h
                · exact hzi
              exact Finset.disjoint_left.mp (P.disjoint i₁ i₂ hne) (hsub i₁ hz1) (hsub i₂ hz2)
        cover := by
          ext z; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
          by_cases hzv : z = v
          · subst hzv; exact ⟨i₀, by simp [newBlock]⟩
          · by_cases hzu : z = u
            · subst hzu; exact ⟨j₀, by simp [newBlock, hj0_ne]⟩
            · have hz_cov : z ∈ Finset.univ.biUnion P.block := P.cover ▸ Finset.mem_univ z
              rcases Finset.mem_biUnion.mp hz_cov with ⟨i, -, hzi⟩
              refine ⟨i, ?_⟩
              dsimp [newBlock]
              split_ifs with h1 h2
              · subst h1; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzu, hzi⟩)
              · subst h2; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzv, hzi⟩)
              · exact hzi }
    -- Prove `internalEdges adj P' < internalEdges adj P`!
    have he_lt : internalEdges adj P' < internalEdges adj P := by
      let cnt (S : Finset V) : ℕ := ((S ×ˢ S).filter (fun p => p.2 ∈ adj p.1)).card
      have hcnt_i0 : cnt (P'.block i₀) < cnt (P.block i₀) := by
        have hsub : ((P'.block i₀ ×ˢ P'.block i₀).filter (fun p => p.2 ∈ adj p.1)) ⊂
            ((P.block i₀ ×ˢ P.block i₀).filter (fun p => p.2 ∈ adj p.1)) := by
          rw [Finset.ssubset_iff_subset_ne]
          refine ⟨?_, ?_⟩
          · rintro ⟨x, y⟩ hxy
            rw [Finset.mem_filter, Finset.mem_product] at hxy ⊢
            have hx : x ∈ insert v ((P.block i₀).erase u) := by simpa [P', newBlock] using hxy.1.1
            have hy : y ∈ insert v ((P.block i₀).erase u) := by simpa [P', newBlock] using hxy.1.2
            rcases Finset.mem_insert.mp hx with hxv | hx'
            · rw [hxv] at hxy
              rcases Finset.mem_insert.mp hy with hyv | hy'
              · rw [hyv] at hxy; exact absurd hxy.2 (hirrefl v)
              · exact absurd (hsym v y hxy.2) (hv_no_nbr_i0 y (Finset.mem_of_mem_erase hy'))
            · rcases Finset.mem_insert.mp hy with hyv | hy'
              · rw [hyv] at hxy; exact absurd hxy.2 (hv_no_nbr_i0 x (Finset.mem_of_mem_erase hx'))
              · exact ⟨⟨Finset.mem_of_mem_erase hx', Finset.mem_of_mem_erase hy'⟩, hxy.2⟩
          · intro heq
            have hmem : (u, w) ∈ (P.block i₀ ×ˢ P.block i₀).filter (fun p => p.2 ∈ adj p.1) :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hw⟩, huw⟩
            rw [← heq, Finset.mem_filter, Finset.mem_product] at hmem
            have hu_in : u ∈ insert v ((P.block i₀).erase u) := by simpa [P', newBlock] using hmem.1.1
            rcases Finset.mem_insert.mp hu_in with huv | hu_er
            · exact hv_not_i0 (huv ▸ hu)
            · exact (Finset.mem_erase.mp hu_er).1 rfl
        exact Finset.card_lt_card hsub
      have hcnt_j0 : cnt (P'.block j₀) ≤ cnt (P.block j₀) := by
        apply Finset.card_le_card
        rintro ⟨x, y⟩ hxy
        rw [Finset.mem_filter, Finset.mem_product] at hxy ⊢
        have hx : x ∈ insert u ((P.block j₀).erase v) := by simpa [P', newBlock, hj0_ne] using hxy.1.1
        have hy : y ∈ insert u ((P.block j₀).erase v) := by simpa [P', newBlock, hj0_ne] using hxy.1.2
        rcases Finset.mem_insert.mp hx with hxu | hx'
        · rw [hxu] at hxy
          rcases Finset.mem_insert.mp hy with hyu | hy'
          · rw [hyu] at hxy; exact absurd hxy.2 (hirrefl u)
          · exact absurd hxy.2 (hu_no_nbr_j0 y (Finset.mem_of_mem_erase hy'))
        · rcases Finset.mem_insert.mp hy with hyu | hy'
          · rw [hyu] at hxy; exact absurd (hsym x u hxy.2) (hu_no_nbr_j0 x (Finset.mem_of_mem_erase hx'))
          · exact ⟨⟨Finset.mem_of_mem_erase hx', Finset.mem_of_mem_erase hy'⟩, hxy.2⟩
      have hcnt_other : ∀ i : Fin m, i ≠ i₀ → i ≠ j₀ → cnt (P'.block i) = cnt (P.block i) := by
        intro i h1 h2; simp [cnt, P', newBlock, h1, h2]
      unfold internalEdges
      change ∑ i : Fin m, cnt (P'.block i) < ∑ i : Fin m, cnt (P.block i)
      refine Finset.sum_lt_sum ?_ ⟨i₀, Finset.mem_univ i₀, hcnt_i0⟩
      intro i _
      by_cases h1 : i = i₀
      · subst h1; exact le_of_lt hcnt_i0
      · by_cases h2 : i = j₀
        · subst h2; exact hcnt_j0
        · exact le_of_eq (hcnt_other i h1 h2)
    exact ih (internalEdges adj P') (hk ▸ he_lt) P' rfl

/-! ## 2. Translation-robust block bias on `(ZMod a)²` (`layers.md` §"Blocks robust to arbitrary translations") -/

/-- **Translation-robust block bias** (`layers.md`): given any labeling `lab : Torus a → H`
    whose character mean has magnitude at most `2 θ`, and `s` steps of the lazy Margulis walk
    with `lazyMargulisRate ^ s ≤ θ`, for EVERY choice of per-block translations `tr : Torus a → H`,
    the average of `χ(lab(π_w x) + tr x)` over all starting vertices `x ∈ (ZMod a)²` and all
    `16^s` walk labels `w : Fin s → Fin 16` has magnitude at most `3 θ`! -/
theorem layers_block_translation_bias {a s : ℕ} [NeZero a]
    {H : Type*} [AddCommGroup H] [Finite H]
    (lab : Torus a → H) (χ : AddChar H ℂ) {θ : ℝ}
    (hθ_rate : lazyMargulisRate ^ s ≤ θ)
    (hmean_le : ‖∑ x : Torus a, χ (lab x)‖ / ((a : ℝ) ^ 2) ≤ 2 * θ)
    (tr : Torus a → H) :
    ‖∑ x : Torus a, ∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x)‖ /
        (((a : ℝ) ^ 2) * (16 : ℝ) ^ s) ≤ 3 * θ := by
  set N : ℝ := (a : ℝ) ^ 2
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne a))
  have hNpos : 0 < N := sq_pos_of_pos ha_pos
  have h16pos : (0 : ℝ) < (16 : ℝ) ^ s := by positivity
  have hcardT : (Fintype.card (Torus a) : ℝ) = N := by simp [Torus, N, sq]
  let f : Torus a → ℂ := fun x => χ (lab x)
  set μ : ℂ := ((N : ℂ)⁻¹) * ∑ x : Torus a, f x
  have hμ_norm : ‖μ‖ ≤ 2 * θ := by
    dsimp [μ]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hNpos, inv_mul_eq_div]
    exact hmean_le
  -- Factor out `χ (tr x)` on each block and take absolute values!
  have hblock_norm :
      ‖∑ x : Torus a, ∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x)‖ /
        (N * (16 : ℝ) ^ s) ≤
      (∑ x : Torus a, ‖lazyMargulisPow a s f x‖) / N := by
    have hpull : ∀ x : Torus a,
        ‖∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x)‖ =
        (16 : ℝ) ^ s * ‖lazyMargulisPow a s f x‖ := by
      intro x
      have hfactor : ∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x) =
          χ (tr x) * ∑ w : Fin s → Fin 16, f (lazyMargulisWordPerm a w x) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro w _
        rw [AddChar.map_add_eq_mul, mul_comm]
      rw [hfactor, norm_mul, addChar_norm_eq_one χ (tr x), one_mul, lazyMargulisPow_eq_avg,
        norm_mul, norm_inv, Complex.norm_natCast, Nat.cast_pow, Nat.cast_ofNat]
      field_simp [ne_of_gt h16pos]
    calc
      ‖∑ x : Torus a, ∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x)‖ / (N * (16 : ℝ) ^ s)
          ≤ (∑ x : Torus a, ‖∑ w : Fin s → Fin 16, χ (lab (lazyMargulisWordPerm a w x) + tr x)‖) /
              (N * (16 : ℝ) ^ s) := div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ((16 : ℝ) ^ s * ∑ x : Torus a, ‖lazyMargulisPow a s f x‖) / (N * (16 : ℝ) ^ s) := by
            simp_rw [hpull, ← Finset.mul_sum]
      _ = (∑ x : Torus a, ‖lazyMargulisPow a s f x‖) / N := by
            field_simp [ne_of_gt hNpos, ne_of_gt h16pos]
  -- Split `f = μ + g` where `∑ g = 0`, so `P₀ f = μ + P₀ g`!
  let g : Torus a → ℂ := fun x => f x - μ
  have hmean_g : ∑ x : Torus a, g x = 0 := by
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hNC : (Fintype.card (Torus a) : ℂ) = (N : ℂ) := by exact_mod_cast hcardT
    rw [hNC]; dsimp [μ]
    have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hNpos
    field_simp [hN0]; ring
  have hsplit_P : ∀ x : Torus a, lazyMargulisPow a s f x = μ + lazyMargulisPow a s g x := by
    intro x
    rw [lazyMargulisPow_eq_avg, lazyMargulisPow_eq_avg]
    simp only [g, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, nsmul_eq_mul, mul_sub]
    have h16C : ((16 ^ s : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by positivity)
    have h1 : ((16 ^ s : ℕ) : ℂ)⁻¹ * (((16 ^ s : ℕ) : ℂ) * μ) = μ := by
      rw [← mul_assoc, inv_mul_cancel₀ h16C, one_mul]
    rw [h1]; ring
  have hg_norm : ∑ x : Torus a, ‖g x‖ ^ 2 ≤ N := by
    have hpyth : ∑ x : Torus a, ‖g x‖ ^ 2 + N * ‖μ‖ ^ 2 = ∑ x : Torus a, ‖f x‖ ^ 2 := by
      have h1 : ∑ x : Torus a, ‖f x‖ ^ 2 = ∑ x : Torus a, (starRingEnd ℂ (f x) * f x).re := by
        apply Finset.sum_congr rfl; intro x _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h2 : ∑ x : Torus a, ‖g x‖ ^ 2 = ∑ x : Torus a, (starRingEnd ℂ (g x) * g x).re := by
        apply Finset.sum_congr rfl; intro x _
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have hexp : ∑ x : Torus a, starRingEnd ℂ (f x) * f x =
          (∑ x : Torus a, starRingEnd ℂ (g x) * g x) + (N : ℂ) * (starRingEnd ℂ μ * μ) := by
        have hpt : ∀ x, starRingEnd ℂ (f x) * f x =
            starRingEnd ℂ (g x) * g x + starRingEnd ℂ μ * g x + μ * starRingEnd ℂ (g x) +
            starRingEnd ℂ μ * μ := by
          intro x
          have hfx : f x = g x + μ := by dsimp [g]; ring
          rw [hfx, map_add]; ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
        have hconj_g : ∑ x : Torus a, starRingEnd ℂ (g x) = 0 := by
          rw [← map_sum, hmean_g, map_zero]
        rw [hmean_g, hconj_g, mul_zero, mul_zero, add_zero, add_zero, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
        have hNC : (Fintype.card (Torus a) : ℂ) = (N : ℂ) := by exact_mod_cast hcardT
        rw [hNC]; ring
      have hre := congrArg Complex.re hexp
      have hmulN : ((N : ℂ) * (starRingEnd ℂ μ * μ)).re = N * (starRingEnd ℂ μ * μ).re := by simp
      have hμ2 : (starRingEnd ℂ μ * μ).re = ‖μ‖ ^ 2 := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      rw [Complex.re_sum, Complex.add_re, Complex.re_sum, hmulN, hμ2] at hre
      rw [h1, h2]; linarith
    have hf_norm : ∑ x : Torus a, ‖f x‖ ^ 2 = N := by
      have h1 : ∀ x : Torus a, ‖f x‖ ^ 2 = 1 := fun x => by
        dsimp [f]; rw [addChar_norm_eq_one]; norm_num
      rw [Finset.sum_congr rfl (fun x _ => h1 x), Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one, hcardT]
    nlinarith [sq_nonneg ‖μ‖]
  have hPg_l2 := lazyMargulisPow_l2_bound a s g hmean_g
  have hPg_l1 : (∑ x : Torus a, ‖lazyMargulisPow a s g x‖) / N ≤ θ := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Torus a))
      (fun _ => (1 : ℝ)) (fun x => ‖lazyMargulisPow a s g x‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcardT] at hcs
    have hrate_nn : 0 ≤ lazyMargulisRate ^ s := pow_nonneg (le_of_lt lazyMargulisRate_pos) s
    have hθ_nn : 0 ≤ θ := le_trans hrate_nn hθ_rate
    have hsq : (∑ x : Torus a, ‖lazyMargulisPow a s g x‖) ^ 2 ≤ (N * θ) ^ 2 := by
      have hrate2 : (lazyMargulisRate ^ s) ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hrate_nn hθ_rate 2
      have h1 : ∑ x : Torus a, ‖lazyMargulisPow a s g x‖ ^ 2 ≤ θ ^ 2 * N := by
        calc
          _ ≤ (lazyMargulisRate ^ s) ^ 2 * ∑ x : Torus a, ‖g x‖ ^ 2 := hPg_l2
          _ ≤ θ ^ 2 * N := mul_le_mul hrate2 hg_norm (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (sq_nonneg _)
      nlinarith
    have hsum_le : ∑ x : Torus a, ‖lazyMargulisPow a s g x‖ ≤ N * θ := by
      have hnn := Finset.sum_nonneg (s := (Finset.univ : Finset (Torus a)))
        (f := fun x => ‖lazyMargulisPow a s g x‖) (fun _ _ => norm_nonneg _)
      have hNt_nn : 0 ≤ N * θ := mul_nonneg (le_of_lt hNpos) hθ_nn
      by_contra hlt
      push Not at hlt
      nlinarith
    exact (div_le_iff₀ hNpos).mpr (by linarith)
  have htri : (∑ x : Torus a, ‖lazyMargulisPow a s f x‖) / N ≤ ‖μ‖ + (∑ x : Torus a, ‖lazyMargulisPow a s g x‖) / N := by
    have h1 : ∑ x : Torus a, ‖lazyMargulisPow a s f x‖ ≤
        N * ‖μ‖ + ∑ x : Torus a, ‖lazyMargulisPow a s g x‖ := by
      calc
        ∑ x : Torus a, ‖lazyMargulisPow a s f x‖
            ≤ ∑ x : Torus a, (‖μ‖ + ‖lazyMargulisPow a s g x‖) :=
              Finset.sum_le_sum (fun x _ => by rw [hsplit_P x]; exact norm_add_le _ _)
        _ = N * ‖μ‖ + ∑ x : Torus a, ‖lazyMargulisPow a s g x‖ := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardT]
    rw [div_le_iff₀ hNpos]
    have hmul : (‖μ‖ + (∑ x : Torus a, ‖lazyMargulisPow a s g x‖) / N) * N =
        N * ‖μ‖ + ∑ x : Torus a, ‖lazyMargulisPow a s g x‖ := by
      field_simp [ne_of_gt hNpos]
    linarith
  linarith

end JalanMoshkovitz
