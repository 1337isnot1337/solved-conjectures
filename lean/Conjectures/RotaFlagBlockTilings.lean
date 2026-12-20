import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Matroid.Minor.Contract
import Mathlib.Combinatorics.Matroid.Minor.Restrict
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Prescribed-block Hall criterion for flag-adapted Rota instances

Formalization of the prescribed-block tiling criterion in
`results/rota-flag-block-tilings/PROOF.md`.

Rows form a finite type `α`, columns a finite type `β`, both of cardinality `n`, and the
bipartite graph is an arbitrary relation `adj : α → β → Prop`.  The prescribed row blocks are
the fibres of a labelling `blk : α → ι`, each of size `s`.  A factor of complete `K_{s,s}`
blocks using exactly these row blocks is a labelling `colBlk : β → ι` of the columns whose
fibres also have size `s` (so the column blocks are matched bijectively with the row blocks by
their common label) such that every row of block `i` is adjacent to every column of block `i`.

Contents:
* `exists_prescribed_factor` / `not_exists_prescribed_factor` / `prescribed_factor_threshold_iff`:
  the universal threshold `n ≥ 2 s K` and its sharpness (for `0 < n`);
* `exists_prescribed_factor_of_budgets` / `not_exists_prescribed_factor_of_budgets` /
  `prescribed_factor_budgets_iff`: the separate-budget criterion
  `min K_L m + min K_R m ≤ m`, `m = n / s`, and its sharpness;
* `flag_grid_schedule`: the iterated grid assignment behind the flag transfer;
* `flag_transfer`: the flag transfer theorem, with the square Rota statement for each nonunit
  quotient layer as an explicit hypothesis.
-/

namespace RotaFlagBlockTilings

open Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι]

/-- The columns that the row `a` is not adjacent to. -/
def rowMissing (adj : α → β → Prop) (a : α) : Finset β := univ.filter fun b => ¬ adj a b

/-- The rows that the column `b` is not adjacent to. -/
def colMissing (adj : α → β → Prop) (b : β) : Finset α := univ.filter fun a => ¬ adj a b

/-- Every row misses at most `KL` columns and every column misses at most `KR` rows. -/
def MissingDegreeLE (adj : α → β → Prop) (KL KR : ℕ) : Prop :=
  (∀ a, #(rowMissing adj a) ≤ KL) ∧ ∀ b, #(colMissing adj b) ≤ KR

/-- The fibres of the labelling `blk` (the blocks) all have exactly `s` elements. -/
def IsBlockPartition {γ : Type*} [Fintype γ] (blk : γ → ι) (s : ℕ) : Prop :=
  ∀ i, #(univ.filter fun c => blk c = i) = s

/-- `colBlk` partitions the columns into blocks of size `s`, the column block labelled `i` being
matched with the prescribed row block labelled `i`, and matched blocks are completely
adjacent: together they form a `K_{s,s}`-factor using exactly the prescribed row blocks. -/
def IsPrescribedFactor (adj : α → β → Prop) (blk : α → ι) (s : ℕ) (colBlk : β → ι) : Prop :=
  IsBlockPartition colBlk s ∧ ∀ a b, blk a = colBlk b → adj a b

/-! ### Auxiliary counting lemmas -/

lemma card_filter_equiv {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ) (p : δ → Prop)
    [DecidablePred p] [DecidablePred fun c => p (e c)] :
    #(univ.filter fun c => p (e c)) = #(univ.filter p) := by
  rw [← Finset.card_map e.toEmbedding]
  congr 1
  ext d
  simp only [mem_map, mem_filter, mem_univ, true_and, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨c, hc, rfl⟩; exact hc
  · intro hd; exact ⟨e.symm d, by simpa using hd, by simp⟩

lemma card_eq_card_mul_of_isBlockPartition {γ : Type*} [Fintype γ] {blk : γ → ι} {s : ℕ}
    (h : IsBlockPartition blk s) : Fintype.card γ = Fintype.card ι * s := by
  have := Finset.card_eq_sum_card_fiberwise (f := blk) (s := univ) (t := univ)
    (by intro x _; simp)
  rw [card_univ] at this
  rw [this]
  trans ∑ _i : ι, s
  · exact sum_congr rfl (fun i _ => by convert h i)
  · simp

lemma card_fst_fiber (s : ℕ) (i : ι) :
    #(univ.filter fun x : ι × Fin s => x.1 = i) = s := by
  have : (univ.filter fun x : ι × Fin s => x.1 = i) = ({i} : Finset ι) ×ˢ (univ : Finset (Fin s)) := by
    ext x; simp [Prod.ext_iff, eq_comm]
  rw [this, card_product]; simp

lemma isBlockPartition_comp {γ δ : Type*} [Fintype γ] [Fintype δ] (e : γ ≃ δ) {b : δ → ι}
    {s : ℕ} (hb : IsBlockPartition b s) : IsBlockPartition (fun c => b (e c)) s := by
  intro i
  exact (card_filter_equiv e (fun y => b y = i)).trans (hb i)

/-! ### The sufficient condition -/

/-- The common neighbourhood of the prescribed row block `i`. -/
def blockNbr (adj : α → β → Prop) (blk : α → ι) (i : ι) : Finset β :=
  univ.filter fun b => ∀ a, blk a = i → adj a b

lemma card_blockNbr_compl_le (adj : α → β → Prop) (blk : α → ι) {s KL : ℕ}
    (hblk : IsBlockPartition blk s) (hrow : ∀ a, #(rowMissing adj a) ≤ KL) (i : ι) :
    #(univ.filter fun b => b ∉ blockNbr adj blk i) ≤ s * KL := by
  have hsub : (univ.filter fun b => b ∉ blockNbr adj blk i) ⊆
      (univ.filter fun a => blk a = i).biUnion (rowMissing adj) := by
    intro b hb
    simp only [blockNbr, mem_filter, mem_univ, true_and, not_forall] at hb
    obtain ⟨a, ha, hab⟩ := hb
    simp only [mem_biUnion, mem_filter, mem_univ, true_and, rowMissing]
    exact ⟨a, ha, hab⟩
  refine (card_le_card hsub).trans ?_
  refine (card_biUnion_le_card_mul _ _ KL (fun a _ => hrow a)).trans ?_
  rw [hblk i]

lemma card_blockNbr_ge (adj : α → β → Prop) (blk : α → ι) {s KL : ℕ}
    (hblk : IsBlockPartition blk s) (hrow : ∀ a, #(rowMissing adj a) ≤ KL) (i : ι) :
    Fintype.card β ≤ #(blockNbr adj blk i) + s * KL := by
  have h1 := card_blockNbr_compl_le adj blk hblk hrow i
  have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset β))
    (fun b => b ∈ blockNbr adj blk i)
  have h3 : (univ.filter fun b => b ∈ blockNbr adj blk i) = blockNbr adj blk i := by
    ext b; simp
  rw [h3, card_univ] at h2
  omega

lemma card_incompatible_le (adj : α → β → Prop) (blk : α → ι) {KR : ℕ}
    (hcol : ∀ b, #(colMissing adj b) ≤ KR) (b : β) :
    #(univ.filter fun i => b ∉ blockNbr adj blk i) ≤ KR := by
  have hsub : (univ.filter fun i => b ∉ blockNbr adj blk i) ⊆ (colMissing adj b).image blk := by
    intro i hi
    simp only [blockNbr, mem_filter, mem_univ, true_and, not_forall] at hi
    obtain ⟨a, ha, hab⟩ := hi
    simp only [mem_image, colMissing, mem_filter, mem_univ, true_and]
    exact ⟨a, hab, ha⟩
  exact (card_le_card hsub).trans (card_image_le.trans (hcol b))

/-- A capacitated Hall argument: if every nonempty set `T` of row blocks has at least `s * #T`
columns in the union of its common neighbourhoods, the prescribed factor exists. -/
lemma exists_factor_of_hall (adj : α → β → Prop) (blk : α → ι) {s : ℕ}
    (hcard : Fintype.card β = Fintype.card ι * s)
    (hhall : ∀ T : Finset ι, s * #T ≤ #(T.biUnion (blockNbr adj blk))) :
    ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk := by
  let t : ι × Fin s → Finset β := fun x => blockNbr adj blk x.1
  have hH : ∀ S : Finset (ι × Fin s), #S ≤ #(S.biUnion t) := by
    intro S
    have hS : S ⊆ S.image Prod.fst ×ˢ (univ : Finset (Fin s)) := by
      intro x hx; simp only [mem_product, mem_image, mem_univ, and_true]; exact ⟨x, hx, rfl⟩
    have h1 : #S ≤ #(S.image Prod.fst) * s := by
      simpa [card_product] using card_le_card hS
    have h2 : S.biUnion t = (S.image Prod.fst).biUnion (blockNbr adj blk) := by
      ext b; simp [t]
    rw [h2]
    have := hhall (S.image Prod.fst)
    rw [mul_comm] at h1
    omega
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨hinj, by simp [hcard]⟩
  let e := Equiv.ofBijective f hbij
  refine ⟨fun b => (e.symm b).1, ?_, ?_⟩
  · intro i
    rw [card_filter_equiv e.symm (fun x => x.1 = i), card_fst_fiber]
  · intro a b hab
    have hb : b = f (e.symm b) := (Equiv.ofBijective_apply_symm_apply f hbij b).symm
    have hmem := hf (e.symm b)
    rw [← hb] at hmem
    simp only [t, blockNbr, mem_filter, mem_univ, true_and] at hmem
    exact hmem a hab

/-- **Separate row and column budgets (sufficiency).**  Let rows `α` and columns `β` both have
`n` elements, let every row miss at most `KL` columns and every column miss at most `KR` rows,
and prescribe any partition of the rows into blocks of size `s`.  With `m = n / s`, if
`min KL m + min KR m ≤ m` then there is a factor of complete `K_{s,s}` blocks using exactly the
prescribed row blocks. -/
theorem exists_prescribed_factor_of_budgets (n s KL KR : ℕ) (adj : α → β → Prop)
    (blk : α → ι) (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hmiss : MissingDegreeLE adj KL KR) (hblk : IsBlockPartition blk s)
    (hbudget : min KL (n / s) + min KR (n / s) ≤ n / s) :
    ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk := by
  have hn : n = Fintype.card ι * s := by rw [← hα]; exact card_eq_card_mul_of_isBlockPartition hblk
  refine exists_factor_of_hall adj blk (by rw [hβ, hn]) ?_
  intro T
  rcases Nat.eq_zero_or_pos s with hs | hs
  · simp [hs]
  have hm : n / s = Fintype.card ι := by
    rw [hn, Nat.mul_div_cancel _ hs]
  rw [hm] at hbudget
  have hTm : #T ≤ Fintype.card ι := card_le_univ T
  by_cases hT : #T ≤ KR
  · rcases T.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
    · simp
    have hT1 : 1 ≤ #T := card_pos.mpr ⟨i0, hi0⟩
    have hge := card_blockNbr_ge adj blk hblk hmiss.1 i0
    have hsub : blockNbr adj blk i0 ⊆ T.biUnion (blockNbr adj blk) :=
      subset_biUnion_of_mem _ hi0
    have hle := card_le_card hsub
    have hnum : #T + KL ≤ Fintype.card ι := by omega
    have : s * (#T + KL) ≤ s * Fintype.card ι := Nat.mul_le_mul_left s hnum
    rw [hβ, hn] at hge
    nlinarith
  · replace hT := not_le.mp hT
    have huniv : T.biUnion (blockNbr adj blk) = univ := by
      apply eq_univ_of_forall
      intro b
      have hinc := card_incompatible_le adj blk hmiss.2 b
      by_contra hb
      have hsub : T ⊆ univ.filter fun i => b ∉ blockNbr adj blk i := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and]
        intro hbi
        exact hb (mem_biUnion.mpr ⟨i, hi, hbi⟩)
      have := card_le_card hsub
      omega
    rw [huniv, card_univ, hβ, hn, mul_comm]
    exact Nat.mul_le_mul_right s hTm

/-- **Universal threshold (sufficiency).**  If rows and columns both have `n` elements, every
vertex misses at most `K` adjacencies to the opposite side, and the rows are partitioned into
prescribed blocks of size `s`, then `n ≥ 2 s K` guarantees a factor of complete `K_{s,s}`
blocks using exactly the prescribed row blocks.  (The hypothesis `s ∣ n` of the written
theorem is implied by the block partition.) -/
theorem exists_prescribed_factor (n s K : ℕ) (adj : α → β → Prop) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hmiss : MissingDegreeLE adj K K) (hblk : IsBlockPartition blk s)
    (hn : 2 * s * K ≤ n) :
    ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk := by
  refine exists_prescribed_factor_of_budgets n s K K adj blk hα hβ hmiss hblk ?_
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp
  have hnm : n = Fintype.card ι * s := by rw [← hα]; exact card_eq_card_mul_of_isBlockPartition hblk
  have hm : n / s = Fintype.card ι := by rw [hnm, Nat.mul_div_cancel _ hs]
  rw [hm]
  have : s * (2 * K) ≤ s * Fintype.card ι := by
    rw [hnm] at hn; nlinarith
  have := Nat.le_of_mul_le_mul_left this hs
  omega

/-! ### Sharpness -/

/-- A relabelling of the rows by `ι × Fin s` that sends every row of block `i` to `(i, _)`. -/
lemma exists_blockEquiv {blk : α → ι} {s : ℕ} (hblk : IsBlockPartition blk s) :
    ∃ r : α ≃ ι × Fin s, ∀ a, (r a).1 = blk a := by
  have hfib : ∀ i, Fintype.card {a // blk a = i} = s := by
    intro i; rw [Fintype.card_subtype]; exact hblk i
  let g : ∀ i, {a // blk a = i} ≃ Fin s := fun i => Fintype.equivFinOfCardEq (hfib i)
  let r : α ≃ ι × Fin s :=
    (Equiv.sigmaFiberEquiv blk).symm.trans ((Equiv.sigmaCongrRight g).trans
      (Equiv.sigmaEquivProd ι (Fin s)))
  refine ⟨r, fun a => ?_⟩
  simp [r, Equiv.sigmaFiberEquiv, Equiv.sigmaCongrRight, Equiv.sigmaEquivProd]

/-- **Separate row and column budgets (sharpness).**  Conversely, if
`m < min KL m + min KR m` with `m = n / s`, then for *every* prescribed partition of `n` rows into
blocks of size `s` there is a bipartite graph with row missing degrees at most `KL` and column
missing degrees at most `KR` with no factor that uses exactly the prescribed row blocks. -/
theorem not_exists_prescribed_factor_of_budgets (n s KL KR : ℕ) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (hblk : IsBlockPartition blk s)
    (hbudget : n / s < min KL (n / s) + min KR (n / s)) :
    ∃ adj : α → β → Prop, MissingDegreeLE adj KL KR ∧
      ¬ ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk := by
  have hn : n = Fintype.card ι * s := by rw [← hα]; exact card_eq_card_mul_of_isBlockPartition hblk
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp at hbudget
  set m := Fintype.card ι with hmdef
  have hm : n / s = m := by rw [hn, Nat.mul_div_cancel _ hs]
  rw [hm] at hbudget
  -- choose `L = min KR m` selected row blocks and `P = min KL m` column labels
  obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι))
    (n := min KR m) (by rw [card_univ]; exact min_le_right _ _)
  obtain ⟨Q, -, hQ⟩ := Finset.exists_subset_card_eq (s := (univ : Finset ι))
    (n := min KL m) (by rw [card_univ]; exact min_le_right _ _)
  obtain ⟨r, hr⟩ := exists_blockEquiv hblk
  have hβ' : Fintype.card β = Fintype.card (ι × Fin s) := by
    rw [hβ, hn, Fintype.card_prod, Fintype.card_fin]
  let eβ : β ≃ ι × Fin s := Fintype.equivOfCardEq hβ'
  -- the `j`-th row of a selected block misses the columns `(q, j)` with `q ∈ Q`
  let adj : α → β → Prop := fun a b =>
    ¬ (blk a ∈ S ∧ (eβ b).2 = (r a).2 ∧ (eβ b).1 ∈ Q)
  refine ⟨adj, ⟨?_, ?_⟩, ?_⟩
  · intro a
    by_cases ha : blk a ∈ S
    · have : rowMissing adj a = univ.filter fun b => eβ b ∈ Q ×ˢ ({(r a).2} : Finset (Fin s)) := by
        ext b
        simp only [rowMissing, adj, mem_filter, mem_univ, true_and, not_not, ha, mem_product,
          mem_singleton]
        tauto
      rw [this, card_filter_equiv eβ (fun x => x ∈ Q ×ˢ ({(r a).2} : Finset (Fin s)))]
      simp only [filter_mem_eq_inter, univ_inter, card_product, card_singleton, mul_one, hQ]
      exact min_le_left _ _
    · have : rowMissing adj a = ∅ := by
        ext b; simp [rowMissing, adj, ha]
      simp [this]
  · intro b
    by_cases hb : (eβ b).1 ∈ Q
    · have : colMissing adj b = univ.filter fun a => r a ∈ S ×ˢ ({(eβ b).2} : Finset (Fin s)) := by
        ext a; simp only [colMissing, adj, mem_filter, mem_univ, true_and, not_not, mem_product,
          mem_singleton, hr, hb, and_true]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
        · rintro ⟨h1, h2⟩; exact ⟨h1, h2.symm⟩
      rw [this, card_filter_equiv r (fun x => x ∈ S ×ˢ ({(eβ b).2} : Finset (Fin s)))]
      simp only [filter_mem_eq_inter, univ_inter, card_product, card_singleton, mul_one, hS]
      exact min_le_left _ _
    · have : colMissing adj b = ∅ := by
        ext a; simp [colMissing, adj, hb]
      simp [this]
  · rintro ⟨colBlk, hpart, hcomp⟩
    -- columns matched to selected blocks avoid the labels in `Q`
    have hsub : (univ.filter fun b => colBlk b ∈ S) ⊆ univ.filter fun b => eβ b ∈ Qᶜ ×ˢ univ := by
      intro b hb
      simp only [mem_filter, mem_univ, true_and] at hb
      simp only [mem_filter, mem_univ, true_and, mem_product, mem_compl, and_true]
      intro hq
      let a := r.symm (colBlk b, (eβ b).2)
      have hba : blk a = colBlk b := by rw [← hr]; simp [a]
      have := hcomp a b hba
      apply this
      refine ⟨by rw [hba]; exact hb, by simp [a], hq⟩
    have h1 : #(univ.filter fun b => colBlk b ∈ S) = #S * s := by
      rw [Finset.card_eq_sum_card_fiberwise (f := colBlk) (t := S) (by intro x hx; simpa using hx)]
      have : ∀ i ∈ S, #((univ.filter fun b => colBlk b ∈ S).filter fun b => colBlk b = i) = s := by
        intro i hi
        rw [← hpart i]; congr 1; ext b; simp only [mem_filter, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · intro h; exact ⟨h ▸ hi, h⟩
      rw [sum_congr rfl this, sum_const, smul_eq_mul]
    have h2 : #(univ.filter fun b => eβ b ∈ Qᶜ ×ˢ (univ : Finset (Fin s))) = (m - min KL m) * s := by
      rw [card_filter_equiv eβ (fun x => x ∈ Qᶜ ×ˢ (univ : Finset (Fin s)))]
      have : (univ.filter fun x : ι × Fin s => x ∈ Qᶜ ×ˢ (univ : Finset (Fin s))) =
          Qᶜ ×ˢ (univ : Finset (Fin s)) := by ext x; simp
      rw [this, card_product, card_compl, hQ, card_univ, Fintype.card_fin]
    have h3 := card_le_card hsub
    rw [h1, h2, hS] at h3
    have h4 := Nat.le_of_mul_le_mul_right h3 hs
    omega

/-- **Universal threshold (sharpness).**  If `0 < n < 2 s K`, then for every prescribed partition
of `n` rows into blocks of size `s` there is a bipartite graph on `n` rows and `n` columns in which
every vertex misses at most `K` opposite adjacencies, but no factor of complete `K_{s,s}` blocks
uses exactly the prescribed row blocks.  (For `n = 0` the empty factor always exists, so the
hypothesis `0 < n` is needed.) -/
theorem not_exists_prescribed_factor (n s K : ℕ) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (hblk : IsBlockPartition blk s)
    (hpos : 0 < n) (hn : n < 2 * s * K) :
    ∃ adj : α → β → Prop, MissingDegreeLE adj K K ∧
      ¬ ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk := by
  refine not_exists_prescribed_factor_of_budgets n s K K blk hα hβ hblk ?_
  have hnm : n = Fintype.card ι * s := by rw [← hα]; exact card_eq_card_mul_of_isBlockPartition hblk
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs; simp at hn
  have hm : n / s = Fintype.card ι := by rw [hnm, Nat.mul_div_cancel _ hs]
  rw [hm]
  have hm0 : 0 < Fintype.card ι := by
    rcases Nat.eq_zero_or_pos (Fintype.card ι) with h | h
    · rw [h] at hnm; omega
    · exact h
  have : s * Fintype.card ι < s * (2 * K) := by rw [hnm] at hn; nlinarith
  have := Nat.lt_of_mul_lt_mul_left this
  omega

/-- **Exact threshold.**  For `0 < n` and every prescribed partition of the rows into blocks of
size `s`, the statement "every bipartite graph on `n + n` vertices with all missing degrees at
most `K` has a `K_{s,s}`-factor using the prescribed row blocks" holds iff `2 s K ≤ n`. -/
theorem prescribed_factor_threshold_iff (n s K : ℕ) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (hblk : IsBlockPartition blk s)
    (hpos : 0 < n) :
    (∀ adj : α → β → Prop, MissingDegreeLE adj K K →
      ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk) ↔ 2 * s * K ≤ n := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨adj, hmiss, hno⟩ := not_exists_prescribed_factor n s K blk hα hβ hblk hpos hlt
    exact hno (h adj hmiss)
  · intro hn adj hmiss
    exact exists_prescribed_factor n s K adj blk hα hβ hmiss hblk hn

/-- **Exact separate-budget criterion.**  With `m = n / s`, the guarantee holds for every graph
with row missing degrees at most `KL` and column missing degrees at most `KR` iff
`min KL m + min KR m ≤ m`. -/
theorem prescribed_factor_budgets_iff (n s KL KR : ℕ) (blk : α → ι)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (hblk : IsBlockPartition blk s) :
    (∀ adj : α → β → Prop, MissingDegreeLE adj KL KR →
      ∃ colBlk : β → ι, IsPrescribedFactor adj blk s colBlk) ↔
      min KL (n / s) + min KR (n / s) ≤ n / s := by
  constructor
  · intro h
    by_contra hlt
    replace hlt := not_le.mp hlt
    obtain ⟨adj, hmiss, hno⟩ :=
      not_exists_prescribed_factor_of_budgets n s KL KR blk hα hβ hblk hlt
    exact hno (h adj hmiss)
  · intro hb adj hmiss
    exact exists_prescribed_factor_of_budgets n s KL KR adj blk hα hβ hmiss hblk hb


/-! ### Non-vacuity: prescribed partitions of `Fin n` exist whenever `s ∣ n` -/

/-- Whenever `s ∣ n`, the rows `Fin n` have a partition into `n / s` blocks of size `s`. -/
theorem exists_isBlockPartition_fin (n s : ℕ) (h : s ∣ n) :
    ∃ blk : Fin n → Fin (n / s), IsBlockPartition blk s := by
  rcases Nat.eq_zero_or_pos s with hs | hs
  · subst hs
    obtain rfl : n = 0 := Nat.eq_zero_of_zero_dvd h
    exact ⟨fun x => x.elim0, fun i => i.elim0⟩
  have hn : n = n / s * s := (Nat.div_mul_cancel h).symm
  let e : Fin n ≃ Fin (n / s) × Fin s := (finCongr hn).trans finProdFinEquiv.symm
  refine ⟨fun x => (e x).1, fun i => ?_⟩
  have key : #(univ.filter fun c => (e c).1 = i) = s := by
    rw [card_filter_equiv e (fun x : Fin (n / s) × Fin s => x.1 = i)]
    convert card_fst_fiber s i using 2
    ext x; simp
  convert key using 2
  ext c; simp

/-! ### Regular bipartite graphs have perfect matchings -/

/-- If every row and every column of the relation `adj` has exactly `k ≥ 1` neighbours, and
the two sides have the same size, there is a bijection `f` with `adj a (f a)` for all `a`. -/
lemma exists_bijective_of_regular (adj : α → β → Prop) [DecidableRel adj] (k : ℕ) (hk : 0 < k)
    (hcard : Fintype.card α = Fintype.card β)
    (hrow : ∀ a, #(univ.filter fun b => adj a b) = k)
    (hcol : ∀ b, #(univ.filter fun a => adj a b) = k) :
    ∃ f : α → β, Function.Bijective f ∧ ∀ a, adj a (f a) := by
  let t : α → Finset β := fun a => univ.filter fun b => adj a b
  have hH : ∀ T : Finset α, #T ≤ #(T.biUnion t) := by
    intro T
    have hdc := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow adj (s := T)
      (t := T.biUnion t)
    have h1 : ∀ a ∈ T, #((T.biUnion t).bipartiteAbove adj a) = k := by
      intro a ha
      rw [← hrow a]
      congr 1
      ext b
      simp only [bipartiteAbove, mem_filter, mem_biUnion, mem_univ, true_and, t]
      exact ⟨fun h => h.2, fun h => ⟨⟨a, ha, h⟩, h⟩⟩
    have h2 : ∀ b ∈ T.biUnion t, #(T.bipartiteBelow adj b) ≤ k := by
      intro b _
      rw [← hcol b]
      apply card_le_card
      intro a ha
      simp only [bipartiteBelow, mem_filter, mem_univ, true_and] at ha ⊢
      exact ha.2
    rw [sum_congr rfl h1, sum_const, smul_eq_mul] at hdc
    have h3 := sum_le_sum h2
    rw [← hdc, sum_const, smul_eq_mul] at h3
    exact Nat.le_of_mul_le_mul_right h3 hk
  obtain ⟨f, hinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hH
  refine ⟨f, ?_, fun a => by simpa [t] using hf a⟩
  rw [Fintype.bijective_iff_injective_and_card]
  exact ⟨hinj, hcard⟩

/-! ### The grid schedule behind the flag transfer

A partial schedule assigns some cells of the row-column grid to layers (`P a b = some j`) and
leaves the remaining cells free (`P a b = none`). -/

section Schedule

variable {J : Type*} [Fintype J] {ιs : J → Type*} [∀ j, Fintype (ιs j)]

/-- Invariant of a partial schedule that has processed the layers in `done`. -/
def ScheduleInv (n : ℕ) (d : J → ℕ) (blk : ∀ j, α → ιs j) (ord done : List J)
    (P : α → β → Option J) : Prop :=
  (∀ a, #(univ.filter fun b => P a b = none) + (done.map d).sum = n) ∧
  (∀ b, #(univ.filter fun a => P a b = none) + (done.map d).sum = n) ∧
  (∀ j ∈ done, (∀ a, #(univ.filter fun b => P a b = some j) = d j) ∧
      ∀ b, #(univ.filter fun a => P a b = some j) = d j) ∧
  (∀ j ∈ done, j ∈ ord → ∃ colBlk : β → ιs j, IsBlockPartition colBlk (d j) ∧
      ∀ a b, P a b = some j ↔ blk j a = colBlk b) ∧
  (∀ j, j ∉ done → ∀ a b, P a b ≠ some j)

lemma scheduleInv_nil (n : ℕ) (d : J → ℕ) (blk : ∀ j, α → ιs j) (ord : List J)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) :
    ScheduleInv (β := β) n d blk ord [] (fun _ _ => none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a; simp [hβ]
  · intro b; simp [hα]
  · simp
  · simp
  · intro j _ a b; simp

/-- Extending a partial schedule by one more layer `j`. -/
lemma scheduleInv_extend {n : ℕ} {d : J → ℕ} {blk : ∀ j, α → ιs j} {ord done : List J}
    {P P' : α → β → Option J} {j : J} (hinv : ScheduleInv n d blk ord done P) (hj : j ∉ done)
    (hsame : ∀ a b j', j' ≠ j → (P' a b = some j' ↔ P a b = some j'))
    (hrow : ∀ a, #(univ.filter fun b => P' a b = none) + d j =
      #(univ.filter fun b => P a b = none))
    (hcol : ∀ b, #(univ.filter fun a => P' a b = none) + d j =
      #(univ.filter fun a => P a b = none))
    (hjrow : ∀ a, #(univ.filter fun b => P' a b = some j) = d j)
    (hjcol : ∀ b, #(univ.filter fun a => P' a b = some j) = d j)
    (hjblk : j ∈ ord → ∃ colBlk : β → ιs j, IsBlockPartition colBlk (d j) ∧
      ∀ a b, P' a b = some j ↔ blk j a = colBlk b) :
    ScheduleInv n d blk ord (done ++ [j]) P' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hinv
  have hne : ∀ j' ∈ done, j' ≠ j := fun j' hj' h => hj (h ▸ hj')
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    have := h1 a; have := hrow a
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    omega
  · intro b
    have := h2 b; have := hcol b
    simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons,
      List.sum_nil]
    omega
  · intro j' hj'
    rcases List.mem_append.mp hj' with hj' | hj'
    · have hfa : ∀ a, (univ.filter fun b => P' a b = some j') =
          univ.filter fun b => P a b = some j' := by
        intro a; ext b; simp [hsame a b j' (hne j' hj')]
      have hfb : ∀ b, (univ.filter fun a => P' a b = some j') =
          univ.filter fun a => P a b = some j' := by
        intro b; ext a; simp [hsame a b j' (hne j' hj')]
      exact ⟨fun a => by rw [hfa]; exact (h3 j' hj').1 a,
        fun b => by rw [hfb]; exact (h3 j' hj').2 b⟩
    · simp only [List.mem_singleton] at hj'
      subst hj'
      exact ⟨hjrow, hjcol⟩
  · intro j' hj' hord
    rcases List.mem_append.mp hj' with hj' | hj'
    · obtain ⟨colBlk, hpart, hiff⟩ := h4 j' hj' hord
      exact ⟨colBlk, hpart, fun a b => by rw [hsame a b j' (hne j' hj')]; exact hiff a b⟩
    · simp only [List.mem_singleton] at hj'
      subst hj'
      exact hjblk hord
  · intro j' hj' a b
    have hj'1 : j' ∉ done := fun h => hj' (List.mem_append_left _ h)
    have hj'2 : j' ≠ j := fun h => hj' (List.mem_append_right _ (by simp [h]))
    intro h
    exact h5 j' hj'1 a b ((hsame a b j' hj'2).mp h)

/-- One step of the prescribed-block phase: the Hall criterion places a nonunit layer. -/
lemma scheduleInv_step_block {n : ℕ} {d : J → ℕ} {blk : ∀ j, α → ιs j} {ord done : List J}
    {P : α → β → Option J} {j : J} (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hinv : ScheduleInv n d blk ord done P) (hj : j ∉ done)
    (hblk : IsBlockPartition (blk j) (d j)) (hres : 2 * d j * (done.map d).sum ≤ n) :
    ∃ P' : α → β → Option J, ScheduleInv n d blk ord (done ++ [j]) P' := by
  let adj : α → β → Prop := fun a b => P a b = none
  have hmiss : MissingDegreeLE adj (done.map d).sum (done.map d).sum := by
    constructor
    · intro a
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset β))
        (fun b => P a b = none)
      have := hinv.1 a
      rw [card_univ, hβ] at h
      have : #(rowMissing adj a) = #(univ.filter fun b => ¬ P a b = none) := by
        unfold rowMissing; congr 1; ext b; simp [adj]
      omega
    · intro b
      have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset α))
        (fun a => P a b = none)
      have := hinv.2.1 b
      rw [card_univ, hα] at h
      have : #(colMissing adj b) = #(univ.filter fun a => ¬ P a b = none) := by
        unfold colMissing; congr 1; ext a; simp [adj]
      omega
  obtain ⟨colBlk, hpart, hcomp⟩ :=
    exists_prescribed_factor n (d j) (done.map d).sum adj (blk j) hα hβ hmiss hblk hres
  have hfree : ∀ a b, blk j a = colBlk b → P a b = none := hcomp
  have hnotj : ∀ a b, P a b ≠ some j := hinv.2.2.2.2 j hj
  let P' : α → β → Option J := fun a b => if blk j a = colBlk b then some j else P a b
  refine ⟨P', scheduleInv_extend hinv hj ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro a b j' hj'
    simp only [P']
    split_ifs with h
    · simp only [Option.some.injEq, hfree a b h, reduceCtorEq, iff_false]
      exact fun h' => hj' h'.symm
    · rfl
  · intro a
    have hsub : (univ.filter fun b => colBlk b = blk j a) ⊆ univ.filter fun b => P a b = none := by
      intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hfree a b hb.symm
    have heq : (univ.filter fun b => P' a b = none) =
        (univ.filter fun b => P a b = none) \ univ.filter fun b => colBlk b = blk j a := by
      ext b; simp only [P', mem_filter, mem_univ, true_and, mem_sdiff]
      split_ifs with h <;> simp [h, eq_comm]
    rw [heq, card_sdiff_of_subset hsub, hpart (blk j a)]
    have := card_le_card hsub
    rw [hpart (blk j a)] at this
    omega
  · intro b
    have hsub : (univ.filter fun a => blk j a = colBlk b) ⊆ univ.filter fun a => P a b = none := by
      intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact hfree a b ha
    have heq : (univ.filter fun a => P' a b = none) =
        (univ.filter fun a => P a b = none) \ univ.filter fun a => blk j a = colBlk b := by
      ext a; simp only [P', mem_filter, mem_univ, true_and, mem_sdiff]
      split_ifs with h <;> simp [h]
    rw [heq, card_sdiff_of_subset hsub, hblk (colBlk b)]
    have := card_le_card hsub
    rw [hblk (colBlk b)] at this
    omega
  · intro a
    rw [← hpart (blk j a)]
    congr 1; ext b; simp only [P', mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp only [hnotj a b, false_iff]; exact fun h' => h h'.symm
  · intro b
    rw [← hblk (colBlk b)]
    congr 1; ext a; simp only [P', mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp only [hnotj a b, false_iff]; exact h
  · intro _
    refine ⟨colBlk, hpart, fun a b => ?_⟩
    simp only [P']
    split_ifs with h
    · simp [h]
    · simp only [hnotj a b, false_iff]; exact h

/-- One step of the unit phase: a perfect matching of the regular free graph places a layer
with increment one. -/
lemma scheduleInv_step_unit {n : ℕ} {d : J → ℕ} {blk : ∀ j, α → ιs j} {ord done : List J}
    {P : α → β → Option J} {j : J} (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (hinv : ScheduleInv n d blk ord done P) (hj : j ∉ done) (hj1 : d j = 1) (hjord : j ∉ ord)
    (hroom : (done.map d).sum + 1 ≤ n) :
    ∃ P' : α → β → Option J, ScheduleInv n d blk ord (done ++ [j]) P' := by
  obtain ⟨f, hbij, hf⟩ := exists_bijective_of_regular (fun a b => P a b = none) (n - (done.map d).sum)
    (by omega) (by rw [hα, hβ]) (fun a => by have := hinv.1 a; omega)
    (fun b => by have := hinv.2.1 b; omega)
  have hnotj : ∀ a b, P a b ≠ some j := hinv.2.2.2.2 j hj
  let P' : α → β → Option J := fun a b => if f a = b then some j else P a b
  have hrowj : ∀ a, (univ.filter fun b => f a = b) = {f a} := by
    intro a; ext b; simp [eq_comm]
  have hcolj : ∀ b, #(univ.filter fun a => f a = b) = 1 := by
    intro b
    obtain ⟨a, rfl⟩ := hbij.2 b
    have : (univ.filter fun a' => f a' = f a) = {a} := by
      ext a'; simp [hbij.1.eq_iff]
    rw [this, card_singleton]
  refine ⟨P', scheduleInv_extend hinv hj ?_ ?_ ?_ ?_ ?_ ?_⟩
  · intro a b j' hj'
    simp only [P']
    split_ifs with h
    · subst h
      simp only [Option.some.injEq, hf a, reduceCtorEq, iff_false]
      exact fun h' => hj' h'.symm
    · rfl
  · intro a
    have heq : (univ.filter fun b => P' a b = none) =
        (univ.filter fun b => P a b = none) \ univ.filter fun b => f a = b := by
      ext b; simp only [P', mem_filter, mem_univ, true_and, mem_sdiff]
      split_ifs with h <;> simp [h]
    have hsub : (univ.filter fun b => f a = b) ⊆ univ.filter fun b => P a b = none := by
      intro b hb; simp only [mem_filter, mem_univ, true_and] at hb ⊢; exact hb ▸ hf a
    rw [heq, card_sdiff_of_subset hsub, hrowj, card_singleton, hj1]
    have := card_le_card hsub
    rw [hrowj, card_singleton] at this
    omega
  · intro b
    have heq : (univ.filter fun a => P' a b = none) =
        (univ.filter fun a => P a b = none) \ univ.filter fun a => f a = b := by
      ext a; simp only [P', mem_filter, mem_univ, true_and, mem_sdiff]
      split_ifs with h <;> simp [h]
    have hsub : (univ.filter fun a => f a = b) ⊆ univ.filter fun a => P a b = none := by
      intro a ha; simp only [mem_filter, mem_univ, true_and] at ha ⊢; exact ha ▸ hf a
    rw [heq, card_sdiff_of_subset hsub, hcolj, hj1]
    have := card_le_card hsub
    rw [hcolj] at this
    omega
  · intro a
    rw [hj1, ← card_singleton (f a), ← hrowj a]
    congr 1; ext b; simp only [P', mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp only [hnotj a b, false_iff]; exact h
  · intro b
    rw [hj1, ← hcolj b]
    congr 1; ext a; simp only [P', mem_filter, mem_univ, true_and]
    split_ifs with h
    · simp [h]
    · simp only [hnotj a b, false_iff]; exact h
  · intro h; exact absurd h hjord

/-- **Grid schedule for the flag transfer.**  Let layers `j : J` have positive increments `d j`
summing to `n`, let rows `α` and columns `β` have `n` elements, and let the nonunit layers be
listed (each exactly once) in a processing order `ord` such that, when the layer `j` is
processed, `2 · d j · K ≤ n` where `K` is the sum of the previously processed increments.  For each
nonunit layer prescribe any partition `blk j` of the rows into blocks of size `d j`.  Then every
grid cell can be assigned a layer `lay a b` so that each row and each column contains exactly
`d j` cells of layer `j`, and for each nonunit layer the cells of that layer are exactly a factor
of complete `K_{d j, d j}` blocks using the prescribed row blocks of `blk j`. -/
theorem flag_grid_schedule (n : ℕ) (d : J → ℕ) (hd : ∀ j, 0 < d j) (hsum : ∑ j, d j = n)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n) (blk : ∀ j, α → ιs j)
    (ord : List J) (hnodup : ord.Nodup) (hmem : ∀ j, j ∈ ord ↔ 2 ≤ d j)
    (hblk : ∀ j ∈ ord, IsBlockPartition (blk j) (d j))
    (hres : ∀ (l₁ : List J) (j : J) (l₂ : List J), ord = l₁ ++ j :: l₂ →
      2 * d j * (l₁.map d).sum ≤ n) :
    ∃ lay : α → β → J,
      (∀ a j, #(univ.filter fun b => lay a b = j) = d j) ∧
      (∀ b j, #(univ.filter fun a => lay a b = j) = d j) ∧
      ∀ j ∈ ord, ∃ colBlk : β → ιs j, IsBlockPartition colBlk (d j) ∧
        ∀ a b, lay a b = j ↔ blk j a = colBlk b := by
  -- phase 1: the nonunit layers in the order `ord`
  have phase1 : ∀ (rest done : List J) (P : α → β → Option J), ord = done ++ rest →
      ScheduleInv n d blk ord done P →
      ∃ P' : α → β → Option J, ScheduleInv n d blk ord ord P' := by
    intro rest
    induction rest with
    | nil =>
      intro done P h hP
      obtain rfl : ord = done := by simpa using h
      exact ⟨P, hP⟩
    | cons j rest ih =>
      intro done P h hP
      have hjdone : j ∉ done := by
        rw [h] at hnodup
        exact fun hj => (List.nodup_append.mp hnodup).2.2 _ hj _ (List.mem_cons_self) rfl
      have hjord : j ∈ ord := by rw [h]; simp
      obtain ⟨P', hP'⟩ := scheduleInv_step_block hα hβ hP hjdone (hblk j hjord)
        (hres done j rest h)
      exact ih (done ++ [j]) P' (by rw [h]; simp) hP'
  obtain ⟨P1, hP1⟩ := phase1 ord [] (fun _ _ => none) (by simp)
    (scheduleInv_nil n d blk ord hα hβ)
  -- phase 2: the unit layers
  let units : List J := (univ.filter fun j => d j = 1).toList
  have hunits_nodup : units.Nodup := Finset.nodup_toList _
  have hunits_mem : ∀ j, j ∈ units ↔ d j = 1 := by intro j; simp [units]
  have hall_nodup : (ord ++ units).Nodup := by
    refine List.nodup_append.mpr ⟨hnodup, hunits_nodup, ?_⟩
    intro x hx y hy hxy
    subst hxy
    have h1 := (hmem x).mp hx
    have h2 := (hunits_mem x).mp hy
    omega
  have hall_sum : ((ord ++ units).map d).sum = n := by
    rw [← List.sum_toFinset d hall_nodup, ← hsum]
    congr 1
    ext j
    simp only [List.mem_toFinset, List.mem_append, mem_univ, iff_true, hmem, hunits_mem]
    have := hd j
    omega
  have phase2 : ∀ (rest du : List J) (P : α → β → Option J), units = du ++ rest →
      ScheduleInv n d blk ord (ord ++ du) P →
      ∃ P' : α → β → Option J, ScheduleInv n d blk ord (ord ++ units) P' := by
    intro rest
    induction rest with
    | nil => intro du P h hP; rw [h, List.append_nil]; exact ⟨P, hP⟩
    | cons j rest ih =>
      intro du P h hP
      have hsplit : ord ++ units = (ord ++ du) ++ j :: rest := by rw [h]; simp
      have hjdone : j ∉ ord ++ du := by
        have := hall_nodup
        rw [hsplit] at this
        exact fun hj => (List.nodup_append.mp this).2.2 _ hj _ (List.mem_cons_self) rfl
      have hju : j ∈ units := by rw [h]; simp
      have hj1 : d j = 1 := (hunits_mem j).mp hju
      have hjnot : j ∉ ord := fun hjo => by have := (hmem j).mp hjo; omega
      have hroom : ((ord ++ du).map d).sum + 1 ≤ n := by
        have := congrArg (fun l => (l.map d).sum) hsplit
        simp only [List.map_append, List.sum_append, List.map_cons, List.sum_cons] at this
        simp only [List.map_append, List.sum_append] at hall_sum hj1 ⊢
        omega
      obtain ⟨P', hP'⟩ := scheduleInv_step_unit hα hβ hP hjdone hj1 hjnot hroom
      exact ih (du ++ [j]) P' (by rw [h]; simp) (by simpa using hP')
  obtain ⟨P2, hP2⟩ := phase2 units [] P1 (by simp) (by simpa using hP1)
  obtain ⟨h1, -, h3, h4, -⟩ := hP2
  have hsome : ∀ a b, ∃ j, P2 a b = some j := by
    intro a b
    have h0 : #(univ.filter fun b => P2 a b = none) = 0 := by have := h1 a; omega
    rw [card_eq_zero, filter_eq_empty_iff] at h0
    have := h0 (mem_univ b)
    exact Option.ne_none_iff_exists'.mp this
  choose lay hlay using hsome
  have hiff : ∀ a b j, lay a b = j ↔ P2 a b = some j := by
    intro a b j; rw [hlay a b]; simp
  have hin : ∀ j, j ∈ ord ++ units := by
    intro j
    rcases Nat.lt_or_ge (d j) 2 with h' | h'
    · exact List.mem_append_right _ ((hunits_mem j).mpr (by have := hd j; omega))
    · exact List.mem_append_left _ ((hmem j).mpr h')
  refine ⟨lay, ?_, ?_, ?_⟩
  · intro a j
    rw [← (h3 j (hin j)).1 a]; congr 1; ext b; simp [hiff]
  · intro b j
    rw [← (h3 j (hin j)).2 b]; congr 1; ext a; simp [hiff]
  · intro j hj
    obtain ⟨colBlk, hpart, hc⟩ := h4 j (List.mem_append_left _ hj) hj
    exact ⟨colBlk, hpart, fun a b => by rw [hiff]; exact hc a b⟩

end Schedule


/-! ### Flag transfer

A flag `F 0 ⊆ F 1 ⊆ ⋯ ⊆ F r` of sets in a matroid `M` (rank zero at the bottom, the whole
ground set at the top) has quotient layers `(M ↾ F (j+1)) ／ F j`.  Each row supplies, for every
layer `j`, an injective family of `d j` elements forming a base of that quotient layer; this is
the layer decomposition of a basis adapted to the flag.  The square Rota statement for a layer
of increment `d` is the hypothesis that any `d` bases of that quotient can be arranged in a
`d × d` array whose columns are again (injectively indexed) bases. -/

section Flag

open Matroid

variable {E : Type*}

/-- The quotient layer `(M ↾ F (j+1)) ／ F j` of a flag. -/
def layerQuot (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E) (j : Fin r) : Matroid E :=
  (M ↾ F j.succ) ／ F j.castSucc

/-- The square Rota statement for `d` bases of the matroid `N`: any `d` injectively indexed
bases `y k` (`k : Fin d`) can be rearranged by permutations `σ k` so that every column
`k ↦ y k (σ k c)` is an injectively indexed base. -/
def SquareRota (N : Matroid E) (d : ℕ) : Prop :=
  ∀ y : Fin d → Fin d → E, (∀ k, Function.Injective (y k) ∧ N.IsBase (Set.range (y k))) →
    ∃ σ : Fin d → Equiv.Perm (Fin d), ∀ c,
      Function.Injective (fun k => y k (σ k c)) ∧ N.IsBase (Set.range fun k => y k (σ k c))

/-- Lifting through one layer: a basis of `X` together with a base of `(M ↾ Y) ／ X` is a
basis of `Y`. -/
lemma lift_isBasis (M : Matroid E) {I X Y B : Set E} (hI : M.IsBasis I X) (hXY : X ⊆ Y)
    (hY : Y ⊆ M.E) (hB : ((M ↾ Y) ／ X).IsBase B) : M.IsBasis (I ∪ B) Y := by
  have hIN : (M ↾ Y).IsBasis I X := (Matroid.isBasis_restrict_iff hY).mpr ⟨hI, hXY⟩
  rw [hIN.contract_eq_contract_delete, Matroid.delete_isBase_iff] at hB
  have h2 := hIN.indep.union_isBasis_union_of_contract_isBasis hB
  have hBI : B ∪ I ⊆ Y := h2.subset.trans (by
    simp only [Matroid.contract_ground, Matroid.restrict_ground_eq]
    exact Set.union_subset (Set.sdiff_subset.trans Set.sdiff_subset) (hI.subset.trans hXY))
  have hcl : Y ⊆ (M ↾ Y).closure (B ∪ I) := by
    intro y hy
    by_cases hyX : y ∈ X
    · exact (M ↾ Y).closure_subset_closure Set.subset_union_right (hIN.subset_closure hyX)
    · apply h2.subset_closure
      by_cases hyI : y ∈ I
      · exact Or.inr hyI
      · left
        simp only [Matroid.contract_ground, Matroid.restrict_ground_eq, Set.mem_sdiff]
        exact ⟨⟨hy, hyI⟩, fun h => hyX h.1⟩
  have h3 : (M ↾ Y).IsBasis (B ∪ I) Y := h2.indep.isBasis_of_subset_of_subset_closure hBI hcl
  rw [Set.union_comm]
  exact ((Matroid.isBasis_restrict_iff hY).mp h3).1

lemma layerQuot_ground (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E) (j : Fin r) :
    (layerQuot M F j).E = F j.succ \ F j.castSucc := by
  simp [layerQuot]

/-- Column lifting: if the rows of a column are split by layers and the elements in each layer
form an injectively indexed base of that quotient layer, the column is an injectively indexed
base of `M`. -/
lemma column_isBase (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E) (hmono : Monotone F)
    (hF0 : M.IsBasis ∅ (F 0)) (hlast : F (Fin.last r) = M.E)
    (lay : α → Fin r) (φ : α → E)
    (hlayer : ∀ j, Set.InjOn φ {a | lay a = j} ∧ (layerQuot M F j).IsBase (φ '' {a | lay a = j})) :
    Function.Injective φ ∧ M.IsBase (Set.range φ) := by
  have hground : ∀ a, φ a ∈ F (lay a).succ ∧ φ a ∉ F (lay a).castSucc := by
    intro a
    have h := (hlayer (lay a)).2.subset_ground (Set.mem_image_of_mem φ (show a ∈ {a' | lay a' = lay a} from rfl))
    rw [layerQuot_ground] at h
    exact h
  refine ⟨?_, ?_⟩
  · intro a1 a2 h
    by_cases hl : lay a1 = lay a2
    · exact (hlayer (lay a1)).1 (show lay a1 = lay a1 from rfl) (show lay a2 = lay a1 from hl.symm) h
    · exfalso
      rcases lt_or_gt_of_ne hl with hlt | hlt
      · have hle : (lay a1).succ ≤ (lay a2).castSucc := by
          rw [Fin.le_def]; simp; exact hlt
        exact (hground a2).2 (h ▸ hmono hle (hground a1).1)
      · have hle : (lay a2).succ ≤ (lay a1).castSucc := by
          rw [Fin.le_def]; simp; exact hlt
        exact (hground a1).2 (h ▸ hmono hle (hground a2).1)
  · have hstep : ∀ t (ht : t ≤ r),
        M.IsBasis (φ '' {a | (lay a).val < t}) (F ⟨t, Nat.lt_succ_of_le ht⟩) := by
      intro t
      induction t with
      | zero =>
        intro _
        have : φ '' {a | (lay a).val < 0} = ∅ := by
          simp
        rw [this]; exact hF0
      | succ t ih =>
        intro ht
        have ih' := ih (Nat.le_of_succ_le ht)
        let j : Fin r := ⟨t, ht⟩
        have hX : F ⟨t, Nat.lt_succ_of_le (Nat.le_of_succ_le ht)⟩ = F j.castSucc := rfl
        have hY : F ⟨t + 1, Nat.lt_succ_of_le ht⟩ = F j.succ := rfl
        have hsub : F j.castSucc ⊆ F j.succ := hmono (Fin.castSucc_le_succ j)
        have hYE : F j.succ ⊆ M.E := hlast ▸ hmono (Fin.le_last _)
        have := lift_isBasis M (hX ▸ ih') hsub hYE (hlayer j).2
        rw [hY]
        convert this using 1
        ext e
        simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_union]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp ha with h | h
          · exact Or.inl ⟨a, h, rfl⟩
          · exact Or.inr ⟨a, Fin.ext h, rfl⟩
        · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
          · exact ⟨a, Nat.lt_succ_of_lt ha, rfl⟩
          · refine ⟨a, ?_, rfl⟩
            show (lay a).val < t + 1
            rw [ha]; exact Nat.lt_succ_self t
    have := hstep r le_rfl
    have hr : (⟨r, Nat.lt_succ_self r⟩ : Fin (r + 1)) = Fin.last r := rfl
    rw [hr, hlast, Matroid.isBasis_ground_iff] at this
    convert this using 1
    ext e
    simp

/-- Sanity check on the input format: a row given layer by layer as injectively indexed bases of
the quotient layers is an injectively indexed base of `M`. -/
theorem layered_row_isBase (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E) (hmono : Monotone F)
    (hF0 : M.IsBasis ∅ (F 0)) (hlast : F (Fin.last r) = M.E) (d : Fin r → ℕ)
    (y : ∀ j, Fin (d j) → E)
    (hy : ∀ j, Function.Injective (y j) ∧ (layerQuot M F j).IsBase (Set.range (y j))) :
    Function.Injective (fun p : Σ j, Fin (d j) => y p.1 p.2) ∧
      M.IsBase (Set.range fun p : Σ j, Fin (d j) => y p.1 p.2) := by
  apply column_isBase M F hmono hF0 hlast (fun p => p.1)
  intro j
  have himg : (fun p : Σ j, Fin (d j) => y p.1 p.2) '' {p | p.1 = j} = Set.range (y j) := by
    ext e
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · rintro ⟨⟨j', k⟩, hj', rfl⟩
      simp only at hj'
      subst hj'
      exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact ⟨⟨j, k⟩, rfl, rfl⟩
  refine ⟨?_, by rw [himg]; exact (hy j).2⟩
  rintro ⟨j1, k1⟩ h1 ⟨j2, k2⟩ h2 h
  simp only [Set.mem_ofPred_eq] at h1 h2
  subst h1 h2
  simp only at h
  rw [(hy _).1 h]

/-- Within a nonunit layer: placing the quotient bases of each prescribed row block into its
matched column block by the square Rota statement. -/
lemma exists_layer_slots_block (M : Matroid E) {r : ℕ} (F : Fin (r + 1) → Set E) (j : Fin r)
    {s : ℕ} {ι' : Type*} [Fintype ι'] (x : α → Fin s → E)
    (hx : ∀ a, Function.Injective (x a) ∧ (layerQuot M F j).IsBase (Set.range (x a)))
    (hrota : SquareRota (layerQuot M F j) s)
    (blk : α → ι') (colBlk : β → ι') (hblk : IsBlockPartition blk s)
    (hcol : IsBlockPartition colBlk s) :
    ∃ slot : α → β → Fin s,
      (∀ a c c', blk a = colBlk c → blk a = colBlk c' → slot a c = slot a c' → c = c') ∧
      ∀ c, Set.InjOn (fun a => x a (slot a c)) {a | blk a = colBlk c} ∧
        (layerQuot M F j).IsBase ((fun a => x a (slot a c)) '' {a | blk a = colBlk c}) := by
  obtain ⟨rr, hrr⟩ := exists_blockEquiv hblk
  obtain ⟨q, hq⟩ := exists_blockEquiv hcol
  have hσ : ∀ i : ι', ∃ σ : Fin s → Equiv.Perm (Fin s), ∀ c,
      Function.Injective (fun k => x (rr.symm (i, k)) (σ k c)) ∧
      (layerQuot M F j).IsBase (Set.range fun k => x (rr.symm (i, k)) (σ k c)) :=
    fun i => hrota (fun k => x (rr.symm (i, k))) (fun k => hx _)
  choose σ hσ using hσ
  refine ⟨fun a c => σ (rr a).1 (rr a).2 (q c).2, ?_, ?_⟩
  · intro a c c' hc hc' h
    simp only at h
    have h2 := (σ (rr a).1 (rr a).2).injective h
    apply q.injective
    refine Prod.ext ?_ h2
    rw [hq, hq, ← hc, ← hc']
  · intro c
    set i := colBlk c with hi
    have hset : {a | blk a = i} = Set.range fun k => rr.symm (i, k) := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      constructor
      · intro ha
        refine ⟨(rr a).2, ?_⟩
        apply rr.injective
        simp [Prod.ext_iff, hrr, ha]
      · rintro ⟨k, rfl⟩
        rw [← hrr]; simp
    have hqc : (q c).1 = i := hq c
    have hfun : ∀ k, (fun a => x a (σ (rr a).1 (rr a).2 (q c).2)) (rr.symm (i, k)) =
        x (rr.symm (i, k)) (σ i k (q c).2) := by
      intro k; simp
    refine ⟨?_, ?_⟩
    · rw [hset]
      rintro _ ⟨k1, rfl⟩ _ ⟨k2, rfl⟩ h
      rw [hfun, hfun] at h
      rw [(hσ i (q c).2).1 h]
    · rw [hset, ← Set.range_comp]
      convert (hσ i (q c).2).2 using 1
      ext e
      simp only [Set.mem_range, Function.comp_apply]
      constructor
      · rintro ⟨k, rfl⟩; exact ⟨k, (hfun k).symm⟩
      · rintro ⟨k, rfl⟩; exact ⟨k, hfun k⟩

/-- **Flag transfer theorem (conditional on square Rota for the quotient layers).**
Let `M` be a matroid with a flag `F 0 ⊆ ⋯ ⊆ F r` (rank zero at the bottom, the whole ground set
at the top) with positive increments `d j` summing to `n`.  Let `n` rows each supply, layer by
layer, an injectively indexed base `x a j` of every quotient layer `(M ↾ F (j+1)) ／ F j` (the
layer decomposition of a basis adapted to the flag).  Suppose the nonunit increments can be
processed in an order `ord` such that each processed increment `s = d j` divides `n` and satisfies
`2 s K ≤ n`, where `K` is the sum of the previously processed increments, and suppose the square
Rota statement holds for each nonunit quotient layer.  Then the `n` bases have a Rota
transversal decomposition: for each row `a` a bijection `τ a` between the `n` columns and the
row's `n` element occurrences such that every column `c ↦ (a ↦ x a (τ a c))` is an injectively
indexed base of `M`. -/
theorem flag_transfer (M : Matroid E) (r n : ℕ) (F : Fin (r + 1) → Set E)
    (hmono : Monotone F) (hF0 : M.IsBasis ∅ (F 0)) (hlast : F (Fin.last r) = M.E)
    (d : Fin r → ℕ) (hd : ∀ j, 0 < d j) (hsum : ∑ j, d j = n)
    (hα : Fintype.card α = n) (hβ : Fintype.card β = n)
    (x : α → ∀ j, Fin (d j) → E)
    (hx : ∀ a j, Function.Injective (x a j) ∧ (layerQuot M F j).IsBase (Set.range (x a j)))
    (ord : List (Fin r)) (hnodup : ord.Nodup) (hmem : ∀ j, j ∈ ord ↔ 2 ≤ d j)
    (hdvd : ∀ j ∈ ord, d j ∣ n)
    (hres : ∀ (l₁ : List (Fin r)) (j : Fin r) (l₂ : List (Fin r)), ord = l₁ ++ j :: l₂ →
      2 * d j * (l₁.map d).sum ≤ n)
    (hrota : ∀ j ∈ ord, SquareRota (layerQuot M F j) (d j)) :
    ∃ τ : α → (β ≃ Σ j, Fin (d j)), ∀ c : β,
      Function.Injective (fun a => x a (τ a c).1 (τ a c).2) ∧
      M.IsBase (Set.range fun a => x a (τ a c).1 (τ a c).2) := by
  -- prescribed row groupings for every layer
  have hdvd' : ∀ j, d j ∣ n := by
    intro j
    by_cases hj : j ∈ ord
    · exact hdvd j hj
    · have : d j = 1 := by have := hd j; have := (hmem j).not.mp hj; omega
      rw [this]; exact one_dvd n
  let eα : α ≃ Fin n := Fintype.equivFinOfCardEq hα
  have hblk0 : ∀ j, ∃ blk : α → Fin (n / d j), IsBlockPartition blk (d j) := by
    intro j
    obtain ⟨b, hb⟩ := exists_isBlockPartition_fin n (d j) (hdvd' j)
    exact ⟨fun a => b (eα a), isBlockPartition_comp eα hb⟩
  choose blk hblk using hblk0
  obtain ⟨lay, hlrow, hlcol, hlblk⟩ := flag_grid_schedule (ιs := fun j => Fin (n / d j)) n d hd hsum
    hα hβ blk ord hnodup hmem (fun j _ => hblk j) hres
  choose colBlk hcolpart hcolblk using hlblk
  -- slots inside each layer
  have hslot : ∀ j, ∃ slot : α → β → Fin (d j),
      (∀ a c c', lay a c = j → lay a c' = j → slot a c = slot a c' → c = c') ∧
      ∀ c, Set.InjOn (fun a => x a j (slot a c)) {a | lay a c = j} ∧
        (layerQuot M F j).IsBase ((fun a => x a j (slot a c)) '' {a | lay a c = j}) := by
    intro j
    by_cases hj : j ∈ ord
    · obtain ⟨slot, h1, h2⟩ := exists_layer_slots_block M F j (fun a => x a j) (fun a => hx a j)
        (hrota j hj) (blk j) (colBlk j hj) (hblk j) (hcolpart j hj)
      have hset : ∀ c, {a | lay a c = j} = {a | blk j a = colBlk j hj c} := by
        intro c; ext a; exact hcolblk j hj a c
      refine ⟨slot, fun a c c' hc hc' h => h1 a c c' ((hcolblk j hj a c).mp hc)
        ((hcolblk j hj a c').mp hc') h, fun c => ?_⟩
      rw [hset c]; exact h2 c
    · have hj1 : d j = 1 := by have := hd j; have := (hmem j).not.mp hj; omega
      have hsub : ∀ u v : Fin (d j), u = v := fun u v => Fin.ext (by omega)
      refine ⟨fun _ _ => ⟨0, hd j⟩, ?_, ?_⟩
      · intro a c c' hc hc' _
        have h1 := hlrow a j
        rw [hj1, Finset.card_eq_one] at h1
        obtain ⟨c0, hc0⟩ := h1
        have e1 : c ∈ ({c0} : Finset β) := by rw [← hc0]; simpa using hc
        have e2 : c' ∈ ({c0} : Finset β) := by rw [← hc0]; simpa using hc'
        simp only [Finset.mem_singleton] at e1 e2
        rw [e1, e2]
      · intro c
        have h1 := hlcol c j
        rw [hj1, Finset.card_eq_one] at h1
        obtain ⟨a0, ha0⟩ := h1
        have hset : {a | lay a c = j} = {a0} := by
          ext a
          have := congrArg (fun S : Finset α => a ∈ S) ha0
          simpa using this
        rw [hset, Set.image_singleton]
        refine ⟨Set.injOn_singleton _ _, ?_⟩
        have hrange : Set.range (x a0 j) = {x a0 j ⟨0, hd j⟩} := by
          ext e; simp only [Set.mem_range, Set.mem_singleton_iff]
          constructor
          · rintro ⟨k, rfl⟩; rw [hsub k ⟨0, hd j⟩]
          · rintro rfl; exact ⟨_, rfl⟩
        rw [← hrange]; exact (hx a0 j).2
  choose slot hslotR hslotC using hslot
  -- the row bijections
  let g : α → β → Σ j, Fin (d j) := fun a c => ⟨lay a c, slot (lay a c) a c⟩
  have hginj : ∀ a, Function.Injective (g a) := by
    intro a c c' h
    have hl : lay a c = lay a c' := congrArg Sigma.fst h
    have hv : (slot (lay a c) a c).val = (slot (lay a c') a c').val := by
      have := (Sigma.mk.inj_iff.mp h).2
      exact (Fin.heq_ext_iff (congrArg d hl)).mp this
    rw [← hl] at hv
    exact hslotR (lay a c) a c c' rfl hl.symm (Fin.ext hv)
  have hcard : Fintype.card β = Fintype.card (Σ j, Fin (d j)) := by
    rw [Fintype.card_sigma]; simp [hβ, hsum]
  have hgbij : ∀ a, Function.Bijective (g a) := fun a =>
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hginj a, hcard⟩
  refine ⟨fun a => Equiv.ofBijective (g a) (hgbij a), fun c => ?_⟩
  -- each column is a base
  have key : Function.Injective (fun a => x a (lay a c) (slot (lay a c) a c)) ∧
      M.IsBase (Set.range fun a => x a (lay a c) (slot (lay a c) a c)) := by
    apply column_isBase M F hmono hF0 hlast (fun a => lay a c)
    intro j
    have hcongr : Set.EqOn (fun a => x a (lay a c) (slot (lay a c) a c))
        (fun a => x a j (slot j a c)) {a | lay a c = j} := by
      intro a ha
      simp only [Set.mem_ofPred_eq] at ha
      subst ha
      rfl
    refine ⟨?_, ?_⟩
    · exact (Set.InjOn.congr (hslotC j c).1 hcongr.symm)
    · rw [Set.EqOn.image_eq hcongr]
      exact (hslotC j c).2
  exact key

end Flag

end

end RotaFlagBlockTilings

