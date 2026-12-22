import Conjectures.PermExpandersWreath

/-!
# Minimal Block Decomposition and Per-Block Maróti Data (`primitive.md` §§1, 3)

Provides the block-decomposition foundation for `PermExpandersPrimitive`:
1. **Minimal block decomposition (`minimal_block_decomposition`, `primitive.md` §1):**
   For any subgroup `G ≤ Equiv.Perm (Fin n)`, discarding fixed points and choosing minimal
   blocks of size `≥ 2` on each nontrivial orbit gives a `G`-invariant partition `blocks` of
   `movedPts G` with `blocks.card ≤ n / 2`, primitive induced setwise-stabilizer action `H_B`
   on every block `B ∈ blocks`, and kernel `K ◁ G` fixing every block setwise.
2. **Per-block Maróti decomposition (`block_small_or_alt_data`, `primitive.md` §§1, 3):**
   Under `MarotiPrimitiveClassification`, every block `B ∈ blocks` yields a small quotient
   `qHom : K →* Q` with `Nat.log 2 |Q| ≤ 65 * (Nat.clog 2 |B|)^2` and `tAlt` alternating
   coordinate maps `qHom.ker →* Alt(rAlt)` whose images are `⊥` or `⊤` and whose joint kernel
   is `(projK B).ker.subgroupOf qHom.ker`.
-/

namespace PermExpanders

open scoped BigOperators Classical

section MinimalBlocks

/-- A subset `B : Finset (Fin n)` is a block for `G ≤ Equiv.Perm (Fin n)` if it is nonempty
and every translate `B.image g` (`g ∈ G`) either equals `B` or is disjoint from `B`. -/
def IsBlock {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n)) : Prop :=
  B.Nonempty ∧ ∀ g ∈ G, B.image g = B ∨ Disjoint (B.image g) B

/-- Points moved by at least one element of `G`. -/
noncomputable def movedPts {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun x : Fin n => ∃ g ∈ G, g x ≠ x

/-- Orbit of `x : Fin n` under `G`. -/
noncomputable def orbitFinset {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun y : Fin n => ∃ g ∈ G, g x = y

lemma mem_orbitFinset_self {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :
    x ∈ orbitFinset G x := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, 1, G.one_mem, rfl⟩

lemma orbitFinset_eq_of_mem {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {x y : Fin n}
    (hy : y ∈ orbitFinset G x) : orbitFinset G y = orbitFinset G x := by
  classical
  rcases (Finset.mem_filter.mp hy).2 with ⟨g, hg, rfl⟩
  ext z
  simp only [orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g, G.mul_mem hh hg, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨h * g⁻¹, G.mul_mem hh (G.inv_mem hg), by simp [Equiv.Perm.mul_apply]⟩

lemma orbitFinset_isBlock {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (x : Fin n) :
    IsBlock G (orbitFinset G x) := by
  classical
  refine ⟨⟨x, mem_orbitFinset_self G x⟩, fun g hg => Or.inl ?_⟩
  ext y
  simp only [Finset.mem_image, orbitFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨z, ⟨h, hh, rfl⟩, rfl⟩
    exact ⟨g * h, G.mul_mem hg hh, rfl⟩
  · rintro ⟨h, hh, rfl⟩
    exact ⟨(g⁻¹ * h) x, ⟨g⁻¹ * h, G.mul_mem (G.inv_mem hg) hh, rfl⟩, by simp [Equiv.Perm.mul_apply]⟩

lemma card_orbitFinset_ge_two {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) {x : Fin n}
    (hx : x ∈ movedPts G) : 2 ≤ (orbitFinset G x).card := by
  classical
  rcases (Finset.mem_filter.mp hx).2 with ⟨g, hg, hgx⟩
  have h1 : x ∈ orbitFinset G x := mem_orbitFinset_self G x
  have h2 : g x ∈ orbitFinset G x := Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, rfl⟩
  have hsub : ({x, g x} : Finset (Fin n)) ⊆ orbitFinset G x := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | h'
    · exact h1
    · rw [Finset.mem_singleton.mp h']; exact h2
  have hcard2 : ({x, g x} : Finset (Fin n)).card = 2 := Finset.card_pair hgx.symm
  exact hcard2 ▸ Finset.card_le_card hsub

/-- Setwise stabilizer induced permutation group `H_B ≤ Equiv.Perm B` on a block `B`. -/
def blockInducedGroup {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) (B : Finset (Fin n)) :
    Subgroup (Equiv.Perm B) where
  carrier := {τ | ∃ g ∈ G, B.image g = B ∧ ∀ x : B, (τ x).1 = g x.1}
  mul_mem' := by
    rintro τ₁ τ₂ ⟨g₁, hg₁, hB₁, h₁⟩ ⟨g₂, hg₂, hB₂, h₂⟩
    refine ⟨g₁ * g₂, G.mul_mem hg₁ hg₂, ?_, fun x => ?_⟩
    · rw [show B.image (g₁ * g₂) = (B.image g₂).image g₁ by
        ext z; simp [Finset.mem_image], hB₂, hB₁]
    · simp [Equiv.Perm.mul_apply, h₁, h₂]
  one_mem' := ⟨1, G.one_mem, by simp, fun _ => rfl⟩
  inv_mem' := by
    rintro τ ⟨g, hg, hB, h₁⟩
    refine ⟨g⁻¹, G.inv_mem hg, ?_, fun x => ?_⟩
    · ext z
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, hy, rfl⟩
        have hy' : y ∈ B.image g := hB.symm ▸ hy
        rcases Finset.mem_image.mp hy' with ⟨w, hw, hgw⟩
        have : w = g⁻¹ y := by rw [← hgw]; simp
        exact this ▸ hw
      · intro hz
        refine ⟨g z, ?_, by simp⟩
        rw [← hB]; exact Finset.mem_image_of_mem g hz
    · have hpt := h₁ (τ⁻¹ x)
      have happ : τ (τ⁻¹ x) = x := τ.apply_symm_apply x
      rw [happ] at hpt
      exact Equiv.Perm.eq_inv_iff_eq.mpr hpt.symm

/-- **Minimal Block Decomposition (`primitive.md` §1):**
Every `G : Subgroup (Equiv.Perm (Fin n))` admits a finite `G`-invariant partition `blocks`
of `movedPts G` into blocks of size `≥ 2` (so `blocks.card ≤ n / 2`) such that on EVERY
`B ∈ blocks`, `blockInducedGroup G B` is **primitive**! -/
theorem minimal_block_decomposition {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n))) :
    ∃ (blocks : Finset (Finset (Fin n))),
      blocks.card ≤ n / 2 ∧
      (∀ B ∈ blocks, 2 ≤ B.card ∧ B ⊆ movedPts G ∧ IsBlock G B) ∧
      (∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂) ∧
      (∀ x ∈ movedPts G, ∃ B ∈ blocks, x ∈ B) ∧
      (∀ g ∈ G, ∀ B ∈ blocks, B.image g ∈ blocks) ∧
      (∀ B ∈ blocks, IsPrimitivePerm (blockInducedGroup G B)) := by
  classical
  let rep (x : Fin n) : Fin n :=
    (orbitFinset G x).min' ⟨x, mem_orbitFinset_self G x⟩
  have hrep_eq : ∀ {x y : Fin n}, y ∈ orbitFinset G x → rep y = rep x := by
    intro x y hy
    have hEq := orbitFinset_eq_of_mem G hy
    dsimp only [rep]
    congr 1
  have hrep_mem : ∀ x : Fin n, rep x ∈ orbitFinset G x := fun x => Finset.min'_mem _ _
  have hex_minBlock : ∀ r : Fin n, r ∈ movedPts G →
      ∃ B : Finset (Fin n),
        r ∈ B ∧ 2 ≤ B.card ∧ B ⊆ orbitFinset G r ∧ IsBlock G B ∧
        ∀ B' : Finset (Fin n), r ∈ B' → 2 ≤ B'.card → B' ⊆ orbitFinset G r →
          IsBlock G B' → B.card ≤ B'.card := by
    intro r hr
    let cands : Finset (Finset (Fin n)) :=
      Finset.univ.filter fun B => r ∈ B ∧ 2 ≤ B.card ∧ B ⊆ orbitFinset G r ∧ IsBlock G B
    have horb_mem : orbitFinset G r ∈ cands :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mem_orbitFinset_self G r,
        card_orbitFinset_ge_two G hr, Finset.Subset.refl _, orbitFinset_isBlock G r⟩
    obtain ⟨B₀, hB₀mem, hB₀min⟩ := Finset.exists_min_image cands Finset.card ⟨_, horb_mem⟩
    have hB₀spec := (Finset.mem_filter.mp hB₀mem).2
    refine ⟨B₀, hB₀spec.1, hB₀spec.2.1, hB₀spec.2.2.1, hB₀spec.2.2.2,
      fun B' hr' h2' hsub' hblk' =>
        hB₀min B' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr', h2', hsub', hblk'⟩)⟩
  have hrep_moved : ∀ {x : Fin n}, x ∈ movedPts G → rep x ∈ movedPts G := by
    intro x hx
    have hEq := orbitFinset_eq_of_mem G (hrep_mem x)
    have hge2 : 2 ≤ (orbitFinset G (rep x)).card := hEq.symm ▸ card_orbitFinset_ge_two G hx
    obtain ⟨y, hy, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (orbitFinset G (rep x)).card) (rep x)
    rcases (Finset.mem_filter.mp hy).2 with ⟨g, hg, hgy⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hgy.symm ▸ hne⟩
  let baseBlock (r : Fin n) : Finset (Fin n) :=
    if hr : r ∈ movedPts G then Classical.choose (hex_minBlock r hr) else ∅
  have hbaseSpec : ∀ r (hr : r ∈ movedPts G),
      r ∈ baseBlock r ∧ 2 ≤ (baseBlock r).card ∧ baseBlock r ⊆ orbitFinset G r ∧
      IsBlock G (baseBlock r) ∧
      ∀ B' : Finset (Fin n), r ∈ B' → 2 ≤ B'.card → B' ⊆ orbitFinset G r →
        IsBlock G B' → (baseBlock r).card ≤ B'.card := fun r hr => by
    simpa [baseBlock, hr] using Classical.choose_spec (hex_minBlock r hr)
  let reps : Finset (Fin n) := (movedPts G).image rep
  let blocks : Finset (Finset (Fin n)) :=
    reps.biUnion fun r => (Finset.univ : Finset G).image (fun g => (baseBlock r).image g.1)
  have hmem_blocks_iff : ∀ B : Finset (Fin n),
      B ∈ blocks ↔ ∃ r ∈ reps, ∃ g ∈ G, B = (baseBlock r).image g := by
    intro B
    simp only [blocks, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨r, hr, ⟨g, hg⟩, rfl⟩; exact ⟨r, hr, g, hg, rfl⟩
    · rintro ⟨r, hr, g, hg, rfl⟩; exact ⟨r, hr, ⟨g, hg⟩, rfl⟩
  have hreps_moved : ∀ r ∈ reps, r ∈ movedPts G ∧ rep r = r := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
    exact ⟨hrep_moved hx, hrep_eq (hrep_mem x)⟩
  have hblock_in_orbit : ∀ r ∈ reps, ∀ g ∈ G, (baseBlock r).image g ⊆ orbitFinset G r := by
    intro r hr g hg z hz
    rcases Finset.mem_image.mp hz with ⟨y, hy, rfl⟩
    have hyO : y ∈ orbitFinset G r := (hbaseSpec r (hreps_moved r hr).1).2.2.1 hy
    rcases (Finset.mem_filter.mp hyO).2 with ⟨h, hh, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g * h, G.mul_mem hg hh, rfl⟩
  have horbit_moved : ∀ r ∈ movedPts G, orbitFinset G r ⊆ movedPts G := by
    intro r hr y hy
    have hEq := orbitFinset_eq_of_mem G hy
    have hge2 : 2 ≤ (orbitFinset G y).card := hEq.symm ▸ card_orbitFinset_ge_two G hr
    obtain ⟨z, hz, hne⟩ := Finset.exists_mem_ne (by omega : 1 < (orbitFinset G y).card) y
    rcases (Finset.mem_filter.mp hz).2 with ⟨g, hg, hgz⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hgz.symm ▸ hne⟩
  have htrans_isBlock : ∀ B : Finset (Fin n), IsBlock G B → ∀ g ∈ G, IsBlock G (B.image g) := by
    intro B hB g hg
    refine ⟨hB.1.image g, fun h hh => ?_⟩
    have hconj := hB.2 (g⁻¹ * h * g) (G.mul_mem (G.mul_mem (G.inv_mem hg) hh) hg)
    have himg : (B.image g).image h = (B.image (g⁻¹ * h * g)).image g := by
      ext z; simp only [Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨(g⁻¹ * h * g) y, ⟨y, hy, rfl⟩, by simp [Equiv.Perm.mul_apply]⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
        exact ⟨g y, ⟨y, hy, rfl⟩, by simp [Equiv.Perm.mul_apply]⟩
    rw [himg]
    rcases hconj with heq | hdisj
    · left; rw [heq]
    · right
      rw [Finset.disjoint_left] at hdisj ⊢
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨u, hu, rfl⟩
      rcases Finset.mem_image.mp hz2 with ⟨v, hv, huv⟩
      exact hdisj hu ((g.injective huv) ▸ hv)
  have hB_props : ∀ B ∈ blocks, 2 ≤ B.card ∧ B ⊆ movedPts G ∧ IsBlock G B := by
    intro B hB
    rcases (hmem_blocks_iff B).mp hB with ⟨r, hr, g, hg, rfl⟩
    have hrM := (hreps_moved r hr).1
    have hsp := hbaseSpec r hrM
    refine ⟨?_, (hblock_in_orbit r hr g hg).trans (horbit_moved r hrM), htrans_isBlock _ hsp.2.2.2.1 g hg⟩
    rw [Finset.card_image_of_injective _ g.injective]
    exact hsp.2.1
  have hB_disj : ∀ B₁ ∈ blocks, ∀ B₂ ∈ blocks, B₁ ≠ B₂ → Disjoint B₁ B₂ := by
    intro B₁ hB₁ B₂ hB₂ hne
    rcases (hmem_blocks_iff B₁).mp hB₁ with ⟨r₁, hr₁, g₁, hg₁, rfl⟩
    rcases (hmem_blocks_iff B₂).mp hB₂ with ⟨r₂, hr₂, g₂, hg₂, rfl⟩
    by_cases hr12 : r₁ = r₂
    · subst hr12
      have hsp := (hbaseSpec r₁ (hreps_moved r₁ hr₁).1).2.2.2.1
      rcases hsp.2 (g₂⁻¹ * g₁) (G.mul_mem (G.inv_mem hg₂) hg₁) with heq | hdisj
      · exfalso; apply hne
        have h1 : ((baseBlock r₁).image (g₂⁻¹ * g₁)).image g₂ = (baseBlock r₁).image g₁ := by
          ext z; simp only [Finset.mem_image]
          constructor
          · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact ⟨y, hy, by simp [Equiv.Perm.mul_apply]⟩
          · rintro ⟨y, hy, rfl⟩; exact ⟨(g₂⁻¹ * g₁) y, ⟨y, hy, rfl⟩, by simp [Equiv.Perm.mul_apply]⟩
        rw [← h1, heq]
      · rw [Finset.disjoint_left] at hdisj ⊢
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨u, hu, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨v, hv, huv⟩
        have hmem : (g₂⁻¹ * g₁) u ∈ (baseBlock r₁).image (g₂⁻¹ * g₁) :=
          Finset.mem_image_of_mem _ hu
        have hmem2 : (g₂⁻¹ * g₁) u ∈ baseBlock r₁ := by
          have : (g₂⁻¹ * g₁) u = v := by
            change g₂⁻¹ (g₁ u) = v; rw [← huv]; simp
          exact this ▸ hv
        exact hdisj hmem hmem2
    · rw [Finset.disjoint_left]
      intro z hz1 hz2
      have hzO1 : z ∈ orbitFinset G r₁ := hblock_in_orbit r₁ hr₁ g₁ hg₁ hz1
      have hzO2 : z ∈ orbitFinset G r₂ := hblock_in_orbit r₂ hr₂ g₂ hg₂ hz2
      have h1 : rep z = r₁ := (hrep_eq hzO1).trans (hreps_moved r₁ hr₁).2
      have h2 : rep z = r₂ := (hrep_eq hzO2).trans (hreps_moved r₂ hr₂).2
      exact hr12 (h1.symm.trans h2)
  have hB_card : blocks.card ≤ n / 2 := by
    have hsum : 2 * blocks.card ≤ ∑ B ∈ blocks, B.card := by
      calc
        2 * blocks.card = ∑ _B ∈ blocks, 2 := by simp [mul_comm]
        _ ≤ ∑ B ∈ blocks, B.card := Finset.sum_le_sum fun B hB => (hB_props B hB).1
    have hbi : (blocks.biUnion id).card = ∑ B ∈ blocks, B.card :=
      Finset.card_biUnion fun B₁ hB₁ B₂ hB₂ hne => hB_disj B₁ hB₁ B₂ hB₂ hne
    have hle_n : (blocks.biUnion id).card ≤ n := by
      simpa using Finset.card_le_univ (blocks.biUnion id)
    omega
  have hB_cov : ∀ x ∈ movedPts G, ∃ B ∈ blocks, x ∈ B := by
    intro x hx
    have hrmem : rep x ∈ orbitFinset G x := hrep_mem x
    rcases (Finset.mem_filter.mp hrmem).2 with ⟨g, hg, hgx⟩
    have hr_in_reps : rep x ∈ reps := Finset.mem_image_of_mem rep hx
    have hr_in_base : rep x ∈ baseBlock (rep x) := (hbaseSpec (rep x) (hrep_moved hx)).1
    refine ⟨(baseBlock (rep x)).image (g⁻¹ : Equiv.Perm (Fin n)),
      (hmem_blocks_iff _).mpr ⟨rep x, hr_in_reps, g⁻¹, G.inv_mem hg, rfl⟩, ?_⟩
    exact Finset.mem_image.mpr ⟨rep x, hr_in_base, by rw [← hgx]; simp⟩
  have hB_inv : ∀ g ∈ G, ∀ B ∈ blocks, B.image g ∈ blocks := by
    intro g hg B hB
    rcases (hmem_blocks_iff B).mp hB with ⟨r, hr, h, hh, rfl⟩
    refine (hmem_blocks_iff _).mpr ⟨r, hr, g * h, G.mul_mem hg hh, ?_⟩
    ext z; simp [Finset.mem_image]
  have hB_prim : ∀ B ∈ blocks, IsPrimitivePerm (blockInducedGroup G B) := by
    intro B hB
    rcases (hmem_blocks_iff B).mp hB with ⟨r, hr, g₀, hg₀, rfl⟩
    have hrM := (hreps_moved r hr).1
    have hsp := hbaseSpec r hrM
    let B₀ := baseBlock r
    have hB_isBlock : IsBlock G (B₀.image g₀) := htrans_isBlock B₀ hsp.2.2.2.1 g₀ hg₀
    constructor
    · intro ⟨x, hx⟩ ⟨y, hy⟩
      have hxO : x ∈ orbitFinset G r := hblock_in_orbit r hr g₀ hg₀ hx
      have hyO : y ∈ orbitFinset G r := hblock_in_orbit r hr g₀ hg₀ hy
      rcases (Finset.mem_filter.mp hxO).2 with ⟨a, ha, rfl⟩
      rcases (Finset.mem_filter.mp hyO).2 with ⟨c, hc, rfl⟩
      let g := c * a⁻¹
      have hg : g ∈ G := G.mul_mem hc (G.inv_mem ha)
      have hgx : g (a r) = c r := by simp [g, Equiv.Perm.mul_apply]
      have hB_eq : (B₀.image g₀).image g = B₀.image g₀ := by
        rcases hB_isBlock.2 g hg with heq | hdisj
        · exact heq
        · exfalso
          exact Finset.disjoint_left.mp hdisj
            (Finset.mem_image.mpr ⟨a r, hx, hgx⟩) hy
      have hmem_img : ∀ z : B₀.image g₀, g z.1 ∈ B₀.image g₀ := fun z => by
        have h1 : g z.1 ∈ (B₀.image g₀).image g := Finset.mem_image_of_mem g z.2
        rwa [hB_eq] at h1
      have hmem_inv : ∀ z : B₀.image g₀, g⁻¹ z.1 ∈ B₀.image g₀ := fun z => by
        have hz : z.1 ∈ (B₀.image g₀).image g := hB_eq.symm ▸ z.2
        rcases Finset.mem_image.mp hz with ⟨w, hw, hgw⟩
        have : w = g⁻¹ z.1 := by rw [← hgw]; simp
        exact this ▸ hw
      let τ : Equiv.Perm (B₀.image g₀) :=
        { toFun := fun z => ⟨g z.1, hmem_img z⟩
          invFun := fun z => ⟨g⁻¹ z.1, hmem_inv z⟩
          left_inv := fun z => by apply Subtype.ext; simp
          right_inv := fun z => by apply Subtype.ext; simp }
      refine ⟨τ, ⟨g, hg, hB_eq, fun _ => rfl⟩, ?_⟩
      apply Subtype.ext; exact hgx
    · intro C hC2 hClt
      by_contra hall
      push Not at hall
      have hC_sub_B : C.map (Function.Embedding.subtype _) ⊆ B₀.image g₀ := by
        intro z hz; rcases Finset.mem_map.mp hz with ⟨x, _, rfl⟩; exact x.2
      let C_fin : Finset (Fin n) := C.map (Function.Embedding.subtype _)
      have hC_card : C_fin.card = C.card := Finset.card_map _
      have hC_isBlock : IsBlock G C_fin := by
        refine ⟨Finset.card_pos.mp (by omega), fun g hg => ?_⟩
        by_cases hdisj : Disjoint (C_fin.image g) C_fin
        · exact Or.inr hdisj
        · left
          rw [Finset.not_disjoint_iff] at hdisj
          rcases hdisj with ⟨z, hz1, hz2⟩
          rcases Finset.mem_image.mp hz1 with ⟨y, hy, rfl⟩
          have hB_eq : (B₀.image g₀).image g = B₀.image g₀ := by
            rcases hB_isBlock.2 g hg with heq | hdB
            · exact heq
            · exfalso
              exact Finset.disjoint_left.mp hdB
                (Finset.mem_image_of_mem g (hC_sub_B hy)) (hC_sub_B hz2)
          have hmem_img : ∀ w : B₀.image g₀, g w.1 ∈ B₀.image g₀ := fun w => by
            have h1 : g w.1 ∈ (B₀.image g₀).image g := Finset.mem_image_of_mem g w.2
            rwa [hB_eq] at h1
          have hmem_inv : ∀ w : B₀.image g₀, g⁻¹ w.1 ∈ B₀.image g₀ := fun w => by
            have hw : w.1 ∈ (B₀.image g₀).image g := hB_eq.symm ▸ w.2
            rcases Finset.mem_image.mp hw with ⟨u, hu, hgu⟩
            have : u = g⁻¹ w.1 := by rw [← hgu]; simp
            exact this ▸ hu
          let τ : Equiv.Perm (B₀.image g₀) :=
            { toFun := fun w => ⟨g w.1, hmem_img w⟩
              invFun := fun w => ⟨g⁻¹ w.1, hmem_inv w⟩
              left_inv := fun w => by apply Subtype.ext; simp
              right_inv := fun w => by apply Subtype.ext; simp }
          have hτ_mem : τ ∈ blockInducedGroup G (B₀.image g₀) := ⟨g, hg, hB_eq, fun _ => rfl⟩
          have hτ_disj : ¬ Disjoint (C.image τ) C := by
            rw [Finset.not_disjoint_iff]
            rcases Finset.mem_map.mp hy with ⟨y', hy'C, rfl⟩
            rcases Finset.mem_map.mp hz2 with ⟨z', hz'C, hzy⟩
            refine ⟨z', ?_, hz'C⟩
            refine Finset.mem_image.mpr ⟨y', hy'C, ?_⟩
            apply Subtype.ext; exact hzy.symm
          have hτ_eq : C.image τ = C := by
            by_contra hneq
            exact hτ_disj (hall τ hτ_mem hneq)
          ext w
          simp only [Finset.mem_image, C_fin, Finset.mem_map, Function.Embedding.coe_subtype]
          constructor
          · rintro ⟨_, ⟨u, huC, rfl⟩, rfl⟩
            have hτu : τ u ∈ C := hτ_eq ▸ Finset.mem_image_of_mem τ huC
            exact ⟨τ u, hτu, rfl⟩
          · rintro ⟨v, hvC, rfl⟩
            have hv_img : v ∈ C.image τ := hτ_eq.symm ▸ hvC
            rcases Finset.mem_image.mp hv_img with ⟨u, huC, rfl⟩
            exact ⟨u.1, ⟨u, huC, rfl⟩, rfl⟩
      obtain ⟨y, hyC⟩ : C_fin.Nonempty := Finset.card_pos.mp (by omega)
      have hyO : y ∈ orbitFinset G r := hblock_in_orbit r hr g₀ hg₀ (hC_sub_B hyC)
      rcases (Finset.mem_filter.mp hyO).2 with ⟨h, hh, rfl⟩
      let C' := C_fin.image (h⁻¹ : Equiv.Perm (Fin n))
      have hC'_r : r ∈ C' := Finset.mem_image.mpr ⟨h r, hyC, by simp⟩
      have hC'_card : C'.card = C.card := by
        rw [Finset.card_image_of_injective _ (h⁻¹ : Equiv.Perm (Fin n)).injective, hC_card]
      have hC'_orb : C' ⊆ orbitFinset G r := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩
        have hwO : w ∈ orbitFinset G r := hblock_in_orbit r hr g₀ hg₀ (hC_sub_B hw)
        rcases (Finset.mem_filter.mp hwO).2 with ⟨a, ha, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⁻¹ * a, G.mul_mem (G.inv_mem hh) ha, rfl⟩
      have hC'_block : IsBlock G C' := htrans_isBlock C_fin hC_isBlock h⁻¹ (G.inv_mem hh)
      have hmin := hsp.2.2.2.2 C' hC'_r (by omega) hC'_orb hC'_block
      have hBcard_eq : Fintype.card ((baseBlock r).image g₀) = (baseBlock r).card := by
        rw [Fintype.card_coe, Finset.card_image_of_injective _ g₀.injective]
      omega
  exact ⟨blocks, hB_card, hB_props, hB_disj, hB_cov, hB_inv, hB_prim⟩

/-- Per-block Maróti decomposition data for the kernel action `projK` (`primitive.md` §§1, 3):
each block `B` yields a small quotient `qHom : K →* Q` with `log₂ |Q| ≤ 65 * (clog₂ |B|)²`
and `tAlt` alternating coordinate maps `qHom.ker →* Alt(rAlt)` whose joint kernel is
`(projK B).ker.subgroupOf qHom.ker` and whose images are each `⊥` or `⊤`. -/
theorem block_small_or_alt_data
    (hMar : MarotiPrimitiveClassification)
    {n : ℕ} (G : Subgroup (Equiv.Perm (Fin n)))
    (blocks : Finset (Finset (Fin n)))
    (hB_props : ∀ B ∈ blocks, 2 ≤ B.card ∧ B ⊆ movedPts G ∧ IsBlock G B)
    (hB_prim : ∀ B ∈ blocks, IsPrimitivePerm (blockInducedGroup G B))
    {K : Type} [Group K] [Fintype K]
    (projK : ∀ B : blocks, K →* blockInducedGroup G B.1)
    (hprojK_normal : ∀ B : blocks, ((projK B).range).Normal)
    (B : blocks) :
    ∃ (Q : Type) (_ : Group Q) (_ : Fintype Q) (qHom : K →* Q)
      (tAlt rAlt : ℕ) (altHom : Fin tAlt → qHom.ker →* alternatingGroup (Fin rAlt)),
      Nat.log 2 (Fintype.card Q) ≤ 65 * (Nat.clog 2 B.1.card) ^ 2 ∧
      (0 < tAlt → 5 ≤ rAlt ∧ tAlt * rAlt ≤ B.1.card) ∧
      (∀ i : Fin tAlt, (altHom i).range = ⊥ ∨ (altHom i).range = ⊤) ∧
      (⨅ i : Fin tAlt, (altHom i).ker) = (projK B).ker.subgroupOf qHom.ker := by
  let isSmall : Prop :=
    Nat.card (blockInducedGroup G B.1) ≤ 2 ^ (64 * (Nat.clog 2 B.1.card) ^ 2)
  by_cases hsm : isSmall
  · have hlogQ : Nat.log 2 (Fintype.card (blockInducedGroup G B.1)) ≤
        65 * (Nat.clog 2 B.1.card) ^ 2 := by
      have h1 : Fintype.card (blockInducedGroup G B.1) ≤ 2 ^ (64 * (Nat.clog 2 B.1.card) ^ 2) := by
        simpa [isSmall, Nat.card_eq_fintype_card] using hsm
      have h2 := Nat.log_mono_right (b := 2) h1
      rw [Nat.log_pow (by norm_num : 1 < 2)] at h2
      omega
    refine ⟨blockInducedGroup G B.1, inferInstance, inferInstance, projK B, 0, 5,
      fun i => Fin.elim0 i, hlogQ, fun h0 => absurd h0 (by omega), fun i => Fin.elim0 i, ?_⟩
    ext ⟨g, hg⟩
    simp only [Subgroup.mem_iInf, Subgroup.mem_subgroupOf, IsEmpty.forall_iff, true_iff]
    exact hg
  · have hcard2 : 2 ≤ Fintype.card B.1 := by
      rw [Fintype.card_coe]; exact (hB_props B.1 B.2).1
    have hprim := hB_prim B.1 B.2
    have hMar_large :
        ∃ (r t k : ℕ) (e : B.1 ≃ (Fin t → KSub r k)) (H' : Subgroup (WreathProd r t)),
          1 ≤ t ∧ 1 ≤ k ∧ 2 * k ≤ r ∧ 63 * t * k < r ∧
          altBase r t ≤ H' ∧
          (∀ i j : Fin t, ∃ h ∈ H', h.coord i = j) ∧
          ((blockInducedGroup G B.1).map (permCongrMulEquiv e).toMonoidHom =
            H'.map (wreathProdHom r t k)) := by
      rcases hMar B.1 (blockInducedGroup G B.1) hcard2 hprim with
        hsm' | ⟨r, t, k, e, H', ht, hk, h2k, halt, htr, heq⟩
      · exfalso; apply hsm
        simpa [isSmall, Fintype.card_coe] using hsm'
      · have hgt : 2 ^ (64 * (Nat.clog 2 (Fintype.card B.1)) ^ 2) <
            Nat.card (blockInducedGroup G B.1) := by
          rw [Fintype.card_coe]; exact lt_of_not_ge hsm
        have hr63 := maroti_large_block_r_gt_63tk (blockInducedGroup G B.1) e H' ht hk h2k heq hgt
        exact ⟨r, t, k, e, H', ht, hk, h2k, hr63, halt, htr, heq⟩
    obtain ⟨r, t, k, e, H', ht, hk, h2k, hr63, halt, htr, heq⟩ := hMar_large
    have hr5 : 5 ≤ r := by nlinarith
    have h2k_lt : 2 * k < r := by nlinarith
    have hinj_w : Function.Injective (wreathProdHom r t k) := wreathProdHom_injective hk h2k_lt
    let e1 : blockInducedGroup G B.1 ≃*
        (blockInducedGroup G B.1).map (permCongrMulEquiv e).toMonoidHom :=
      (blockInducedGroup G B.1).equivMapOfInjective (permCongrMulEquiv e).toMonoidHom
        (permCongrMulEquiv e).injective
    let e2 : H' ≃* H'.map (wreathProdHom r t k) :=
      H'.equivMapOfInjective (wreathProdHom r t k) hinj_w
    let eH : blockInducedGroup G B.1 ≃* H' :=
      (e1.trans (MulEquiv.subgroupCongr heq)).trans e2.symm
    let projW : K →* H' := eH.toMonoidHom.comp (projK B)
    let qHom : K →* C2Wreath t := (signWreathHom r t).comp (H'.subtype.comp projW)
    have hm_eq : B.1.card = (Nat.choose r k) ^ t := by
      rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_fun, Fintype.card_fin]
      congr 1
      rw [Fintype.card_subtype]
      have : (Finset.univ.filter fun s : Finset (Fin r) => s.card = k) =
          Finset.powersetCard k (Finset.univ : Finset (Fin r)) := by
        ext s; simp [Finset.mem_powersetCard]
      rw [this, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    have htr_le : t * r ≤ B.1.card := hm_eq ▸ mul_le_choose_pow ht hk h2k
    have hlogQ : Nat.log 2 (Fintype.card (C2Wreath t)) ≤ 65 * (Nat.clog 2 B.1.card) ^ 2 := by
      have h2t_le_m : 2 ^ t ≤ B.1.card := by
        rw [hm_eq]
        have h2le : 2 ≤ Nat.choose r k := by
          have h1 : r ≤ Nat.choose r k := by
            have := choose_le_choose_of_le_half hk (by omega : k ≤ r / 2)
            simpa using this
          omega
        exact Nat.pow_le_pow_left h2le t
      have ht_le_clog : t ≤ Nat.clog 2 B.1.card := by
        have h1 := Nat.clog_mono_right 2 h2t_le_m
        rwa [Nat.clog_pow 2 t (by norm_num)] at h1
      have hc2_le : Fintype.card (C2Wreath t) ≤ 2 ^ (2 * (Nat.clog 2 B.1.card) ^ 2) := by
        rw [card_c2Wreath]
        have hfac : t.factorial ≤ t ^ t := Nat.factorial_le_pow t
        have ht2 : t ≤ 2 ^ (Nat.clog 2 B.1.card) :=
          ht_le_clog.trans (Nat.lt_two_pow_self (n := Nat.clog 2 B.1.card)).le
        have hpow1 : t ^ t ≤ 2 ^ ((Nat.clog 2 B.1.card) ^ 2) := by
          calc
            t ^ t ≤ (2 ^ (Nat.clog 2 B.1.card)) ^ t := Nat.pow_le_pow_left ht2 t
            _ = 2 ^ (Nat.clog 2 B.1.card * t) := by rw [← pow_mul]
            _ ≤ 2 ^ (Nat.clog 2 B.1.card * Nat.clog 2 B.1.card) :=
                Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ ht_le_clog)
            _ = 2 ^ ((Nat.clog 2 B.1.card) ^ 2) := by rw [sq]
        have hpow2 : 2 ^ t ≤ 2 ^ ((Nat.clog 2 B.1.card) ^ 2) :=
          Nat.pow_le_pow_right (by norm_num)
            (ht_le_clog.trans (Nat.le_self_pow (by norm_num : 2 ≠ 0) _))
        calc
          t.factorial * 2 ^ t ≤ t ^ t * 2 ^ t := Nat.mul_le_mul_right _ hfac
          _ ≤ 2 ^ ((Nat.clog 2 B.1.card) ^ 2) * 2 ^ ((Nat.clog 2 B.1.card) ^ 2) :=
              Nat.mul_le_mul hpow1 hpow2
          _ = 2 ^ (2 * (Nat.clog 2 B.1.card) ^ 2) := by rw [← pow_add, two_mul]
      have hlog := Nat.log_mono_right (b := 2) hc2_le
      rw [Nat.log_pow (by norm_num : 1 < 2)] at hlog
      omega
    have hker_alt : ∀ g : qHom.ker, (projW g.1).1 ∈ altBase r t := fun g => by
      rw [← ker_signWreathHom]
      exact g.2
    let altHom (i : Fin t) : qHom.ker →* alternatingGroup (Fin r) :=
      { toFun := fun g =>
          ⟨(projW g.1).1.fiber i, by
            rcases hker_alt g with ⟨α, hα⟩
            rw [← hα]
            exact (α i).2⟩
        map_one' := by apply Subtype.ext; simp
        map_mul' := fun g₁ g₂ => by
          apply Subtype.ext
          rcases hker_alt g₁ with ⟨α₁, hα₁⟩
          have hc1 : (projW g₁.1).1.coord = 1 := by rw [← hα₁]; rfl
          change (projW (g₁.1 * g₂.1)).1.fiber i =
            (projW g₁.1).1.fiber i * (projW g₂.1).1.fiber i
          rw [map_mul, Subgroup.coe_mul, WreathProd.mul_fiber, hc1, inv_one,
            Equiv.Perm.coe_one, id_eq] }
    have haltHom_dich : ∀ i : Fin t, (altHom i).range = ⊥ ∨ (altHom i).range = ⊤ := by
      intro i
      have : ((projK B).range).Normal := hprojK_normal B
      have hprojW_norm : (projW.range).Normal := by
        have hreq : projW.range = ((projK B).range).map eH.toMonoidHom := by
          ext x
          simp only [MonoidHom.mem_range, Subgroup.mem_map, projW, MonoidHom.comp_apply,
            MulEquiv.coe_toMonoidHom]
          constructor
          · rintro ⟨k, rfl⟩; exact ⟨projK B k, ⟨k, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
        rw [hreq]
        exact (hprojK_normal B).map eH.toMonoidHom eH.surjective
      have : (projW.range).Normal := hprojW_norm
      rcases normal_subgroup_wreath_dichotomy hr5 H' halt htr projW.range with hbot | hfull
      · left
        ext α
        simp only [Subgroup.mem_bot, MonoidHom.mem_range]
        constructor
        · rintro ⟨g, rfl⟩
          have h1 : projW g.1 = 1 := Subgroup.mem_bot.mp (hbot ▸ ⟨g.1, rfl⟩)
          apply Subtype.ext; change (projW g.1).1.fiber i = 1; rw [h1]; rfl
        · rintro rfl; exact ⟨1, map_one _⟩
      · right
        ext α
        simp only [Subgroup.mem_top, iff_true, MonoidHom.mem_range]
        have hmem : (⟨altBaseHom r t (Pi.mulSingle i α), halt ⟨Pi.mulSingle i α, rfl⟩⟩ : H') ∈
            projW.range := hfull ⟨Pi.mulSingle i α, rfl⟩
        rcases hmem with ⟨k₀, hk₀⟩
        have hk₀_ker : k₀ ∈ qHom.ker := by
          change signWreathHom r t (projW k₀).1 = 1
          rw [hk₀]
          change altBaseHom r t (Pi.mulSingle i α) ∈ (signWreathHom r t).ker
          rw [ker_signWreathHom]
          exact ⟨Pi.mulSingle i α, rfl⟩
        refine ⟨⟨k₀, hk₀_ker⟩, ?_⟩
        apply Subtype.ext
        change (projW k₀).1.fiber i = α.1
        rw [hk₀]
        simp [altBaseHom]
    have haltHom_ker : (⨅ i : Fin t, (altHom i).ker) = (projK B).ker.subgroupOf qHom.ker := by
      ext g
      simp only [Subgroup.mem_iInf, MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      constructor
      · intro hall
        have hW1 : projW g.1 = 1 := by
          rcases hker_alt g with ⟨α, hα⟩
          apply Subtype.ext
          apply WreathProd.ext
          · rw [← hα]; rfl
          · funext i
            exact congrArg Subtype.val (hall i)
        exact eH.injective (by rw [map_one]; exact hW1)
      · intro h1 i
        apply Subtype.ext
        change (eH (projK B g.1)).1.fiber i = 1
        rw [h1, map_one]; rfl
    exact ⟨C2Wreath t, inferInstance, inferInstance, qHom, t, r, altHom,
      hlogQ, fun _ => ⟨hr5, htr_le⟩, haltHom_dich, haltHom_ker⟩

end MinimalBlocks

end PermExpanders
