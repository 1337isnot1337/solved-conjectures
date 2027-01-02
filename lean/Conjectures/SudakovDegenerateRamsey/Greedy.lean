import Conjectures.SudakovDegenerateRamsey.Process
import Conjectures.SudakovDegenerateRamsey.CliqueHosts

/-!
# The random greedy embedding

The vertices of the target graph are placed part by part, inside a part by decreasing defect. The
image of a vertex is uniform among the unused common neighbours of the images of its earlier
neighbours, if at least half of the common neighbours are unused.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι : Type*} [Fintype V] [Fintype ι]

/-- The data of the greedy embedding of a graph on `ι`. -/
structure Greedy (V ι : Type*) where
  /-- the part of a vertex; parts are processed in increasing order -/
  part : ι → ℕ
  /-- the set receiving a vertex -/
  T : ι → Finset V
  /-- the threshold for the number of candidates -/
  θ : ι → ℝ

namespace Greedy

variable (g : Greedy V ι) (K : SimpleGraph V) (H : SimpleGraph ι)

/-- The earlier neighbours. -/
def N (x : ι) : Finset ι := {w | H.Adj x w ∧ g.part w < g.part x}

/-- The images of the earlier neighbours are distinct and lie in the correct sets. -/
def Ok (ψ : ι → V) (x : ι) : Prop := (∀ w ∈ g.N H x, ψ w ∈ g.T w) ∧ Set.InjOn ψ (g.N H x)

/-- The candidates for `x`. -/
def B (ψ : ι → V) (x : ι) : Finset V :=
  if g.Ok H ψ x then com K ((g.N H x).image ψ) (g.T x) else g.T x

/-- The defect of `x`. -/
def ω (x : ι) (ψ : ι → V) : ℝ :=
  if g.Ok H ψ x then defect (g.θ x) #(com K ((g.N H x).image ψ) (g.T x)) else 0

/-- `x` comes first in `R`. -/
def First (R : Finset ι) (φ : ι → V) (x : ι) : Prop :=
  x ∈ R ∧ ∀ y ∈ R, g.part x < g.part y ∨ g.part x = g.part y ∧ g.ω K H y φ ≤ g.ω K H x φ

lemma exists_first {R : Finset ι} (hR : R.Nonempty) (φ : ι → V) : ∃ x, g.First K H R φ x := by
  obtain ⟨y, hy, hmin⟩ := exists_min_image R g.part hR
  obtain ⟨x, hx, hmax⟩ := exists_max_image (R.filter fun z => g.part z = g.part y)
    (fun z => g.ω K H z φ) ⟨y, by simp [hy]⟩
  obtain ⟨hxR, hxy⟩ := mem_filter.mp hx
  refine ⟨x, hxR, fun z hz => ?_⟩
  rw [hxy]
  rcases (hmin z hz).lt_or_eq with h | h
  · exact .inl h
  · exact .inr ⟨h, hmax z (mem_filter.mpr ⟨hz, h.symm⟩)⟩

/-- The choice set: the unused candidates if they are at least half of the candidates. -/
def Ch (R : Finset ι) (φ : ι → V) (x : ι) : Finset V :=
  if #(g.B K H φ x) ≤ 2 * #(g.B K H φ x \ Rᶜ.image φ) then g.B K H φ x \ Rᶜ.image φ
  else g.B K H φ x

/-- The rules of the embedding process. -/
def rules [Nonempty ι] (Γ : ℝ) : Rules V ι where
  T := g.T
  next R φ := if h : R.Nonempty then (g.exists_first K H h φ).choose else Classical.arbitrary ι
  Ch := g.Ch K H
  ρ x φ := Γ * max 1 (g.ω K H x φ)

/-- The conditions for the process. -/
structure Good (Γ : ℝ) : Prop where
  T_ne : ∀ x, (g.T x).Nonempty
  θ_pos : ∀ x, 0 < g.θ x
  Γ_ge : 2 ≤ Γ
  ratio : ∀ x, (#(g.T x) : ℝ) ≤ Γ / 2 * g.θ x
  com_ne : ∀ ψ x, g.Ok H ψ x → (com K ((g.N H x).image ψ) (g.T x)).Nonempty
  proper : ∀ x y, H.Adj x y → g.part x ≠ g.part y

variable {g K H}

lemma Ok.congr {φ ψ : ι → V} {x : ι} (h : ∀ i ∈ g.N H x, φ i = ψ i) (hx : g.Ok H φ x) :
    g.Ok H ψ x :=
  ⟨fun w hw => h w hw ▸ hx.1 w hw, fun a ha b hb hab =>
    hx.2 ha hb (by rw [h a ha, h b hb]; exact hab)⟩

lemma ω_congr {φ ψ : ι → V} {x : ι} (h : ∀ i ∈ g.N H x, φ i = ψ i) :
    g.ω K H x φ = g.ω K H x ψ := by
  have h1 : g.Ok H φ x ↔ g.Ok H ψ x :=
    ⟨Ok.congr h, Ok.congr fun i hi => (h i hi).symm⟩
  have h2 : (g.N H x).image φ = (g.N H x).image ψ := image_congr fun i hi => h i hi
  unfold ω; rw [h2]; simp only [h1]

lemma ω_nonneg (hθ : 0 ≤ g.θ x) (φ : ι → V) : 0 ≤ g.ω K H x φ := by
  unfold ω; split_ifs
  · exact defect_nonneg hθ _
  · exact le_rfl

lemma Good.B_ne {Γ : ℝ} (hg : g.Good K H Γ) (φ : ι → V) (x : ι) : (g.B K H φ x).Nonempty := by
  unfold B; split_ifs with h
  · exact hg.com_ne φ x h
  · exact hg.T_ne x

lemma B_sub (φ : ι → V) (x : ι) : g.B K H φ x ⊆ g.T x := by
  unfold B; split_ifs
  · exact com_subset _ _ _
  · exact Subset.rfl

lemma Ch_sub (R : Finset ι) (φ : ι → V) (x : ι) : g.Ch K H R φ x ⊆ g.B K H φ x := by
  unfold Ch; split_ifs
  · exact sdiff_subset
  · exact Subset.rfl

lemma card_B_le (R : Finset ι) (φ : ι → V) (x : ι) :
    #(g.B K H φ x) ≤ 2 * #(g.Ch K H R φ x) := by
  unfold Ch; split_ifs with h
  · exact h
  · omega

/-- The candidates are numerous in terms of the defect. -/
lemma Good.θ_le {Γ : ℝ} (hg : g.Good K H Γ) (φ : ι → V) {x : ι} (h : g.Ok H φ x) :
    g.θ x ≤ max 1 (g.ω K H x φ) * #(g.B K H φ x) := by
  have hne : (0 : ℝ) < #(g.B K H φ x) := by exact_mod_cast card_pos.mpr (hg.B_ne φ x)
  have hB : g.B K H φ x = com K ((g.N H x).image φ) (g.T x) := ite_eq_left h
  have hω : g.ω K H x φ = defect (g.θ x) #(g.B K H φ x) := by rw [hB]; exact ite_eq_left h
  rw [hω]
  unfold defect
  split_ifs with h1
  · calc g.θ x ≤ 1 * #(g.B K H φ x) := by rw [one_mul]; exact h1
      _ ≤ _ := by gcongr; exact le_max_left _ _
  · calc g.θ x = g.θ x / #(g.B K H φ x) * #(g.B K H φ x) := by field_simp
      _ ≤ _ := by gcongr; exact le_max_right _ _

theorem Good.valid [Nonempty ι] {Γ : ℝ} (hg : g.Good K H Γ) : (g.rules K H Γ).Valid where
  T_ne := hg.T_ne
  next_mem R φ hR := by
    simp only [rules, dite_eq_left hR]
    exact (g.exists_first K H hR φ).choose_spec.1
  Ch_ne R φ x := by
    have h1 := card_pos.mpr (hg.B_ne φ x)
    have h2 := card_B_le (g := g) (K := K) (H := H) R φ x
    exact card_pos.mp (by change 0 < #(g.Ch K H R φ x); omega)
  Ch_sub R φ x := (Ch_sub R φ x).trans (B_sub φ x)
  card_le R φ x := by
    change (#(g.T x) : ℝ) ≤ Γ * max 1 (g.ω K H x φ) * #(g.Ch K H R φ x)
    have h2 : (#(g.B K H φ x) : ℝ) ≤ 2 * #(g.Ch K H R φ x) := by
      exact_mod_cast card_B_le (g := g) (K := K) (H := H) R φ x
    have hΓ := hg.Γ_ge
    have hm : (1 : ℝ) ≤ max 1 (g.ω K H x φ) := le_max_left _ _
    by_cases h : g.Ok H φ x
    · calc (#(g.T x) : ℝ) ≤ Γ / 2 * g.θ x := hg.ratio x
        _ ≤ Γ / 2 * (max 1 (g.ω K H x φ) * (2 * #(g.Ch K H R φ x))) := by
          have := hg.θ_le φ h
          gcongr
          exact this.trans (by gcongr)
        _ = _ := by ring
    · have hB : g.B K H φ x = g.T x := ite_eq_right h
      rw [hB] at h2
      calc (#(g.T x) : ℝ) ≤ 2 * 1 * #(g.Ch K H R φ x) := by linarith
        _ ≤ _ := by gcongr
  ρ_nonneg x φ := by
    have hΓ := hg.Γ_ge
    exact mul_nonneg (by linarith) (zero_le_one.trans (le_max_left _ _))
  ρ_dep R φ ψ hR h := by
    simp only [rules, dite_eq_left hR]
    set x := (g.exists_first K H hR φ).choose
    have hx : g.First K H R φ x := (g.exists_first K H hR φ).choose_spec
    congr 2
    refine ω_congr fun i hi => h i fun hiR => ?_
    have h1 := (mem_filter.mp hi).2.2
    rcases hx.2 i hiR with h2 | h2 <;> omega

lemma one_le_ω {φ : ι → V} {x : ι} (h : g.ω K H x φ ≠ 0) :
    1 ≤ g.ω K H x φ := by
  unfold ω defect at h ⊢
  split_ifs at h ⊢ with h1 h2
  · exact absurd rfl h
  · rcases Nat.eq_zero_or_pos #(com K ((g.N H x).image φ) (g.T x)) with h0 | h0
    · rw [h0] at h; simp at h
    · rw [one_le_div (by exact_mod_cast h0)]; exact (not_le.mp h2).le
  · exact absurd rfl h

variable (g K H) in
/-- The state of a successful process, when the elements of `R` remain. -/
structure State (R : Finset ι) (φ : ι → V) : Prop where
  inj : ∀ x ∉ R, ∀ y ∉ R, φ x = φ y → x = y
  mem : ∀ x ∉ R, φ x ∈ g.T x
  adj : ∀ x ∉ R, ∀ y ∉ R, H.Adj x y → K.Adj (φ x) (φ y)
  order : ∀ x ∉ R, ∀ y ∈ R, g.part x < g.part y ∨
    g.part x = g.part y ∧ g.ω K H y φ ≤ g.ω K H x φ

lemma State.part_le {R : Finset ι} {φ : ι → V} (hS : g.State K H R φ) {x y : ι} (hx : x ∉ R)
    (hy : y ∈ R) : g.part x ≤ g.part y := by
  rcases hS.order x hx y hy with h | h <;> omega

lemma State.notMem_of_N {R : Finset ι} {φ : ι → V} (hS : g.State K H R φ) {x y : ι} (hx : x ∉ R)
    (hy : y ∈ g.N H x) : y ∉ R := fun hyR => by
  have h1 := hS.part_le hx hyR
  have h2 := (mem_filter.mp hy).2.2
  omega

lemma First.part_le {R : Finset ι} {φ : ι → V} {x y : ι} (hx : g.First K H R φ x) (hy : y ∈ R) :
    g.part x ≤ g.part y := by
  rcases hx.2 y hy with h | h <;> omega

lemma First.notMem_of_N {R : Finset ι} {φ : ι → V} {x y : ι} (hx : g.First K H R φ x)
    (hy : y ∈ g.N H x) : y ∉ R := fun hyR => by
  have h1 := hx.part_le hyR
  have h2 := (mem_filter.mp hy).2.2
  omega

lemma State.ok {R : Finset ι} {φ : ι → V} (hS : g.State K H R φ) {x : ι}
    (hx : g.First K H R φ x) : g.Ok H φ x :=
  ⟨fun _ hw => hS.mem _ (hx.notMem_of_N hw), fun _ ha _ hb hab =>
    hS.inj _ (hx.notMem_of_N ha) _ (hx.notMem_of_N hb) hab⟩

/-- At least half of the candidates are unused. -/
lemma State.card_unused {Γ : ℝ} (hg : g.Good K H Γ) {e : ℕ} (he : 1 ≤ e) {R : Finset ι}
    {φ ψ : ι → V} (hS : g.State K H R φ) {x : ι} (hx : g.First K H R φ x)
    (hψ : ∀ i ∉ R, ψ i = φ i)
    (hclash : (#{w | ¬ Disjoint (g.T w) (g.T x)} : ℝ) ≤ g.θ x / 2)
    (hzero : ∀ w, g.part w ≠ g.part x → ¬ Disjoint (g.T w) (g.T x) → g.ω K H x φ = 0)
    (hsum : 2 * ∑ w with g.part w = g.part x, g.ω K H w ψ ^ e ≤ g.θ x) :
    #(g.B K H φ x) ≤ 2 * #(g.B K H φ x \ Rᶜ.image φ) := by
  have hok := hS.ok hx
  have hθ := hg.θ_le φ hok
  have hθ0 := fun y => (hg.θ_pos y).le
  set F := (Rᶜ).filter fun w => ¬ Disjoint (g.T w) (g.T x)
  have h1 : #(g.B K H φ x ∩ Rᶜ.image φ) ≤ #F := by
    refine (card_le_card (t := F.image φ) fun v hv => ?_).trans card_image_le
    obtain ⟨hvB, hvU⟩ := mem_inter.mp hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hvU
    refine mem_image_of_mem _ (mem_filter.mpr ⟨hw, ?_⟩)
    exact not_disjoint_iff.mpr ⟨_, hS.mem w (mem_compl.mp hw), B_sub _ _ hvB⟩
  have h2 : 2 * (#F : ℝ) ≤ #(g.B K H φ x) := by
    by_cases h0 : g.ω K H x φ = 0
    · have h3 : (#F : ℝ) ≤ #{w | ¬ Disjoint (g.T w) (g.T x)} := by
        exact_mod_cast card_le_card (filter_subset_filter _ (subset_univ _))
      rw [h0, max_eq_left zero_le_one, one_mul] at hθ
      linarith
    · have h3 := one_le_ω h0
      rw [max_eq_right h3] at hθ
      have h4 : (#F : ℝ) * g.ω K H x φ ≤ ∑ w with g.part w = g.part x, g.ω K H w ψ ^ e := by
        rw [← nsmul_eq_mul, ← sum_const]
        refine (sum_le_sum fun w hw => ?_).trans (sum_le_sum_of_subset_of_nonneg (s := F)
          (fun w hw => ?_) fun w _ _ => pow_nonneg (ω_nonneg (hθ0 w) ψ) _)
        · obtain ⟨hwR, hwd⟩ := mem_filter.mp hw
          rw [mem_compl] at hwR
          have h5 : g.part w = g.part x := by
            by_contra hne; exact h0 (hzero w hne hwd)
          have h6 : g.ω K H x φ ≤ g.ω K H w φ := by
            rcases hS.order w hwR x hx.1 with h | h
            · omega
            · exact h.2
          rw [ω_congr (φ := ψ) (ψ := φ) fun i hi => hψ i (hS.notMem_of_N hwR hi)]
          exact h6.trans (le_self_pow₀ (h3.trans h6) (by omega))
        · obtain ⟨hwR, hwd⟩ := mem_filter.mp hw
          refine mem_filter.mpr ⟨mem_univ _, ?_⟩
          by_contra hne; exact h0 (hzero w hne hwd)
      have h5 : 2 * (#F : ℝ) * g.ω K H x φ ≤ #(g.B K H φ x) * g.ω K H x φ := by
        calc _ = 2 * ((#F : ℝ) * g.ω K H x φ) := by ring
          _ ≤ _ := by linarith
      exact le_of_mul_le_mul_right h5 (by linarith)
  have h3 : 2 * #F ≤ #(g.B K H φ x) := by exact_mod_cast h2
  have h4 := card_sdiff_add_card_inter (g.B K H φ x) (Rᶜ.image φ)
  omega

/-- One successful step. -/
lemma State.step {Γ : ℝ} (hg : g.Good K H Γ) {R : Finset ι} {φ : ι → V}
    (hS : g.State K H R φ) {x : ι} (hx : g.First K H R φ x) {v : V}
    (hv : v ∈ g.B K H φ x \ Rᶜ.image φ) :
    g.State K H (R.erase x) (Function.update φ x v) := by
  obtain ⟨hvB, hvU⟩ := mem_sdiff.mp hv
  have hvR : ∀ y ∉ R, φ y ≠ v := fun y hy h =>
    hvU (mem_image.mpr ⟨y, mem_compl.mpr hy, h⟩)
  have hne : ∀ y ∉ R, y ≠ x := fun y hy h => hy (h ▸ hx.1)
  have hup : ∀ y ∉ R, Function.update φ x v y = φ y := fun y hy =>
    Function.update_of_ne (hne y hy) _ _
  have hcase : ∀ y, y ∉ R.erase x → y = x ∨ y ∉ R := fun y hy => by
    by_cases h : y = x
    · exact .inl h
    · exact .inr fun h' => hy (mem_erase.mpr ⟨h, h'⟩)
  have hcom : ∀ y ∉ R, H.Adj x y → K.Adj (φ y) v := by
    intro y hy hxy
    have h1 : y ∈ g.N H x := by
      refine mem_filter.mpr ⟨mem_univ _, hxy, ?_⟩
      exact lt_of_le_of_ne (hS.part_le hy hx.1) (hg.proper y x hxy.symm)
    have h2 : g.B K H φ x = com K ((g.N H x).image φ) (g.T x) := ite_eq_left (hS.ok hx)
    rw [h2, mem_com] at hvB
    exact hvB.2 _ (mem_image_of_mem _ h1)
  have hω : ∀ y, g.part y ≤ g.part x → g.ω K H y (Function.update φ x v) = g.ω K H y φ := by
    intro y hy
    refine ω_congr fun i hi => Function.update_of_ne (fun h => ?_) _ _
    have := (mem_filter.mp hi).2.2
    rw [h] at this; omega
  constructor
  · intro a ha b hb hab
    rcases hcase a ha with rfl | ha' <;> rcases hcase b hb with rfl | hb'
    · rfl
    · rw [Function.update_self, hup b hb'] at hab; exact absurd hab.symm (hvR b hb')
    · rw [Function.update_self, hup a ha'] at hab; exact absurd hab (hvR a ha')
    · rw [hup a ha', hup b hb'] at hab; exact hS.inj a ha' b hb' hab
  · intro a ha
    rcases hcase a ha with rfl | ha'
    · rw [Function.update_self]; exact B_sub _ _ hvB
    · rw [hup a ha']; exact hS.mem a ha'
  · intro a ha b hb hab
    rcases hcase a ha with rfl | ha' <;> rcases hcase b hb with rfl | hb'
    · exact absurd hab (H.irrefl)
    · rw [Function.update_self, hup b hb']; exact (hcom b hb' hab).symm
    · rw [Function.update_self, hup a ha']; exact hcom a ha' hab.symm
    · rw [hup a ha', hup b hb']; exact hS.adj a ha' b hb' hab
  · intro a ha b hb
    obtain ⟨hbx, hbR⟩ := mem_erase.mp hb
    have hxb := hx.2 b hbR
    rcases hcase a ha with rfl | ha'
    · rcases hxb with h | h
      · exact .inl h
      · right; rw [hω _ le_rfl, hω _ h.1.ge]; exact h
    · rcases hS.order a ha' b hbR with h | h
      · exact .inl h
      · have h1 := hS.part_le ha' hx.1
        have h2 := hx.part_le hbR
        right; rw [hω a h1, hω b (by omega)]; exact h

/-- **Success.** If in every part the sum of the powers of the defects is small then the process
embeds the target. -/
theorem Good.embeds [Nonempty ι] {Γ : ℝ} (hg : g.Good K H Γ) {e : ℕ} (he : 1 ≤ e)
    (hclash : ∀ x, (#{w | ¬ Disjoint (g.T w) (g.T x)} : ℝ) ≤ g.θ x / 2)
    (hzero : ∀ φ x w, g.part w ≠ g.part x → ¬ Disjoint (g.T w) (g.T x) → g.ω K H x φ = 0)
    {φ ψ : ι → V} (hr : (g.rules K H Γ).Reach ∅ (Fintype.card ι) univ φ ψ)
    (hsum : ∀ x, 2 * ∑ w with g.part w = g.part x, g.ω K H w ψ ^ e ≤ g.θ x) :
    Function.Injective ψ ∧ (∀ x, ψ x ∈ g.T x) ∧ ∀ x y, H.Adj x y → K.Adj (ψ x) (ψ y) := by
  have key : ∀ k, ∀ R : Finset ι, #R = k → ∀ φ, g.State K H R φ →
      (g.rules K H Γ).Reach ∅ k R φ ψ → g.State K H ∅ ψ := by
    intro k
    induction k with
    | zero =>
      intro R hR φ hS hr
      rw [card_eq_zero] at hR
      rw [show ψ = φ from hr, ← hR]; exact hS
    | succ k ih =>
      intro R hR φ hS hr
      have hRne : R.Nonempty := card_pos.mp (by omega)
      have hψ : ∀ i ∉ R, ψ i = φ i := fun i hi => hg.valid.reach_eq hR hr hi
      obtain ⟨v, hv, hr'⟩ := hr
      set x := (g.rules K H Γ).next R φ with hxdef
      have hx : g.First K H R φ x := by
        rw [hxdef]; simp only [rules, dite_eq_left hRne]
        exact (g.exists_first K H hRne φ).choose_spec
      have hsrc : (g.rules K H Γ).src ∅ R φ = g.Ch K H R φ x := ite_eq_right (notMem_empty _)
      rw [hsrc, Ch, ite_eq_left (hS.card_unused hg he hx hψ (hclash x) (hzero φ x) (hsum x))] at hv
      exact ih _ (by rw [card_erase_of_mem hx.1]; omega) _ (hS.step hg hx hv) hr'
  have h := key _ univ card_univ φ ⟨by simp, by simp, by simp, by simp⟩ hr
  exact ⟨fun a b hab => h.inj a (notMem_empty _) b (notMem_empty _) hab,
    fun x => h.mem x (notMem_empty _), fun x y => h.adj x (notMem_empty _) y (notMem_empty _)⟩

end Greedy

end

end SudakovDegenerateRamsey
