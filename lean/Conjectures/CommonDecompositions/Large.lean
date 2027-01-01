import Conjectures.CommonDecompositions.Matchings
import Conjectures.CommonDecompositions.Linear
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Cast

/-!
# Larger edge counts (Section 9)

Disjoint complete bipartite graphs, then disjoint stars, bring the common edge count down to
`1000 n` with fewer than `n / 10` parts. Blocks of 1000 parts made of eight-edge stars and a
final group of matchings then use `0.6 n + o(n)` parts.
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-! ### Disjoint copies of a template -/

/-- `G` contains a copy of the template `T`. -/
def Contains {α : Type*} [DecidableEq α] (G : Finset (Sym2 V)) (T : Finset (Sym2 α)) : Prop :=
  ∃ f : α → V, Function.Injective f ∧ T.image (Sym2.map f) ⊆ G

/-- `t` disjoint copies of `T`. -/
def copies {α : Type*} [DecidableEq α] (T : Finset (Sym2 α)) (t : ℕ) :
    Finset (Sym2 (Fin t × α)) :=
  univ.biUnion fun i => T.image (Sym2.map (Prod.mk i))

lemma card_copies {α : Type*} [DecidableEq α] (T : Finset (Sym2 α)) (t : ℕ) :
    (copies T t).card = t * T.card := by
  unfold copies
  rw [card_biUnion]
  · rw [sum_congr rfl fun i _ => card_image_of_injective T
      (Sym2.map.injective (Prod.mk_right_injective i)), sum_const, card_univ, Fintype.card_fin,
      smul_eq_mul]
  · intro i _ j _ hij
    rw [Function.onFun, disjoint_left]
    intro e h1 h2
    obtain ⟨a, _, rfl⟩ := mem_image.1 h1
    obtain ⟨b, _, hb⟩ := mem_image.1 h2
    induction a with
    | _ x y =>
      have : (i, x) ∈ Sym2.map (Prod.mk j) b := by
        rw [hb]; exact Sym2.mem_mk_left _ _
      obtain ⟨z, _, hz⟩ := Sym2.mem_map.1 this
      exact hij (congrArg Prod.fst hz).symm

/-- Choose the copies successively, deleting the vertices already used. -/
lemma contains_copies {α : Type*} [DecidableEq α] [Fintype α] (T : Finset (Sym2 α))
    (hcov : ∀ a, ∃ e ∈ T, a ∈ e) (th : ℕ)
    (hbase : ∀ G : Finset (Sym2 V), Loopless G → th ≤ G.card → Contains G T) (t : ℕ)
    {G : Finset (Sym2 V)} (hG : Loopless G)
    (hE : th + t * Fintype.card α * Fintype.card V ≤ G.card) :
    Contains G (copies T t) := by
  induction t generalizing G with
  | zero =>
    have h : IsEmpty (Fin 0 × α) := inferInstance
    exact ⟨fun p => h.elim p, fun a => h.elim a, by simp [copies]⟩
  | succ t ih =>
    rw [Nat.succ_mul, Nat.add_mul] at hE
    obtain ⟨f, hf, hfG⟩ := ih hG (by omega)
    set U := univ.image f with hU
    have hUc : U.card ≤ t * Fintype.card α := card_image_le.trans (by simp)
    set G' := G.filter fun e => ∀ u ∈ U, u ∉ e with hG'
    have hG'c : th ≤ G'.card := by
      have h1 : G ⊆ G' ∪ U.biUnion fun u => G.filter (u ∈ ·) := by
        intro e he
        by_cases h : ∀ u ∈ U, u ∉ e
        · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
        · push Not at h
          obtain ⟨u, hu, hue⟩ := h
          exact mem_union_right _ (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨he, hue⟩⟩)
      have h2 : (U.biUnion fun u => G.filter (u ∈ ·)).card ≤ U.card * Fintype.card V := by
        refine card_biUnion_le.trans ?_
        rw [← smul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun u _ => (deg_le_pred hG u).trans (Nat.sub_le _ _)
      have h3 := (card_le_card h1).trans (card_union_le _ _)
      have h4 := Nat.mul_le_mul_right (Fintype.card V) hUc
      omega
    obtain ⟨g, hg, hgG⟩ := hbase G' (hG.mono (filter_subset _ _)) hG'c
    have hgU : ∀ a : α, g a ∉ U := by
      intro a h
      obtain ⟨e, he, hae⟩ := hcov a
      have : Sym2.map g e ∈ G' := hgG (mem_image_of_mem _ he)
      exact (mem_filter.1 this).2 _ h (Sym2.mem_map.2 ⟨a, hae, rfl⟩)
    have hfg : ∀ (p : Fin t × α) (a : α), f p ≠ g a := fun p a h =>
      hgU a (h ▸ mem_image_of_mem _ (mem_univ _))
    set F : Fin (t + 1) × α → V := fun p => Fin.cases (g p.2) (fun i => f (i, p.2)) p.1 with hF
    refine ⟨F, ?_, fun e he => ?_⟩
    · rintro ⟨i, a⟩ ⟨j, b⟩ h
      simp only [hF] at h
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero] at h
          rw [hg h]
        | succ j =>
          simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact absurd h.symm (hfg _ _)
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact absurd h (hfg _ _)
        | succ j =>
          simp only [Fin.cases_succ] at h
          have := hf h
          rw [Prod.mk.injEq] at this
          rw [this.1, this.2]
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
      obtain ⟨i, _, hi⟩ := mem_biUnion.1 hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hi
      rw [Sym2.map_map]
      induction i using Fin.cases with
      | zero =>
        have : Sym2.map (F ∘ Prod.mk 0) y = Sym2.map g y :=
          Sym2.map_congr fun a _ => by simp [hF]
        rw [this]
        exact (mem_filter.1 (hgG (mem_image_of_mem _ hy))).1
      | succ i =>
        have : Sym2.map (F ∘ Prod.mk i.succ) y = Sym2.map f (Sym2.map (Prod.mk i) y) := by
          rw [Sym2.map_map]
          exact Sym2.map_congr fun a _ => by simp [hF]
        rw [this]
        refine hfG (mem_image_of_mem _ (mem_biUnion.2 ⟨i, mem_univ _, ?_⟩))
        exact mem_image_of_mem _ hy

/-- The complete bipartite graph `K_{w,w}`. -/
def biclique (w : ℕ) : Finset (Sym2 (Fin w ⊕ Fin w)) :=
  univ.image fun p : Fin w × Fin w => s(Sum.inl p.1, Sum.inr p.2)

lemma card_biclique (w : ℕ) : (biclique w).card = w * w := by
  rw [biclique, card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rw [Sym2.eq_iff] at h
  simpa using h

lemma biclique_covers {w : ℕ} (hw : 0 < w) : ∀ a, ∃ e ∈ biclique w, a ∈ e := by
  rintro (a | a)
  · exact ⟨s(Sum.inl a, Sum.inr ⟨0, hw⟩), mem_image.2 ⟨(a, ⟨0, hw⟩), mem_univ _, rfl⟩,
      Sym2.mem_mk_left _ _⟩
  · exact ⟨s(Sum.inl ⟨0, hw⟩, Sum.inr a), mem_image.2 ⟨(⟨0, hw⟩, a), mem_univ _, rfl⟩,
      Sym2.mem_mk_right _ _⟩

/-- A dense graph on many vertices contains `K_{w,w}`. -/
lemma exists_biclique {ρ : ℝ} (hρ : 0 < ρ) {w : ℕ} (hw : 0 < w) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ G : Finset (Sym2 (Fin n)), Loopless G → ρ * n ^ 2 / 2 ≤ G.card →
      Contains G (biclique w) := by
  have hc : 0 < ρ / 2 * (ρ / 4) ^ w := by positivity
  obtain ⟨N, hN⟩ := exists_nat_ge (max (4 * w / ρ) (w / (ρ / 2 * (ρ / 4) ^ w)) + 1)
  refine ⟨N, fun n hn G hG hE => ?_⟩
  have hnr : max (4 * w / ρ) (w / (ρ / 2 * (ρ / 4) ^ w)) + 1 ≤ (n : ℝ) :=
    hN.trans (by exact_mod_cast hn)
  have hn1 : 4 * (w : ℝ) ≤ ρ * n := by
    have h1 : 4 * w / ρ ≤ (n : ℝ) := by
      have := le_max_left (4 * (w : ℝ) / ρ) (w / (ρ / 2 * (ρ / 4) ^ w))
      linarith
    rwa [div_le_iff₀ hρ, mul_comm (n : ℝ)] at h1
  have hn2 : (w : ℝ) ≤ n * (ρ / 2 * (ρ / 4) ^ w) := by
    have h1 : (w : ℝ) / (ρ / 2 * (ρ / 4) ^ w) ≤ n := by
      have := le_max_right (4 * (w : ℝ) / ρ) (w / (ρ / 2 * (ρ / 4) ^ w))
      linarith
    rwa [div_le_iff₀ hc] at h1
  have hw1 : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have hn0 : (0 : ℝ) < n := by
    by_contra h
    have : ρ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ.le (not_lt.1 h)
    linarith
  set a := ⌈ρ * n / 2⌉₊ with ha
  have har : ρ * n / 2 ≤ a := Nat.le_ceil _
  set H := univ.filter fun v => a ≤ deg G v with hH
  -- many vertices of large degree
  have hHc : ρ * n / 2 ≤ H.card := by
    have h1 : ∑ v, (deg G v : ℝ) = 2 * G.card := by exact_mod_cast sum_deg hG
    have h2 : ∀ v : Fin n, (deg G v : ℝ) ≤ ρ * n / 2 + if v ∈ H then (n : ℝ) else 0 := by
      intro v
      by_cases h : v ∈ H
      · rw [ite_eq_left h]
        have : deg G v ≤ n := by
          have := deg_le_pred hG v
          rw [Fintype.card_fin] at this
          omega
        have h3 : (deg G v : ℝ) ≤ n := by exact_mod_cast this
        have : 0 ≤ ρ * n / 2 := by positivity
        linarith
      · rw [ite_eq_right h, add_zero]
        have h3 : deg G v < a := by
          by_contra h4
          exact h (mem_filter.2 ⟨mem_univ _, not_lt.1 h4⟩)
        exact (Nat.lt_ceil.1 h3).le
    have h3 := sum_le_sum (s := univ) fun v _ => h2 v
    rw [h1, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← sum_filter, filter_univ_mem, sum_const, nsmul_eq_mul] at h3
    have h4 : ρ * n / 2 * n ≤ H.card * n := by nlinarith
    exact le_of_mul_le_mul_right h4 hn0
  have : ∀ v : Fin n, ∃ L : Finset (Fin n), v ∉ L ∧ L.card = deg G v ∧ ∀ x ∈ L, s(v, x) ∈ G :=
    fun v => exists_neighbors hG v
  choose Nb hNbv hNbc hNb using this
  obtain ⟨W, hW, hcount⟩ : ∃ W ∈ (univ : Finset (Fin n)).powersetCard w,
      w ≤ (H.filter fun v => W ⊆ Nb v).card := by
    by_contra hcon
    push Not at hcon
    have h1 : ∑ W ∈ (univ : Finset (Fin n)).powersetCard w, (H.filter fun v => W ⊆ Nb v).card
        = ∑ v ∈ H, (deg G v).choose w := by
      simp_rw [card_filter]
      rw [sum_comm]
      refine sum_congr rfl fun v _ => ?_
      rw [← card_filter, ← hNbc v, ← card_powersetCard]
      congr 1
      ext W
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
      tauto
    have h2 : H.card * a.choose w ≤ ∑ v ∈ H, (deg G v).choose w := by
      rw [← smul_eq_mul]
      exact card_nsmul_le_sum _ _ _ fun v hv => Nat.choose_le_choose _ (mem_filter.1 hv).2
    have h3 : ∑ W ∈ (univ : Finset (Fin n)).powersetCard w, (H.filter fun v => W ⊆ Nb v).card
        ≤ n.choose w * (w - 1) := by
      refine (sum_le_card_nsmul _ _ (w - 1) fun W hW => ?_).trans ?_
      · have := hcon W hW
        omega
      · rw [card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]
    have h4 : H.card * a.choose w ≤ n.choose w * (w - 1) := h2.trans (h1 ▸ h3)
    have hwa : (w : ℝ) ≤ ρ * n / 4 := by linarith
    have hfac : (0 : ℝ) < w.factorial := by exact_mod_cast w.factorial_pos
    have h5 : (ρ * n / 4) ^ w / w.factorial ≤ (a.choose w : ℝ) := by
      refine le_trans ?_ (Nat.pow_le_choose (α := ℝ) w a)
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) hfac.le
      have hwa' : w ≤ a + 1 := by
        have : (w : ℝ) ≤ a := by linarith
        have : w ≤ a := by exact_mod_cast this
        omega
      rw [Nat.cast_sub hwa']
      push_cast
      linarith
    have h6 : (n.choose w : ℝ) ≤ (n : ℝ) ^ w / w.factorial := Nat.choose_le_pow_div w n
    have h7 : (w : ℝ) * ((n : ℝ) ^ w / w.factorial) ≤
        (ρ * n / 2) * ((ρ * n / 4) ^ w / w.factorial) := by
      have e : (ρ * n / 2) * ((ρ * n / 4) ^ w / w.factorial) =
          (n * (ρ / 2 * (ρ / 4) ^ w)) * ((n : ℝ) ^ w / w.factorial) := by
        rw [show ρ * n / 4 = (ρ / 4) * n by ring, mul_pow]
        ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hn2 (by positivity)
    have h8 : (ρ * n / 2) * ((ρ * n / 4) ^ w / w.factorial) ≤ (H.card : ℝ) * a.choose w :=
      mul_le_mul hHc h5 (by positivity) (Nat.cast_nonneg _)
    have h9 : (H.card : ℝ) * a.choose w ≤ n.choose w * (w - 1) := by
      have := (Nat.cast_le (α := ℝ)).2 h4
      push_cast [Nat.cast_sub (show 1 ≤ w from hw)] at this
      exact this
    have h10 : (n.choose w : ℝ) * (w - 1) ≤ (n : ℝ) ^ w / w.factorial * (w - 1) :=
      mul_le_mul_of_nonneg_right h6 (by linarith)
    have h11 : 0 < (n : ℝ) ^ w / w.factorial := div_pos (pow_pos hn0 _) hfac
    linarith
  obtain ⟨X, hX, hXc⟩ := exists_subset_card_eq hcount
  have hWc : W.card = w := (mem_powersetCard.1 hW).2
  let eX := (X.equivFinOfCardEq hXc).symm
  let eW := (W.equivFinOfCardEq hWc).symm
  have hadj : ∀ (i j : Fin w), s((eX i).1, (eW j).1) ∈ G := by
    intro i j
    have h1 := (mem_filter.1 (hX (eX i).2)).2 (eW j).2
    exact hNb _ _ h1
  have hne : ∀ (i j : Fin w), (eX i).1 ≠ (eW j).1 := fun i j h =>
    hG _ (hadj i j) (Sym2.mk_isDiag_iff.2 h)
  refine ⟨Sum.elim (fun i => (eX i).1) (fun j => (eW j).1), ?_, fun e he => ?_⟩
  · exact Function.Injective.sumElim (fun a b h => eX.injective (Subtype.ext h))
      (fun a b h => eW.injective (Subtype.ext h)) hne
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
    obtain ⟨p, _, rfl⟩ := mem_image.1 hx
    simpa using hadj p.1 p.2

/-! ### Removing one part at a time -/

/-- All loopless graphs with `E` edges. -/
def allE (n E : ℕ) : Set (Finset (Sym2 (Fin n))) := {G | Loopless G ∧ G.card = E}

/-- Remove from every graph a copy of the same `k` edges. -/
lemma can_remove {α : Type*} [DecidableEq α] [Finite α] {n E k r : ℕ} (T : Finset (Sym2 α))
    (hT : ∀ G ∈ allE n E, Contains G T) (hk : k ≤ T.card) (h : Can (allE n (E - k)) r) :
    Can (allE n E) (r + 1) := by
  obtain ⟨T₀, hT₀, hT₀c⟩ := exists_subset_card_eq hk
  rcases (allE n E).eq_empty_or_nonempty with he | ⟨G₀, hG₀⟩
  · rw [he]
    exact ⟨fun _ => ∅, fun G hG => absurd hG (Set.notMem_empty _)⟩
  obtain ⟨f₀, hf₀, -⟩ := hT G₀ hG₀
  refine h.step_one (T₀.image (Sym2.map f₀)) fun G hG => ?_
  obtain ⟨f, hf, hfG⟩ := hT G hG
  have hsub : T₀.image (Sym2.map f) ⊆ G := (image_subset_image hT₀).trans hfG
  refine ⟨_, hsub, ?_, hG.1.mono sdiff_subset, ?_⟩
  · obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f₀ f hf₀ hf
    refine ⟨σ, ?_⟩
    rw [image_image]
    refine image_congr fun e _ => ?_
    simp only [Function.comp, Sym2.map_map]
    exact Sym2.map_congr fun a _ => hσ a
  · rw [card_sdiff_of_subset hsub, card_image_of_injective _ (Sym2.map.injective hf), hT₀c, hG.2]

/-- Disjoint stars as a template. -/
def stars (t r : ℕ) : Finset (Sym2 (Fin t × Option (Fin r))) :=
  univ.image fun p : Fin t × Fin r => s((p.1, none), (p.1, some p.2))

lemma card_stars (t r : ℕ) : (stars t r).card = t * r := by
  rw [stars, card_image_of_injective, card_univ, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin]
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  rw [Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, -⟩
  · simp only [Prod.mk.injEq, Option.some.injEq] at h2
    rw [h2.1, h2.2]
  · simp at h1

lemma contains_stars {G : Finset (Sym2 V)} {t r : ℕ} (F : StarForest G fun _ : Fin t => r) :
    Contains G (stars t r) := by
  let e := fun i => ((F.L i).equivFinOfCardEq (F.card_L i)).symm
  refine ⟨fun p => p.2.elim (F.c p.1) fun k => (e p.1 k).1, ?_, fun x hx => ?_⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [Option.elim] at h
    · rw [F.c_inj h]
    · exact absurd (h ▸ (e j b).2) (F.c_not_mem _ _)
    · exact absurd (h ▸ (e i a).2) (F.c_not_mem _ _)
    · have hij : i = j := by
        by_contra hne
        exact disjoint_left.1 (F.disj i j hne) (e i a).2 (h ▸ (e j b).2)
      subst hij
      rw [(e i).injective (Subtype.ext h)]
  · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨p, _, rfl⟩ := mem_image.1 hy
    simpa using F.adj p.1 _ (e p.1 p.2).2

/-! ### The reduction to `1000 n` edges -/

/-- The bound on the number of further parts needed to come down to `1000 n` edges. -/
noncomputable def potential (ρ : ℝ) (w n E : ℕ) : ℝ :=
  if E ≤ 1000 * n then 0
  else if E ^ 3 < n ^ 4 then 64 * n / 1000 + 1 - 64 * n ^ 2 / E
  else if (E : ℝ) < ρ * n ^ 2 then 64 * n / 1000 + 2 + 128 * Real.sqrt E
  else 64 * n / 1000 + 3 + 128 * (Real.sqrt ρ * n) + 8 * (E - ρ * n ^ 2) / (ρ * n * w)

/-- One step: some template lies in every graph with `E` edges and lowers the potential. -/
lemma exists_step {ρ : ℝ} (hρ : 0 < ρ) {w : ℕ} (hw : 0 < w) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ E : ℕ, 1000 * n < E →
      ∃ k : ℕ, 0 < k ∧ (∀ r, Can (allE n (max (E - k) (1000 * n))) r → Can (allE n E) (r + 1)) ∧
        potential ρ w n (max (E - k) (1000 * n)) + 1 ≤ potential ρ w n E := by
  obtain ⟨N1, hN1⟩ := exists_biclique hρ hw
  obtain ⟨N2, hN2⟩ := exists_nat_ge (8 * w / ρ)
  refine ⟨max N1 (max N2 4096), fun n hn E hE => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
  have hEr : (1000 * n : ℝ) < E := by exact_mod_cast hE
  have hE0 : (0 : ℝ) < E := by
    have : (0 : ℝ) < 1000 * n := by positivity
    linarith
  -- it suffices to find a template contained in every graph with `E` edges
  suffices H : ∃ (β : Type) (_ : DecidableEq β) (_ : Finite β) (T : Finset (Sym2 β)),
      (∀ G ∈ allE n E, Contains G T) ∧ 0 < T.card ∧
      (1000 * n < E - T.card → potential ρ w n (E - T.card) + 1 ≤ potential ρ w n E) by
    obtain ⟨β, _, _, T, hT, hT0, hpot⟩ := H
    refine ⟨T.card, hT0, fun r h => ?_, ?_⟩
    · refine can_remove (k := E - max (E - T.card) (1000 * n)) T hT (by omega) ?_
      rwa [show E - (E - max (E - T.card) (1000 * n)) = max (E - T.card) (1000 * n) by omega]
    by_cases h : 1000 * n < E - T.card
    · rw [max_eq_left h.le]
      exact hpot h
    · rw [max_eq_right (not_lt.1 h)]
      have h0 : potential ρ w n (1000 * n) = 0 := ite_eq_left le_rfl
      rw [h0, zero_add, potential, ite_eq_right (not_le.2 hE)]
      split_ifs with h3 h2
      · have : 64 * (n : ℝ) ^ 2 / E ≤ 64 * n / 1000 := by
          rw [div_le_iff₀ hE0]
          have := mul_le_mul_of_nonneg_left hEr.le (show (0 : ℝ) ≤ 64 * n / 1000 by positivity)
          nlinarith
        linarith
      · have h1 := Real.sqrt_nonneg (E : ℝ)
        have h4 : (0 : ℝ) ≤ 64 * n / 1000 := by positivity
        linarith
      · have h1 : 0 ≤ 8 * ((E : ℝ) - ρ * n ^ 2) / (ρ * n * w) :=
          div_nonneg (by linarith [not_lt.1 h2]) (by positivity)
        have h4 : (0 : ℝ) ≤ 64 * n / 1000 := by positivity
        have h5 : 0 ≤ 128 * (Real.sqrt ρ * n) := by positivity
        linarith
  by_cases hdense : ¬ E ^ 3 < n ^ 4 ∧ ρ * n ^ 2 ≤ (E : ℝ)
  · -- disjoint complete bipartite graphs
    obtain ⟨h3, h2⟩ := hdense
    set t := ⌊ρ * n / (4 * w)⌋₊ with ht
    have hx : (2 : ℝ) ≤ ρ * n / (4 * w) := by
      have h1 : 8 * w / ρ ≤ (n : ℝ) := hN2.trans (by exact_mod_cast hn.2.1)
      rw [div_le_iff₀ hρ] at h1
      rw [le_div_iff₀ (by positivity)]
      linarith
    have ht1 : (t : ℝ) ≤ ρ * n / (4 * w) := Nat.floor_le (by positivity)
    have ht2 : ρ * n / (8 * w) ≤ t := by
      have h1 := Nat.lt_floor_add_one (ρ * n / (4 * w))
      rw [← ht] at h1
      have e : ρ * n / (8 * w) = ρ * n / (4 * w) / 2 := by ring
      rw [e]
      linarith
    have ht0 : 0 < t := Nat.floor_pos.2 (by linarith)
    have hcard : (copies (biclique w) t).card = t * (w * w) := by
      rw [card_copies, card_biclique]
    refine ⟨_, inferInstance, inferInstance, copies (biclique w) t, fun G hG => ?_,
      hcard ▸ Nat.mul_pos ht0 (Nat.mul_pos hw hw), fun hlt => ?_⟩
    · set th := ⌈ρ * n ^ 2 / 2⌉₊ with hth
      refine contains_copies _ (biclique_covers hw) th (fun G' hG' h => ?_) t hG.1 ?_
      · exact hN1 n hn.1 G' hG' ((Nat.le_ceil _).trans (Nat.cast_le.2 h))
      rw [hG.2, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      have h4 : (t : ℝ) * (w + w) * n ≤ ρ * n ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right ht1 (show (0 : ℝ) ≤ (w + w) * n by positivity)
        have e : ρ * n / (4 * w) * ((w + w) * n) = ρ * n ^ 2 / 2 := by field_simp; ring
        rw [e] at this
        linarith
      have h5 : th + t * (w + w) * n ≤ ⌈ρ * n ^ 2 / 2 + t * (w + w) * n⌉₊ := by
        have : ρ * n ^ 2 / 2 + (t : ℝ) * (w + w) * n =
            ρ * n ^ 2 / 2 + ((t * (w + w) * n : ℕ) : ℝ) := by push_cast; ring
        rw [this, Nat.ceil_add_natCast (by positivity)]
      refine h5.trans (Nat.ceil_le.2 ?_)
      linarith
    · have hle : (copies (biclique w) t).card ≤ E := by omega
      have hstep : ρ * n * w / 8 ≤ ((copies (biclique w) t).card : ℝ) := by
        rw [hcard]
        push_cast
        have := mul_le_mul_of_nonneg_right ht2 (show (0 : ℝ) ≤ w * w by positivity)
        have e : ρ * n / (8 * w) * (w * w) = ρ * n * w / 8 := by field_simp
        rwa [e] at this
      set h := (copies (biclique w) t).card with hh
      have hE' : ((E - h : ℕ) : ℝ) = E - h := by rw [Nat.cast_sub hle]
      have htop : potential ρ w n E =
          64 * n / 1000 + 3 + 128 * (Real.sqrt ρ * n) + 8 * (E - ρ * n ^ 2) / (ρ * n * w) := by
        rw [potential, ite_eq_right (not_le.2 hE), ite_eq_right h3, ite_eq_right (not_lt.2 h2)]
      rw [htop, potential, ite_eq_right (not_le.2 hlt)]
      have hb : 0 ≤ 8 * ((E : ℝ) - ρ * n ^ 2) / (ρ * n * w) :=
        div_nonneg (by linarith) (by positivity)
      have h5 : 0 ≤ 128 * (Real.sqrt ρ * n) := by positivity
      split_ifs with h3' h2'
      · have h6 : (0 : ℝ) ≤ 64 * n ^ 2 / ((E - h : ℕ) : ℝ) := by positivity
        linarith
      · have h6 : Real.sqrt ((E - h : ℕ) : ℝ) ≤ Real.sqrt ρ * n := by
          rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hρ.le]
          exact h2'.le
        linarith
      · have h6 : 8 * (((E - h : ℕ) : ℝ) - ρ * n ^ 2) / (ρ * n * w) + 1 ≤
            8 * (E - ρ * n ^ 2) / (ρ * n * w) := by
          have hpos : 0 < ρ * n * w := by positivity
          rw [div_add_one hpos.ne', div_le_div_iff_of_pos_right hpos, hE']
          linarith
        linarith
  · -- disjoint stars
    have hsparse : ¬ E ^ 3 < n ^ 4 → (E : ℝ) < ρ * n ^ 2 := fun h =>
      not_le.1 fun h' => hdense ⟨h, h'⟩
    set x := Real.sqrt (Real.sqrt E) with hx
    have hx0 : 0 ≤ x := Real.sqrt_nonneg _
    have hx2 : x ^ 2 = Real.sqrt E := Real.sq_sqrt (Real.sqrt_nonneg _)
    have hx4 : x ^ 4 = E := by
      rw [show x ^ 4 = (x ^ 2) ^ 2 by ring, hx2, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hx8 : 8 ≤ x := by
      by_contra h
      have h1 := pow_le_pow_left₀ hx0 (not_le.1 h).le 4
      have h2 : (4096 : ℝ) ≤ n := by exact_mod_cast hn.2.2
      norm_num [hx4] at h1
      linarith
    set y := (E : ℝ) / n with hy
    have hy8 : 8 ≤ y := by
      rw [hy, le_div_iff₀ hn0]
      linarith
    set m := min y x with hm
    have hm8 : 8 ≤ m := le_min hy8 hx8
    set t := ⌊m / 4⌋₊ with ht
    have ht1 : (t : ℝ) ≤ m / 4 := Nat.floor_le (by linarith)
    have ht2 : m / 8 ≤ t := by
      have := Nat.lt_floor_add_one (m / 4)
      rw [← ht] at this
      linarith
    have ht0 : 1 ≤ t := Nat.le_floor (by push_cast; linarith)
    have htr : (1 : ℝ) ≤ t := by exact_mod_cast ht0
    have hcard : (stars t t).card = t * t := card_stars t t
    clear_value t m y x
    refine ⟨_, inferInstance, inferInstance, stars t t, fun G hG => ?_,
      hcard ▸ Nat.mul_pos ht0 ht0, fun hlt => ?_⟩
    · have htn : (t : ℝ) * n ≤ E / 4 := by
        have h1 : (t : ℝ) ≤ y / 4 := ht1.trans (by
          have := min_le_left y x
          linarith)
        have h2 := mul_le_mul_of_nonneg_right h1 hn0.le
        have e : y / 4 * n = E / 4 := by rw [hy]; field_simp
        linarith
      have htx : (t : ℝ) ≤ x / 4 := ht1.trans (by
        have := min_le_right y x
        linarith)
      have h4t : (t : ℝ) ^ 4 ≤ E / 256 := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg t) htx 4
        rw [div_pow, hx4] at this
        norm_num at this ⊢
        linarith
      have hlast : (t : ℝ) ^ 2 * (t + 1) ^ 2 ≤ 4 * t ^ 4 := by
        have : (t + 1 : ℝ) ^ 2 ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        have := mul_le_mul_of_nonneg_left this (sq_nonneg (t : ℝ))
        nlinarith
      obtain ⟨F⟩ := exists_starForest_of_card (V := Fin n) hG.1 t t (by
        rw [Fintype.card_fin, hG.2, ← Nat.cast_lt (α := ℝ)]
        push_cast [Nat.cast_sub ht0]
        have h1 : (n : ℝ) * (t - 1) ≤ t * n := by nlinarith
        linarith)
      exact contains_stars F
    · have hle : t * t ≤ E := by omega
      rw [hcard] at hlt ⊢
      have hE' : ((E - t * t : ℕ) : ℝ) = E - (t : ℝ) ^ 2 := by
        rw [Nat.cast_sub hle]; push_cast; ring
      have hE'0 : (0 : ℝ) < ((E - t * t : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < E - t * t by omega)
      have ht20 : (0 : ℝ) ≤ (t : ℝ) ^ 2 := sq_nonneg _
      rw [potential, ite_eq_right (not_le.2 hlt), potential, ite_eq_right (not_le.2 hE)]
      by_cases h3 : E ^ 3 < n ^ 4
      · have h3' : (E - t * t) ^ 3 < n ^ 4 :=
          (Nat.pow_le_pow_left (Nat.sub_le _ _) 3).trans_lt h3
        rw [ite_eq_left h3, ite_eq_left h3']
        have hyx : y ≤ x := by
          by_contra h
          have h1 : x * n < E := by
            have := mul_lt_mul_of_pos_right (not_le.1 h) hn0
            rwa [hy, div_mul_cancel₀ _ hn0.ne'] at this
          have h2 : (n : ℝ) < x ^ 3 := by
            have : x * n < x * x ^ 3 := by rw [← pow_succ', hx4]; exact h1
            exact lt_of_mul_lt_mul_left this hx0
          have h4 := pow_lt_pow_left₀ h2 hn0.le (show 4 ≠ 0 by omega)
          have e : (x ^ 3) ^ 4 = (E : ℝ) ^ 3 := by rw [← hx4]; ring
          rw [e] at h4
          have : n ^ 4 < E ^ 3 := by exact_mod_cast h4
          omega
        have hty : (E : ℝ) / (8 * n) ≤ t := by
          have : m = y := hm.trans (min_eq_left hyx)
          rw [this] at ht2
          have e : (E : ℝ) / (8 * n) = y / 8 := by rw [hy]; ring
          linarith
        have hsq : (E : ℝ) ^ 2 / (64 * n ^ 2) ≤ (t : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) hty 2
          rw [div_pow, mul_pow] at this
          norm_num at this ⊢
          exact this
        have key : 64 * (n : ℝ) ^ 2 / E + 1 ≤ 64 * n ^ 2 / ((E - t * t : ℕ) : ℝ) := by
          rw [le_div_iff₀ hE'0, hE', div_add_one hE0.ne', div_mul_eq_mul_div, div_le_iff₀ hE0]
          rw [div_le_iff₀ (by positivity)] at hsq
          have h5 : 0 ≤ (t : ℝ) ^ 2 * E := mul_nonneg ht20 hE0.le
          nlinarith
        linarith
      · rw [ite_eq_right h3, ite_eq_left (hsparse h3)]
        have hxy : x ≤ y := by
          rw [hy, le_div_iff₀ hn0]
          have h1 : n ^ 4 ≤ E ^ 3 := not_lt.1 h3
          have h2 : (n : ℝ) ≤ x ^ 3 := by
            refine le_of_pow_le_pow_left₀ (show 4 ≠ 0 by omega) (by positivity) ?_
            have e : (x ^ 3) ^ 4 = (E : ℝ) ^ 3 := by rw [← hx4]; ring
            rw [e]
            exact_mod_cast h1
          have := mul_le_mul_of_nonneg_left h2 hx0
          rwa [← pow_succ', hx4] at this
        have htx : x / 8 ≤ t := by
          have : m = x := hm.trans (min_eq_right hxy)
          rwa [this] at ht2
        have hsq : Real.sqrt E / 64 ≤ (t : ℝ) ^ 2 := by
          have := pow_le_pow_left₀ (by positivity) htx 2
          rw [div_pow, hx2] at this
          norm_num at this ⊢
          exact this
        split_ifs with h3' h2'
        · have h6 : (0 : ℝ) ≤ 64 * n ^ 2 / ((E - t * t : ℕ) : ℝ) := by positivity
          have h7 := Real.sqrt_nonneg (E : ℝ)
          linarith
        · have hs : Real.sqrt ((E - t * t : ℕ) : ℝ) + 1 / 128 ≤ Real.sqrt E := by
            have h1 := Real.sq_sqrt hE'0.le
            have h2 := Real.sq_sqrt hE0.le
            have h4 := Real.sqrt_nonneg ((E - t * t : ℕ) : ℝ)
            have h5 := Real.sqrt_nonneg (E : ℝ)
            have h6 : Real.sqrt ((E - t * t : ℕ) : ℝ) ≤ Real.sqrt E :=
              Real.sqrt_le_sqrt (by rw [hE']; linarith)
            have h7 : 0 < Real.sqrt E := Real.sqrt_pos.2 hE0
            rw [hE'] at h1 h4 h6 ⊢
            generalize Real.sqrt (E - (t : ℝ) ^ 2) = a at h1 h4 h6 ⊢
            generalize Real.sqrt E = b at h2 h5 h6 h7 hsq ⊢
            have h8 : (b - a) * (b + a) = (t : ℝ) ^ 2 := by
              linear_combination h2 - h1
            have h9 : (b - a) * (b + a) ≤ (b - a) * (2 * b) :=
              mul_le_mul_of_nonneg_left (by linarith only [h6]) (by linarith only [h6])
            have h10 : 1 / 128 * (2 * b) ≤ (b - a) * (2 * b) := by
              linarith only [h8, h9, hsq]
            have := le_of_mul_le_mul_right h10 (by linarith only [h7])
            linarith only [this]
          linarith
        · have h1 : ((E - t * t : ℕ) : ℝ) ≤ E := by rw [hE']; linarith
          exact absurd (h1.trans_lt (hsparse h3)) h2'

/-- The reduction: all further parts are counted by the potential. -/
lemma can_reduce {ρ : ℝ} (hρ : 0 < ρ) {w : ℕ} (hw : 0 < w) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ E : ℕ, 1000 * n ≤ E → ∀ r, Can (allE n (1000 * n)) r →
      ∃ k : ℕ, (k : ℝ) ≤ potential ρ w n E ∧ Can (allE n E) (r + k) := by
  obtain ⟨N, hN⟩ := exists_step hρ hw
  refine ⟨N, fun n hn E => ?_⟩
  induction E using Nat.strong_induction_on with
  | _ E ih =>
    intro hE r hr
    rcases eq_or_lt_of_le hE with rfl | hlt
    · exact ⟨0, by simp [potential], by simpa using hr⟩
    obtain ⟨k, hk, hstep, hpot⟩ := hN n hn E hlt
    obtain ⟨j, hj, hcan⟩ := ih (max (E - k) (1000 * n)) (by omega) (le_max_right _ _) r hr
    refine ⟨j + 1, ?_, ?_⟩
    · push_cast
      linarith
    · rw [← add_assoc]
      exact hstep _ hcan

/-! ### Blocks of eight-edge stars -/

/-- One part: 500 disjoint stars with eight edges, using up to 500 prescribed centers. -/
lemma exists_part_eight {D : ℕ} {G : Finset (Sym2 V)} (hG : Loopless G) (hD : ∀ v, deg G v ≤ D)
    (W : Finset V) (hW : W.card ≤ 500) (hWd : ∀ w ∈ W, 10000 ≤ deg G w)
    (hbig : 499 * D + 45000000 + Fintype.card V * 7 / 2 < G.card) :
    ∃ F : StarForest G (fun _ : Fin 500 => 8), ∀ w ∈ W, ∃ i, F.c i = w := by
  have hV : Nonempty V := by
    obtain ⟨e, -⟩ := card_pos.1 (show 0 < G.card by omega)
    induction e with
    | _ a b => exact ⟨a⟩
  set H := univ.filter fun v => 10000 ≤ deg G v with hH
  have hWH : W ⊆ H := fun w hw => mem_filter.2 ⟨mem_univ _, hWd w hw⟩
  obtain ⟨C, hWC, hCH, hCc⟩ : ∃ C, W ⊆ C ∧ C ⊆ H ∧ C.card = min 500 H.card :=
    exists_subsuperset_card_eq hWH (le_min hW (card_le_card hWH)) (min_le_right _ _)
  have hCq : C.card ≤ 500 := hCc ▸ min_le_left _ _
  obtain ⟨J, -, hJc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin 500))) (n := C.card)
    (by rw [card_univ, Fintype.card_fin]; exact hCq)
  obtain ⟨c, hcJ, hcC, hcsur⟩ : ∃ c : Fin 500 → V, Set.InjOn c J ∧ (∀ i ∈ J, c i ∈ C) ∧
      ∀ v ∈ C, ∃ i ∈ J, c i = v := by
    obtain ⟨v₀⟩ := hV
    let e := Finset.equivOfCardEq hJc
    refine ⟨fun i => if h : i ∈ J then (e ⟨i, h⟩ : V) else v₀, fun a ha b hb hab => ?_,
      fun i hi => ?_, fun v hv => ⟨_, (e.symm ⟨v, hv⟩).2, ?_⟩⟩
    · rw [mem_coe] at ha hb
      simp only [dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
    · simp only [dite_eq_left hi]
      exact (e ⟨i, hi⟩).2
    · dsimp only
      rw [dite_eq_left (e.symm ⟨v, hv⟩).2, Subtype.coe_eta, e.apply_symm_apply]
  have hdeg : ∀ i ∈ J, 4500 ≤ deg G (c i) := by
    intro i hi
    have := (mem_filter.1 (hCH (hcC i hi))).2
    omega
  obtain ⟨Δ, hout, hE⟩ : ∃ Δ, (∀ v, (∀ i ∈ J, c i ≠ v) → deg G v ≤ Δ) ∧
      ∀ i ∉ J, ∑ j ∈ J, deg G (c j) + 4500 * Δ + Fintype.card V * (8 - 1) / 2 < G.card := by
    rcases eq_or_lt_of_le hCq with hfull | hlt
    · have : J = univ := eq_univ_of_card _ (by rw [hJc, hfull, Fintype.card_fin])
      exact ⟨Fintype.card V, fun v _ => (deg_le_pred hG v).trans (Nat.sub_le _ _),
        fun i hi => absurd (this ▸ mem_univ i) hi⟩
    refine ⟨10000, fun v hv => ?_, fun i _ => ?_⟩
    · have hCH' : C = H := eq_of_subset_of_card_le hCH (by omega)
      by_contra h
      obtain ⟨i, hi, hiv⟩ := hcsur v (hCH' ▸ mem_filter.2 ⟨mem_univ _, by omega⟩)
      exact hv i hi hiv
    have hsum : ∑ j ∈ J, deg G (c j) ≤ C.card * D := by
      rw [← hJc, ← smul_eq_mul]
      exact sum_le_card_nsmul _ _ _ fun j _ => hD _
    have : C.card * D ≤ 499 * D := Nat.mul_le_mul_right _ (by omega)
    omega
  obtain ⟨F, hF⟩ := exists_starForest (s := fun _ : Fin 500 => 8) hG hcJ 4500 Δ
    (by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]) hdeg hout hE hV
  refine ⟨F, fun w hw => ?_⟩
  obtain ⟨i, hi, hiw⟩ := hcsur w (hWC hw)
  exact ⟨i, (hF i hi).trans hiw⟩

/-- A block of 1000 parts keeps `E = 1000 D` and lowers `D` by 4000. -/
lemma can_block_eight {D r : ℕ} (hn : 10 ^ 9 ≤ Fintype.card V)
    (hD : Fintype.card V ≤ 3 * D) (h : Can (cls V (1000 * (D - 4000)) (D - 4000)) r) :
    Can (cls V (1000 * D) D) (r + 1000) := by
  have main : ∀ G ∈ cls V (1000 * D) D, ∃ P : ℕ → Finset (Sym2 V),
      (∀ k < 1000, ∃ G' : Finset (Sym2 V), ∃ F : StarForest G' (fun _ : Fin 500 => 8),
        P k = F.edges ∧ P k ⊆ G) ∧ (∀ k < 1000, ∀ l < 1000, k ≠ l → Disjoint (P k) (P l)) ∧
      G \ (range 1000).biUnion P ∈ cls V (1000 * (D - 4000)) (D - 4000) := by
    rintro G ⟨hG, hGE, hGD⟩
    set W := univ.filter fun v => D - 4000 < deg G v with hW
    have hWq : W.card ≤ 1000 := by
      by_contra hc
      obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq (show 1001 ≤ W.card by omega)
      have h5 := sum_deg_le G S
      have h6 : S.card * (D - 4000 + 1) ≤ ∑ v ∈ S, deg G v := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum _ _ _ fun v hv => (mem_filter.1 (hS hv)).2
      rw [hSc] at h5 h6
      omega
    obtain ⟨W0, hW0, hW0c⟩ := exists_subset_card_eq (min_le_right 500 W.card)
    set W1 := W \ W0 with hW1
    have hW0q : W0.card ≤ 500 := hW0c ▸ min_le_left _ _
    have hW1q : W1.card ≤ 500 := by
      rw [hW1, card_sdiff_of_subset hW0, hW0c]
      omega
    have hWsub : ∀ k : ℕ, (if k % 2 = 0 then W0 else W1) ⊆ W := by
      intro k
      split
      exacts [hW0, sdiff_subset]
    have rounds : ∀ k ≤ 1000, ∃ P : ℕ → Finset (Sym2 V),
        (∀ i < k, ∃ G' : Finset (Sym2 V), ∃ F : StarForest G' (fun _ : Fin 500 => 8),
          P i = F.edges ∧ P i ⊆ G) ∧ (∀ i < k, ∀ l < k, i ≠ l → Disjoint (P i) (P l)) ∧
        (∀ w ∈ W0, 8 * ((k + 1) / 2) ≤ deg ((range k).biUnion P) w) ∧
        ∀ w ∈ W1, 8 * (k / 2) ≤ deg ((range k).biUnion P) w := by
      intro k
      induction k with
      | zero =>
        intro _
        exact ⟨fun _ => ∅, by simp, by simp, by simp, by simp⟩
      | succ k ih =>
        intro hk
        obtain ⟨P, hP, hPd, hP0, hP1⟩ := ih (by omega)
        set U := (range k).biUnion P with hU
        have hUG : U ⊆ G := biUnion_subset.2 fun i hi => by
          obtain ⟨_, _, _, h⟩ := hP i (mem_range.1 hi)
          exact h
        have hUc : U.card = k * 4000 := by
          rw [hU, card_biUnion fun i hi l hl hil => hPd i (mem_range.1 hi) l (mem_range.1 hl) hil,
            sum_congr rfl fun i hi => show (P i).card = 4000 by
              obtain ⟨_, F, h, -⟩ := hP i (mem_range.1 hi)
              rw [h, F.card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul],
            sum_const, card_range, smul_eq_mul]
        set G' := G \ U with hG'
        have hG'c : G'.card + k * 4000 = 1000 * D := by
          rw [← hUc, ← hGE]
          exact card_sdiff_add_card_eq_card hUG
        have hWd : ∀ w ∈ W, 10000 ≤ deg G' w := by
          intro w hw
          have h5 := deg_sdiff_add hUG w
          rw [← hG'] at h5
          have h6 : D - 4000 < deg G w := (mem_filter.1 hw).2
          have h7 : deg U w ≤ k * 4000 := (deg_le_card _ _).trans hUc.le
          omega
        obtain ⟨F, hF⟩ := exists_part_eight (D := D) (G := G') (hG.mono sdiff_subset)
          (fun v => (deg_mono sdiff_subset v).trans (hGD v)) (if k % 2 = 0 then W0 else W1)
          (by split; exacts [hW0q, hW1q]) (fun w hw => hWd w (hWsub k hw)) (by omega)
        have hFU : Disjoint F.edges U := disjoint_of_subset_left F.edges_subset sdiff_disjoint
        have hsub : F.edges ⊆ G := F.edges_subset.trans sdiff_subset
        set P' := Function.update P k F.edges with hP'
        have hP'k : P' k = F.edges := Function.update_self _ _ _
        have hP'i : ∀ i < k, P' i = P i := fun i hi => Function.update_of_ne hi.ne _ _
        have hPU : ∀ i < k, P i ⊆ U := fun i hi => subset_biUnion_of_mem P (mem_range.2 hi)
        have hU' : (range (k + 1)).biUnion P' = F.edges ∪ U := by
          rw [range_add_one, biUnion_insert, hP'k]
          congr 1
          exact biUnion_congr rfl fun i hi => hP'i i (mem_range.1 hi)
        have hgain : ∀ w ∈ (if k % 2 = 0 then W0 else W1), 8 ≤ deg F.edges w := by
          intro w hw
          obtain ⟨i, hi⟩ := hF w hw
          exact hi ▸ F.le_deg_edges i
        refine ⟨P', fun i hi => ?_, fun i hi l hl hil => ?_, fun w hw => ?_, fun w hw => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
          · rw [hP'i i hi]; exact hP i hi
          · exact ⟨G', F, hP'k, hP'k ▸ hsub⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | hi' <;>
            rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl' | hl'
          · rw [hP'i i hi', hP'i l hl']; exact hPd i hi' l hl' hil
          · rw [hP'i i hi', hl', hP'k]
            exact (disjoint_of_subset_right (hPU i hi') hFU).symm
          · rw [hP'i l hl', hi', hP'k]
            exact disjoint_of_subset_right (hPU l hl') hFU
          · exact absurd (hi'.trans hl'.symm) hil
        · rw [hU', deg_union hFU]
          have h1 := hP0 w hw
          rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
          · have := hgain w (by rw [ite_eq_left hk2]; exact hw)
            omega
          · omega
        · rw [hU', deg_union hFU]
          have h1 := hP1 w hw
          rcases Nat.mod_two_eq_zero_or_one k with hk2 | hk2
          · omega
          · have := hgain w (by rw [ite_eq_right (by omega)]; exact hw)
            omega
    obtain ⟨P, hP, hPd, hP0, hP1⟩ := rounds 1000 le_rfl
    refine ⟨P, hP, hPd, ?_⟩
    have hUG : (range 1000).biUnion P ⊆ G := biUnion_subset.2 fun i hi => by
      obtain ⟨_, _, _, h⟩ := hP i (mem_range.1 hi)
      exact h
    have hUc : ((range 1000).biUnion P).card = 1000 * 4000 := by
      rw [card_biUnion fun i hi l hl hil => hPd i (mem_range.1 hi) l (mem_range.1 hl) hil,
        sum_congr rfl fun i hi => show (P i).card = 4000 by
          obtain ⟨_, F, h, -⟩ := hP i (mem_range.1 hi)
          rw [h, F.card_edges, sum_const, card_univ, Fintype.card_fin, smul_eq_mul],
        sum_const, card_range, smul_eq_mul]
    refine ⟨hG.mono sdiff_subset, ?_, fun v => ?_⟩
    · rw [card_sdiff_of_subset hUG, hUc, hGE]
      omega
    · have h5 := deg_sdiff_add hUG v
      by_cases hv : v ∈ W
      · have h6 : 4000 ≤ deg ((range 1000).biUnion P) v := by
          by_cases hv0 : v ∈ W0
          · have := hP0 v hv0
            omega
          · have := hP1 v (mem_sdiff.2 ⟨hv, hv0⟩)
            omega
        have := hGD v
        omega
      · have : ¬ D - 4000 < deg G v := fun h => hv (mem_filter.2 ⟨mem_univ _, h⟩)
        omega
  rcases (cls V (1000 * D) D).eq_empty_or_nonempty with hemp | ⟨G₀, hG₀⟩
  · rw [hemp]
    exact ⟨fun _ => ∅, fun G hG => absurd hG (Set.notMem_empty _)⟩
  obtain ⟨P₀, hP₀, -, -⟩ := main G₀ hG₀
  refine h.step (fun k => P₀ k) fun G hG => ?_
  obtain ⟨P, hP, hPd, hrest⟩ := main G hG
  refine ⟨fun k => P k, fun i j hij => hPd _ i.2 _ j.2 fun h => hij (Fin.ext h), fun i => ?_,
    fun i => ?_, ?_⟩
  · obtain ⟨_, _, _, h⟩ := hP i i.2
    exact h
  · obtain ⟨_, F₀, h0, -⟩ := hP₀ i i.2
    obtain ⟨_, F, h1, -⟩ := hP i i.2
    simp only [h0, h1]
    exact F₀.iso F
  · have : univ.biUnion (fun k : Fin 1000 => P k) = (range 1000).biUnion P := by
      ext e
      simp only [mem_biUnion, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, h⟩ => ⟨⟨i, hi⟩, h⟩⟩
    rw [this]
    exact hrest

/-- From `E = 1000 D` with `D ≤ n` to the end: blocks while `D ≥ n/3`, then matchings. -/
lemma can_thousand {n : ℕ} (hn : 10 ^ 9 ≤ n) (D : ℕ) (hD : D ≤ n) :
    ∃ k : ℕ, Can (cls (Fin n) (1000 * D) D) k ∧
      (k : ℝ) ≤ n / 4 + D / 4 + 4001 * (n.sqrt + 1) + 1000 := by
  induction D using Nat.strong_induction_on with
  | _ D ih =>
    by_cases h : 3 * D < n
    · refine ⟨_, can_tail (by omega), ?_⟩
      have h1 : 3 * (D : ℝ) ≤ n := by exact_mod_cast h.le
      push_cast
      linarith
    · obtain ⟨k, hk, hkb⟩ := ih (D - 4000) (by omega) (by omega)
      refine ⟨k + 1000, can_block_eight (by simpa using hn) (by simpa using not_lt.1 h) hk, ?_⟩
      rw [Nat.cast_sub (by omega)] at hkb
      push_cast at hkb ⊢
      linarith

/-- Section 9: reducing the common edge count to `1000 n` costs less than `n / 10` parts, here at most `0.09 n`. -/
lemma can_to_thousand : ∃ N : ℕ, ∀ n ≥ N, ∀ E : ℕ, 1000 * n ≤ E → ∀ r,
    Can (allE n (1000 * n)) r → ∃ k : ℕ, (k : ℝ) ≤ 9 / 100 * n ∧ Can (allE n E) (r + k) := by
  obtain ⟨ρ, w, hρ, hw, hsmall, hρ1⟩ : ∃ ρ : ℝ, ∃ w : ℕ, 0 < ρ ∧ 0 < w ∧
      8 / (ρ * w) ≤ 1 / 100 ∧ Real.sqrt ρ = 1 / 10000 := by
    refine ⟨(1 / 10000) ^ 2, 10 ^ 11, by positivity, by positivity, ?_,
      Real.sqrt_sq (by positivity)⟩
    rw [Nat.cast_pow]
    norm_num
  obtain ⟨N1, hN1⟩ := can_reduce hρ hw
  refine ⟨max N1 1000, fun n hn E hE r hr => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2⟩ := hn
  have hbig : (1000 : ℝ) ≤ n := by exact_mod_cast hn2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  by_cases hEn : n ^ 2 < E
  · refine ⟨0, by push_cast; positivity, ⟨fun _ => ∅, fun G hG => ?_⟩⟩
    have h1 := sum_deg hG.1
    have h2 : ∑ v, deg G v ≤ n * n := by
      refine (sum_le_card_nsmul _ _ n fun v _ => ?_).trans (by simp)
      exact (deg_le_pred hG.1 v).trans (by simp)
    have h3 := hG.2
    rw [sq] at hEn
    omega
  obtain ⟨j, hj, hcan⟩ := hN1 n hn1 E hE r hr
  refine ⟨j, hj.trans ?_, hcan⟩
  have hEr : (E : ℝ) ≤ n ^ 2 := by exact_mod_cast not_lt.1 hEn
  have hpot : potential ρ w n E ≤ 64 * n / 1000 + 3 + 128 * (Real.sqrt ρ * n) + n / 100 := by
    have h5 : 0 ≤ 128 * (Real.sqrt ρ * n) := by positivity
    unfold potential
    split_ifs with h1 h2 h3
    · positivity
    · have : (0 : ℝ) ≤ 64 * n ^ 2 / E := by positivity
      linarith
    · have : Real.sqrt E ≤ Real.sqrt ρ * n := by
        rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hρ.le]
        exact h3.le
      linarith
    · have hw0 : (0 : ℝ) < w := by exact_mod_cast hw
      have h6 : 8 * ((E : ℝ) - ρ * n ^ 2) / (ρ * n * w) ≤ n / 100 := by
        have hnp : (0 : ℝ) < n := by linarith
        have hpos : 0 < ρ * n * w := by positivity
        rw [div_le_iff₀ hpos]
        rw [div_le_iff₀ (by positivity)] at hsmall
        have h7 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (n : ℝ))
        have h8 : 0 ≤ ρ * n ^ 2 := by positivity
        have e : (n : ℝ) / 100 * (ρ * n * w) = 1 / 100 * (ρ * w) * n ^ 2 := by ring
        linarith
      linarith
  rw [hρ1] at hpot
  linarith

/-- Section 9: every edge count from `1000 n` on needs at most `0.6 n` parts. -/
lemma can_large : ∃ N : ℕ, ∀ n ≥ N, ∀ E : ℕ, 1000 * n ≤ E →
    ∃ k : ℕ, Can (allE n E) k ∧ (k : ℝ) ≤ 6 / 10 * n := by
  obtain ⟨N1, hN1⟩ := can_to_thousand
  obtain ⟨N2, hN2⟩ := exists_sqrt_small (show (0 : ℝ) < 1 / 200 by norm_num)
  obtain ⟨N3, hN3⟩ := exists_scale (200 * 1000)
  refine ⟨max N1 (max N2 (max N3 (10 ^ 9))), fun n hn E hE => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
  have hsq := hN2 n hn2
  have hbig := hN3 n hn3
  obtain ⟨k0, hk0, hk0b⟩ := can_thousand hn4 n le_rfl
  have hbase : Can (allE n (1000 * n)) k0 :=
    hk0.subfamily fun G hG => ⟨hG.1, hG.2, fun v => (deg_le_pred hG.1 v).trans (by simp)⟩
  obtain ⟨j, hj, hcan⟩ := hN1 n hn1 E hE k0 hbase
  refine ⟨_, hcan, ?_⟩
  push_cast
  linarith

end CommonDecompositions
