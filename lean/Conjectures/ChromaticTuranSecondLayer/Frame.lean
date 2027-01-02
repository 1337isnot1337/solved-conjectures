import Conjectures.ChromaticTuranSecondLayer.Classes

/-!
# Parts and exceptional vertices relative to a distinguished clique

For a `K_{r+1}`-free graph with a distinguished `r`-clique, every vertex misses a member of the
clique. The vertices missing exactly one member form `r` independent parts; the others are the
exceptional vertices. The quadratic form is expanded relative to this decomposition.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- A distinguished `r`-clique together with, for every vertex, a clique member it misses. -/
structure Frame {V : Type*} (r : ℕ) (G : SimpleGraph V) where
  c : Fin r → V
  frame : IsFrame G c
  root : V → Fin r
  root_spec : ∀ v, ¬ G.Adj v (c (root v))

lemma IsFrame.injective {V : Type*} {r : ℕ} {G : SimpleGraph V} {c : Fin r → V}
    (h : IsFrame G c) : Function.Injective c := fun i j hij => by
  by_contra hne; exact (h i j hne).ne hij

lemma IsFrame.isNClique {V : Type*} {r : ℕ} {G : SimpleGraph V} {c : Fin r → V}
    (h : IsFrame G c) (S : Finset (Fin r)) : G.IsNClique #S (S.image c) := by
  refine ⟨fun a ha b hb hab => ?_, card_image_of_injective _ h.injective⟩
  simp only [coe_image, Set.mem_image, mem_coe] at ha hb
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  exact h i j fun h => hab (by rw [h])

lemma exists_frame {V : Type*} {r : ℕ} {G : SimpleGraph V} (hc : G.CliqueFree (r + 1))
    {c : Fin r → V} (h : IsFrame G c) : ∃ F : Frame r G, F.c = c := by
  have : ∀ v, ∃ i, ¬ G.Adj v (c i) := by
    intro v
    by_contra hcon
    push Not at hcon
    have h1 := (h.isNClique univ).insert (a := v) fun b hb => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hb
      exact hcon i
    rw [card_univ, Fintype.card_fin] at h1
    exact hc _ h1
  choose g hg using this
  exact ⟨⟨c, h, g, hg⟩, rfl⟩

/-- The number of members of the distinguished clique adjacent to `v`. -/
noncomputable def kdeg {V : Type*} {r : ℕ} (G : SimpleGraph V) (c : Fin r → V) (v : V) : ℕ :=
  #(univ.filter fun i => G.Adj v (c i))

/-- The linear cost `L`. -/
noncomputable def costL {r : ℕ} (G : SimpleGraph V) (c : Fin r → V) : ℕ :=
  ∑ v, (r - 1 - kdeg G c v)

/-- The quadratic cost `W`. -/
noncomputable def costW {r : ℕ} (G : SimpleGraph V) (c : Fin r → V) : ℕ :=
  ∑ v, ((r - 1) ^ 2 - kdeg G c v ^ 2)

namespace Frame

variable {r : ℕ} {G : SimpleGraph V} (F : Frame r G)

/-- The exceptional vertices, which miss at least two members of the clique. -/
noncomputable def exc : Finset V :=
  univ.filter fun v => ∃ j, j ≠ F.root v ∧ ¬ G.Adj v (F.c j)

lemma adj_c {v : V} (hv : v ∉ F.exc) (j : Fin r) : G.Adj v (F.c j) ↔ j ≠ F.root v := by
  simp only [exc, mem_filter, mem_univ, true_and, not_exists, not_and, not_not] at hv
  exact ⟨fun h h' => F.root_spec v (h' ▸ h), hv j⟩

lemma root_c (i : Fin r) : F.root (F.c i) = i := by
  by_contra h
  exact F.root_spec (F.c i) (F.frame i _ (Ne.symm h))

lemma c_notMem (i : Fin r) : F.c i ∉ F.exc := by
  simp only [exc, mem_filter, mem_univ, true_and, not_exists, not_and, not_not, F.root_c]
  exact fun j hj => F.frame i j hj.symm

lemma twin_root {v : V} {i : Fin r} (h : Twin G v (F.c i)) : F.root v = i ∧ v ∉ F.exc := by
  have h1 : ∀ j, G.Adj v (F.c j) ↔ j ≠ i := fun j => by
    rw [h, F.adj_c (F.c_notMem i), F.root_c]
  have h2 : F.root v = i := by
    by_contra hne; exact F.root_spec v ((h1 _).2 hne)
  refine ⟨h2, ?_⟩
  simp only [exc, mem_filter, mem_univ, true_and, not_exists, not_and, not_not, h2]
  exact fun j hj => (h1 j).2 hj

lemma indep (hc : G.CliqueFree (r + 1)) {u v : V} (hu : u ∉ F.exc) (hv : v ∉ F.exc)
    (huv : F.root u = F.root v) : ¬ G.Adj u v := by
  intro h
  have h1 := F.frame.isNClique (univ.erase (F.root u))
  have h2 := h1.insert (a := v) fun b hb => by
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
    exact (F.adj_c hv i).2 (huv ▸ ne_of_mem_erase hi)
  have h3 := h2.insert (a := u) fun b hb => by
    rcases mem_insert.1 hb with rfl | hb
    · exact h
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hb
      exact (F.adj_c hu i).2 (ne_of_mem_erase hi)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h3
  have := (F.root u).pos
  rw [show r - 1 + 1 + 1 = r + 1 by omega] at h3
  exact hc _ h3

lemma kdeg_regular {v : V} (hv : v ∉ F.exc) : kdeg G F.c v = r - 1 := by
  have : (univ.filter fun i => G.Adj v (F.c i)) = univ.erase (F.root v) := by
    ext i; simp [F.adj_c hv]
  rw [kdeg, this, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]

lemma kdeg_exc {v : V} (hv : v ∈ F.exc) : kdeg G F.c v + 2 ≤ r := by
  obtain ⟨j, hj, hv⟩ := (mem_filter.1 hv).2
  have h1 : (univ.filter fun i => G.Adj v (F.c i)) ⊆ (univ.erase (F.root v)).erase j := by
    intro i hi
    have hi := (mem_filter.1 hi).2
    refine mem_erase.2 ⟨fun h => hv (h ▸ hi), mem_erase.2 ⟨fun h => F.root_spec v (h ▸ hi),
      mem_univ _⟩⟩
  have h2 := card_le_card h1
  rw [card_erase_of_mem (mem_erase.2 ⟨hj, mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ,
    Fintype.card_fin] at h2
  have h3 : 2 ≤ r := by
    have : ({F.root v, j} : Finset (Fin r)).card ≤ r := by
      simpa using card_le_univ ({F.root v, j} : Finset (Fin r))
    rwa [card_pair hj.symm] at this
  unfold kdeg; omega

lemma costL_eq : costL G F.c = ∑ v ∈ F.exc, (r - 1 - kdeg G F.c v) := by
  refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
  rw [F.kdeg_regular hv]; simp

lemma costW_eq : costW G F.c = ∑ v ∈ F.exc, ((r - 1) ^ 2 - kdeg G F.c v ^ 2) := by
  refine (sum_subset (subset_univ _) fun v _ hv => ?_).symm
  rw [F.kdeg_regular hv]; simp

/-- The regular vertices that are not twins of a clique member. -/
noncomputable def sing : Finset V :=
  univ.filter fun v => v ∉ F.exc ∧ ¬ Twin G v (F.c (F.root v))

/-- The part of index `i`. -/
noncomputable def part (i : Fin r) : Finset V := univ.filter fun v => v ∉ F.exc ∧ F.root v = i

lemma mem_exc {v : V} : v ∈ F.exc ↔ ∃ j, j ≠ F.root v ∧ ¬ G.Adj v (F.c j) := by simp [exc]

lemma mem_sing {v : V} : v ∈ F.sing ↔ v ∉ F.exc ∧ ¬ Twin G v (F.c (F.root v)) := by simp [sing]

lemma mem_part {v : V} {i : Fin r} : v ∈ F.part i ↔ v ∉ F.exc ∧ F.root v = i := by simp [part]

/-- The weight of a part. -/
noncomputable def wt (x : V → ℝ) (i : Fin r) : ℝ := ∑ v ∈ F.part i, x v

/-- The sum of `x` over the regular neighbors of `a`. -/
noncomputable def regSum (x : V → ℝ) (a : V) : ℝ :=
  ∑ w ∈ F.excᶜ, if G.Adj a w then x w else 0

/-- The nonneighbors of `u` in the other parts. -/
noncomputable abbrev mlist (u : V) : Finset V := missList G F.root F.exc u

lemma sum_wt (x : V → ℝ) (S : Finset (Fin r)) :
    ∑ i ∈ S, F.wt x i = ∑ v ∈ F.excᶜ, if F.root v ∈ S then x v else 0 := by
  simp only [wt, part, sum_filter]
  rw [sum_comm, ← sum_filter_add_sum_filter_not univ (fun v => v ∉ F.exc)]
  have h1 : univ.filter (fun v => v ∉ F.exc) = F.excᶜ := by ext; simp
  rw [h1]
  have h2 : ∑ v ∈ univ.filter (fun v => ¬ v ∉ F.exc),
      ∑ i ∈ S, (if v ∉ F.exc ∧ F.root v = i then x v else 0) = 0 :=
    sum_eq_zero fun v hv => sum_eq_zero fun i _ => by
      rw [ite_eq_right]; exact fun h => (mem_filter.1 hv).2 h.1
  rw [h2, add_zero]
  refine sum_congr rfl fun v hv => ?_
  have hv := mem_compl.1 hv
  simp only [hv, not_false_eq_true, true_and]
  rw [sum_ite_eq]

lemma sum_wt_univ (x : V → ℝ) : ∑ i, F.wt x i = ∑ v ∈ F.excᶜ, x v := by
  rw [F.sum_wt]; simp

lemma regSum_regular (hc : G.CliqueFree (r + 1)) (x : V → ℝ) {u : V} (hu : u ∉ F.exc) :
    F.regSum x u = ∑ v ∈ F.excᶜ, x v - F.wt x (F.root u) - ∑ w ∈ F.mlist u, x w := by
  have h1 : F.wt x (F.root u) = ∑ v ∈ F.excᶜ, if F.root v = F.root u then x v else 0 := by
    have := F.sum_wt x {F.root u}
    simpa using this
  have h2 : ∑ w ∈ F.mlist u, x w
      = ∑ v ∈ F.excᶜ, if F.root v ≠ F.root u ∧ ¬ G.Adj u v then x v else 0 := by
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext w; simp [missList]
  rw [h1, h2, regSum, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun v hv => ?_
  by_cases h3 : F.root v = F.root u
  · simp [h3, F.indep hc hu (mem_compl.1 hv) h3.symm]
  · by_cases h4 : G.Adj u v <;> simp [h3, h4]

/-- The expansion of the adjacency quadratic form relative to the parts. -/
theorem quad_split (hc : G.CliqueFree (r + 1)) (x : V → ℝ) :
    quad G x = (∑ v ∈ F.excᶜ, x v) ^ 2 - ∑ i, F.wt x i ^ 2
      - ∑ v ∈ F.excᶜ, x v * ∑ w ∈ F.mlist v, x w
      + 2 * ∑ a ∈ F.exc, x a * F.regSum x a
      + ∑ a ∈ F.exc, x a * ∑ b ∈ F.exc, if G.Adj a b then x b else 0 := by
  have h1 : ∀ v, nsum G x v = F.regSum x v + ∑ b ∈ F.exc, if G.Adj v b then x b else 0 := by
    intro v; rw [nsum, regSum, sum_compl_add_sum]
  have h2 : ∑ v ∈ F.excᶜ, x v * ∑ b ∈ F.exc, (if G.Adj v b then x b else 0)
      = ∑ a ∈ F.exc, x a * F.regSum x a := by
    simp only [regSum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun v _ => ?_
    by_cases hh : G.Adj v a
    · simp [hh, hh.symm, mul_comm]
    · simp [hh, mt G.adj_symm hh]
  have h3 : ∑ v ∈ F.excᶜ, x v * F.regSum x v = (∑ v ∈ F.excᶜ, x v) ^ 2 - ∑ i, F.wt x i ^ 2
      - ∑ v ∈ F.excᶜ, x v * ∑ w ∈ F.mlist v, x w := by
    have h4 : ∑ i, F.wt x i ^ 2 = ∑ v ∈ F.excᶜ, x v * F.wt x (F.root v) := by
      have h5 : ∀ i, F.wt x i ^ 2 = F.wt (fun v => x v * F.wt x (F.root v)) i := by
        intro i
        rw [sq, wt, sum_mul, wt]
        refine sum_congr rfl fun v hv => ?_
        rw [(mem_filter.1 hv).2.2, wt]
      rw [sum_congr rfl fun i _ => h5 i, F.sum_wt_univ]
    rw [h4, sq, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun v hv => ?_
    rw [F.regSum_regular hc x (mem_compl.1 hv)]; ring
  rw [quad, ← sum_compl_add_sum F.exc, sum_congr rfl fun v _ => by rw [h1 v, mul_add]]
  have h6 : ∑ a ∈ F.exc, x a * nsum G x a = ∑ a ∈ F.exc, x a * F.regSum x a
      + ∑ a ∈ F.exc, x a * ∑ b ∈ F.exc, if G.Adj a b then x b else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v _ => by rw [h1 v, mul_add]
  rw [sum_add_distrib, h2, h3, h6]
  ring

/-- An exceptional vertex sees the twin classes of the clique members it is adjacent to, and no
other regular vertices up to those without twins. -/
lemma abs_regSum_sub (x : V → ℝ) {B : ℝ} (hx : ∀ v, 0 ≤ x v ∧ x v ≤ B) (a : V) :
    |F.regSum x a - ∑ i, (if G.Adj a (F.c i) then F.wt x i else 0)| ≤ B * #F.sing := by
  have h1 : ∑ i, (if G.Adj a (F.c i) then F.wt x i else 0)
      = ∑ v ∈ F.excᶜ, if G.Adj a (F.c (F.root v)) then x v else 0 := by
    rw [← sum_filter, F.sum_wt]; simp
  rw [h1, regSum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h2 : ∀ v ∈ F.excᶜ, |(if G.Adj a v then x v else 0)
      - (if G.Adj a (F.c (F.root v)) then x v else 0)| ≤ if v ∈ F.sing then B else 0 := by
    intro v hv
    have hv := mem_compl.1 hv
    by_cases hs : v ∈ F.sing
    · rw [ite_eq_left hs]
      have := hx v
      split_ifs <;> simp [abs_of_nonneg, this.1, this.2, this.1.trans this.2]
    · have ht : Twin G v (F.c (F.root v)) := by simpa [sing, hv] using hs
      have : G.Adj a v ↔ G.Adj a (F.c (F.root v)) := by
        rw [G.adj_comm, ht, G.adj_comm]
      simp [this, hs]
  refine (sum_le_sum h2).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have hB : 0 ≤ B := (hx a).1.trans (hx a).2
  gcongr
  exact fun v hv => (mem_filter.1 hv).2

/-- Missing cross pairs only involve vertices without twins in the clique. -/
lemma mlist_subset {u : V} (hu : u ∉ F.exc) : F.mlist u ⊆ F.sing := by
  intro w hw
  obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 hw
  refine mem_filter.2 ⟨mem_univ _, h1, fun ht => h3 ?_⟩
  rw [G.adj_comm, ht, G.adj_comm]
  exact (F.adj_c hu _).2 h2

lemma mem_mlist_comm {u w : V} (hu : u ∉ F.exc) (hw : w ∉ F.exc) :
    w ∈ F.mlist u ↔ u ∈ F.mlist w := by
  simp only [missList, mem_filter, mem_univ, true_and, hu, hw, not_false_eq_true, G.adj_comm u w,
    ne_comm (a := F.root w)]

lemma mlist_eq_empty {u : V} (hu : u ∉ F.exc) (hs : u ∉ F.sing) : F.mlist u = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => hs ?_
  have hw' := (mem_filter.1 (F.mlist_subset hu hw)).2.1
  exact F.mlist_subset hw' ((F.mem_mlist_comm hu hw').1 hw)

end Frame

end ChromaticTuranSecondLayer
