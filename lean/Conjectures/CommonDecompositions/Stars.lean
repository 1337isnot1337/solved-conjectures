import Conjectures.CommonDecompositions.Defs
import Conjectures.ErdosSaksSosInducedTrees
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Star forests and vertex covers

`StarForest G s` is a family of vertex disjoint stars in `G`, the `i`-th with `s i` edges.
`exists_starForest` is the greedy construction used in Sections 7 and 9 of the written proof,
`exists_starForest_of_card` is inequality (12), and `exists_cover` is inequality (2).
-/

namespace CommonDecompositions

open Finset

variable {V : Type*} [DecidableEq V] [Fintype V] {ι : Type*} [Fintype ι] [DecidableEq ι]

set_option linter.unusedSectionVars false

/-- Vertex disjoint stars of `G` with prescribed sizes. -/
structure StarForest (G : Finset (Sym2 V)) (s : ι → ℕ) where
  c : ι → V
  L : ι → Finset V
  card_L : ∀ i, (L i).card = s i
  c_inj : Function.Injective c
  c_not_mem : ∀ i j, c i ∉ L j
  disj : ∀ i j, i ≠ j → Disjoint (L i) (L j)
  adj : ∀ i, ∀ x ∈ L i, s(c i, x) ∈ G

namespace StarForest

variable {G : Finset (Sym2 V)} {s : ι → ℕ} (F : StarForest G s)

def part (i : ι) : Finset (Sym2 V) := (F.L i).image fun x => s(F.c i, x)

def edges : Finset (Sym2 V) := univ.biUnion F.part

lemma card_part (i : ι) : (F.part i).card = s i := by
  rw [part, card_image_star, F.card_L]

lemma mem_part_center {i : ι} {e : Sym2 V} (he : e ∈ F.part i) : F.c i ∈ e := by
  obtain ⟨x, _, rfl⟩ := mem_image.1 he
  exact Sym2.mem_mk_left _ _

lemma loopless_part (i : ι) : Loopless (F.part i) := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  rw [Sym2.mk_isDiag_iff]
  exact fun h => F.c_not_mem i i (h ▸ hx)

lemma part_subset (i : ι) : F.part i ⊆ G := by
  intro e he
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  exact F.adj i x hx

lemma edges_subset : F.edges ⊆ G := biUnion_subset.2 fun i _ => F.part_subset i

lemma vdisj {i j : ι} (h : i ≠ j) : VDisj (F.part i) (F.part j) := by
  intro e he f hf v hve hvf
  obtain ⟨x, hx, rfl⟩ := mem_image.1 he
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hf
  rcases Sym2.mem_iff.1 hve with rfl | rfl <;> rcases Sym2.mem_iff.1 hvf with h' | h'
  · exact h (F.c_inj h')
  · exact F.c_not_mem i j (h' ▸ hy)
  · exact F.c_not_mem j i (h' ▸ hx)
  · exact disjoint_left.1 (F.disj i j h) hx (h' ▸ hy)

lemma card_edges : F.edges.card = ∑ i, s i := by
  rw [edges, card_biUnion fun i _ j _ hij => (F.vdisj hij).disjoint]
  exact sum_congr rfl fun i _ => F.card_part i

/-- Star forests with the same sizes are isomorphic, whatever their host graphs. -/
lemma iso {G' : Finset (Sym2 V)} (F' : StarForest G' s) : Iso F.edges F'.edges :=
  iso_biUnion _ _ _
    (fun i _ => star_iso (fun _ => F.mem_part_center) (F.loopless_part i)
      (fun _ => F'.mem_part_center) (F'.loopless_part i) (by rw [F.card_part, F'.card_part]))
    (fun _ _ _ _ h => F.vdisj h) (fun _ _ _ _ h => F'.vdisj h)

/-- Each center loses at least the size of its star. -/
lemma le_deg_edges (i : ι) : s i ≤ deg F.edges (F.c i) := by
  rw [← F.card_part i]
  refine card_le_card fun e he => mem_filter.2 ⟨?_, F.mem_part_center he⟩
  exact mem_biUnion.2 ⟨i, mem_univ _, he⟩

end StarForest

/-- The edges at `v` have `deg G v` distinct other ends. -/
lemma exists_neighbors {G : Finset (Sym2 V)} (hG : Loopless G) (v : V) :
    ∃ L : Finset V, v ∉ L ∧ L.card = deg G v ∧ ∀ x ∈ L, s(v, x) ∈ G := by
  obtain ⟨L, hvL, hL, himg⟩ := star_eq_image (v := v) (P := G.filter (v ∈ ·))
    (fun e he => (mem_filter.1 he).2) (hG.mono (filter_subset _ _))
  refine ⟨L, hvL, hL, fun x hx => ?_⟩
  have : s(v, x) ∈ L.image fun x => s(v, x) := mem_image_of_mem _ hx
  rw [himg] at this
  exact (mem_filter.1 this).1

section Greedy

variable (G : Finset (Sym2 V)) (s : ι → ℕ) (J : Finset ι) (c₀ : ι → V)

/-- A partial star forest: centers chosen on `J ∪ T`, leaves on `T`. -/
private structure Partial (T : Finset ι) where
  c : ι → V
  L : ι → Finset V
  hc : ∀ i ∈ J, c i = c₀ i
  c_inj : Set.InjOn c ↑(J ∪ T)
  card_L : ∀ i ∈ T, (L i).card = s i
  c_not_mem : ∀ i ∈ J ∪ T, ∀ j ∈ T, c i ∉ L j
  disj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (L i) (L j)
  adj : ∀ i ∈ T, ∀ x ∈ L i, s(c i, x) ∈ G

variable {G s J c₀}

private def Partial.used {T : Finset ι} (p : Partial G s J c₀ T) : Finset V :=
  (J ∪ T).image p.c ∪ T.biUnion p.L

private lemma Partial.card_used {T : Finset ι} (p : Partial G s J c₀ T) :
    p.used.card ≤ (J ∪ T).card + ∑ i ∈ T, s i :=
  (card_union_le _ _).trans <| Nat.add_le_add card_image_le <|
    card_biUnion_le.trans (sum_le_sum fun i hi => (p.card_L i hi).le)

private lemma Partial.extend {T : Finset ι} (p : Partial G s J c₀ T) {i : ι} (hi : i ∉ T)
    (v : V) (M : Finset V) (hv : i ∈ J → v = p.c i) (hv' : i ∉ J → v ∉ p.used)
    (hM : M.card = s i) (hMu : ∀ x ∈ M, x ∉ p.used) (hvM : v ∉ M)
    (hadj : ∀ x ∈ M, s(v, x) ∈ G) : Nonempty (Partial G s J c₀ (insert i T)) := by
  set c' := Function.update p.c i v with hc'
  set L' := Function.update p.L i M with hL'
  have hcc : ∀ j ∈ J ∪ T, c' j = p.c j := by
    intro j hj
    by_cases hji : j = i
    · subst hji
      rcases mem_union.1 hj with h | h
      · rw [hc', Function.update_self, hv h]
      · exact absurd h hi
    · exact Function.update_of_ne hji _ _
  have hci : c' i = v := Function.update_self _ _ _
  have hLi : L' i = M := Function.update_self _ _ _
  have hLj : ∀ j ∈ T, L' j = p.L j := fun j hj =>
    Function.update_of_ne (fun h => hi (by rwa [h] at hj)) _ _
  have hmem : ∀ j, j ∈ J ∪ insert i T → j ∈ J ∪ T ∨ (j = i ∧ i ∉ J) := by
    intro j hj
    rcases mem_union.1 hj with h | h
    · exact Or.inl (mem_union_left _ h)
    rcases mem_insert.1 h with rfl | h
    · by_cases hJ : j ∈ J
      exacts [Or.inl (mem_union_left _ hJ), Or.inr ⟨rfl, hJ⟩]
    · exact Or.inl (mem_union_right _ h)
  have husedc : ∀ j ∈ J ∪ T, p.c j ∈ p.used := fun j hj =>
    mem_union_left _ (mem_image_of_mem _ hj)
  have husedL : ∀ j ∈ T, ∀ x ∈ p.L j, x ∈ p.used := fun j hj x hx =>
    mem_union_right _ (mem_biUnion.2 ⟨j, hj, hx⟩)
  refine ⟨⟨c', L', ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j hj
    rw [hcc j (mem_union_left _ hj), p.hc j hj]
  · intro a ha b hb hab
    rcases hmem a ha with ha' | ⟨rfl, haJ⟩ <;> rcases hmem b hb with hb' | ⟨rfl, hbJ⟩
    · rw [hcc a ha', hcc b hb'] at hab
      exact p.c_inj ha' hb' hab
    · rw [hcc a ha', hci] at hab
      exact absurd (hab ▸ husedc a ha') (hv' hbJ)
    · rw [hci, hcc b hb'] at hab
      exact absurd (hab.symm ▸ husedc b hb') (hv' haJ)
    · rfl
  · intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · rw [hLi, hM]
    · rw [hLj j hj, p.card_L j hj]
  · intro a ha b hb₀
    rcases mem_insert.1 hb₀ with rfl | hb
    · rw [hLi]
      rcases hmem a ha with ha' | ⟨rfl, -⟩
      · rw [hcc a ha']
        exact fun h => hMu _ h (husedc a ha')
      · rwa [hci]
    · rw [hLj b hb]
      rcases hmem a ha with ha' | ⟨rfl, haJ⟩
      · rw [hcc a ha']
        exact p.c_not_mem a ha' b hb
      · rw [hci]
        exact fun h => hv' haJ (husedL b hb _ h)
  · intro a ha b hb hab
    have new : ∀ b ∈ T, Disjoint (L' i) (L' b) := by
      intro b hb
      rw [hLi, hLj b hb, disjoint_left]
      exact fun x hx h => hMu x hx (husedL b hb x h)
    rcases mem_insert.1 ha with hai | ha' <;> rcases mem_insert.1 hb with hbi | hb'
    · exact absurd (hai.trans hbi.symm) hab
    · rw [hai]; exact new b hb'
    · rw [hbi]; exact (new a ha').symm
    · rw [hLj a ha', hLj b hb']
      exact p.disj a ha' b hb' hab
  · intro j hj x hx
    rcases mem_insert.1 hj with rfl | hj
    · rw [hLi] at hx
      rw [hci]
      exact hadj x hx
    · rw [hLj j hj] at hx
      rw [hcc j (mem_union_right _ hj)]
      exact p.adj j hj x hx

/-- The greedy construction. The centers in `J` are prescribed and have large degree. The other
stars are found among the vertices not yet used, and the leaves at the prescribed centers are
chosen last. -/
theorem exists_starForest (hG : Loopless G) (hc : Set.InjOn c₀ J) (N Δ : ℕ)
    (hN : ∑ i, (s i + 1) ≤ N) (hdeg : ∀ i ∈ J, N ≤ deg G (c₀ i))
    (hout : ∀ v, (∀ i ∈ J, c₀ i ≠ v) → deg G v ≤ Δ)
    (hE : ∀ i ∉ J, ∑ j ∈ J, deg G (c₀ j) + N * Δ + Fintype.card V * (s i - 1) / 2 < G.card)
    (hV : Nonempty V) :
    ∃ F : StarForest G s, ∀ i ∈ J, F.c i = c₀ i := by
  have hcount : ∀ U : Finset ι, ∀ T ⊆ U, U.card + ∑ i ∈ T, s i ≤ ∑ i ∈ U, (s i + 1) := by
    intro U T hT
    rw [sum_add_distrib, ← card_eq_sum_ones, add_comm]
    exact Nat.add_le_add_right (sum_le_sum_of_subset hT) _
  have hNle : ∀ U : Finset ι, ∑ i ∈ U, (s i + 1) ≤ N := fun U =>
    (sum_le_sum_of_subset (subset_univ U)).trans hN
  have stage1 : ∀ A : Finset ι, A ⊆ Jᶜ → Nonempty (Partial G s J c₀ A) := by
    intro A
    induction A using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨⟨c₀, fun _ => ∅, fun _ _ => rfl, by simpa using hc, by simp, by simp, by simp,
        by simp⟩⟩
    | insert i A hi ih =>
      intro hA
      obtain ⟨p⟩ := ih ((subset_insert _ _).trans hA)
      have hiJ : i ∉ J := mem_compl.1 (hA (mem_insert_self _ _))
      set G' := G.filter fun e => ∀ u ∈ p.used, u ∉ e with hG'
      have hUN : p.used.card ≤ N :=
        p.card_used.trans ((hcount _ _ subset_union_right).trans (hNle _))
      have hsumU : ∑ u ∈ p.used, deg G u ≤ ∑ j ∈ J, deg G (c₀ j) + N * Δ := by
        rw [← sum_inter_add_sum_sdiff p.used (J.image c₀)]
        refine Nat.add_le_add ?_ ?_
        · rw [← sum_image (f := deg G) hc]
          exact sum_le_sum_of_subset inter_subset_right
        · refine (sum_le_card_nsmul _ _ Δ fun u hu => hout u fun j hj h => ?_).trans ?_
          · exact (mem_sdiff.1 hu).2 (mem_image.2 ⟨j, hj, h⟩)
          · exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans hUN)
      have hG'card : G.card ≤ G'.card + ∑ u ∈ p.used, deg G u := by
        have : G ⊆ G' ∪ p.used.biUnion fun u => G.filter (u ∈ ·) := by
          intro e he
          by_cases h : ∀ u ∈ p.used, u ∉ e
          · exact mem_union_left _ (mem_filter.2 ⟨he, h⟩)
          · push Not at h
            obtain ⟨u, hu, hue⟩ := h
            exact mem_union_right _ (mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨he, hue⟩⟩)
        exact (card_le_card this).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left card_biUnion_le _))
      have hbig : Fintype.card V * (s i - 1) / 2 < G'.card := by
        have := hE i hiJ
        omega
      have hG'l : Loopless G' := hG.mono (filter_subset _ _)
      obtain ⟨v, -, hmax⟩ := exists_max_image univ (deg G') univ_nonempty
      have h2 : 2 * G'.card ≤ Fintype.card V * deg G' v := by
        rw [← sum_deg hG'l]
        exact sum_le_card_nsmul _ _ _ fun u _ => hmax u (mem_univ _)
      have hsv : s i ≤ deg G' v := by
        by_contra h
        have h3 : Fintype.card V * deg G' v ≤ Fintype.card V * (s i - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        omega
      have hpos : 0 < deg G' v := by
        refine Nat.pos_of_ne_zero fun h => ?_
        rw [h, mul_zero] at h2
        omega
      have hvU : v ∉ p.used := by
        intro hv
        obtain ⟨e, he⟩ := card_pos.1 hpos
        rw [mem_filter, hG', mem_filter] at he
        exact he.1.2 v hv he.2
      obtain ⟨M, hvM, hMc, hMadj⟩ := exists_neighbors hG'l v
      obtain ⟨M', hM', hM'c⟩ := exists_subset_card_eq (hMc.symm ▸ hsv)
      refine p.extend hi v M' (fun h => absurd h hiJ) (fun _ => hvU) hM'c ?_
        (fun h => hvM (hM' h)) (fun x hx => (mem_filter.1 (hMadj x (hM' hx))).1)
      intro x hx hxU
      exact (mem_filter.1 (hMadj x (hM' hx))).2 x hxU (Sym2.mem_mk_right _ _)
  have stage2 : ∀ B : Finset ι, B ⊆ J → Nonempty (Partial G s J c₀ (Jᶜ ∪ B)) := by
    intro B
    induction B using Finset.induction_on with
    | empty => intro _; simpa using stage1 _ Subset.rfl
    | insert i B hi ih =>
      intro hB
      obtain ⟨p⟩ := ih ((subset_insert _ _).trans hB)
      have hiJ : i ∈ J := hB (mem_insert_self _ _)
      have hiT : i ∉ Jᶜ ∪ B := by
        rw [mem_union, mem_compl]
        exact fun h => h.elim (fun h => h hiJ) hi
      rw [union_insert]
      set v := p.c i with hv
      obtain ⟨M, hvM, hMc, hMadj⟩ := exists_neighbors hG v
      have hvU : v ∈ p.used := mem_union_left _ (mem_image_of_mem _ (mem_union_left _ hiJ))
      have hU : p.used.card + s i ≤ N := by
        have h1 := p.card_used
        have h2 := hcount (J ∪ (Jᶜ ∪ B)) (insert i (Jᶜ ∪ B))
          (insert_subset (mem_union_left _ hiJ) subset_union_right)
        rw [sum_insert hiT] at h2
        have h3 := hNle (J ∪ (Jᶜ ∪ B))
        omega
      have havail : s i ≤ (M \ p.used).card := by
        have h1 : M ∩ p.used ⊆ p.used.erase v := fun x hx => by
          rw [mem_inter] at hx
          exact mem_erase.2 ⟨fun h => hvM (h ▸ hx.1), hx.2⟩
        have h2 := card_le_card h1
        rw [card_erase_of_mem hvU] at h2
        have h3 := card_sdiff_add_card_inter M p.used
        have h4 : N ≤ deg G v := by rw [hv, p.hc i hiJ]; exact hdeg i hiJ
        have h5 : 0 < p.used.card := card_pos.2 ⟨v, hvU⟩
        omega
      obtain ⟨M', hM', hM'c⟩ := exists_subset_card_eq havail
      exact p.extend hiT v M' (fun _ => rfl) (fun h => absurd hiJ h) hM'c
        (fun x hx => (mem_sdiff.1 (hM' hx)).2) (fun h => hvM (mem_sdiff.1 (hM' h)).1)
        (fun x hx => hMadj x (mem_sdiff.1 (hM' hx)).1)
  obtain ⟨p⟩ := stage2 J Subset.rfl
  have hall : ∀ i, i ∈ Jᶜ ∪ J := fun i => by
    rw [union_comm, union_compl]; exact mem_univ _
  exact ⟨⟨p.c, p.L, fun i => p.card_L i (hall i),
    fun a b h => p.c_inj (mem_union_right _ (hall a)) (mem_union_right _ (hall b)) h,
    fun i j => p.c_not_mem i (mem_union_right _ (hall i)) j (hall j),
    fun i j h => p.disj i (hall i) j (hall j) h, fun i => p.adj i (hall i)⟩, p.hc⟩

end Greedy

/-- Inequality (12): a graph with more than `tn + n(r-1)/2 + t²(r+1)²` edges contains `t`
vertex disjoint stars with `r` edges. -/
theorem exists_starForest_of_card {G : Finset (Sym2 V)} (hG : Loopless G) (t r : ℕ)
    (h : 2 * (t * Fintype.card V) + Fintype.card V * (r - 1) + 2 * (t ^ 2 * (r + 1) ^ 2)
      < 2 * G.card) :
    Nonempty (StarForest G fun _ : Fin t => r) := by
  have hV : Nonempty V := by
    obtain ⟨e, -⟩ := card_pos.1 (show 0 < G.card by omega)
    induction e with
    | _ a b => exact ⟨a⟩
  set H := univ.filter fun v => t * (r + 1) ≤ deg G v with hH
  have key : ∀ (J : Finset (Fin t)) (c : Fin t → V), Set.InjOn c J → (∀ i ∈ J, c i ∈ H) →
      ∀ Δ, (∀ v, (∀ i ∈ J, c i ≠ v) → deg G v ≤ Δ) →
      (∀ i ∉ J, ∑ j ∈ J, deg G (c j) + t * (r + 1) * Δ + Fintype.card V * (r - 1) / 2
        < G.card) → Nonempty (StarForest G fun _ : Fin t => r) := by
    intro J c hc hcH Δ hout hE
    have := exists_starForest (s := fun _ : Fin t => r) hG hc (t * (r + 1)) Δ
      (by simp) (fun i hi => (mem_filter.1 (hcH i hi)).2) hout hE hV
    exact this.elim fun F _ => ⟨F⟩
  have hfun : ∀ (J : Finset (Fin t)) (K : Finset V), J.card = K.card →
      ∃ c : Fin t → V, Set.InjOn c J ∧ (∀ i ∈ J, c i ∈ K) ∧ ∀ v ∈ K, ∃ i ∈ J, c i = v := by
    intro J K hJK
    obtain ⟨v₀⟩ := hV
    let e := Finset.equivOfCardEq hJK
    refine ⟨fun i => if h : i ∈ J then (e ⟨i, h⟩ : V) else v₀, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [mem_coe] at ha hb
      simp only [dite_eq_left ha, dite_eq_left hb] at hab
      exact congrArg Subtype.val (e.injective (Subtype.ext hab))
    · intro i hi
      simp only [dite_eq_left hi]
      exact (e ⟨i, hi⟩).2
    · intro v hv
      refine ⟨_, (e.symm ⟨v, hv⟩).2, ?_⟩
      dsimp only
      rw [dite_eq_left (e.symm ⟨v, hv⟩).2, Subtype.coe_eta, e.apply_symm_apply]
  rcases le_or_gt t H.card with hle | hlt
  · obtain ⟨K, hK, hKc⟩ := exists_subset_card_eq hle
    obtain ⟨c, hc, hcK, -⟩ := hfun univ K (by simp [hKc])
    exact key univ c hc (fun i hi => hK (hcK i hi)) (Fintype.card V)
      (fun v _ => (deg_le_pred hG v).trans (Nat.sub_le _ _))
      (fun i hi => absurd (mem_univ i) hi)
  · obtain ⟨J, -, hJc⟩ := exists_subset_card_eq (s := (univ : Finset (Fin t))) (n := H.card)
      (by simpa using hlt.le)
    obtain ⟨c, hc, hcH, hsur⟩ := hfun J H hJc
    refine key J c hc hcH (t * (r + 1)) (fun v hv => ?_) (fun i _ => ?_)
    · by_contra hlt'
      obtain ⟨i, hi, hiv⟩ := hsur v (mem_filter.2 ⟨mem_univ _, by omega⟩)
      exact hv i hi hiv
    · have h1 : ∑ j ∈ J, deg G (c j) ≤ t * Fintype.card V := by
        refine (sum_le_card_nsmul _ _ (Fintype.card V) fun j _ => ?_).trans ?_
        · exact (deg_le_pred hG _).trans (Nat.sub_le _ _)
        · exact Nat.mul_le_mul_right _ ((card_le_univ _).trans (by simp))
      have h2 : t * (r + 1) * (t * (r + 1)) = t ^ 2 * (r + 1) ^ 2 := by ring
      omega

/-- Caro-Wei, in the form of inequality (2): there is a vertex cover `C` with
`|C| ≤ n - ∑ 1/(1+d(v))` and `|C| (2M + n) ≤ 2nM`. -/
theorem exists_cover {G : Finset (Sym2 V)} (hG : Loopless G) :
    ∃ C : Finset V, (∀ e ∈ G, ∃ v ∈ C, v ∈ e) ∧
      (C.card : ℝ) ≤ Fintype.card V - ∑ v, 1 / (1 + (deg G v : ℝ)) ∧
      C.card * (2 * G.card + Fintype.card V) ≤ 2 * Fintype.card V * G.card := by
  classical
  set K := SimpleGraph.fromEdgeSet (G : Set (Sym2 V)) with hK
  obtain ⟨I, -, hind, hsum⟩ := ErdosSaksSosInducedTrees.exists_indep K univ
  have hdeg : ∀ v, (univ.filter (K.Adj v)).card = deg G v := by
    intro v
    obtain ⟨L, hvL, hL, hadj⟩ := exists_neighbors hG v
    rw [← hL]
    congr 1
    ext x
    rw [mem_filter, hK, SimpleGraph.fromEdgeSet_adj, mem_coe]
    constructor
    · rintro ⟨-, he, -⟩
      have hsub : L.image (fun x => s(v, x)) = G.filter (v ∈ ·) := by
        refine eq_of_subset_of_card_le (fun e h => ?_) (by rw [card_image_star, hL]; rfl)
        obtain ⟨y, hy, rfl⟩ := mem_image.1 h
        exact mem_filter.2 ⟨hadj y hy, Sym2.mem_mk_left _ _⟩
      have : s(v, x) ∈ G.filter (v ∈ ·) := mem_filter.2 ⟨he, Sym2.mem_mk_left _ _⟩
      rw [← hsub] at this
      obtain ⟨y, hy, hyx⟩ := mem_image.1 this
      exact Sym2.congr_right.1 hyx ▸ hy
    · exact fun hx => ⟨mem_univ _, hadj x hx, fun h => hvL (h ▸ hx)⟩
  replace hsum : ∑ v, 1 / (1 + (deg G v : ℝ)) ≤ I.card := by
    refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) hsum
    rw [← hdeg v]
    congr
  have hcard : (Iᶜ.card : ℝ) = Fintype.card V - I.card := by
    rw [card_compl, Nat.cast_sub (card_le_univ _)]
  have h1 : (Iᶜ.card : ℝ) ≤ Fintype.card V - ∑ v, 1 / (1 + (deg G v : ℝ)) := by
    rw [hcard]; exact sub_le_sub_left hsum _
  refine ⟨Iᶜ, fun e he => ?_, h1, ?_⟩
  · induction e with
    | _ a b =>
      by_cases ha : a ∈ I
      · refine ⟨b, mem_compl.2 fun hb => ?_, Sym2.mem_mk_right _ _⟩
        refine hind a ha b hb ?_
        rw [hK, SimpleGraph.fromEdgeSet_adj]
        exact ⟨he, fun h => hG _ he h⟩
      · exact ⟨a, mem_compl.2 ha, Sym2.mem_mk_left _ _⟩
  · rcases isEmpty_or_nonempty V with hV | hV
    · have : Iᶜ = ∅ := eq_empty_of_forall_notMem fun v _ => hV.elim v
      simp [this]
    set n := Fintype.card V with hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
    have hpos : ∀ v, (0 : ℝ) < 1 + deg G v := fun v => by positivity
    have hcs := sq_sum_div_le_sum_sq_div (univ : Finset V) (fun _ => (1 : ℝ))
      (g := fun v => 1 + (deg G v : ℝ)) (fun v _ => hpos v)
    have htot : ∑ v, (1 + (deg G v : ℝ)) = 2 * G.card + n := by
      rw [sum_add_distrib, sum_const, card_univ, nsmul_one, ← hn, add_comm]
      congr 1
      exact_mod_cast sum_deg hG
    simp only [one_pow, sum_const, card_univ, nsmul_one, ← hn] at hcs
    rw [htot, div_le_iff₀ (by positivity)] at hcs
    have h3 : (Iᶜ.card : ℝ) * (2 * G.card + n) ≤ 2 * n * G.card := by
      have h4 := mul_le_mul_of_nonneg_right h1
        (show (0 : ℝ) ≤ 2 * G.card + n by positivity)
      nlinarith [h4, hcs]
    exact_mod_cast h3

end CommonDecompositions
