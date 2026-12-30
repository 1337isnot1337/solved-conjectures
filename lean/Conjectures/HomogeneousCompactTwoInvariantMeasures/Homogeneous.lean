import Conjectures.HomogeneousCompactTwoInvariantMeasures.Space

/-!
# Homogeneity of the space with split points

Lemma 5 of the written proof: any two points of `Spl A` are exchanged by a homeomorphism that
preserves every atomless measure that is invariant under the action of `Λ`. The homeomorphism is
glued from countably many elements of `Λ` that exchange small clopen sets near the two points.
-/

open MeasureTheory Set TopologicalSpace Filter Topology
open scoped NNReal ENNReal

namespace HomogeneousCompactTwoInvariantMeasures

/-! ### Partitions of the sides -/

/-- A side is divided near its point into clopen sets with prescribed values. -/
lemma exists_parts {x : B} {S : Set B} (hS : Side x S) {q : ℕ → ℕ} (hq : StrictMono q)
    {s : ℕ → Bool → ℝ} (hs : ∀ i, s (2 * i) = v (S ∩ cell (q i) x)) (hG : ∀ i, s i ∈ Gam)
    (hlt : ∀ i t, s (i + 1) t < s i t) :
    ∃ C : ℕ → Set B, (∀ i, IsClopen (C i)) ∧ (∀ i j z, z ∈ C i → z ∈ C j → i = j) ∧
      (∀ i, v (C i) = s i - s (i + 1)) ∧ (∀ i, C i ⊆ S ∩ cell (q (i / 2)) x) ∧
      ∀ i, ∀ z ∈ S ∩ cell (q i) x, ∃ j ≥ 2 * i, z ∈ C j := by
  let W : ℕ → Set B := fun i ↦ (S ∩ cell (q i) x) \ cell (q (i + 1)) x
  have hWc : ∀ i, IsClopen (W i) := by
    intro i
    have : W i = (S \ cell (q (i + 1)) x) ∩ cell (q i) x := by
      ext z
      simp only [W, Set.mem_sdiff, mem_inter_iff]
      tauto
    rw [this]
    exact (hS.clopen _).inter (isClopen_cell _ x)
  have hWv : ∀ i, v (W i) = s (2 * i) - s (2 * i + 2) := by
    intro i
    have h1 := v_inter_add_diff (S ∩ cell (q i) x) (measurableSet_cell (q (i + 1)) x)
    have h2 : S ∩ cell (q i) x ∩ cell (q (i + 1)) x = S ∩ cell (q (i + 1)) x := by
      rw [inter_assoc, inter_eq_self_of_subset_right (cell_anti (hq.monotone i.le_succ) x)]
    rw [h2] at h1
    rw [show 2 * i + 2 = 2 * (i + 1) by ring, hs, hs, ← h1, add_sub_cancel_left]
  have hE : ∀ i, ∃ E ⊆ W i, IsClopen E ∧ v E = s (2 * i) - s (2 * i + 1) := by
    intro i
    refine exists_clopen_subset (hWc i) (Gam.sub_mem (hG _) (hG _)) (fun t ↦ ?_) fun t ↦ ?_
    · exact sub_pos.2 (hlt _ t)
    · rw [hWv]
      exact sub_lt_sub_left (hlt (2 * i + 1) t) _
  choose E hEW hEc hEv using hE
  have hWd : ∀ {i j z}, z ∈ W i → z ∈ W j → i = j := by
    have key : ∀ {i j z}, z ∈ W i → z ∈ W j → ¬ i < j := fun hi hj hij ↦
      hi.2 (cell_anti (hq.monotone hij) x hj.1.2)
    intro i j z hi hj
    exact le_antisymm (not_lt.1 (key hj hi)) (not_lt.1 (key hi hj))
  let C : ℕ → Set B := fun i ↦ if i % 2 = 0 then E (i / 2) else W (i / 2) \ E (i / 2)
  have hCW : ∀ i, C i ⊆ W (i / 2) := by
    intro i
    by_cases h : i % 2 = 0
    · simp only [C, h, ite_true]
      exact hEW _
    · simp only [C, h, ite_false]
      exact sdiff_subset
  refine ⟨C, fun i ↦ ?_, fun i j z hi hj ↦ ?_, fun i ↦ ?_, fun i ↦ (hCW i).trans sdiff_subset,
    fun i z hz ↦ ?_⟩
  · by_cases h : i % 2 = 0
    · simp only [C, h, ite_true]
      exact hEc _
    · simp only [C, h, ite_false]
      exact (hWc _).diff (hEc _)
  · have h1 := hWd (hCW i hi) (hCW j hj)
    by_cases h2 : i % 2 = 0 <;> by_cases h3 : j % 2 = 0
    · omega
    · simp only [C, h2, h3, ite_true, ite_false] at hi hj
      rw [h1] at hi
      exact absurd hi hj.2
    · simp only [C, h2, h3, ite_true, ite_false] at hi hj
      rw [← h1] at hj
      exact absurd hj hi.2
    · omega
  · by_cases h : i % 2 = 0
    · simp only [C, h, ite_true]
      rw [hEv, show 2 * (i / 2) = i by omega]
    · simp only [C, h, ite_false]
      rw [v_diff (hEc _).isOpen.measurableSet (hEW _), hWv, hEv, sub_sub_sub_cancel_left,
        show 2 * (i / 2) + 1 = i by omega, show 2 * (i / 2) + 2 = i + 1 by omega]
  · have h1 : ∃ k, z ∉ cell (q (i + k + 1)) x := by
      obtain ⟨n, hn⟩ := exists_cell_notMem (x := x) (y := z) (by
        rintro rfl
        exact hS.notMem hz.1)
      refine ⟨n, fun h ↦ hn (cell_anti (le_trans ?_ hq.le_apply) x h)⟩
      omega
    classical
    have h2 := Nat.find_spec h1
    set k := Nat.find h1 with hk
    have h3 : z ∈ cell (q (i + k)) x := by
      rcases Nat.eq_zero_or_pos k with h4 | h4
      · rw [h4]
        exact hz.2
      · have h5 := Nat.find_min h1 (m := k - 1) (by omega)
        rw [not_not, show i + (k - 1) + 1 = i + k by omega] at h5
        exact h5
    have h4 : z ∈ W (i + k) := ⟨⟨hz.1, h3⟩, h2⟩
    by_cases h5 : z ∈ E (i + k)
    · refine ⟨2 * (i + k), by omega, ?_⟩
      have h6 : 2 * (i + k) % 2 = 0 := by omega
      have h7 : 2 * (i + k) / 2 = i + k := by omega
      simp only [C, h6, h7, ite_true]
      exact h5
    · refine ⟨2 * (i + k) + 1, by omega, ?_⟩
      have h6 : ¬ (2 * (i + k) + 1) % 2 = 0 := by omega
      have h7 : (2 * (i + k) + 1) / 2 = i + k := by omega
      simp only [C, h6, h7, ite_false]
      exact ⟨h4, h5⟩

lemma tendsto_v_inter (S : Set B) (x : B) (t : Bool) :
    Tendsto (fun n ↦ v (S ∩ cell n x) t) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg)
    (fun n ↦ (v_mono inter_subset_right t).trans (v_cell_le n x t)) tendsto_a

/-- Two sides are divided near their points into clopen sets with the same values. -/
lemma exists_match {x y : B} {S T : Set B} (hS : Side x S) (hT : Side y T) (N : ℕ) :
    ∃ C D : ℕ → Set B, ((∀ i, IsClopen (C i)) ∧ (∀ i j z, z ∈ C i → z ∈ C j → i = j) ∧
        (∀ i, C i ⊆ S ∩ cell N x) ∧ (∀ n, ∀ᶠ i in atTop, C i ⊆ cell n x) ∧
        ∃ n, S ∩ cell n x ⊆ ⋃ i, C i) ∧
      ((∀ i, IsClopen (D i)) ∧ (∀ i j z, z ∈ D i → z ∈ D j → i = j) ∧
        (∀ i, D i ⊆ T ∩ cell N y) ∧ (∀ n, ∀ᶠ i in atTop, D i ⊆ cell n y) ∧
        ∃ n, T ∩ cell n y ⊆ ⋃ i, D i) ∧
      ∀ i, v (C i) = v (D i) := by
  let w : ℕ → ℕ → Bool → ℝ := fun i k ↦
    if i % 2 = 0 then v (S ∩ cell k x) else v (T ∩ cell k y)
  have hw0 : ∀ i k t, 0 < w i k t := by
    intro i k t
    by_cases h : i % 2 = 0
    · simp only [w, h, ite_true]
      exact v_pos (hS.isOpen.inter (isClopen_cell k x).isOpen) (hS.nonempty k) t
    · simp only [w, h, ite_false]
      exact v_pos (hT.isOpen.inter (isClopen_cell k y).isOpen) (hT.nonempty k) t
  have hwG : ∀ i k, w i k ∈ Gam := by
    intro i k
    by_cases h : i % 2 = 0
    · simp only [w, h, ite_true]
      exact hS.val k
    · simp only [w, h, ite_false]
      exact hT.val k
  have hwt : ∀ i t, Tendsto (fun k ↦ w i k t) atTop (𝓝 0) := by
    intro i t
    by_cases h : i % 2 = 0
    · simp only [w, h, ite_true]
      exact tendsto_v_inter S x t
    · simp only [w, h, ite_false]
      exact tendsto_v_inter T y t
  have h1 : ∀ i k, ∃ k' > k, ∀ t, w (i + 1) k' t < w i k t := by
    intro i k
    have h2 := fun t ↦ (hwt (i + 1) t).eventually_lt_const (hw0 i k t)
    obtain ⟨k', h3, h4, h5⟩ := ((eventually_gt_atTop k).and ((h2 false).and (h2 true))).exists
    exact ⟨k', h3, fun t ↦ by cases t <;> assumption⟩
  choose f hf hf' using h1
  let p : ℕ → ℕ := fun i ↦ Nat.rec N (fun i k ↦ f i k) i
  have hp : ∀ i, p (i + 1) = f i (p i) := fun _ ↦ rfl
  have hpm : StrictMono p := strictMono_nat_of_lt_succ fun i ↦ by rw [hp]; exact hf _ _
  have hp0 : ∀ i, N ≤ p i := fun i ↦ hpm.monotone (Nat.zero_le i)
  let s : ℕ → Bool → ℝ := fun i ↦ w i (p i)
  have hslt : ∀ i t, s (i + 1) t < s i t := fun i t ↦ by
    change w (i + 1) (p (i + 1)) t < _
    rw [hp]
    exact hf' _ _ t
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5⟩ := exists_parts hS (q := fun i ↦ p (2 * i)) (s := s)
    (fun i j h ↦ hpm (show 2 * i < 2 * j by omega)) (fun i ↦ by
      have : 2 * i % 2 = 0 := by omega
      simp only [s, w, this, ite_true]) (fun i ↦ hwG _ _) hslt
  obtain ⟨D, hD1, hD2, hD3, hD4, hD5⟩ := exists_parts hT (q := fun i ↦ p (2 * i + 1))
    (s := fun i ↦ s (i + 1)) (fun i j h ↦ hpm (show 2 * i + 1 < 2 * j + 1 by omega))
    (fun i ↦ by
      have : ¬ (2 * i + 1) % 2 = 0 := by omega
      simp only [s, w, this, ite_false]) (fun i ↦ hwG _ _) fun i ↦ hslt _
  refine ⟨fun i ↦ C (i + 1), D, ⟨fun i ↦ hC1 _, fun i j z hi hj ↦ ?_, fun i ↦ ?_, fun n ↦ ?_, ?_⟩,
    ⟨hD1, hD2, fun i ↦ ?_, fun n ↦ ?_, ?_⟩, fun i ↦ (hC3 _).trans (hD3 i).symm⟩
  · have := hC2 _ _ z hi hj
    omega
  · exact (hC4 _).trans (inter_subset_inter_right _ (cell_anti (hp0 _) x))
  · filter_upwards [eventually_ge_atTop (2 * n)] with i hi
    refine ((hC4 _).trans inter_subset_right).trans (cell_anti ?_ x)
    exact le_trans (by omega) hpm.le_apply
  · refine ⟨p (2 * 1), fun z hz ↦ ?_⟩
    obtain ⟨j, hj, hz'⟩ := hC5 1 z hz
    refine mem_iUnion.2 ⟨j - 1, ?_⟩
    rwa [show j - 1 + 1 = j by omega]
  · exact (hD4 _).trans (inter_subset_inter_right _ (cell_anti (hp0 (2 * (i / 2) + 1)) y))
  · filter_upwards [eventually_ge_atTop (2 * n)] with i hi
    refine ((hD4 _).trans inter_subset_right).trans (cell_anti ?_ y)
    exact le_trans (by omega) (hpm.le_apply (x := 2 * (i / 2) + 1))
  · refine ⟨p (2 * 0 + 1), fun z hz ↦ ?_⟩
    obtain ⟨j, -, hz'⟩ := hD5 0 z hz
    exact mem_iUnion.2 ⟨j, hz'⟩

/-! ### Gluing -/

/-- Two points `c false` and `c true` with clopen sets `P s i` that converge to `c s`, and
homeomorphisms that exchange `P false i` and `P true i`, define a homeomorphism that exchanges the
two points. -/
theorem exists_glued {X : Type*} [TopologicalSpace X] [T2Space X] (c : Bool → X)
    (P : Bool → ℕ → Set X) (k : Bool → ℕ → X ≃ₜ X) (hc : c false ≠ c true)
    (hP : ∀ s i, IsClopen (P s i))
    (hd : ∀ s s' i j z, z ∈ P s i → z ∈ P s' j → s = s' ∧ i = j) (hcP : ∀ s s' i, c s ∉ P s' i)
    (hk : ∀ s i, ∀ z ∈ P s i, k s i z ∈ P (!s) i) (hk' : ∀ s i z, k (!s) i (k s i z) = z)
    (hlim : ∀ s, ∀ U ∈ 𝓝 (c s), ∀ᶠ i in atTop, P s i ⊆ U)
    (hnb : ∀ s, {c s} ∪ ⋃ i, P s i ∈ 𝓝 (c s)) :
    ∃ h : X ≃ₜ X, (∀ s, h (c s) = c (!s)) ∧ (∀ s i, ∀ z ∈ P s i, h z = k s i z) ∧
      ∀ z, (∀ s, z ≠ c s) → (∀ s i, z ∉ P s i) → h z = z := by
  have hcs : ∀ s s', c s = c s' → s = s' := by
    intro s s' h
    cases s <;> cases s' <;> first | rfl | exact absurd h hc | exact absurd h.symm hc
  have h1 : ∀ z, ∃ w, (∀ s, z = c s → w = c (!s)) ∧ (∀ s i, z ∈ P s i → w = k s i z) ∧
      ((∀ s, z ≠ c s) → (∀ s i, z ∉ P s i) → w = z) := by
    intro z
    by_cases h1 : ∃ s, z = c s
    · obtain ⟨s, rfl⟩ := h1
      exact ⟨c (!s), fun s' h ↦ by rw [hcs _ _ h], fun s' i h ↦ absurd h (hcP _ _ _),
        fun h ↦ absurd rfl (h s)⟩
    · push Not at h1
      by_cases h2 : ∃ s i, z ∈ P s i
      · obtain ⟨s, i, h2⟩ := h2
        refine ⟨k s i z, fun s' h ↦ absurd h (h1 s'), fun s' j h ↦ ?_, fun _ h ↦ absurd h2 (h s i)⟩
        obtain ⟨rfl, rfl⟩ := hd _ _ _ _ _ h2 h
        rfl
      · push Not at h2
        exact ⟨z, fun s' h ↦ absurd h (h1 s'), fun s i h ↦ absurd h (h2 s i), fun _ _ ↦ rfl⟩
  choose h hh1 hh2 hh3 using h1
  replace hh1 : ∀ s, h (c s) = c (!s) := fun s ↦ hh1 _ s rfl
  have hinv : ∀ z, h (h z) = z := by
    intro z
    by_cases h1 : ∃ s, z = c s
    · obtain ⟨s, rfl⟩ := h1
      rw [hh1, hh1, Bool.not_not]
    · push Not at h1
      by_cases h2 : ∃ s i, z ∈ P s i
      · obtain ⟨s, i, h2⟩ := h2
        rw [hh2 z s i h2, hh2 _ (!s) i (hk s i z h2), hk']
      · push Not at h2
        rw [hh3 z h1 h2, hh3 z h1 h2]
  have hcont : Continuous h := by
    refine continuous_iff_continuousAt.2 fun z ↦ ?_
    by_cases h1 : ∃ s, z = c s
    · obtain ⟨s, rfl⟩ := h1
      refine tendsto_def.2 fun U hU ↦ ?_
      rw [hh1] at hU
      obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim _ U hU)
      have h2 : ∀ᶠ w in 𝓝 (c s), ∀ i ∈ Finset.range N, w ∉ P s i :=
        (Finset.eventually_all _).2 fun i _ ↦ (hP s i).compl.isOpen.mem_nhds (hcP s s i)
      filter_upwards [hnb s, h2] with w hw hw'
      rcases hw with hw | hw
      · rw [mem_singleton_iff.1 hw, mem_preimage, hh1]
        exact mem_of_mem_nhds hU
      · obtain ⟨i, hi⟩ := mem_iUnion.1 hw
        have h3 : N ≤ i := by
          by_contra h3
          exact hw' i (Finset.mem_range.2 (not_le.1 h3)) hi
        rw [mem_preimage, hh2 w s i hi]
        exact hN i h3 (hk s i w hi)
    · push Not at h1
      by_cases h2 : ∃ s i, z ∈ P s i
      · obtain ⟨s, i, h2⟩ := h2
        refine (k s i).continuous.continuousAt.congr ?_
        filter_upwards [(hP s i).isOpen.mem_nhds h2] with w hw
        exact (hh2 w s i hw).symm
      · push Not at h2
        have h3 : ∀ s, ∀ᶠ w in 𝓝 z, w ≠ c s ∧ ∀ i, w ∉ P s i := by
          intro s
          obtain ⟨U, V, hU, hV, hzU, hcV, hUV⟩ := t2_separation (h1 s)
          obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim s V (hV.mem_nhds hcV))
          have h4 : ∀ᶠ w in 𝓝 z, ∀ i ∈ Finset.range N, w ∉ P s i :=
            (Finset.eventually_all _).2 fun i _ ↦ (hP s i).compl.isOpen.mem_nhds (h2 s i)
          filter_upwards [hU.mem_nhds hzU, h4] with w hw hw'
          refine ⟨fun h ↦ disjoint_left.1 hUV hw (h ▸ hcV), fun i hi ↦ ?_⟩
          rcases Nat.lt_or_ge i N with h5 | h5
          · exact hw' i (Finset.mem_range.2 h5) hi
          · exact disjoint_left.1 hUV hw (hN i h5 hi)
        refine continuousAt_id.congr ?_
        filter_upwards [h3 false, h3 true] with w hw hw'
        exact (hh3 w (fun s ↦ by cases s; exacts [hw.1, hw'.1])
          (fun s ↦ by cases s; exacts [hw.2, hw'.2])).symm
  exact ⟨⟨⟨h, h, hinv, hinv⟩, hcont, hcont⟩, hh1, fun s i z hz ↦ hh2 z s i hz, hh3⟩

/-! ### Lemma 5 -/

namespace Spl

variable {A : Set B}

/-- **Lemma 5.** Any two points of `Spl A` are exchanged by a homeomorphism that preserves all
atomless probability measures that are invariant under the action of `Λ`. -/
theorem exists_exchange (hA : Inv A) {x y : Spl A} (hxy : x ≠ y) :
    ∃ h : Spl A ≃ₜ Spl A, h x = y ∧ h y = x ∧ ∀ ν : Measure (Spl A), IsProbabilityMeasure ν →
      (∀ z, ν {z} = 0) → (∀ g (hg : g ∈ Lam), ν.map (hat hA hg) = ν) → ν.map h = ν := by
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy
  obtain ⟨N₁, -, hN₁⟩ := x.nhds_hasBasis.mem_iff.1 (hU.mem_nhds hxU)
  obtain ⟨N₂, -, hN₂⟩ := y.nhds_hasBasis.mem_iff.1 (hV.mem_nhds hyV)
  set N := max N₁ N₂
  have hN : ∀ z, z ∈ x.nb N → z ∉ y.nb N := fun z h1 h2 ↦ disjoint_left.1 hUV
    (hN₁ (x.nb_anti (le_max_left N₁ N₂) h1)) (hN₂ (y.nb_anti (le_max_right N₁ N₂) h2))
  obtain ⟨C, D, ⟨hC1, hC2, hC3, hC4, nC, hC5⟩, ⟨hD1, hD2, hD3, hD4, nD, hD5⟩, hCD⟩ :=
    exists_match x.isSide y.isSide N
  choose g hg hg' using fun i ↦ exists_mem_Lam (hC1 i) (hD1 i) (hCD i)
  let c : Bool → Spl A := fun s ↦ bif s then y else x
  let P : Bool → ℕ → Set (Spl A) := fun s i ↦ pt ⁻¹' (bif s then D i else C i)
  let k : Bool → ℕ → Spl A ≃ₜ Spl A := fun s i ↦
    bif s then (hat hA (hg i)).symm else hat hA (hg i)
  have hdCD : ∀ i j (z : Spl A), z.pt ∈ C i → z.pt ∉ D j := fun i j z h1 h2 ↦
    hN z (Or.inr (hC3 i h1)) (Or.inr (hD3 j h2))
  have hdisj : ∀ s s' i j z, z ∈ P s i → z ∈ P s' j → s = s' ∧ i = j := by
    intro s s' i j z h1 h2
    cases s <;> cases s'
    · exact ⟨rfl, hC2 i j _ h1 h2⟩
    · exact absurd h2 (hdCD i j z h1)
    · exact absurd h1 (hdCD j i z h2)
    · exact ⟨rfl, hD2 i j _ h1 h2⟩
  have hcP : ∀ s s' i, c s ∉ P s' i := by
    intro s s' i h
    cases s <;> cases s'
    · exact x.isSide.notMem (hC3 i h).1
    · exact hN x (x.mem_nb_self N) (Or.inr (hD3 i h))
    · exact hN y (Or.inr (hC3 i h)) (y.mem_nb_self N)
    · exact y.isSide.notMem (hD3 i h).1
  have hPc : ∀ s i, IsClopen (P s i) := by
    intro s i
    cases s
    · exact (hC1 i).preimage continuous_pt
    · exact (hD1 i).preimage continuous_pt
  obtain ⟨h, h1, h2, h3⟩ := exists_glued c P k hxy hPc hdisj hcP
    (by
      intro s i z hz
      cases s
      · exact (hg' i z.pt).2 hz
      · change ((hat hA (hg i)).symm z).pt ∈ C i
        rw [← hg' i, ← pt_hat hA (hg i), Homeomorph.apply_symm_apply]
        exact hz)
    (by
      intro s i z
      cases s
      · exact (hat hA (hg i)).symm_apply_apply z
      · exact (hat hA (hg i)).apply_symm_apply z)
    (by
      intro s U hU
      cases s
      · obtain ⟨n, -, hn⟩ := x.nhds_hasBasis.mem_iff.1 hU
        filter_upwards [hC4 n] with i hi z hz
        exact hn (Or.inr ⟨(hC3 i hz).1, hi hz⟩)
      · obtain ⟨n, -, hn⟩ := y.nhds_hasBasis.mem_iff.1 hU
        filter_upwards [hD4 n] with i hi z hz
        exact hn (Or.inr ⟨(hD3 i hz).1, hi hz⟩))
    (by
      intro s
      cases s
      · refine mem_of_superset (x.nhds_hasBasis.mem_of_mem (i := nC) trivial) ?_
        rintro z (rfl | hz)
        · exact Or.inl rfl
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hC5 hz)
          exact Or.inr (mem_iUnion.2 ⟨i, hi⟩)
      · refine mem_of_superset (y.nhds_hasBasis.mem_of_mem (i := nD) trivial) ?_
        rintro z (rfl | hz)
        · exact Or.inl rfl
        · obtain ⟨i, hi⟩ := mem_iUnion.1 (hD5 hz)
          exact Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  refine ⟨h, h1 false, h1 true, fun ν _ h0 hν ↦ ?_⟩
  -- the pieces: the sets `P s i` and the set of all other points
  let R : Set (Spl A) := {z | ∀ q : Bool × ℕ, z ∉ P q.1 q.2} \ {x, y}
  let Q : Option (Bool × ℕ) → Set (Spl A) := fun o ↦ o.elim R fun q ↦ P q.1 q.2
  let j : Option (Bool × ℕ) → Spl A ≃ₜ Spl A := fun o ↦
    o.elim (Homeomorph.refl _) fun q ↦ k q.1 q.2
  have hR : MeasurableSet R := by
    refine MeasurableSet.diff ?_ (toFinite _).measurableSet
    rw [ofPred_forall]
    exact MeasurableSet.iInter fun q ↦ (hPc q.1 q.2).compl.isOpen.measurableSet
  have hhj : ∀ o, ∀ z ∈ Q o, h z = j o z := by
    rintro (_ | q) z hz
    · refine h3 z (fun s h ↦ hz.2 ?_) fun s i ↦ hz.1 (s, i)
      cases s
      · exact Or.inl h
      · exact Or.inr h
    · exact h2 q.1 q.2 z hz
  have hQd : ∀ o o' z, z ∈ Q o → z ∈ Q o' → o = o' := by
    rintro (_ | q) (_ | q') z hz hz'
    · rfl
    · exact absurd hz' (hz.1 q')
    · exact absurd hz (hz'.1 q)
    · have := hdisj _ _ _ _ z hz hz'
      exact congrArg some (Prod.ext this.1 this.2)
  ext E hE
  rw [Measure.map_apply h.continuous.measurable hE]
  refine measure_preimage_eq_of_pieces h Q (fun o ↦ (j o).toMeasurableEquiv) ?_ ?_ ?_ hhj ?_ hE
  · rintro (_ | q)
    · exact hR
    · exact (hPc q.1 q.2).isOpen.measurableSet
  · refine measure_mono_null (t := {x, y}) (fun z hz ↦ ?_)
      (null_of_countable h0 (toFinite _).countable)
    by_contra hz'
    refine hz (mem_iUnion.2 ?_)
    by_cases h4 : ∃ q : Bool × ℕ, z ∈ P q.1 q.2
    · obtain ⟨q, hq⟩ := h4
      exact ⟨some q, hq⟩
    · push Not at h4
      exact ⟨none, h4, hz'⟩
  · rintro (_ | ⟨s, i⟩)
    · exact Measure.map_id
    · cases s
      · exact hν _ (hg i)
      · have h4 : (hat hA (hg i)).symm = hat hA (Lam.inv_mem (hg i)) := Homeomorph.ext fun _ ↦ rfl
        change ν.map (hat hA (hg i)).symm = ν
        rw [h4]
        exact hν _ _
  · intro o o' hoo'
    have h4 : (j o '' Q o) ∩ (j o' '' Q o') = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨⟨z, hz, rfl⟩, ⟨z', hz', h5⟩⟩
      rw [← hhj o z hz, ← hhj o' z' hz'] at h5
      rw [h.injective h5] at hz'
      exact hoo' (hQd o o' z hz hz')
    change ν ((j o '' Q o) ∩ (j o' '' Q o')) = 0
    rw [h4, measure_empty]

/-- **Lemma 4(b)**: the lift of an atomless measure is atomless. -/
lemma lift_singleton {μ : Measure B} [IsFiniteMeasure μ] (h0 : ∀ x, μ {x} = 0) {ν : Measure (Spl A)}
    (hν : ∀ V, IsClopen V → ν V = μ (pt '' V)) (z : Spl A) : ν {z} = 0 := by
  have h1 : Tendsto (fun n ↦ μ (cell n z.pt)) atTop (𝓝 (μ (⋂ n, cell n z.pt))) :=
    tendsto_measure_iInter_atTop (fun n ↦ (measurableSet_cell n _).nullMeasurableSet)
      (fun i j h ↦ cell_anti h _) ⟨0, measure_ne_top _ _⟩
  have h2 : ⋂ n, cell n z.pt = {z.pt} := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ ?_⟩
    · by_contra h
      obtain ⟨n, hn⟩ := exists_cell_notMem (fun h' ↦ h h'.symm : z.pt ≠ y)
      exact hn (mem_iInter.1 hy n)
    · rw [mem_singleton_iff.1 hy]
      exact mem_iInter.2 fun n ↦ mem_cell_self _ _
  rw [h2, h0] at h1
  refine le_antisymm (ge_of_tendsto' h1 fun n ↦ ?_) zero_le
  calc ν {z} ≤ ν (z.nb n) := measure_mono (singleton_subset_iff.2 (z.mem_nb_self n))
    _ = μ (pt '' z.nb n) := hν _ (z.isClopen_nb n)
    _ ≤ _ := measure_mono (by
      rintro _ ⟨w, hw, rfl⟩
      exact pt_mem_of_mem_nb hw)

/-- **Lemma 4(b)**: the lift of a `g`-invariant measure is `ĝ`-invariant. -/
lemma map_hat_lift (hA : Inv A) {μ : Measure B} [IsFiniteMeasure μ] {ν : Measure (Spl A)}
    [ν.Regular] (hν : ∀ V, IsClopen V → ν V = μ (pt '' V)) {g : B ≃ₜ B} (hg : g ∈ Lam)
    (hμ : μ.map g = μ) : ν.map (hat hA hg) = ν := by
  have := Measure.Regular.map (μ := ν) (hat hA hg)
  refine ext_of_clopen fun V hV ↦ ?_
  rw [Measure.map_apply (hat hA hg).continuous.measurable hV.isOpen.measurableSet,
    hν _ (hV.preimage (hat hA hg).continuous), hν V hV]
  conv_rhs => rw [← hμ, Measure.map_apply g.continuous.measurable
    (isClosed_image_pt hV.isClosed).measurableSet]
  congr 1
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨_, hz, rfl⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨(hat hA hg).symm z, by simpa using hz, g.injective ?_⟩
    rw [← h, ← pt_hat hA hg, Homeomorph.apply_symm_apply]

/-- **Lemma 4(b)**: the lift determines the measure. -/
lemma lift_injective {μ μ' : Measure B} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    {ν : Measure (Spl A)} (hν : ∀ V, IsClopen V → ν V = μ (pt '' V))
    (hν' : ∀ V, IsClopen V → ν V = μ' (pt '' V)) : μ = μ' := by
  refine ext_of_clopen fun U hU ↦ ?_
  have h1 : pt '' (pt ⁻¹' U : Set (Spl A)) = U :=
    image_preimage_eq U fun x ↦ ⟨lift A x, rfl⟩
  have h2 := hU.preimage (continuous_pt (A := A))
  rw [← h1, ← hν _ h2, hν' _ h2]

end Spl

end HomogeneousCompactTwoInvariantMeasures
