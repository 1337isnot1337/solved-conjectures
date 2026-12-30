import Conjectures.OrderedStarCliques.Prune

/-!
# The structure of the pruned system
-/

namespace OrderedStarCliques

open Finset FullStarMatching

theorem LL_le {V : Type*} [DecidableEq V] {H : Finset (Finset V)} {s q : ℕ} (hq : 1 ≤ q)
    (hqs : q ≤ s) (hF : ¬ ContainsFP (q + 1) H) {A X : Finset V} (hA : A.card = s)
    (hd : Disjoint A X) : totalEdges (lk H A X) ≤ s * SimpleGraph.turanNumber X.card q := by
  have h1 := (ordered_star_bound hq (by simpa [hA] using hqs) (lk_free hF hd)).1
  simpa [hA] using h1

theorem untypical_bound {a k η : ℝ} (hη : 0 < η) (hk : 0 < k) (h3 : 8 / η ^ 2 ≤ k)
    (h2 : a * (η * k) ≤ 2 * (η ^ 2 / 8 * k ^ 2) + k) : a ≤ η * k := by
  rw [div_le_iff₀ (by positivity)] at h3
  have h4 : k * 8 ≤ k * (k * η ^ 2) := mul_le_mul_of_nonneg_left h3 hk.le
  have h5 : a * (η * k) ≤ (η * k) * (η * k) := by nlinarith
  exact le_of_mul_le_mul_right h5 (by positivity)

theorem exists_struct {s q : ℕ} (hq : 2 ≤ q) (hqs : q ≤ s) (K : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (V : Type*) [DecidableEq V] [Fintype V] (H : Finset (Finset V)) (A : Finset V),
      IsTripleSystem H → ¬ ContainsFP (q + 1) H → A.card = s → n₀ ≤ (Aᶜ).card →
      s * SimpleGraph.turanNumber (Aᶜ).card q ≤
        totalEdges (lk H A Aᶜ) + s ^ 2 * (Aᶜ).card + s ^ 3 →
      ∃ (X Ty I : Finset V) (h : ℕ) (p : V → Fin h), Struct H A s q K η X Ty I h p := by
  classical
  obtain ⟨δ, hδ, n₁, hpart⟩ := exists_partition hq hqs (ε := η ^ 2 / 8) (by positivity)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs0 : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  set C : ℝ := 16 * q * s ^ 2 / η with hC
  have hC0 : 0 < C := by positivity
  obtain ⟨n₀, hn₀⟩ := exists_nat_ge (s + 4 * q / η + 8 * q * K / η + 2 * C +
    2 * (K + n₁ + 4 * s ^ 2 / δ + 2 * s * q ^ 2 / η + 8 / η ^ 2 + 1))
  refine ⟨n₀, fun V _ _ H A hH hF hA hm hbig => ?_⟩
  set m := (Aᶜ).card with hmdef
  have hmR : s + 4 * q / η + 8 * q * K / η + 2 * C +
    2 * (K + n₁ + 4 * s ^ 2 / δ + 2 * s * q ^ 2 / η + 8 / η ^ 2 + 1) ≤ (m : ℝ) :=
    hn₀.trans (by exact_mod_cast hm)
  have p1 : 0 < 4 * q / η := by positivity
  have p2 : 0 ≤ 8 * q * K / η := by positivity
  have p3 : 0 < 4 * s ^ 2 / δ := by positivity
  have p4 : 0 < 2 * s * q ^ 2 / η := by positivity
  have p5 : 0 < 8 / η ^ 2 := by positivity
  have p6 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have p7 : (0 : ℝ) ≤ n₁ := Nat.cast_nonneg _
  have hm0 : (0 : ℝ) < m := by linarith
  -- the pruning parameter
  set l : ℕ := ⌊η * m / (4 * q)⌋₊ with hl
  have l1 : (l : ℝ) ≤ η * m / (4 * q) := Nat.floor_le (by positivity)
  have l2 : η * m / (8 * q) ≤ l := by
    have h1 : 1 ≤ η * m / (4 * q) := by
      rw [le_div_iff₀ (by positivity)]
      have : 4 * q / η ≤ m := by linarith
      rw [div_le_iff₀ hη] at this; linarith
    have h2 := Nat.lt_floor_add_one (η * m / (4 * q))
    have h3 : η * m / (8 * q) = η * m / (4 * q) / 2 := by field_simp; ring
    have h4 : (1 : ℝ) ≤ l := by
      have : 1 ≤ l := Nat.le_floor (by simpa using h1)
      exact_mod_cast this
    rw [h3]; linarith
  have l3 : (K : ℝ) ≤ l := by
    refine le_trans ?_ l2
    rw [le_div_iff₀ (by positivity)]
    have : 8 * q * K / η ≤ m := by linarith
    rw [div_le_iff₀ hη] at this; linarith
  obtain ⟨X, hX, hdeg, hpr⟩ := exists_pruned (A := A) hH (s := s) (show 1 ≤ q by omega) Aᶜ l
  have hAX : Disjoint A X := disjoint_of_subset_right hX disjoint_compl_right
  have hLX := LL_le (by omega) hqs hF hA hAX
  set k := X.card with hk
  have hkm : k ≤ m := card_le_card hX
  have hkmR : (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hprR : (totalEdges (lk H A Aᶜ) : ℝ) + s * SimpleGraph.turanNumber k q + l * (m - k) ≤
      totalEdges (lk H A X) + s * SimpleGraph.turanNumber m q := by exact_mod_cast hpr
  have hLXR : (totalEdges (lk H A X) : ℝ) ≤ s * SimpleGraph.turanNumber k q := by exact_mod_cast hLX
  have hbigR : (s * SimpleGraph.turanNumber m q : ℝ) ≤
      totalEdges (lk H A Aᶜ) + s ^ 2 * m + s ^ 3 := by exact_mod_cast hbig
  have hs3 : (s : ℝ) ^ 3 ≤ s ^ 2 * m := by
    rw [show (s : ℝ) ^ 3 = s ^ 2 * s by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hmk : (m : ℝ) - k ≤ C := by
    have h1 : l * ((m : ℝ) - k) ≤ 2 * s ^ 2 * m := by linarith
    have h2 : η * m / (8 * q) * ((m : ℝ) - k) ≤ 2 * s ^ 2 * m :=
      (mul_le_mul_of_nonneg_right l2 (by linarith)).trans h1
    rw [hC, le_div_iff₀ hη]
    have h3 : m * (((m : ℝ) - k) * η) ≤ m * (16 * q * s ^ 2) := by
      have : η * m / (8 * q) * ((m : ℝ) - k) * (8 * q) = m * (((m : ℝ) - k) * η) := by
        field_simp
      rw [← this]
      exact (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (by ring)
    exact le_of_mul_le_mul_left h3 hm0
  have hk2 : (m : ℝ) ≤ 2 * k := by linarith
  have hkbig : K + n₁ + 4 * s ^ 2 / δ + 2 * s * q ^ 2 / η + 8 / η ^ 2 + 1 ≤ (k : ℝ) := by linarith
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨h, p, I, h1, hhq, hI, hcol, hsize, hW⟩ := hpart V H A X hH hF hA hAX
    (by have : (n₁ : ℝ) ≤ k := by linarith
        exact_mod_cast this) (by
      have h1 : 4 * s ^ 2 / δ ≤ (k : ℝ) := by linarith
      rw [div_le_iff₀ hδ] at h1
      have h2 : 4 * (s : ℝ) ^ 2 * k ≤ δ * (k : ℝ) ^ 2 := by
        calc 4 * (s : ℝ) ^ 2 * k ≤ (k * δ) * k := mul_le_mul_of_nonneg_right h1 hk0.le
          _ = _ := by ring
      have h3 : 0 ≤ l * ((m : ℝ) - k) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      have h4 : (s : ℝ) ^ 2 * m ≤ s ^ 2 * (2 * k) := mul_le_mul_of_nonneg_left hk2 (by positivity)
      linarith)
  let Ty := X.filter fun x => ({y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard : ℝ) ≤ η * k
  refine ⟨X, Ty, I, h, p, ?_⟩
  refine ⟨hX, ?_, ?_, ?_, h1, hhq, hI, hcol, fun j => by exact_mod_cast hsize j, filter_subset _ _, ?_,
    fun v hv => (mem_filter.1 hv).2⟩
  · have : (K : ℝ) ≤ k := by linarith
    exact_mod_cast this
  · have h2 : (K : ℤ) * ((m : ℤ) - k) ≤ l * ((m : ℤ) - k) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast l3) (by omega)
    linarith
  · intro x hx
    have h2 := hdeg x hx
    have h3 : (s : ℝ) * (((q : ℝ) - 1) * (2 * k - 1) - q ^ 2) - 2 * q * l ≤
        2 * q * ∑ y ∈ X, (cn H A x y : ℝ) := by exact_mod_cast h2
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    have h4 : 2 * s * q ^ 2 / η ≤ (k : ℝ) := by linarith
    rw [div_le_iff₀ hη] at h4
    have h5 : q * (l : ℝ) ≤ η * m / 4 := by
      calc q * (l : ℝ) ≤ q * (η * m / (4 * q)) := mul_le_mul_of_nonneg_left l1 hq0.le
        _ = _ := by field_simp
    have h6 : η * m ≤ η * (2 * k) := mul_le_mul_of_nonneg_left hk2 hη.le
    have h7 : (s : ℝ) * (q - 1) ≤ s * q ^ 2 := by
      refine mul_le_mul_of_nonneg_left ?_ hs0.le; nlinarith
    have h8 : (s : ℝ) * (((q : ℝ) - 1) * (2 * k - 1) - q ^ 2) =
      2 * (q * (s * k)) - 2 * (s * k) - s * (q - 1) - s * q ^ 2 := by ring
    rw [h8] at h3
    change (q : ℝ) * (k * s - _) ≤ _
    have h9 : (q : ℝ) * (k * s - ∑ y ∈ X, (cn H A x y : ℝ)) =
      q * (s * k) - q * ∑ y ∈ X, (cn H A x y : ℝ) := by ring
    rw [h9]; linarith
  · have h2 : ((X \ Ty).card : ℝ) * (η * k) ≤ 2 * (η ^ 2 / 8 * (k : ℝ) ^ 2) + k := by
      refine le_trans ?_ hW
      push_cast
      rw [← nsmul_eq_mul]
      refine (card_nsmul_le_sum (X \ Ty) (fun x => ({y ∈ (X : Set V) | ¬ Md H A I p x y}.ncard : ℝ))
        _ fun x hx => ?_).trans (sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => by positivity)
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      by_contra! h3
      exact hx2 (mem_filter.2 ⟨hx1, h3.le⟩)
    exact untypical_bound hη hk0 (by linarith) h2

end OrderedStarCliques
