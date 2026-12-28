import Conjectures.FullStarMatching.Rays
import Conjectures.FullStarMatching.Count

/-!
# The upper bound from equality in the linear program

If the two bounds in (5) agree with the linear coefficient, a large extremal system has lines on
its centers, and every double and every triple of centers respects these lines.
-/

namespace FullStarMatching

open Finset
open scoped Classical

set_option linter.unusedSectionVars false

variable {s q : ℕ}

/-- Noncenters representing every part at `a`, all in a triple with `a` and `d`, are impossible. -/
theorem Frame.no_transversal {ι : Type*} [Fintype ι] {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q}
    {Mk : Finset ι} (F : Frame S q c Mk) (a d : Fin s) (u : Fin q → ι) (hc : ∀ j, c a (u j) = j)
    (hu : ∀ j k, j ≠ k → u j ∉ Mk ∨ u k ∉ Mk) (hd : ∀ j, (S.D (u j)).Adj a d) : False := by
  have hinj : Function.Injective fun j => (Sum.inr (u j) : Fin s ⊕ ι) := by
    intro i j h
    have h' : u i = u j := Sum.inr_injective h
    rw [← hc i, ← hc j, h']
  refine F.free.1 a (insert (.inl d) (univ.image fun j => (Sum.inr (u j) : Fin s ⊕ ι))) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_image, coe_univ, Set.image_univ, Set.mem_insert_iff,
      Set.mem_range] at hx hy
    rcases hx with rfl | ⟨i, rfl⟩ <;> rcases hy with rfl | ⟨j, rfl⟩
    · exact absurd rfl hxy
    · exact hd j
    · exact hd i
    · have hij : i ≠ j := fun h => hxy (by rw [h])
      have hne : c a (u i) ≠ c a (u j) := by rw [hc, hc]; exact hij
      rcases hu i j hij with h | h
      · exact F.full a _ _ h hne
      · exact F.full' a _ _ h hne
  · rw [card_insert_of_notMem (by simp), card_image_of_injective _ hinj]
    simp

/-- Two centers with the same letter at `a` do not form a triple with `a`. -/
theorem Frame.no_collinear {ι : Type*} [Fintype ι] {S : Sys (Fin s) ι} {c : Fin s → ι → Fin q}
    {Mk : Finset ι} (F : Frame S q c Mk) (a d e : Fin s) (j₀ : Fin q) (u : Fin q → ι)
    (hc : ∀ j, c a (u j) = j) (hu : ∀ j, u j ∉ Mk) (hd : ∀ j, j ≠ j₀ → (S.D (u j)).Adj a d)
    (he : ∀ j, j ≠ j₀ → (S.D (u j)).Adj a e) (h : ({a, d, e} : Finset (Fin s)) ∈ S.C) : False := by
  have hinj : Function.Injective fun j => (Sum.inr (u j) : Fin s ⊕ ι) := by
    intro i j h
    have h' : u i = u j := Sum.inr_injective h
    rw [← hc i, ← hc j, h']
  have hde := (Sys.triple_ne S.hC h).2.2
  have h' : ({a, e, d} : Finset (Fin s)) ∈ S.C := by rwa [pair_comm e d]
  refine F.free.1 a (insert (.inl d) (insert (.inl e)
    ((univ.erase j₀).image fun j => (Sum.inr (u j) : Fin s ⊕ ι)))) ⟨?_, ?_⟩
  · intro x hx y hy hxy
    simp only [coe_insert, coe_image, Set.mem_insert_iff, Set.mem_image, mem_coe, mem_erase,
      mem_univ, and_true] at hx hy
    rcases hx with rfl | rfl | ⟨i, hi, rfl⟩ <;> rcases hy with rfl | rfl | ⟨j, hj, rfl⟩
    · exact absurd rfl hxy
    · exact (S.linkA_inl a d e).2 h
    · exact hd j hj
    · exact (S.linkA_inl a e d).2 h'
    · exact absurd rfl hxy
    · exact he j hj
    · exact hd i hi
    · exact he i hi
    · refine F.full a _ _ (hu i) ?_
      rw [hc, hc]; exact fun h => hxy (by rw [h])
  · rw [card_insert_of_notMem (by simp [hde]), card_insert_of_notMem (by simp),
      card_image_of_injective _ hinj, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
    have := j₀.pos; omega

/-- Lines on the centers of a large extremal system, when the linear coefficient is maximal. -/
theorem exists_upper (hs : 1 ≤ s) (hq : 2 ≤ q) {m : ℕ} (hm : threshold s q < m)
    (hρ : rho s q = lam q * (s.choose 2 : ℕ))
    (ht : (SimpleGraph.turanNumber s (q - 1) : ℝ) = lam q * (s.choose 2 : ℕ)) :
    ∃ (b : Fin s → Fin s → Fin q) (c : Fin s → Fin m → Fin q) (x : Fin m → ℕ), IsLines b ∧
      (∀ a j, ∃ j' < q - 1, ldeg b a j + 1 = s / (q - 1) + if j' < s % (q - 1) then 1 else 0) ∧
      ∑ i, x i = m ∧ (E s q m : ℝ) ≤ s * (lam q * m ^ 2 / 2) -
        (∑ a, ∑ j, (mg c x a j - m / q) ^ 2) / 2 +
        ∑ i, (x i : ℝ) * ne (wordGraph b fun a => c a i) + (noncol b).card := by
  have hm1 : 400 * s ^ 3 * q ^ 4 ≤ m := by unfold threshold at hm; omega
  have hm3 : peelB s q < m := by unfold threshold at hm; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  obtain ⟨S, c, Mk, x, F, hN, h2, h3, -⟩ := exists_near hs hq hm1
  obtain ⟨g, y, hy, -, hyfree⟩ := hN.exists_dir (Z := univ) hs hq F (fun i hi => absurd (mem_univ i) hi)
    (by rw [h2]; exact hm3)
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hy.pos
  let L : Finset (Fin m) := univ.filter fun i => y i ≠ 0
  have hLM : ∀ i ∈ L, i ∉ Mk := fun i hi h => (mem_filter.1 hi).2 (hy.one i h)
  choose b hb using F.exists_letter L hLM
  have hT : Tight b (fun i => (y i : ℝ) / (q * g)) (fun i a => c a i) S.D := by
    refine ⟨fun i => by positivity, fun i hi => ?_, fun a j => ?_, ?_, ht⟩
    · have hyi : y i ≠ 0 := by rintro h; exact hi (by simp [h])
      have hL : i ∈ L := mem_filter.2 ⟨mem_univ _, hyi⟩
      exact ⟨fun a d h => ⟨h.ne, hb a d i hL h, hb d a i hL h.symm⟩, hyfree i hyi⟩
    · have h1 := hy.mg a j
      rw [mg, ← sum_filter] at h1
      rw [← sum_div, h1]; field_simp
    · have h1 := hy.dbl
      rw [Sys.wd] at h1
      have h4 : ∑ i, (y i : ℝ) / (q * g) * ne (S.D i) = (∑ i, (y i : ℝ) * ne (S.D i)) / (q * g) := by
        rw [sum_div]; exact sum_congr rfl fun i _ => by ring
      rw [h4, h1, hρ]; field_simp
  obtain ⟨hl1, hl2⟩ := hT.lines hs hq
  choose u hu1 hu2 using hT.exists_letter (by omega)
  have huy : ∀ a j, y (u a j) ≠ 0 := fun a j h => hu1 a j (by simp [h])
  have huM : ∀ a j, u a j ∉ Mk := fun a j => hLM _ (mem_filter.2 ⟨mem_univ _, huy a j⟩)
  have hD : ∀ i, S.D i ≤ wordGraph b fun a => c a i := by
    have key : ∀ i a d, (S.D i).Adj a d → c a i ≠ b a d := by
      intro i a d h heq
      refine F.no_transversal a d (fun j => if j = c a i then i else u a j) (fun j => ?_)
        (fun j k hjk => ?_) fun j => ?_
      · by_cases hj : j = c a i
        · simp [hj]
        · simp only [hj, ite_false]; exact hu2 a j
      · by_cases hj : j = c a i
        · have hk : k ≠ c a i := fun h => hjk (hj.trans h.symm)
          right; simp only [hk, ite_false]; exact huM a k
        · left; simp only [hj, ite_false]; exact huM a j
      · by_cases hj : j = c a i
        · simp only [hj, ite_true]; exact h
        · simp only [hj, ite_false]
          rw [hT.adj_iff hs (by omega) (hu1 a j) h.ne, hu2 a j, ← heq]; exact hj
    exact fun i a d h => ⟨h.ne, key i a d h, key i d a h.symm⟩
  have hC : S.C ⊆ noncol b := by
    intro e he
    obtain ⟨a, d, f, -, -, -, rfl⟩ := card_eq_three.1 (S.hC e he)
    obtain ⟨k1, k2, k3⟩ := Sys.triple_ne S.hC he
    rw [mem_noncol hl1]
    refine ⟨k1, k2, fun heq => F.no_collinear a d f (b a d) (u a) (hu2 a) (huM a) ?_ ?_ he⟩
    · intro j hj
      rw [hT.adj_iff hs (by omega) (hu1 a j) k1, hu2 a j]; exact hj
    · intro j hj
      rw [hT.adj_iff hs (by omega) (hu1 a j) k2, hu2 a j, ← heq]; exact hj
  refine ⟨b, c, x, hl1, hl2, h2, ?_⟩
  have hmass : mass x = m := by rw [mass_cast, h2]
  have e1 := F.val_blow (by omega) x hN.one
  rw [h3, hmass] at e1
  have e2 : (0 : ℝ) ≤ Frame.missing S c :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e3 : (S.C.card : ℝ) ≤ (noncol b).card := by exact_mod_cast card_le_card hC
  have e4 : S.wd x ≤ ∑ i, (x i : ℝ) * ne (wordGraph b fun a => c a i) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact_mod_cast ne_le_ne (hD i)
  linarith

/-- The defect of a partition from the Turán number, in integral form. -/
theorem link_deficit (hq : 1 ≤ q) {k h : ℕ} (hh : h < q) (z : Fin q → ℝ)
    (hz : ∑ j, z j = (q * k + h : ℕ)) :
    lam q * ((q * k + h : ℕ) : ℝ) ^ 2 / 2 - (∑ j, (z j - ((q * k + h : ℕ) : ℝ) / q) ^ 2) / 2 =
      SimpleGraph.turanNumber (q * k + h) q - (∑ j, (z j - k) * (z j - k - 1)) / 2 := by
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  rw [turanNumber_real hq k h hh]
  have h1 : ∑ j, (z j - ((q * k + h : ℕ) : ℝ) / q) ^ 2 =
      ∑ j, z j ^ 2 - ((q * k + h : ℕ) : ℝ) ^ 2 / q := by
    have : ∀ j, (z j - ((q * k + h : ℕ) : ℝ) / q) ^ 2 =
        z j ^ 2 - 2 * ((q * k + h : ℕ) : ℝ) / q * z j + (((q * k + h : ℕ) : ℝ) / q) ^ 2 := by
      intro j; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hz]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp; ring
  have h2 : ∑ j, (z j - k) * (z j - k - 1) =
      ∑ j, z j ^ 2 - (2 * k + 1) * ((q * k + h : ℕ) : ℝ) + q * (k * (k + 1)) := by
    have : ∀ j, (z j - k) * (z j - k - 1) = z j ^ 2 - (2 * k + 1) * z j + k * (k + 1) := by
      intro j; ring
    simp only [this, sum_add_distrib, sum_sub_distrib, ← mul_sum, hz]
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [h1, h2]
  push_cast
  field_simp
  ring

end FullStarMatching
