import Conjectures.ChenDiameterConjecture.Transport

/-!
# The bound at scale two

For `s = 2` the diameter is at most `2k/c + 1`. The written proof cites this from Chen's paper. The
argument here compares the sums of a Lipschitz function over the neighbours of two vertices `x, z`
at distance two by transport through one common neighbour. The terms at the other `c-1` common
neighbours nearly cancel.
-/

namespace ChenDiameterConjecture

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]

namespace Core

variable {c a : ℕ} (C : Core G 1 c a)
include C

theorem outer_one {x y : V} : outer G 1 x y = (G.neighborFinset x).erase y := by
  have hcn := C.connected
  ext u
  rw [mem_outer hcn, mem_erase, mem_neighborFinset, dist_eq_one_iff_adj, Nat.one_le_iff_ne_zero,
    Ne, hcn.dist_eq_zero_iff, and_comm]
  exact and_congr_left fun _ => ⟨fun h h' => h h'.symm, fun h h' => h h'.symm⟩

/-- For `d(x,z) = 2` the neighbour sums of a function of edge Lipschitz constant one differ by at
most `2(k-c)`. -/
theorem neighbor_sum_le {k : ℕ} (hr : ∀ v, G.degree v = k) (hc2 : 2 ≤ c) (hac : a ≤ c) {f : V → ℝ}
    (hf : ∀ u v, G.Adj u v → |f u - f v| ≤ 1) {x z : V} (hxz : G.dist x z = 2) :
    ∑ u ∈ G.neighborFinset z, f u - ∑ u ∈ G.neighborFinset x, f u ≤ 2 * ((k : ℝ) - c) := by
  have hcn := C.connected
  have hne : x ≠ z := by rintro rfl; rw [SimpleGraph.dist_self] at hxz; omega
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  -- the common neighbours
  set M : Finset V := {y ∈ G.neighborFinset x | G.Adj z y} with hM
  have hMx : ∀ {y}, y ∈ M ↔ G.Adj x y ∧ G.Adj z y := by
    intro y; rw [hM, mem_filter, mem_neighborFinset]
  have hMc : #M = c := by
    rw [← C.count_c z x (by rw [dist_comm]; exact hxz), hM]
    congr 1; exact filter_congr fun y _ => dist_eq_one_iff_adj.symm
  -- the inner transport sums
  set R : V → V → V → ℝ := fun x y u =>
    ∑ v ∈ G.neighborFinset u with G.dist y v = 1 ∧ 1 ≤ G.dist x v, (f v - f u) with hR
  have hRle : ∀ {x y u}, G.Adj x y → G.Adj x u → u ≠ y → |R x y u| ≤ (c : ℝ) - 1 := by
    intro x y u hy hu hne
    have h1 := C.card_row hy (dist_eq_one_iff_adj.mpr hu) (Nat.one_le_iff_ne_zero.mpr (by
      rw [Ne, hcn.dist_eq_zero_iff]; exact hne.symm))
    have h2 : #{v ∈ G.neighborFinset u | G.dist y v = 1 ∧ 1 ≤ G.dist x v} + 1 ≤ c := by
      rw [h1]; split_ifs <;> omega
    have h3 : (#{v ∈ G.neighborFinset u | G.dist y v = 1 ∧ 1 ≤ G.dist x v} : ℝ) + 1 ≤ c := by
      exact_mod_cast h2
    calc _ ≤ ∑ _v ∈ G.neighborFinset u with G.dist y _v = 1 ∧ 1 ≤ G.dist x _v, (1 : ℝ) := by
          refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v hv => ?_)
          rw [mem_filter, mem_neighborFinset] at hv
          exact hf v u hv.1.symm
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul, mul_one]; linarith
  have htr : ∀ {x y}, G.Adj x y → ((c : ℝ) - 1) * ((∑ v ∈ G.neighborFinset y, f v - f x) -
      (∑ u ∈ G.neighborFinset x, f u - f y)) = ∑ u ∈ (G.neighborFinset x).erase y, R x y u := by
    intro x y hxy
    have h := C.transport hxy f
    rw [C.outer_one, C.outer_one, sum_erase_eq_sub (by simpa using hxy.symm),
      sum_erase_eq_sub (by simpa using hxy)] at h
    exact h
  -- split off the common neighbours
  have hsplit : ∀ {x y}, G.Adj x y → (∀ u ∈ M, G.Adj x u) → y ∈ M → ∀ g : V → ℝ,
      ∑ u ∈ (G.neighborFinset x).erase y, g u =
      ∑ u ∈ G.neighborFinset x \ M, g u + ∑ u ∈ M.erase y, g u := by
    intro x y hxy hsub hy g
    rw [← sum_union]
    · refine sum_congr ?_ fun _ _ => rfl
      ext u
      simp only [mem_erase, mem_union, mem_sdiff, mem_neighborFinset]
      constructor
      · rintro ⟨h1, h2⟩
        by_cases h3 : u ∈ M
        · exact Or.inr ⟨h1, h3⟩
        · exact Or.inl ⟨h2, h3⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by rintro rfl; exact h2 hy, h1⟩
        · exact ⟨h1, hsub u h2⟩
    · exact disjoint_sdiff_self_left.mono_right (erase_subset _ _)
  have hcard : ∀ {x}, (∀ u ∈ M, G.Adj x u) → (#(G.neighborFinset x \ M) : ℝ) = k - c := by
    intro x hsub
    rw [card_sdiff_of_subset fun u hu => by simpa using hsub u hu, hMc,
      card_neighborFinset_eq_degree, hr, Nat.cast_sub]
    rw [← hMc, ← hr x, ← card_neighborFinset_eq_degree]
    exact card_le_card fun u hu => by simpa using hsub u hu
  -- on common neighbours the two transports nearly cancel
  have hcancel : ∀ y ∈ M, ∀ u ∈ M.erase y, R x y u - R z y u = f z - f x := by
    intro y hy u hu
    rw [mem_erase] at hu
    obtain ⟨hyx, hyz⟩ := hMx.mp hy
    obtain ⟨hux, huz⟩ := hMx.mp hu.2
    have e : ∀ w, G.Adj w y → G.Adj w u → R w y u =
        ∑ v ∈ G.neighborFinset u with G.Adj y v, (f v - f u) - (f w - f u) := by
      intro w hwy hwu
      rw [hR]
      simp only
      rw [← sum_erase_eq_sub (a := w) (by simp [hwu.symm, hwy.symm])]
      refine sum_congr ?_ fun _ _ => rfl
      ext v
      rw [mem_erase, mem_filter, mem_filter, dist_eq_one_iff_adj, Nat.one_le_iff_ne_zero, Ne,
        hcn.dist_eq_zero_iff]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨fun h => h3 h.symm, h1, h2⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, h3, fun h => h1 h.symm⟩
    rw [e x hyx hux, e z hyz huz]; ring
  have hy : ∀ y ∈ M, ((c : ℝ) - 1) * (∑ u ∈ G.neighborFinset z, f u -
      ∑ u ∈ G.neighborFinset x, f u + (f z - f x)) ≤
      2 * ((k : ℝ) - c) * (c - 1) + (c - 1) * (f z - f x) := by
    intro y hy
    obtain ⟨hyx, hyz⟩ := hMx.mp hy
    have h1 := htr hyx
    have h2 := htr hyz
    rw [hsplit hyx (fun u hu => (hMx.mp hu).1) hy] at h1
    rw [hsplit hyz (fun u hu => (hMx.mp hu).2) hy] at h2
    have h3 : ∑ u ∈ M.erase y, R x y u - ∑ u ∈ M.erase y, R z y u = ((c : ℝ) - 1) * (f z - f x) := by
      rw [← sum_sub_distrib, sum_congr rfl (hcancel y hy), sum_const, nsmul_eq_mul,
        card_erase_of_mem hy, hMc, Nat.cast_sub (by omega), Nat.cast_one]
    have bound : ∀ {x}, G.Adj x y → (∀ u ∈ M, G.Adj x u) →
        |∑ u ∈ G.neighborFinset x \ M, R x y u| ≤ ((k : ℝ) - c) * (c - 1) := by
      intro x hxy hsub
      rw [← hcard hsub, ← nsmul_eq_mul, ← sum_const]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u hu => ?_)
      rw [mem_sdiff, mem_neighborFinset] at hu
      exact hRle hxy hu.1 (by rintro rfl; exact hu.2 hy)
    have h4 := (abs_le.mp (bound hyx fun u hu => (hMx.mp hu).1)).2
    have h5 := (abs_le.mp (bound hyz fun u hu => (hMx.mp hu).2)).1
    linarith
  obtain ⟨y, hyM⟩ := card_pos.mp (by rw [hMc]; omega : 0 < #M)
  have h := hy y hyM
  have hc1 : (0 : ℝ) < (c : ℝ) - 1 := by linarith
  refine le_of_mul_le_mul_left ?_ hc1
  linarith

/-- **Scale two.** In a `k`-regular graph with `s = 2` the diameter is at most `2k/c + 1`. -/
theorem dist_le_scale_two {k : ℕ} (hr : ∀ v, G.degree v = k) (hc2 : 2 ≤ c) (hac : a ≤ c)
    (x y : V) : (G.dist x y : ℝ) ≤ 2 * (k / c) + 1 := by
  have hcn := C.connected
  have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  set f : V → ℝ := fun u => G.dist x u with hf
  have h0 : ∀ u v, G.Adj u v → |f u - f v| ≤ 1 := by
    intro u v huv
    have h1 : (G.dist x v : ℝ) ≤ G.dist x u + 1 := by exact_mod_cast dist_adj_le hcn huv x
    have h2 : (G.dist x u : ℝ) ≤ G.dist x v + 1 := by exact_mod_cast dist_adj_le hcn huv.symm x
    rw [hf, abs_le]; constructor <;> simp only <;> linarith
  have chain : ∀ q : ℕ, ∀ y, G.dist x y = 2 * q →
      ∑ u ∈ G.neighborFinset y, f u ≤ k + 2 * q * ((k : ℝ) - c) := by
    intro q
    induction q with
    | zero =>
      intro y hy
      rw [mul_zero, hcn.dist_eq_zero_iff] at hy
      subst hy
      have : ∑ u ∈ G.neighborFinset x, f u = ∑ _u ∈ G.neighborFinset x, (1 : ℝ) := by
        refine sum_congr rfl fun u hu => ?_
        rw [hf]; simp only
        rw [dist_eq_one_iff_adj.mpr ((mem_neighborFinset _ _ _).mp hu), Nat.cast_one]
      rw [this, sum_const, card_neighborFinset_eq_degree, hr]; simp
    | succ q ih =>
      intro y hy
      obtain ⟨p, hp, hpd⟩ := exists_parent hcn (x := x) (u := y) (by omega)
      obtain ⟨p', hp', hpd'⟩ := exists_parent hcn (x := x) (u := p) (by omega)
      have h1 := ih p' (by omega)
      have h2 : G.dist p' y = 2 := by
        have h3 := hcn.dist_triangle (u := x) (v := p') (w := y)
        have h4 := dist_adj_le hcn hp.symm p'
        rw [dist_eq_one_iff_adj.mpr hp'.symm] at h4
        omega
      have h3 := C.neighbor_sum_le hr hc2 hac h0 h2
      push_cast; linarith
  have even : ∀ q : ℕ, ∀ y, G.dist x y = 2 * q → (G.dist x y : ℝ) ≤ 2 * (k / c) := by
    intro q y hy
    have h1 := chain q y hy
    have h4 : (G.dist x y : ℝ) = 2 * q := by exact_mod_cast hy
    have h2 : (k : ℝ) * (2 * q - 1) ≤ ∑ u ∈ G.neighborFinset y, f u := by
      rw [← hr y, ← card_neighborFinset_eq_degree, ← nsmul_eq_mul, ← sum_const]
      refine sum_le_sum fun u hu => ?_
      have := abs_le.mp (h0 y u ((mem_neighborFinset _ _ _).mp hu))
      have h5 : f y = 2 * q := h4
      linarith [this.2]
    rw [h4, mul_div_assoc', le_div_iff₀ (by linarith)]
    linarith
  rcases Nat.even_or_odd' (G.dist x y) with ⟨q, hq | hq⟩
  · linarith [even q y hq]
  · obtain ⟨p, _, hpd⟩ := exists_parent hcn (x := x) (u := y) (by omega)
    have h1 := even q p (by omega)
    have h2 : (G.dist x p : ℝ) + 1 = G.dist x y := by exact_mod_cast hpd
    linarith

end Core

end ChenDiameterConjecture
