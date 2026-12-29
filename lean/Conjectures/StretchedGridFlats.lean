import Conjectures.StretchedGridFlats.Depth
import Conjectures.StretchedGridFlats.Statements

/-!
# The depth of flats in the stretched grid

This formalizes `results/stretched-grid-flats/PROOF.md`. The depth of a flat `F` in a finite set
`S` is the smallest number of points of `S` in a closed halfspace that contains `F`.

* `depth_stretchedGrid_le` is Theorem 1, the conjecture of Bukh and Nivasch: for `k < d` and
  `ε > 0`, if `m` is large, every `k`-flat in `ℝ ^ d` has depth at most
  `((k + 1) / (k + d + 1) + ε) m ^ d` in the stretched grid with `m ^ d` points.
* `exists_points` is Theorem 2: for every `n` some set of `n` points in `ℝ ^ d` has no `k`-flat of
  depth more than `(k + 1) / (k + d + 1) n + 2 ^ d - 1`, for any `k < d`.
* `centerflat_constant_le`: the constant in the centerflat conjecture is at most
  `(k + 1) / (k + d + 1)`.
* `gluing_lemma` and `exists_family`, in the file `Statements`, are Lemma 3 and Proposition 4, over
  an arbitrary ordered field.

The proof keeps the induction and the gluing of the written proof. It replaces residue fields and
Tarski's theorem by explicit margins that lie in given convex subrings.
-/

namespace StretchedGridFlats

open Finset Module Filter

/-- The scales `K₁ = 2 d` and `K_{b+1} = K_b ^ m` of the stretched grid, indexed from `0`. -/
def gridScale (d m : ℕ) : ℕ → ℕ
  | 0 => 2 * d
  | b + 1 => gridScale d m b ^ m

/-- The point `(K₁ ^ a₁, …, K_d ^ a_d)`. -/
def gridPoint (d m : ℕ) (a : Fin d → Fin m) : Fin d → ℝ :=
  fun b => (gridScale d m b : ℝ) ^ (a b : ℕ)

open Classical in
/-- The stretched grid of Bukh, Matoušek and Nivasch with `m` values for each coordinate. -/
noncomputable def stretchedGrid (d m : ℕ) : Finset (Fin d → ℝ) :=
  univ.image (gridPoint d m)

lemma two_le_gridScale {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) (b : ℕ) : 2 ≤ gridScale d m b := by
  induction b with
  | zero => simp only [gridScale]; omega
  | succ b ih =>
    simp only [gridScale]
    calc 2 ≤ gridScale d m b := ih
      _ = gridScale d m b ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right (by omega) hm

lemma gridPoint_injective {d m : ℕ} : Function.Injective (gridPoint d m) := by
  intro a a' h
  funext b
  have h1 : 2 ≤ gridScale d m b :=
    two_le_gridScale (by have := b.2; omega) (by have := (a b).2; omega) b
  have h2 := congrFun h b
  simp only [gridPoint] at h2
  exact Fin.ext (Nat.pow_right_injective h1 (by exact_mod_cast h2))

/-- The stretched grid has `m ^ d` points. -/
theorem card_stretchedGrid (d m : ℕ) : #(stretchedGrid d m) = m ^ d := by
  classical
  rw [stretchedGrid, card_image_of_injective _ gridPoint_injective]
  simp

/-- The number of grid points with one exponent close to `a0`. -/
lemma card_slab {d m : ℕ} (b : Fin d) (a0 L : ℕ) :
    #{a : Fin d → Fin m | a0 ≤ (a b : ℕ) + L ∧ (a b : ℕ) ≤ a0 + L} ≤
      (2 * L + 1) * m ^ (d - 1) := by
  classical
  set T : Finset (Fin m) := {x | a0 ≤ (x : ℕ) + L ∧ (x : ℕ) ≤ a0 + L} with hT
  have h1 : ({a : Fin d → Fin m | a0 ≤ (a b : ℕ) + L ∧ (a b : ℕ) ≤ a0 + L} : Finset _) ⊆
      Fintype.piFinset fun i => if i = b then T else univ := by
    intro a ha
    rw [mem_filter] at ha
    refine Fintype.mem_piFinset.2 fun i => ?_
    split_ifs with hi
    · rw [hi, hT, mem_filter]
      exact ⟨mem_univ _, ha.2⟩
    · exact mem_univ _
  have h2 : #T ≤ 2 * L + 1 := by
    have : #T ≤ #(Icc (a0 - L) (a0 + L)) := by
      refine card_le_card_of_injOn (fun x => (x : ℕ)) (fun x hx => ?_) fun x _ y _ h => Fin.ext h
      have := (mem_filter.1 hx).2
      simp only [coe_Icc, Set.mem_Icc]
      omega
    rw [Nat.card_Icc] at this
    omega
  refine (card_le_card h1).trans ?_
  rw [Fintype.card_piFinset, ← mul_prod_erase univ _ (mem_univ b), ite_eq_left rfl]
  refine Nat.mul_le_mul h2 (le_of_eq ?_)
  rw [prod_congr rfl fun i hi => by rw [ite_eq_right (ne_of_mem_erase hi)]]
  simp

/-- If two powers of `g ≥ 2` have a quotient of at most `g ^ N`, the exponents differ by at most
`N`. -/
lemma exponent_le {g : ℝ} (hg : 2 ≤ g) {a a' N : ℕ} (h : g ^ a / g ^ a' ≤ g ^ N) : a ≤ a' + N := by
  have h0 : 0 < g ^ a' := by positivity
  rw [div_le_iff₀ h0, ← pow_add] at h
  have := (pow_le_pow_iff_right₀ (by linarith : 1 < g)).1 h
  omega

/-- **Theorem 1.** For every `ε > 0` and all large `m`, every `k`-flat in `ℝ ^ d` has depth at most
`((k + 1) / (k + d + 1) + ε) m ^ d` in the stretched grid with `m ^ d` points. -/
theorem depth_stretchedGrid_le {d k : ℕ} (hk : k < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth (stretchedGrid d m) F : ℝ) ≤ ((k + 1 : ℝ) / (k + d + 1) + ε) * (m : ℝ) ^ d := by
  classical
  have hd : 1 ≤ d := by omega
  -- the slabs have half-width `m / q`
  obtain ⟨q, hq⟩ := exists_nat_gt (2 ^ d * 4 / ε)
  have hq0 : (0 : ℝ) < q := lt_of_le_of_lt (by positivity) hq
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hqε : 2 ^ d * 4 / (q : ℝ) ≤ ε := by
    rw [div_le_iff₀ hq0]
    rw [div_lt_iff₀ hε] at hq
    linarith
  have h1 : ∀ᶠ m in atTop, 1 ≤ m := eventually_ge_atTop 1
  have h2le : ∀ b, ∀ᶠ m in atTop, (2 : ℝ) ≤ gridScale d m b := fun b => h1.mono fun m hm => by
    exact_mod_cast two_le_gridScale hd hm b
  have hmain := eventually_shallow hk (η := fun b m => (gridScale d m b : ℝ))
    (Y := fun b m => {y | ∃ a < m, y = (gridScale d m b : ℝ) ^ a}) h2le
    (fun b N => by
      filter_upwards [h2le b, eventually_gt_atTop N] with m h2 hN
      simp only [gridScale]
      push_cast
      exact pow_lt_pow_right₀ (by linarith) hN)
    (fun b _ => by
      filter_upwards [h2le b] with m h2
      rintro _ ⟨a, _, rfl⟩
      exact one_le_pow₀ (by linarith))
    (fun b _ => ⟨1, by
      filter_upwards [h2le b] with m h2
      rintro _ ⟨a, ha, rfl⟩
      simp only [gridScale, pow_one]
      push_cast
      exact pow_le_pow_right₀ (by linarith) ha.le⟩)
    (stretchedGrid d) (fun m x hx b => by
      obtain ⟨a, _, rfl⟩ := mem_image.1 hx
      exact ⟨a b, (a b).2, rfl⟩)
    (fun m => ε * (m : ℝ) ^ d) (by
      intro U hU E hE hEY
      set slab : ℕ → ℕ × (ℕ → ℝ) → Finset (Fin d → ℝ) := fun m e =>
        if h : e.1 < d ∧ ∃ a < m, e.2 m = (gridScale d m e.1 : ℝ) ^ a then
          (univ.filter fun a : Fin d → Fin m => h.2.choose ≤ (a ⟨e.1, h.1⟩ : ℕ) + m / q ∧
            (a ⟨e.1, h.1⟩ : ℕ) ≤ h.2.choose + m / q).image (gridPoint d m) else ∅ with hslab
      refine ⟨fun m => E.biUnion (slab m), ?_, ?_⟩
      · filter_upwards [hU (eventually_ge_atTop q)] with m hm
        have h3 : #(E.biUnion (slab m)) ≤ 2 ^ d * ((2 * (m / q) + 1) * m ^ (d - 1)) := by
          refine (card_biUnion_le_card_mul _ _ _ fun e _ => ?_).trans
            (Nat.mul_le_mul_right _ (hE.trans (Nat.sub_le _ _)))
          simp only [hslab]
          split_ifs with h
          · exact card_image_le.trans (card_slab _ _ _)
          · simp
        have h4 : ((m / q : ℕ) : ℝ) ≤ m / q := by
          rw [le_div_iff₀ hq0]; exact_mod_cast Nat.div_mul_le_self m q
        have h5 : (1 : ℝ) ≤ m / q := by
          rw [le_div_iff₀ hq0, one_mul]; exact_mod_cast hm
        have h6 : (m : ℝ) ^ d = m * (m : ℝ) ^ (d - 1) := by
          rw [← pow_succ']; congr 1; omega
        calc (#(E.biUnion (slab m)) : ℝ) ≤ 2 ^ d * ((2 * (m / q : ℕ) + 1) * (m : ℝ) ^ (d - 1)) := by
              exact_mod_cast h3
          _ ≤ 2 ^ d * ((4 * (m / q : ℝ)) * (m : ℝ) ^ (d - 1)) := by gcongr; linarith
          _ = 2 ^ d * 4 / (q : ℝ) * (m : ℝ) ^ d := by rw [h6]; ring
          _ ≤ _ := by gcongr
      · intro e he hed N
        filter_upwards [(hEY e he).2, hU (h2le e.1), hU (eventually_ge_atTop (N * q))]
          with m hY h2 hm x hx hxB hnear
        refine hxB (mem_biUnion.2 ⟨e, he, ?_⟩)
        have hN : N ≤ m / q := (Nat.le_div_iff_mul_le hq0').2 hm
        obtain ⟨a, _, rfl⟩ := mem_image.1 hx
        have h : e.1 < d ∧ ∃ a < m, e.2 m = (gridScale d m e.1 : ℝ) ^ a := ⟨hed, hY⟩
        have hch := h.2.choose_spec.2
        simp only [hslab]
        rw [dite_eq_left h]
        refine mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, ?_⟩)
        rw [hch] at hnear
        have h3 := exponent_le h2 hnear.1
        have h4 := exponent_le h2 hnear.2
        omega)
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1 hmain
  refine ⟨m₀, fun m hm F hF => (hm₀ m hm F hF).trans (le_of_eq ?_)⟩
  rw [card_stretchedGrid]
  push_cast
  ring

/-- The scales of the stretched diagonal. -/
def diagScale (j : ℕ) : ℕ → ℕ
  | 0 => 2
  | b + 1 => diagScale j b ^ (j + 1)

lemma two_le_diagScale (j b : ℕ) : 2 ≤ diagScale j b := by
  induction b with
  | zero => simp [diagScale]
  | succ b ih =>
    simp only [diagScale]
    exact ih.trans (Nat.le_self_pow (by omega) _)

/-- The points of the stretched diagonal. -/
def diagPoint (d j a : ℕ) : Fin d → ℝ := fun b => (diagScale j (b + 1) : ℝ) ^ a

open Classical in
/-- The first `n` points of the stretched diagonal. -/
noncomputable def diagonal (d n j : ℕ) : Finset (Fin d → ℝ) := (range n).image (diagPoint d j)

lemma diagPoint_injective {d : ℕ} (hd : 1 ≤ d) (j : ℕ) : Function.Injective (diagPoint d j) := by
  intro a a' h
  have h2 := congrFun h ⟨0, hd⟩
  simp only [diagPoint] at h2
  exact Nat.pow_right_injective (two_le_diagScale j _) (by exact_mod_cast h2)

lemma card_diagonal {d : ℕ} (hd : 1 ≤ d) (n j : ℕ) : #(diagonal d n j) = n := by
  classical
  rw [diagonal, card_image_of_injective _ (diagPoint_injective hd j), card_range]

lemma eventually_depth_diagonal_le {d k : ℕ} (hk : k < d) (n : ℕ) :
    ∀ᶠ j in atTop, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth (diagonal d n j) F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * n + (2 ^ d - 1) := by
  classical
  have hd : 1 ≤ d := by omega
  have h2le : ∀ b j, (2 : ℝ) ≤ diagScale j b := fun b j => by exact_mod_cast two_le_diagScale j b
  have hgrow : ∀ b N : ℕ, ∀ᶠ j in atTop, (diagScale j b : ℝ) ^ N < diagScale j (b + 1) :=
    fun b N => by
      filter_upwards [eventually_ge_atTop N] with j hN
      simp only [diagScale]
      push_cast
      exact pow_lt_pow_right₀ (by linarith [h2le b j]) (by omega)
  have hmain := eventually_shallow hk (η := fun b j => (diagScale j b : ℝ))
    (Y := fun b j => {y | ∃ a < n, y = (diagScale j (b + 1) : ℝ) ^ a})
    (fun b => Eventually.of_forall (h2le b)) hgrow
    (fun b _ => Eventually.of_forall fun j => by
      rintro _ ⟨a, _, rfl⟩
      exact one_le_pow₀ (by linarith [h2le (b + 1) j]))
    (fun b _ => ⟨n, Eventually.of_forall fun j => by
      rintro _ ⟨a, ha, rfl⟩
      exact pow_le_pow_right₀ (by linarith [h2le (b + 1) j]) ha.le⟩)
    (diagonal d n) (fun j x hx b => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
      exact ⟨a, mem_range.1 ha, rfl⟩)
    (fun _ => 2 ^ d - 1) (by
      intro U hU E hE hEY
      refine ⟨fun j => E.biUnion fun e => (diagonal d n j).filter fun x =>
        ∃ h : e.1 < d, x ⟨e.1, h⟩ = e.2 j, Eventually.of_forall fun j => ?_, ?_⟩
      · have h3 : #(E.biUnion fun e => (diagonal d n j).filter fun x =>
            ∃ h : e.1 < d, x ⟨e.1, h⟩ = e.2 j) ≤ 2 ^ d - 1 := by
          refine (card_biUnion_le_card_mul _ _ 1 fun e _ => ?_).trans (by simpa using hE)
          refine card_le_one.2 fun x hx y hy => ?_
          obtain ⟨hx, h, hx'⟩ := mem_filter.1 hx
          obtain ⟨hy, h', hy'⟩ := mem_filter.1 hy
          obtain ⟨a, _, rfl⟩ := mem_image.1 hx
          obtain ⟨a', _, rfl⟩ := mem_image.1 hy
          congr 1
          refine Nat.pow_right_injective (two_le_diagScale j (e.1 + 1)) ?_
          have := hx'.trans hy'.symm
          simp only [diagPoint] at this
          exact_mod_cast this
        have h4 : ((2 ^ d - 1 : ℕ) : ℝ) = 2 ^ d - 1 := by
          rw [Nat.cast_sub Nat.one_le_two_pow]; simp
        rw [← h4]
        exact_mod_cast h3
      · intro e he hed N
        filter_upwards [(hEY e he).2, hU (hgrow e.1 N)] with j hY hg x hx hxB hnear
        obtain ⟨a', _, hY⟩ := hY
        have hx0 := hx
        obtain ⟨a, _, rfl⟩ := mem_image.1 hx
        have hne : a ≠ a' := by
          rintro rfl
          exact hxB (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨hx0, hed, hY.symm⟩⟩)
        rw [hY] at hnear
        simp only [diagPoint] at hnear
        have h2 := h2le (e.1 + 1) j
        have key : ∀ a a' : ℕ, a < a' →
            ¬ (diagScale j (e.1 + 1) : ℝ) ^ a' / (diagScale j (e.1 + 1) : ℝ) ^ a ≤
              (diagScale j e.1 : ℝ) ^ N := by
          intro a a' haa hcon
          rw [div_le_iff₀ (by positivity)] at hcon
          have h3 : (diagScale j (e.1 + 1) : ℝ) ^ (a + 1) ≤ (diagScale j (e.1 + 1) : ℝ) ^ a' :=
            pow_le_pow_right₀ (by linarith) haa
          rw [pow_succ'] at h3
          have h4 := le_of_mul_le_mul_right (h3.trans hcon) (by positivity)
          exact absurd h4 (not_le.2 hg)
        rcases lt_or_gt_of_ne hne with h | h
        · exact key a a' h hnear.2
        · exact key a' a h hnear.1)
  filter_upwards [hmain] with j hj F hF
  have := hj F hF
  rwa [card_diagonal hd] at this

/-- **Theorem 2.** For every `n` there is a set of `n` points in `ℝ ^ d` in which every `k`-flat,
for every `k < d`, has depth at most `(k + 1) / (k + d + 1) n + 2 ^ d - 1`. -/
theorem exists_points {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    ∃ S : Finset (Fin d → ℝ), #S = n ∧ ∀ k < d, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F →
      (depth S F : ℝ) ≤ (k + 1 : ℝ) / (k + d + 1) * n + (2 ^ d - 1) := by
  have h : ∀ᶠ j in atTop, ∀ k : Fin d, ∀ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat (k : ℕ) F →
      (depth (diagonal d n j) F : ℝ) ≤ ((k : ℕ) + 1 : ℝ) / ((k : ℕ) + d + 1) * n + (2 ^ d - 1) :=
    eventually_all.2 fun k => eventually_depth_diagonal_le k.2 n
  obtain ⟨j, hj⟩ := h.exists
  exact ⟨diagonal d n j, card_diagonal hd n j, fun k hk F hF => hj ⟨k, hk⟩ F hF⟩

open Finset Module Filter

/-- The constant in the centerflat conjecture cannot be larger than `(k + 1) / (k + d + 1)`: if for
some constants `c` and `C` every finite set of `n` points in `ℝ ^ d` has a `k`-flat of depth at
least `c n - C`, then `c ≤ (k + 1) / (k + d + 1)`. -/
theorem centerflat_constant_le {d k : ℕ} (hk : k < d) {c C : ℝ}
    (h : ∀ S : Finset (Fin d → ℝ), ∃ F : AffineSubspace ℝ (Fin d → ℝ), IsFlat k F ∧
      c * #S - C ≤ depth S F) : c ≤ (k + 1 : ℝ) / (k + d + 1) := by
  by_contra hcon
  rw [not_le, ← sub_pos] at hcon
  obtain ⟨n, hn⟩ := exists_nat_gt ((C + (2 ^ d - 1)) / (c - (k + 1 : ℝ) / (k + d + 1)))
  rw [div_lt_iff₀ hcon] at hn
  obtain ⟨S, hS, hSF⟩ := exists_points (by omega : 1 ≤ d) n
  obtain ⟨F, hF, hcF⟩ := h S
  have h1 := hSF k hk F hF
  rw [hS] at hcF
  linarith

end StretchedGridFlats
