import Conjectures.HindmanStraussLargeness.Ideals

/-!
# Quasi-central sets under layered matrices

Suppose the rows of a rational matrix have ranks such that, for each rank, some nonnegative input
gives one on the rows of this rank and zero on the rows of larger rank. If all members of an
idempotent ultrafilter `p` on the positive integers are piecewise syndetic, then the preimage of
each member of `p` is piecewise syndetic. The ranks are treated one after the other, starting with
the largest one. The Hales–Jewett theorem gives, for almost all inputs of the later rows, a common
shift into the set of returns to a minimal left ideal. A limit of the shifted inputs is then lifted
to the smallest ideal.
-/

open Finset Filter Matrix
open scoped Classical

namespace HindmanStraussLargeness

open HindmanStraussDensityJ (IsPiecewiseSyndetic mem_add toZ exists_subsums multiples_mem_pi
  mem_solPNat_iff subsums)
open HLSConsecutiveTriples (IsMinimalIdempotent exists_minimalIdempotent castHom isGood_map)
open EssentialCrMatrixPreimages (Regular Essential im im_apply solPNat multiples_mem
  exists_denominator essential_sol)

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

variable {ι κ : Type} [Fintype κ]

/-! ### Maps between the semigroups -/

omit [Fintype κ] in
theorem toZ_apply (z : κ → ℕ+) (j : κ) : toZ z j = ((z j : ℕ) : ℤ) := rfl

omit [Fintype κ] in
theorem toZ_add (x y : κ → ℕ+) : toZ (x + y) = toZ x + toZ y :=
  funext fun j => by simp [toZ_apply]

/-- An ultrafilter that contains the range of an injective map is the image of an ultrafilter. -/
theorem exists_map_eq {α β : Type*} {f : α → β} (hf : Function.Injective f) {u : Ultrafilter β}
    (h : Set.range f ∈ u) : ∃ v : Ultrafilter α, v.map f = u :=
  ⟨u.comap hf h, Ultrafilter.coe_inj.1 (by
    rw [Ultrafilter.coe_map, Ultrafilter.coe_comap]; exact map_comap_of_mem h)⟩

/-- Multiplication by `c`, from the positive integers to the integers. -/
def mulHom (c : ℕ) : ℕ+ →ₙ+ ℤ where
  toFun n := c * (n : ℕ)
  map_add' a b := by push_cast; ring

theorem mulHom_apply (c : ℕ) (n : ℕ+) : mulHom c n = c * (n : ℕ) := rfl

theorem mulHom_injective {c : ℕ} (hc : 0 < c) : Function.Injective (mulHom c) := fun a b h => by
  have h1 : (c : ℤ) ≠ 0 := by exact_mod_cast hc.ne'
  exact PNat.coe_injective (by exact_mod_cast mul_left_cancel₀ h1 h)

theorem map_mulHom_mem {c : ℕ} (hc : 0 < c) {q : Ultrafilter ℕ+}
    (hq : q ∈ smallestIdeal (Ultrafilter ℕ+)) :
    q.map (mulHom c) ∈ smallestIdeal (Ultrafilter ℤ) := by
  obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
  obtain ⟨v, hv⟩ := exists_map_eq (mulHom_injective hc) (u := p.map castHom) (by
    change {n : ℕ+ | castHom n ∈ Set.range (mulHom c)} ∈ p
    refine mem_of_superset (multiples_mem hp.1 c hc) ?_
    rintro n ⟨k, hk⟩
    change ((n : ℕ) : ℤ) = c * k at hk
    have hn : (0 : ℤ) < c * k := by rw [← hk]; exact Int.natCast_pos.2 n.pos
    have hk0 : 0 < k := pos_of_mul_pos_right hn (Int.natCast_nonneg c)
    refine ⟨⟨k.toNat, by omega⟩, ?_⟩
    change (c : ℤ) * (k.toNat : ℤ) = ((n : ℕ) : ℤ)
    rw [Int.toNat_of_nonneg hk0.le, ← hk])
  refine map_smallestIdeal (mulHom c) (v := v) ?_ hq
  rw [hv]
  exact mem_smallestIdeal.2 (isGood_map hp).min

/-- An integral linear form on the vectors of positive integers. -/
def form (a : (κ → ℤ) →+ ℤ) : (κ → ℕ+) →ₙ+ ℤ where
  toFun z := a (toZ z)
  map_add' x y := by
    rw [toZ_add, map_add]

omit [Fintype κ] in
theorem form_apply (a : (κ → ℤ) →+ ℤ) (z : κ → ℕ+) : form a z = a (toZ z) := rfl

/-- The vector `z + m h`. -/
def adv (h : κ → ℕ) (z : κ → ℕ+) (m : ℕ) : κ → ℕ+ := fun j => ⟨z j + m * h j, by
  have := (z j).pos; omega⟩

omit [Fintype κ] in
theorem form_adv (a : (κ → ℤ) →+ ℤ) (h : κ → ℕ) (z : κ → ℕ+) (m : ℕ) :
    form a (adv h z m) = form a z + m * a fun j => (h j : ℤ) := by
  have h1 : toZ (adv h z m) = toZ z + m • fun j => (h j : ℤ) := funext fun j => by
    simp [toZ_apply, adv]
  rw [form_apply, h1, map_add, map_nsmul, nsmul_eq_mul, form_apply]

omit [Fintype κ] in
/-- The image of a line of inputs under a linear form. -/
theorem map_adv (a : (κ → ℤ) →+ ℤ) {h : κ → ℕ} {c : ℕ} (hc : a (fun j => (h j : ℤ)) = c)
    (z : κ → ℕ+) (n : ℕ) (r : Ultrafilter ℕ+) :
    (r.map fun x : ℕ+ => adv h z (n + x)).map (form a) =
      pure (form a z + c * n) + r.map (mulHom c) := by
  refine Ultrafilter.coe_inj.1 (Filter.ext fun B => ?_)
  change {x : ℕ+ | form a (adv h z (n + x)) ∈ B} ∈ r ↔
    {x : ℕ+ | form a z + c * n + mulHom c x ∈ B} ∈ r
  have : ∀ x : ℕ+, form a (adv h z (n + x)) = form a z + c * n + mulHom c x := fun x => by
    rw [form_adv, hc, mulHom_apply]; push_cast; ring
  simp only [this]

omit [Fintype κ] in
/-- **Formula (2).** A linear form that is positive in some nonnegative direction sends the smallest
ideal to the smallest ideal. -/
theorem map_form_mem (a : (κ → ℤ) →+ ℤ) {h : κ → ℕ} {c : ℕ} (hc0 : 0 < c)
    (hc : a (fun j => (h j : ℤ)) = c) {q : Ultrafilter (κ → ℕ+)}
    (hq : q ∈ smallestIdeal (Ultrafilter (κ → ℕ+))) :
    q.map (form a) ∈ smallestIdeal (Ultrafilter ℤ) := by
  obtain ⟨p, hp, -⟩ := exists_minimalIdempotent (pure (1 : ℕ+))
  refine map_smallestIdeal (form a) (v := p.map fun x : ℕ+ => adv h 1 (0 + x)) ?_ hq
  rw [map_adv a hc]
  exact smallestIdeal_add_left _ (map_mulHom_mem hc0 (mem_smallestIdeal_of_minimal hp))

/-! ### Common returns -/

/-- For almost all `z` along an idempotent the numbers `a i z` have a common shift into the set of
returns of `r` to `E`. -/
theorem common_return {α : Type} [Finite α] (a : α → (κ → ℤ) →+ ℤ) {c : ℕ} (hc : 0 < c)
    {r : Ultrafilter ℤ} (hr : r ∈ smallestIdeal (Ultrafilter ℤ)) {E : Set ℤ} (hE : E ∈ r)
    (hEc : ∀ x ∈ E, (c : ℤ) ∣ x) {q : Ultrafilter (κ → ℕ+)} (hq : q + q = q) :
    {z | ∃ n : ℕ+, ∀ i, {x | form (a i) z + c * (n : ℕ) + x ∈ E} ∈ r} ∈ q := by
  have := Fintype.ofFinite α
  by_contra hcon
  rw [← Ultrafilter.compl_mem_iff_notMem] at hcon
  set W := {z | ∃ n : ℕ+, ∀ i, {x | form (a i) z + c * (n : ℕ) + x ∈ E} ∈ r}
  -- finitely many shifts return
  obtain ⟨G, hG⟩ := HindmanStraussDensityJ.exists_finite_cover (M := ℤ)
    (S := fun t => {f | {x | t + (f + x) ∈ E} ∈ r}) fun v => by
      obtain ⟨u, hu⟩ := mem_smallestIdeal.1 hr v
      rw [← hu] at hE
      exact u.nonempty_of_mem hE
  obtain ⟨σ, _, hσ⟩ := Combinatorics.Line.exists_mono_in_high_dimension α G
  -- vectors with all sums in the complement of `W`
  obtain ⟨y', hy'⟩ := exists_subsums (q := q.map toZ) (by
    refine Eq.trans ?_ (congrArg (Ultrafilter.map toZ) hq)
    refine Ultrafilter.coe_inj.1 (Filter.ext fun B => ?_)
    change {x | {y | toZ x + toZ y ∈ B} ∈ q} ∈ q ↔ {x | {y | toZ (x + y) ∈ B} ∈ q} ∈ q
    simp only [toZ_add]) (Fintype.card σ)
    (toZ '' (Wᶜ ∩ {z | ∀ j, c ∣ (z j : ℕ)}))
    (show toZ ⁻¹' (toZ '' (Wᶜ ∩ {z | ∀ j, c ∣ (z j : ℕ)})) ∈ q from
      mem_of_superset (inter_mem hcon (multiples_mem_pi hq hc)) (Set.subset_preimage_image _ _))
  let y : σ → κ → ℤ := fun s => y' (Fintype.equivFin σ s)
  have hy : ∀ J : Finset σ, J.Nonempty →
      ∑ s ∈ J, y s ∈ toZ '' (Wᶜ ∩ {z | ∀ j, c ∣ (z j : ℕ)}) := fun J hJ => by
    have := hy' (J.map (Fintype.equivFin σ).toEmbedding) hJ.map
    rwa [sum_map] at this
  have hyc : ∀ s i, (c : ℤ) ∣ a i (y s) := fun s i => by
    obtain ⟨z, ⟨-, hz⟩, h1⟩ := hy {s} (singleton_nonempty s)
    rw [sum_singleton] at h1
    choose k hk using hz
    have h2 : y s = c • fun j => (k j : ℤ) := by
      rw [← h1]; funext j; simp [toZ_apply, hk j]
    rw [h2, map_nsmul, nsmul_eq_mul]
    exact dvd_mul_right _ _
  let B : ℤ := ∑ s, ∑ i, |a i (y s)| + ∑ g ∈ G, |g| + 1
  choose t ht hS using hG
  obtain ⟨l, ⟨g, hg⟩, hl⟩ := hσ fun w => ⟨t (c * B + ∑ s, a (w s) (y s)), ht _⟩
  let J : Finset σ := univ.filter fun s => l.idxFun s = none
  have hJ : J.Nonempty := by
    obtain ⟨s, hs⟩ := l.proper
    exact ⟨s, mem_filter.2 ⟨mem_univ _, hs⟩⟩
  obtain ⟨z, ⟨hzW, -⟩, hz⟩ := hy J hJ
  refine hzW ?_
  rcases isEmpty_or_nonempty α with hα | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun i => hα.elim i⟩
  let b : ℤ := ∑ s ∈ univ.filter (fun s => ¬ l.idxFun s = none), a (l i₀ s) (y s)
  have hsum : ∀ i, ∑ s, a (l i s) (y s) = form (a i) z + b := fun i => by
    rw [← sum_filter_add_sum_filter_not univ fun s => l.idxFun s = none, form_apply, hz, map_sum]
    congr 1
    · refine sum_congr rfl fun s hs => ?_
      rw [l.apply_none i s (mem_filter.1 hs).2]
    · refine sum_congr rfl fun s hs => ?_
      obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hs).2
      rw [l.apply_some hk, l.apply_some hk]
  have hret : ∀ i, {x | form (a i) z + (c * B + b + g) + x ∈ E} ∈ r := fun i => by
    have h1 := hS (c * B + ∑ s, a (l i s) (y s))
    have h2 : t (c * B + ∑ s, a (l i s) (y s)) = g := congrArg Subtype.val (hl i)
    rw [h2] at h1
    refine mem_of_superset h1 fun x hx => ?_
    change g + (c * B + ∑ s, a (l i s) (y s) + x) ∈ E at hx
    change form (a i) z + (c * B + b + g) + x ∈ E
    rw [hsum] at hx
    convert hx using 1
    ring
  have hb : (c : ℤ) ∣ b := dvd_sum fun s _ => hyc _ _
  have hza : (c : ℤ) ∣ form (a i₀) z := by
    rw [form_apply, hz, map_sum]
    exact dvd_sum fun s _ => hyc _ _
  have hgc : (c : ℤ) ∣ g := by
    obtain ⟨x, hx, hxE⟩ := r.nonempty_of_mem (inter_mem (hret i₀) hE)
    have h1 := hEc _ hx
    have h2 := (Int.dvd_add_left (hEc _ hxE)).1 h1
    have h3 := (Int.dvd_add_right hza).1 h2
    exact (Int.dvd_add_right (dvd_add (dvd_mul_right _ _) hb)).1 h3
  obtain ⟨k, hk⟩ : (c : ℤ) ∣ c * B + b + g := dvd_add (dvd_add (dvd_mul_right _ _) hb) hgc
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hbB : -∑ s, ∑ i, |a i (y s)| ≤ b := by
    refine neg_le_of_neg_le ((neg_le_abs b).trans ((abs_sum_le_sum_abs _ _).trans ?_))
    refine (sum_le_sum fun s _ => single_le_sum (f := fun i => |a i (y s)|)
      (fun i _ => abs_nonneg _) (mem_univ (l i₀ s))).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun s _ _ => sum_nonneg fun i _ => abs_nonneg _
  have hgB : -∑ g ∈ G, |g| ≤ (g : ℤ) := neg_le_of_neg_le ((neg_le_abs _).trans
    (single_le_sum (f := fun g : ℤ => |g|) (fun i _ => abs_nonneg _) hg))
  have hB0 : 0 ≤ B := by positivity
  have hk0 : 0 < (c : ℤ) * k := by
    rw [← hk]
    have : B ≤ c * B := le_mul_of_one_le_left hB0 hc1
    simp only [B] at this ⊢
    linarith
  have hk1 : 0 < k := pos_of_mul_pos_right hk0 (by omega)
  refine ⟨⟨k.toNat, by omega⟩, fun i => ?_⟩
  have h1 := hret i
  rw [hk] at h1
  rwa [PNat.mk_coe, Int.toNat_of_nonneg hk1.le]

/-! ### The induction over the ranks -/

/-- The rows of rank at least `l`. -/
def upper (A : Matrix ι κ ℚ) (ρ : ι → ℕ) (l : ℕ) : Matrix {i // l ≤ ρ i} κ ℚ := fun i => A i

/-- The preimages of the members of an idempotent with piecewise syndetic members, for the rows of
rank at least `l`. -/
theorem piecewiseSyndetic_upper [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A *ᵥ g l) i = 1) ∧ (l < ρ i → (A *ᵥ g l) i = 0))
    {m : ℕ} (hm : ∀ i, ρ i < m) {p : Ultrafilter ℕ+} (hp : p + p = p)
    (hpK : ∀ P ∈ p, IsPiecewiseSyndetic P) (n : ℕ) : ∀ l, m ≤ l + n → ∀ P ∈ p,
      IsPiecewiseSyndetic (solPNat (upper A ρ l) P) := by
  induction n with
  | zero =>
    intro l hl P _
    obtain ⟨u, hu, -⟩ := exists_minimalIdempotent (pure (1 : κ → ℕ+))
    refine isPiecewiseSyndetic_iff.2 ⟨u, mem_smallestIdeal_of_minimal hu, ?_⟩
    exact mem_of_superset univ_mem fun z _ i => absurd (hm i.1) (by have := i.2; omega)
  | succ n ih =>
    intro l hl P hP
    -- integral rows and integral directions
    obtain ⟨d, hd, hA⟩ := exists_denominator fun q : ι × κ => A q.1 q.2
    choose M hM using fun i j => hA (i, j)
    let a : ι → (κ → ℤ) →+ ℤ := fun i =>
      { toFun := fun z => ∑ j, M i j * z j
        map_zero' := by simp
        map_add' := fun x y => by simp [mul_add, sum_add_distrib] }
    have ha : ∀ i z, ((a i z : ℤ) : ℚ) = d * im A z i := fun i z => by
      change ((∑ j, M i j * z j : ℤ) : ℚ) = d * ∑ j, A i j * (z j : ℚ)
      push_cast
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [← hM]; ring
    have hdir : ∀ l, ∃ (h : κ → ℕ) (c : ℕ), 0 < c ∧
        (∀ i, ρ i = l → a i (fun j => (h j : ℤ)) = c) ∧
        ∀ i, l < ρ i → a i (fun j => (h j : ℤ)) = 0 := fun l => by
      obtain ⟨e, he, h1⟩ := exists_denominator (g l)
      choose h h2 using h1
      have h3 : ∀ j, 0 ≤ h j := fun j => by
        have : (0 : ℚ) ≤ h j := by rw [← h2]; exact mul_nonneg (Nat.cast_nonneg _) (hg l j)
        exact_mod_cast this
      have h4 : ∀ i, ((a i fun j => (((h j).toNat : ℕ) : ℤ) : ℤ) : ℚ) =
          d * (e * (A *ᵥ g l) i) := fun i => by
        rw [ha, EssentialCrMatrixPreimages.im_of_cast A (g := g l) (t := e) fun j => ?_]
        rw [Int.toNat_of_nonneg (h3 j), h2]
      refine ⟨fun j => (h j).toNat, d * e, Nat.mul_pos hd he, fun i hi => ?_,
        fun i hi => ?_⟩
      · have := h4 i
        rw [(hAg l i).1 hi, mul_one] at this
        exact_mod_cast this
      · have := h4 i
        rw [(hAg l i).2 hi, mul_zero, mul_zero] at this
        exact_mod_cast this
    obtain ⟨h, c, hc, h1, h0⟩ := hdir l
    -- a point of the smallest ideal that contains the multiples of `d` coming from `P`
    obtain ⟨p', hp', hPp'⟩ := isPiecewiseSyndetic_iff.1
      (hpK _ (inter_mem hP (multiples_mem hp c hc)))
    set r := p'.map (mulHom d) with hr
    have hrK : r ∈ smallestIdeal (Ultrafilter ℤ) := map_mulHom_mem hd hp'
    let E : Set ℤ := mulHom d '' (P ∩ {s | (c : ℤ) ∣ EssentialCrMatrixPreimages.Scalar.toInt s})
    have hE : E ∈ r := by
      change mulHom d ⁻¹' E ∈ p'
      exact mem_of_superset hPp' (Set.subset_preimage_image _ _)
    have hEc : ∀ x ∈ E, (c : ℤ) ∣ x := by
      rintro _ ⟨x, hx, rfl⟩
      exact dvd_mul_of_dvd_right hx.2 _
    obtain ⟨r₁, hr₁⟩ := exists_map_eq (mulHom_injective hc) (u := r) (by
      refine mem_of_superset hE ?_
      rintro _ ⟨x, hx, rfl⟩
      obtain ⟨k, hk⟩ := hx.2
      change ((x : ℕ) : ℤ) = c * k at hk
      have hk0 : 0 < k := pos_of_mul_pos_right (by rw [← hk]; exact Int.natCast_pos.2 x.pos)
        (Int.natCast_nonneg c)
      refine ⟨⟨d * k.toNat, Nat.mul_pos hd (by omega)⟩, ?_⟩
      change (c : ℤ) * ((d * k.toNat : ℕ) : ℤ) = d * ((x : ℕ) : ℤ)
      rw [hk]
      push_cast
      rw [Int.toNat_of_nonneg hk0.le]
      ring)
    -- the inputs of the previous stage with a common return
    obtain ⟨q, hq, hPq, hqK⟩ := essential_sol (upper A ρ (l + 1)) regular_piecewiseSyndetic hp
      (fun P hP => by
        rw [← EssentialCrMatrixPreimages.solPNat_eq]; exact ih (l + 1) (by omega) P hP) hP
    rw [← EssentialCrMatrixPreimages.solPNat_eq] at hPq
    have hW := common_return (fun i : {i // ρ i = l} => a i) hc hrK hE hEc hq
    set W := {z | ∃ n : ℕ+, ∀ i : {i // ρ i = l},
      {x | form (a i) z + c * (n : ℕ) + x ∈ E} ∈ r}
    obtain ⟨q', hq', hWq'⟩ := isPiecewiseSyndetic_iff.1 (hqK _ (inter_mem hW hPq))
    let N : (κ → ℕ+) → ℕ := fun z => if h : z ∈ W then (h.choose : ℕ) else 1
    let w : Ultrafilter (κ → ℕ+) := q'.bind fun z => r₁.map fun x : ℕ+ => adv h z (N z + x)
    have hw1 : ∀ i, ρ i = l → w.map (form (a i)) =
        q'.bind fun z => pure (form (a i) z + c * N z) + r := fun i hi => by
      rw [← hr₁]
      simp only [← map_adv (a i) (h1 i hi)]
      exact Ultrafilter.coe_inj.1 (Filter.ext fun B => Iff.rfl)
    have hw2 : ∀ i, l < ρ i → w.map (form (a i)) = q'.map (form (a i)) := fun i hi => by
      refine Ultrafilter.coe_inj.1 (Filter.ext fun B => ?_)
      change {z | {x : ℕ+ | form (a i) (adv h z (N z + x)) ∈ B} ∈ r₁} ∈ q' ↔
        {z | form (a i) z ∈ B} ∈ q'
      simp only [form_adv, h0 i hi, mul_zero, add_zero]
      refine iff_of_eq (congrArg (· ∈ q') (Set.ext fun z => ?_))
      exact eventually_const (f := (r₁ : Filter ℕ+))
    obtain ⟨w', hw'K, hw'⟩ := exists_lift (fun i : {i // l ≤ ρ i} => form (a i)) (w := w)
      fun ⟨i, hi⟩ => by
        rcases hi.eq_or_lt with hi | hi
        · rw [hw1 i hi.symm]
          have hc := isClosed_range_add (Ultrafilter.continuous_add_left (M := ℤ)) r
          exact ⟨_, isMinimalLeftIdeal_range hrK, bind_mem_closed hc q' fun z => ⟨_, rfl⟩⟩
        · rw [hw2 i hi]
          obtain ⟨h', c', hc', h2, -⟩ := hdir (ρ i)
          exact map_form_mem (a i) hc' (h2 i rfl) hq'
    refine isPiecewiseSyndetic_iff.2 ⟨w', hw'K, ?_⟩
    have hmem : ∀ i : {i // l ≤ ρ i}, {z | form (a i) z ∈ mulHom d '' P} ∈ w' := by
      rintro ⟨i, hi⟩
      change mulHom d '' P ∈ w'.map (form (a i))
      rw [hw' ⟨i, hi⟩]
      rcases hi.eq_or_lt with hi | hi
      · rw [hw1 i hi.symm]
        refine mem_of_superset (x := E) ?_ (Set.image_mono Set.inter_subset_left)
        change {z | {x | form (a i) z + c * N z + x ∈ E} ∈ r} ∈ q'
        refine mem_of_superset hWq' fun z hz => ?_
        have h3 := hz.1.choose_spec ⟨i, hi.symm⟩
        have h4 : N z = hz.1.choose := dite_eq_left hz.1
        rw [← h4] at h3
        exact h3
      · rw [hw2 i hi]
        change {z | form (a i) z ∈ mulHom d '' P} ∈ q'
        refine mem_of_superset hWq' fun z hz => ?_
        obtain ⟨x, hx, h3⟩ := mem_solPNat_iff.1 hz.2 ⟨i, hi⟩
        refine ⟨x, hx, ?_⟩
        have h4 := ha i (toZ z)
        rw [show im A (toZ z) i = ((x : ℕ) : ℚ) from h3] at h4
        rw [mulHom_apply, form_apply]
        exact_mod_cast h4.symm
    refine mem_of_superset (iInter_mem.2 hmem) fun z hz => mem_solPNat_iff.2 fun i => ?_
    obtain ⟨x, hx, h3⟩ := Set.mem_iInter.1 hz i
    refine ⟨x, hx, ?_⟩
    have h4 := ha i (toZ z)
    rw [← form_apply, ← h3, mulHom_apply] at h4
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    refine mul_left_cancel₀ hd0 (h4.symm.trans ?_)
    push_cast
    rfl

/-- The preimage of a member of an idempotent with piecewise syndetic members is piecewise
syndetic. -/
theorem piecewiseSyndetic_sol [Finite ι] {A : Matrix ι κ ℚ} {ρ : ι → ℕ} {g : ℕ → κ → ℚ}
    (hg : ∀ l j, 0 ≤ g l j)
    (hAg : ∀ l i, (ρ i = l → (A *ᵥ g l) i = 1) ∧ (l < ρ i → (A *ᵥ g l) i = 0))
    {p : Ultrafilter ℕ+} (hp : p + p = p) (hpK : ∀ P ∈ p, IsPiecewiseSyndetic P) {P : Set ℕ+}
    (hP : P ∈ p) : IsPiecewiseSyndetic (solPNat A P) := by
  have := Fintype.ofFinite ι
  refine regular_piecewiseSyndetic.mono (piecewiseSyndetic_upper hg hAg (m := univ.sup ρ + 1)
    (fun i => Nat.lt_succ_of_le (Finset.le_sup (mem_univ i))) hp hpK (univ.sup ρ + 1) 0
    (by omega) P hP) fun z hz i => hz ⟨i, Nat.zero_le _⟩

end HindmanStraussLargeness
