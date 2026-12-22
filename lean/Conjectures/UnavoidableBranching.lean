import Conjectures.UnavoidableSampling
import Mathlib.Tactic.FieldSimp

/-!
# Branching numbers for the dense unavoidable tree

The constant multiplying each power of the alphabet size depends only
on the depth r and the density error E. Branches of size one contribute
no competitors at the first split.
-/

namespace UnavoidableBranching
open Finset UnavoidablePruning UnavoidableSampling UnavoidableDensity
open scoped Classical
noncomputable section

variable {r n i t k l : ℕ} {c d E : ℝ} {b : ℕ → ℝ}

def copies (n : ℕ) (c a : ℝ) := max 1 ⌊c * (n:ℝ)^a⌋₊

def levels (n : ℕ) (c : ℝ) (b : ℕ → ℝ) : ℕ → ℕ → List ℕ
  | _,0 => []
  | k,l+1 => copies n c (b (k+1)) :: levels n c b (k+1) l

theorem length_levels (n : ℕ) (c : ℝ) (b : ℕ → ℝ) (k l : ℕ) :
    (levels n c b k l).length = l := by
  induction l generalizing k with
  | zero => rfl
  | succ l ih => rw [levels,List.length_cons,ih]

theorem prod_pos (n : ℕ) (c : ℝ) (b : ℕ → ℝ) (k l : ℕ) :
    0 < (levels n c b k l).prod := by
  induction l generalizing k with
  | zero => simp [levels]
  | succ l ih =>
    rw [levels,List.prod_cons]
    exact Nat.mul_pos (le_max_left 1 _) (ih _)

private theorem copies_le (hn : 0 < n) (hc : 0 ≤ c) (hc' : c ≤ 1)
    {a : ℝ} (ha : 0 ≤ a) : (copies n c a:ℝ) ≤ (n:ℝ)^a := by
  have ht : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu := Real.rpow_nonneg (Nat.cast_nonneg n) a
  rw [copies,Nat.cast_max,Nat.cast_one]
  exact max_le (Real.one_le_rpow ht ha)
    ((Nat.floor_le (mul_nonneg hc hu)).trans (mul_le_of_le_one_left hu hc'))

private theorem alternatives (n : ℕ) (hc : 0 ≤ c) (a : ℝ) :
    ((copies n c a - 1:ℕ):ℝ) ≤ c * (n:ℝ)^a := by
  have h : copies n c a - 1 ≤ ⌊c * (n:ℝ)^a⌋₊ := by unfold copies; omega
  exact (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))

private theorem half_lower (n : ℕ) (c a : ℝ) :
    c/4 * (n:ℝ)^a ≤ (half (copies n c a):ℝ) := by
  have h := Nat.lt_floor_add_one (c * (n:ℝ)^a)
  have ht : ⌊c * (n:ℝ)^a⌋₊ + 1 ≤ 4 * half (copies n c a) := by
    unfold half copies
    omega
  have hu : (⌊c * (n:ℝ)^a⌋₊:ℝ) + 1 ≤ 4 * (half (copies n c a):ℝ) := by
    exact_mod_cast ht
  linarith

private theorem split_sum (b : ℕ → ℝ) (k t : ℕ) :
    ∑ p ∈ Ioc k (k+(t+1)), b p = b (k+1) + ∑ p ∈ Ioc (k+1) (k+1+t), b p := by
  have he : Ioc k (k+(t+1)) = insert (k+1) (Ioc (k+1) (k+1+t)) := by
    ext p
    simp only [mem_insert,mem_Ioc]
    omega
  rw [he,sum_insert (by simp)]

private theorem prod_upper (hn : 0 < n) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hb : ∀ p, 0 ≤ b p) (ht : t ≤ l) (k : ℕ) :
    (((levels n c b k l).take t).prod:ℝ) ≤ (n:ℝ)^(∑ p ∈ Ioc k (k+t), b p) := by
  induction t generalizing l k with
  | zero => simp
  | succ t ih =>
    obtain _|l := l
    · omega
    rw [levels,List.take_succ_cons,List.prod_cons,Nat.cast_mul,split_sum,
      Real.rpow_add (Nat.cast_pos.mpr hn)]
    exact mul_le_mul (copies_le hn hc hc' (hb _)) (ih (by omega) _) (Nat.cast_nonneg _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem competitors_upper (hn : 0 < n) (hc : 0 ≤ c) (hc' : c ≤ 1)
    (hb : ∀ p, 0 ≤ b p) (hlt : i+t < l) (k : ℕ) :
    (competitors (levels n c b k l) i t:ℝ) ≤
      c * (n:ℝ)^(∑ p ∈ Ioc (k+i) (k+i+(t+1)), b p) := by
  induction i generalizing k l with
  | zero =>
    obtain _|l := l
    · omega
    rw [levels,competitors,Nat.cast_mul,Nat.add_zero,split_sum,
      Real.rpow_add (Nat.cast_pos.mpr hn),← mul_assoc]
    exact mul_le_mul (alternatives n hc _) (prod_upper hn hc hc' hb (by omega) _)
      (Nat.cast_nonneg _) (by positivity)
  | succ i ih =>
    obtain _|l := l
    · omega
    rw [levels,competitors,show k+i.succ = k+1+i by omega]
    exact ih (by omega) _

theorem retained_lower (hn : 0 < n) (hc : 0 ≤ c) (b : ℕ → ℝ) (k l : ℕ) :
    (c/4)^l * (n:ℝ)^(∑ p ∈ Ioc k (k+l), b p) ≤
      (((levels n c b k l).map half).prod:ℝ) := by
  induction l generalizing k with
  | zero => simp [levels]
  | succ l ih =>
    rw [levels,List.map_cons,List.prod_cons,Nat.cast_mul,pow_succ',split_sum,
      Real.rpow_add (Nat.cast_pos.mpr hn),mul_mul_mul_comm]
    exact mul_le_mul (half_lower _ _ _) (ih _) (by positivity) (Nat.cast_nonneg _)

def exponent (r : ℕ) (d : ℝ) := branch r (d / ((r:ℝ)-1)) (1-d)

theorem exponent_nonneg (hr : 2 ≤ r) (hd : 0 < d) (hd' : d ≤ 1) (i : ℕ) :
    0 ≤ exponent r d i := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hb : 0 ≤ d / ((r:ℝ)-1) := div_nonneg hd.le (by linarith)
  rw [exponent,branch]
  split
  · exact le_min (div_nonneg hb (Nat.cast_nonneg _)) (sub_nonneg.mpr hd')
  split
  · exact sub_nonneg.mpr hd'
  exact hb

theorem sum_exponent (hr : 2 ≤ r) (hd : 0 < d) :
    ∑ p ∈ Ioc 0 r, exponent r d p =
      min (1-d/r) (2-(r:ℝ)*d/((r:ℝ)-1)) := by
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hp : (0:ℝ) < r := by linarith
  have ht : 0 < (r:ℝ)-1 := by linarith
  let β := d / ((r:ℝ)-1)
  have hb : 0 < β := div_pos hd ht
  have h₁ : ((r:ℝ)-2)*β + (1-d) + β / r = 1-d/r := by
    unfold β
    field_simp
    ring
  have h₂ : ((r:ℝ)-2)*β + (1-d) + (1-d) = 2-(r:ℝ)*d/((r:ℝ)-1) := by
    unfold β
    field_simp
    ring
  have hscale (p : ℕ) : exponent r d p = β * UnavoidableGreedy.weight r ((1-d)/β) p :=
    (scale hr hb (1-d) p).symm
  simp_rw [hscale]
  rw [← mul_sum,UnavoidableGreedy.sum_weight _ (by omega) le_rfl,
    ite_eq_left rfl,ite_eq_left rfl,Nat.cast_zero,sub_zero,mul_add,mul_add,mul_sub,mul_sub,
    mul_min_of_nonneg _ _ hb.le,← mul_div_assoc,mul_one,mul_div_cancel₀ _ hb.ne',
    ← h₁,← h₂]
  rcases le_total (β / r) (1-d) with h|h
  · rw [min_eq_left h,min_eq_left (add_le_add le_rfl h)]
    ring
  rw [min_eq_right h,min_eq_right (add_le_add le_rfl h)]
  ring

def coefficient (r : ℕ) (E : ℝ) :=
  ((4*r*r.factorial:ℕ):ℝ) * errorFactor r E

def factor (r : ℕ) (E : ℝ) :=
  1 / (1 + (2:ℝ)^r * (r:ℝ)^2 * coefficient r E)

def pattern (r n : ℕ) (d E : ℝ) := levels n (factor r E) (exponent r d) 0 r

private theorem coeff_nn (r : ℕ) (E : ℝ) : 0 ≤ coefficient r E :=
  mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le

theorem factor_pos (r : ℕ) (E : ℝ) : 0 < factor r E := by
  have h := coeff_nn r E
  unfold factor
  positivity

theorem factor_le (r : ℕ) (E : ℝ) : factor r E ≤ 1 := by
  have h := coeff_nn r E
  exact (div_le_iff₀ (show 0 < 1 + (2:ℝ)^r * (r:ℝ)^2 * coefficient r E by positivity)).mpr
    (by rw [one_mul]; exact le_add_of_nonneg_right (by positivity))

theorem threshold (r : ℕ) (E : ℝ) :
    (2:ℝ)^r * ((r:ℝ)^2 * (factor r E * coefficient r E)) < 1 := by
  have h := coeff_nn r E
  let z := (2:ℝ)^r * (r:ℝ)^2 * coefficient r E
  have hz : 0 < 1 + z := by unfold z; positivity
  calc
    _ = z / (1+z) := by unfold z factor; ring
    _ < _ := (div_lt_iff₀ hz).mpr (by linarith)

theorem collision_budget (hn : 0 < n) (hr : 2 ≤ r) (hd : 0 < d) (hd' : d ≤ 1)
    (E : ℝ) (hlt : i+t < r) :
    (competitors (pattern r n d E) i t:ℝ) * estimate r n d E i (i+t) ≤
      factor r E * coefficient r E := by
  have hu := competitors_upper hn (factor_pos r E).le (factor_le r E)
    (exponent_nonneg hr hd hd') hlt 0
  rw [zero_add,show i+(t+1) = i+t+1 by omega] at hu
  let a := ∑ p ∈ Ioc i (i+t+1), exponent r d p
  have he : estimate r n d E i (i+t) = coefficient r E * (n:ℝ)^(-a) := by
    rw [estimate,coefficient]
    exact (mul_assoc _ _ _).symm
  rw [he]
  have hb := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn : (0:ℝ) < n) a
  apply (mul_le_mul_of_nonneg_right hu (mul_nonneg (coeff_nn r E)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _))).trans
  change factor r E * (n:ℝ)^a * (coefficient r E * (n:ℝ)^(-a)) ≤ _
  rw [mul_mul_mul_comm,Real.rpow_neg (Nat.cast_nonneg _),mul_inv_cancel₀ hb.ne',mul_one]

def retained (r n : ℕ) (d E : ℝ) := (pattern r n d E).map half

/-- Number of distinct paths in the fixed smaller tree. -/
theorem path_count (hn : 0 < n) (hr : 2 ≤ r) (hd : 0 < d) (E : ℝ) :
    (factor r E/4)^r * (n:ℝ)^min (1-d/r) (2-(r:ℝ)*d/((r:ℝ)-1)) ≤
      (Fintype.card (Leaf (retained r n d E)):ℝ) := by
  have h := retained_lower hn (factor_pos r E).le (exponent r d) 0 r
  rw [zero_add,sum_exponent hr hd] at h
  rw [leaf_count]
  exact h

variable {Ω : Type*} [Fintype Ω] {S : Finset (Fin r → Ω)}

private theorem realize {ms : List ℕ} (h : ms.length = r)
    (hr : 2 ≤ r) (hn : 0 < Fintype.card Ω) (hs : S.Nonempty)
    (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^r / S.card) ≤ d * Real.log (Fintype.card Ω) + E)
    (hm : 0 < ms.prod)
    (hc : ∀ i t, i+t < r → (competitors ms i t:ℝ) *
      estimate r (Fintype.card Ω) d E i (i+t) ≤ factor r E * coefficient r E) :
    ∃ π : Equiv.Perm (Fin r), ∃ f : Leaf (ms.map half) → (Fin r → Ω),
      (∀ p, f p ∈ S) ∧ ∀ j : Fin r, ∀ p q,
        f p (π j) = f q (π j) ↔ same (ms.map half) (j.val+1) p q := by
  subst r
  exact dense_sampling hr hn hs hd hd' he ht hm
    (mul_nonneg (factor_pos _ _).le (coeff_nn _ _)) hc (threshold _ _)

private theorem same_all (ms : List ℕ) (p q : Leaf ms) :
    same ms ms.length p q → p = q := by
  induction ms with
  | nil =>
    intro _
    cases p
    cases q
    rfl
  | cons m ms ih =>
    obtain ⟨i,p⟩ := p
    obtain ⟨j,q⟩ := q
    rintro ⟨h,h'⟩
    change i = j at h
    cases h
    have hq : p = q := ih p q h'
    cases hq
    rfl

/-- In a partite family the alphabets at distinct coordinates are disjoint. -/
def Partite (S : Finset (Fin r → Ω)) :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ i j : Fin r, x i = y j → i = j

/-- The fixed pattern embeds into every partite family meeting the
density inequality. The coordinate permutation may depend on the host.
Two path positions share a label exactly when they are the same node. -/
theorem embedded_tree (hr : 2 ≤ r) (hn : 0 < Fintype.card Ω) (hs : S.Nonempty)
    (hp : Partite S) (hd : 0 < d) (hd' : d ≤ 1) (he : 0 ≤ E)
    (ht : Real.log ((Fintype.card Ω:ℝ)^r / S.card) ≤ d * Real.log (Fintype.card Ω) + E) :
    let ms := retained r (Fintype.card Ω) d E
    ∃ π : Equiv.Perm (Fin r), ∃ f : Leaf ms ↪ (Fin r → Ω),
      (∀ p, f p ∈ S) ∧ ∀ i j : Fin r, ∀ p q,
        f p (π i) = f q (π j) ↔ i = j ∧ same ms (i.val+1) p q := by
  let ms := retained r (Fintype.card Ω) d E
  have hl : (pattern r (Fintype.card Ω) d E).length = r := length_levels _ _ _ _ _
  obtain ⟨π,f,hf,hg⟩ := realize hl hr hn hs hd hd' he ht
    (prod_pos _ _ _ _ _) (fun _ _ hi => collision_budget hn hr hd hd' E hi)
  have hlen : ms.length = r := by unfold ms retained; rw [List.length_map,hl]
  have hinj : Function.Injective f := by
    intro p q h
    let j : Fin r := ⟨r-1,by omega⟩
    have he := (hg j p q).mp (congrFun h _)
    have hj : j.val+1 = ms.length := by dsimp [j]; omega
    rw [hj] at he
    exact same_all ms p q he
  refine ⟨π,⟨f,hinj⟩,hf,fun i j p q => ?_⟩
  change f p (π i) = f q (π j) ↔ _
  constructor
  · intro h
    have hij := π.injective (hp _ (hf p) _ (hf q) _ _ h)
    subst j
    exact ⟨rfl,(hg i p q).mp h⟩
  rintro ⟨rfl,h⟩
  exact (hg i p q).mpr h

end
end UnavoidableBranching
