module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsBounds.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsOrientation

/-! Weighted mass estimates for a fixed carry. The comparison column has
the same top digits on both sides but accepts either output carry. This
bounds an arbitrary subset of the low representations, even when the
opposite carry would cross a stage endpoint. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

def mass {α β : Type*} [Fintype α] [Fintype β] (p : α → ℝ) (p' : β → ℝ)
    (m : α → β → ℕ) := ∑ x, ∑ y, p x * p' y * m x y

theorem mass_le {α β : Type*} [Fintype α] [Fintype β] {p : α → ℝ} {p' : β → ℝ}
    {m : α → β → ℕ} {w U H : ℝ} (hw : 0 < w) (hh : 0 ≤ H)
    (hm : ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*w)
    (h : ∀ x y, 0 < m x y → w * (p x * p' y) ≤ H) :
    mass p p' m ≤ U * H := by
  apply (mul_le_mul_iff_right₀ hw).mp
  calc
    _ ≤ ((∑ x, ∑ y, m x y : ℕ) : ℝ) * H := by
      simp only [mass, Nat.cast_sum, sum_mul, mul_sum]
      refine sum_le_sum fun x _ ↦ sum_le_sum fun y _ ↦ ?_
      by_cases hz : 0 < m x y
      · rw [← mul_assoc, mul_comm (m x y : ℝ)]
        exact mul_le_mul_of_nonneg_right (h x y hz) (Nat.cast_nonneg _)
      · simp [Nat.eq_zero_of_not_pos hz]
    _ ≤ U*w*H := mul_le_mul_of_nonneg_right hm hh
    _ = _ := by ring

namespace Block

def idealColumn (A : Block) (c : ℝ) (t a b : ℕ) :=
  ∑ z, (full A.q A.pos).component t z a b (weight c) (weight c)

theorem idealColumn_nonneg (A : Block) (c : ℝ) (t a b : ℕ) : 0 ≤ A.idealColumn c t a b :=
  sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _)

theorem rate_compare_ideal {A : Block} {c η : ℝ} {t a b k d d' x y : ℕ}
    (hc : 0 < c) (hk : 2 ≤ k) (hη : 0 ≤ η) (he : 2 ≤ η*k)
    (hka : k ≤ a) (hkb : k ≤ b) (ht : t < A.q)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) (hx : x < A.q) (hy : y < A.q) :
    (A.q : ℝ) * (rate c d (x+A.q*a) * rate c d' (y+A.q*b)) ≤
      (1+η)^2 * A.idealColumn c t a b := by
  let F := full A.q A.pos
  have hcyc : ((F.cyclic t false : ℕ) : ℝ) = A.q := by
    rw [cyclic_full A.pos ht]
  rw [← hcyc, cyclic, Nat.cast_sum, sum_mul, idealColumn, mul_sum]
  refine sum_le_sum fun z _ ↦ ?_
  rw [← nsmul_eq_mul, ← sum_const, component, mul_sum]
  refine sum_le_sum fun p hp ↦ ?_
  obtain ⟨hx',hy'⟩ := (mem_pairs.mp hp).1
  have h₁ := weight_close hc hη A.pos hk he hka hka (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hx a).round hd) (in_column (mem_range.mp hx') a)
  have h₂ := weight_close hc hη A.pos hk he hkb hkb (Nat.le_succ _) (Nat.le_succ _)
    ((in_column hy b).round hd') (in_column (mem_range.mp hy') b)
  refine (mul_le_mul h₁ h₂ (weight_nonneg _ _) (mul_nonneg (by linarith)
    (weight_nonneg _ _))).trans_eq ?_
  change _ = (1+η)^2 * (weight c (p.1 + A.q*a) * weight c (p.2 + A.q*b))
  ring

theorem shifted_indices {L R : Finset ℕ} {s : ℕ} (e z : Bool) :
    indices L R s e ⊆ indices L R (s-e.toNat+z.toNat) z := by
  intro i hi
  obtain ⟨hp, hl, hs⟩ := mem_indices.mp hi
  exact mem_indices.mpr ⟨hp, hl, by omega⟩

/-- The comparison with the two possible lower sums costs only two
ideal convolutions, at n and possibly n ± q. -/
theorem idealColumns_le (A : Block) (L R : Finset ℕ) {c : ℝ} (hc : 0 < c)
    (n : ℕ) (e : Bool) :
    (∑ i ∈ indices L R (n/A.q) e, A.idealColumn c (n%A.q) i.1 i.2) ≤
      2 * (c * log (((n+A.q : ℕ):ℝ)+2)) := by
  let F := full A.q A.pos
  let t := n % A.q
  let s := n / A.q
  have ht : t < A.q := Nat.mod_lt _ A.pos
  unfold idealColumn
  rw [sum_comm]
  have H (z : Bool) :
      (∑ i ∈ indices L R s e, F.component t z i.1 i.2 (weight c) (weight c)) ≤
        c * log (((n+A.q : ℕ):ℝ)+2) := by
    let s' := s-e.toNat+z.toNat
    let n' := t+A.q*s'
    have hq : n' ≤ n+A.q := by
      have hz := bit_bound z
      have hle : s' ≤ s+1 := Nat.add_le_add (Nat.sub_le _ _) hz
      have h₁ := Nat.mul_le_mul_left A.q hle
      rw [Nat.mul_succ] at h₁
      have h₂ : t+A.q*s = n := Nat.mod_add_div _ _
      unfold n'
      omega
    calc
      _ ≤ ∑ i ∈ indices L R s' z, F.component t z i.1 i.2 (weight c) (weight c) :=
        sum_le_sum_of_subset_of_nonneg (shifted_indices e z)
          (fun _ _ _ ↦ sum_nonneg fun _ _ ↦ mul_nonneg (weight_nonneg _ _) (weight_nonneg _ _))
      _ = F.orderedPart L R n' z (weight c) (weight c) := by
        change _ = ∑ i ∈ indices L R ((t+A.q*s')/A.q) z,
          F.component ((t+A.q*s')%A.q) z i.1 i.2 (weight c) (weight c)
        rw [pack_mod ht, pack_div ht]
      _ ≤ _ := by
        refine (F.orderedPart_le L R n' z (weight_nonneg c) (weight_nonneg c)).trans ?_
        refine (ideal_masked_upper hc A.q L R n').trans ?_
        exact mul_le_mul_of_nonneg_left (log_le_log (by positivity)
          (add_le_add_left (Nat.cast_le.mpr hq) 2)) hc.le
  rw [Fintype.sum_bool, two_mul]
  exact add_le_add (H true) (H false)

end Block

namespace ColumnMaps

variable {α β V : Type*} [Fintype α] [Fintype β]
variable {A : Labeled α β} {B : ColumnMaps α β V} {L R : Finset ℕ}
    {p : V → ℝ} {c ρ σ l u U η : ℝ} {k d d' n : ℕ} {e : Bool}

def Supported (A : Labeled α β) (n : ℕ) (e : Bool) (m : α → β → ℕ) (U : ℝ) : Prop :=
  (∀ x y, 0 < m x y → 0 < A.entry (n%A.q) false e x y) ∧
    ((∑ x, ∑ y, m x y : ℕ) : ℝ) ≤ U*A.mean

theorem Supported.nonneg {m : α → β → ℕ} (hm : Supported A n e m U)
    (hA : 0 < A.mean) : 0 ≤ U :=
  nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hm.2) hA

theorem Encodes.mass_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) {m : α → β → ℕ}
    (hm : Supported A n e m U) {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e)
    {H : ℝ} (hH : 0 ≤ H)
    (hterm : ∀ x < A.q, ∀ y < A.q, x+y = n%A.q + A.q*e.toNat →
      (A.q : ℝ) * (rate c d (x+A.q*i.1) * rate c d' (y+A.q*i.2)) ≤ H) :
    (B.box i).tableMean p m ≤ U*H := by
  obtain ⟨⟨hL,hR⟩, hlt, _⟩ := mem_indices.mp hi
  rw [BipartiteLabels.tableMean, B.box_left hlt, B.box_right]
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  refine mass_le (p := fun x ↦ p (B.left i.1 x)) (p' := fun y ↦ p (B.right i.2 y))
    hmean hH hm.2 ?_
  intro x y hxy
  obtain ⟨⟨a,b⟩, hpair, rfl, rfl⟩ := Labeled.entry_pos.mp (hm.1 x y hxy)
  obtain ⟨⟨ha,hb⟩, hs⟩ := Block.mem_pairs.mp hpair
  rw [B.encodes_rounding hp hL hR ha hb, hA.mean_eq]
  simp only [Bool.toNat_false, Nat.add_zero] at hs
  refine le_trans (le_of_eq ?_) (hterm _ (A.left_lt _ ha) _ (A.right_lt _ hb) hs)
  have hρ := hA.left_pos
  have hσ := hA.right_pos
  unfold sample
  field_simp

theorem Encodes.total_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 2 ≤ k)
    (hη : 0 ≤ η) (he : 2 ≤ η*k) (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b)
    (hd : d ∣ A.q) (hd' : d' ∣ A.q) {m : α → β → ℕ}
    (hm : Supported A n e m U) :
    (∑ i ∈ indices L R (n/A.q) e, (B.box i).tableMean p m) ≤
      U * ((1+η)^2 * (2 * (c * log (((n+A.q : ℕ) : ℝ)+2)))) := by
  have hmean : 0 < A.mean := by
    rw [hA.mean_eq]
    exact mul_pos (Nat.cast_pos.mpr A.pos) (mul_pos hA.left_pos hA.right_pos)
  have hnonneg := hm.nonneg hmean
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (A.idealColumns_le L R hc n e) (sq_nonneg _)) hnonneg)
  rw [mul_sum, mul_sum]
  refine sum_le_sum fun i hi ↦ ?_
  have hi' := (mem_indices.mp hi).1
  refine hp.mass_bound hA hm hi (mul_nonneg (sq_nonneg _) (A.idealColumn_nonneg _ _ _ _)) ?_
  intro _ hx _ hy _
  exact Block.rate_compare_ideal (A := A.toBlock) hc hk hη he (hL _ hi'.1)
    (hR _ hi'.2) (Nat.mod_lt _ A.pos) hd hd' hx hy

theorem Encodes.small_bound
    (hp : B.Encodes A L R p (sample c d ρ) (sample c d' σ))
    (hA : A.toBlock.Flat ρ σ l u) (hc : 0 < c) (hk : 0 < k)
    (hL : ∀ a ∈ L, k ≤ a) (hR : ∀ b ∈ R, k ≤ b) (hd : d ∣ A.q) (hd' : d' ∣ A.q)
    {m : α → β → ℕ} (hm : Supported A n e m U)
    {i : ℕ × ℕ} (hi : i ∈ indices L R (n/A.q) e) :
    (B.box i).tableMean p m ≤ cap c U k n := by
  have hlog := cap_nonneg hc.le (show (0:ℝ) ≤ 1 by norm_num) k n
  unfold cap at hlog ⊢
  rw [one_mul] at hlog
  refine hp.mass_bound hA hm hi hlog ?_
  intro x hx y hy hs
  obtain ⟨⟨ha,hb⟩, _, heq⟩ := mem_indices.mp hi
  have hsum : (x+A.q*i.1) + (y+A.q*i.2) = n := by
    calc
      _ = x+y + A.q*(i.1+i.2) := by ring
      _ = n%A.q + A.q*(i.1+i.2+e.toNat) := by rw [hs]; ring
      _ = n := by rw [heq, Nat.mod_add_div]
  have hx' := ((in_column hx i.1).round hd).lower (hL _ ha)
  have hy' := ((in_column hy i.2).round hd').lower (hR _ hb)
  rw [mul_comm, ← le_div_iff₀ (by exact_mod_cast A.pos : (0:ℝ) < A.q)]
  exact weight_pair_small hc A.pos hk hx' hy'
    ((Nat.mul_div_le _ _).trans (by omega)) ((Nat.mul_div_le _ _).trans (by omega))

end ColumnMaps
end Erdos66.Digit
