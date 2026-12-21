module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteHash.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66RemoteCyclic
public import Conjectures.Erdos66RemoteUniform

/-! The independent color refinement in §4.3. Each site in D has one
random color. A site determines the complementary summand uniquely. -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Remote

variable {q T : ℕ} {D P : Finset ℕ} {S : Finset (Finset ℕ)}

def hit (q : ℕ) (P : Finset ℕ) (v x : ℕ) : Prop :=
  ∃ y ∈ P, (y+x) % q = v

theorem cyclic_card_hit (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) :
    (cyclicPairs q P D v).card = (D.filter (hit q P v)).card := by
  refine card_bij (fun z _ ↦ z.2) ?_ ?_ ?_
  · intro z hz
    obtain ⟨⟨hy,hx⟩,h⟩ := mem_cyclicPairs.mp hz
    exact mem_filter.mpr ⟨hx,z.1,hy,h⟩
  · rintro ⟨y,x⟩ hz ⟨y',x'⟩ hz' hxx
    change x = x' at hxx
    subst x'
    obtain ⟨⟨hy,_⟩,he⟩ := mem_cyclicPairs.mp hz
    obtain ⟨⟨hy',_⟩,he'⟩ := mem_cyclicPairs.mp hz'
    have h : y + x ≡ y' + x [MOD q] := he.trans he'.symm
    exact Prod.ext ((Nat.ModEq.add_right_cancel' x h).eq_of_lt_of_lt (hp y hy) (hp y' hy')) rfl
  · intro x hx
    obtain ⟨hx',y,hy,h⟩ := mem_filter.mp hx
    exact ⟨(y,x),mem_cyclicPairs.mpr ⟨⟨hy,hx'⟩,h⟩,rfl⟩

variable {K : Type*}

def coloredHit (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : ℝ :=
  if k = c ∧ hit q P v x then 1 else 0

theorem coloredHit_bounds (q : ℕ) (D : Finset ℕ) (P : Finset ℕ) (v : ℕ) (c : K)
    (x : D) (k : K) : coloredHit q D P v c x k ∈ Set.Icc (0 : ℝ) 1 := by
  unfold coloredHit
  split_ifs <;> simp

theorem coloredHit_sum (hp : ∀ y ∈ P, y < q) (D : Finset ℕ) (v : ℕ) (c : K) (f : ℕ → K) :
    (∑ x : D, coloredHit q D P v c x (f x)) =
      ((cyclicPairs q P (D.filter (fun x ↦ f x = c)) v).card : ℝ) := by
  rw [cyclic_card_hit hp, filter_filter, univ_eq_attach]
  exact (sum_attach D (fun x ↦ if f x = c ∧ hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _)

theorem coloredHit_mean [Fintype K] (hp : ∀ y ∈ P, y < q)
    (D : Finset ℕ) (v : ℕ) (c : K) :
    (∑ x : D, (∑ k, coloredHit q D P v c x k) / Fintype.card K) =
      (cyclicPairs q P D v).card / (Fintype.card K : ℝ) := by
  rw [← sum_div, cyclic_card_hit hp, univ_eq_attach]
  congr 1
  refine Eq.trans ?_ ((sum_attach D (fun x ↦ if hit q P v x then (1 : ℝ) else 0)).trans
    (sum_boole _ _))
  refine sum_congr rfl fun x _ ↦ ?_
  by_cases h : hit q P v x <;> simp [coloredHit,h]

theorem hash_mean {T B x r y : ℝ} (hT : 1 ≤ T) (hB : exp 1 * B ≤ √T)
    (hx : 0 ≤ x) (hy : 1 ≤ y) (hr : r ≤ B*(1+x)) :
    exp (1+log T/2) * (r/T^2) ≤ 20*y + 20*(x/T) := by
  have h0 := zero_lt_one.trans_le hT
  calc
    _ ≤ exp (1+log T/2) * ((B*(1+x))/T^2) := by gcongr
    _ = exp 1 * B * √T * (1+x) / T^2 := by rw [exp_add, exp_half, exp_log h0]; ring
    _ ≤ √T * √T * (1+x) / T^2 := by gcongr
    _ = 1/T + x/T := by rw [Real.mul_self_sqrt h0.le]; field_simp
    _ ≤ _ := by
      have h1 : 1/T ≤ 1 := (div_le_one h0).mpr hT
      linarith only [h1,hy,div_nonneg hx h0.le]

theorem hash_exponent {T Q x y : ℝ} (hT : 1 ≤ T) (hx : 0 ≤ x)
    (hy : log Q ≤ log T * y) :
    exp ((1-(1+log T/2))*((20*y + 20*(x/T))/1)) ≤ exp (-(10*log Q)) := by
  rw [exp_le_exp, div_one]
  have h := mul_nonneg (log_nonneg hT) (div_nonneg hx (zero_le_one.trans hT))
  linarith

theorem hash_union {Q Z T : ℝ} (hQ : 1 < Q) (hT : 0 ≤ T) (hT' : T ≤ Q)
    (hZ : Z ≤ (log Q)^5) :
    Z * (Q*T^2) * exp (-(10*log Q)) < 1 := by
  have h0 := zero_lt_one.trans hQ
  have hz := hZ.trans (pow_le_pow_left₀ (log_nonneg hQ.le) (log_le_self h0.le) 5)
  calc
    _ ≤ Q^5 * (Q*Q^2) * exp (-(10*log Q)) := by gcongr
    _ = exp (8*log Q) * exp (-(10*log Q)) := by
      rw [show (8:ℝ)*log Q = log (Q^8) by rw [log_pow]; norm_num, exp_log (by positivity)]
      ring
    _ < _ := by rw [← exp_add, exp_lt_one_iff]; linarith only [log_pos hQ]

def hashClass (D : Finset ℕ) (f : ℕ → K) (c : K) : Finset ℕ := D.filter fun x ↦ f x = c

/-- The number T² of colors is fixed in advance, as are all the old tests. -/
theorem hash_exists {B : ℝ} (hQ : 1 < (q : ℝ)) (hT : 0 < T) (hT' : T ≤ q)
    (hy : 1 ≤ (log (log q))^2) (hlog : log q ≤ log T * (log (log q))^2)
    (hB : exp 1 * B ≤ √(T : ℝ)) (hs : (S.card : ℝ) ≤ (log q)^5)
    (hp : ∀ P ∈ S, ∀ y ∈ P, y < q)
    (h : ∀ P ∈ S, CyclicBound q P D (B * (1 + P.card / √(q : ℝ)))) :
    ∃ f : ℕ → Fin (T^2), ∀ P ∈ S, ∀ c,
      CyclicBound q P (hashClass D f c)
        (20*(log (log q))^2 + 20*(P.card / √(q : ℝ) / T)) := by
  let : NeZero (T^2) := ⟨(pow_pos hT _).ne'⟩
  let J := Finset ℕ × ℕ × Fin (T^2)
  let W : Finset J := S ×ˢ range q ×ˢ univ
  let F := fun j : J ↦ coloredHit q D j.1 j.2.1 j.2.2
  let z := fun j : J ↦ 20*(log (log q))^2 + 20*(j.1.card / √(q : ℝ) / T)
  have h1 : (1 : ℝ) ≤ T := by exact_mod_cast Nat.one_le_of_lt hT
  have ht : 0 ≤ 1 + log T / 2 := by linarith only [log_nonneg h1]
  have hw : (W.card : ℝ) * exp (-(10*log q)) < 1 := by
    dsimp only [W,J]
    simp only [card_product,card_range,card_univ,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    exact hash_union hQ (Nat.cast_nonneg _) (Nat.cast_le.mpr hT') hs
  obtain ⟨g,hg⟩ := uniform_choices F z zero_lt_one ht
    (fun j _ ↦ coloredHit_bounds q D j.1 j.2.1 j.2.2)
    (by
      intro j hj
      obtain ⟨hp',hv⟩ := mem_product.mp hj
      have hv' := mem_range.mp (mem_product.mp hv).1
      unfold F z
      rw [coloredHit_mean (hp j.1 hp'), Fintype.card_fin, Nat.cast_pow]
      exact hash_mean h1 hB (by positivity) hy (h _ hp' _ hv'))
    (fun _ _ ↦ hash_exponent h1 (by positivity) hlog) hw
  let f := fun x ↦ if hx : x ∈ D then g ⟨x,hx⟩ else 0
  refine ⟨f, ?_⟩
  intro P hP c v hv
  have hh := hg (P,v,c) (mk_mem_product hP (mk_mem_product (mem_range.mpr hv) (mem_univ c)))
  rw [hashClass, ← coloredHit_sum (hp P hP)]
  refine le_trans (le_of_eq ?_) hh.le
  refine sum_congr rfl fun x _ ↦ ?_
  simp [F,f,x.property]

end Erdos66.Remote
