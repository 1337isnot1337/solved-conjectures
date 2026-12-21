-- Discovery Lab with Codex, including GPT Astra's earlier restricted 2-bases library.
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/Limit.lean
-- Adapted to Lean 4.35 and the solved-conjectures module layout.

import Conjectures.Erdos819Base

/-! Last cyclic enlargement and the all-integer limit for Erdős #819. -/
noncomputable section
namespace E819
open Filter Finset
open scoped Pointwise Topology

/-- Every point in Y × Z/Q has an actual modular sum witness, using the
same lifted set A. No choice of an integer carry is prescribed. -/
theorem enlarge {L M Q B : ℕ} [NeZero Q] (hc : L.Coprime Q)
    (X Y : Finset (ZMod L)) (χ : ZMod L → Fin M)
    (pairs : ∀ y ∈ Y, ∃ x ∈ X, ∃ x' ∈ X, x + x' = y ∧ χ x ≠ χ x')
    (U : Fin M → Finset (ZMod Q)) (price : ∀ i, (U i).card ≤ B)
    (cover : ∀ i j, i ≠ j → ∀ z, z ∈ U i + U j) :
    ∃ A : Finset (ZMod (L*Q)), A.card ≤ X.card * B ∧ Y.card * Q ≤ (A+A).card := by
  classical
  let e := ZMod.chineseRemainder hc
  let V := fun x => (U (χ x)).image (fun z => e.symm (x,z))
  let A := X.biUnion V
  refine ⟨A,?_,?_⟩
  · calc
      A.card ≤ ∑ x ∈ X, (V x).card := card_biUnion_le
      _ ≤ ∑ _x ∈ X, B := sum_le_sum (fun x _ => card_image_le.trans (price (χ x)))
      _ = X.card * B := by simp
  · have inc : (Y ×ˢ (univ : Finset (ZMod Q))) ⊆ (A+A).image e := by
      rintro ⟨y,z⟩ h
      obtain ⟨x,hx,x',hx',hy,hd⟩ := pairs y (mem_product.mp h).1
      obtain ⟨u,hu,v,hv,hz⟩ := Finset.mem_add.mp (cover _ _ hd z)
      have a : e.symm (x,u) ∈ A :=
        mem_biUnion.mpr ⟨x,hx,mem_image_of_mem _ hu⟩
      have a' : e.symm (x',v) ∈ A :=
        mem_biUnion.mpr ⟨x',hx',mem_image_of_mem _ hv⟩
      refine mem_image.mpr ⟨_,Finset.mem_add.mpr ⟨_,a,_,a',rfl⟩,?_⟩
      rw [map_add,e.apply_symm_apply,e.apply_symm_apply]
      exact Prod.ext hy hz
    have h := (card_le_card inc).trans card_image_le
    rwa [card_product,card_univ,ZMod.card] at h

/-- Find a consecutive pair of squared budgets around each sufficiently
large N, above any fixed starting index J. -/
private theorem bracket_budget (B : ℕ → ℝ) (large : ∀ j : ℕ, (j:ℝ) ≤ B j) (J : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∃ j ≥ J, B j ≤ N ∧ (N:ℝ) < B (j+1) := by
  classical
  obtain ⟨N₀,h₀⟩ := exists_nat_gt (B J)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  have init : B J ≤ (N:ℝ) := h₀.le.trans (Nat.cast_le.mpr hN)
  have ex : ∃ k : ℕ, J ≤ k ∧ (N:ℝ) < B k := by
    refine ⟨J+N+1,by omega,lt_of_lt_of_le ?_ (large _)⟩
    exact_mod_cast (show N < J + N + 1 by omega)
  let k := Nat.find ex
  obtain ⟨hjk,hk⟩ : J ≤ k ∧ (N:ℝ) < B k := Nat.find_spec ex
  have ne : k ≠ J := by rintro h; rw [h] at hk; exact not_lt.mpr init hk
  refine ⟨k-1,by omega,?_,by rwa [show k-1+1=k by omega]⟩
  exact le_of_not_gt fun h => Nat.find_min ex (show k-1 < k by omega) ⟨by omega,h⟩

/-- Bernoulli's inequality controls the loss after the two CRT enlargements. -/
private theorem account {δ N m F : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (budget : N ≤ (1+δ)^8 * (2*m)) (good : (1-δ)^2 * m ≤ F) :
    (1/2 - 5*δ)*N ≤ F := by
  have hd1 : 0 ≤ 1-δ := by linarith
  have hb := one_add_mul_le_pow (show -2 ≤ -δ by linarith) 10
  norm_num [← sub_eq_add_neg] at hb
  have hpow : ((1-δ)*(1+δ))^8 ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith)
  calc
    _ ≤ ((1-δ)^10 / 2) * N := mul_le_mul_of_nonneg_right (by linarith) hN
    _ ≤ ((1-δ)^10 / 2) * ((1+δ)^8 * (2*m)) :=
      mul_le_mul_of_nonneg_left budget (by positivity)
    _ = ((1-δ)*(1+δ))^8 * ((1-δ)^2 * m) := by ring
    _ ≤ (1-δ)^2 * m := mul_le_of_le_one_left (by positivity) hpow
    _ ≤ F := good

/-- The price is squared as a real number before bracketing N. This
avoids rounding the seed coefficient up to an integer. -/
theorem all_scales {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    (seed : Seed δ) (tracks : FullTracks) :
    ∀ᶠ N : ℕ in atTop, (1/2 - 5*δ)*N ≤ (f N:ℝ) := by
  obtain ⟨L,M,hL,_,_,X,Y,χ,cost,mass,pairs⟩ := seed
  let D := M.factorial
  have hD : 0 < D := Nat.factorial_pos _
  let p := fun j : ℕ => 1+D*(L*j)
  have pge (j : ℕ) : j ≤ p j := by
    have h := (Nat.le_mul_of_pos_left j hL).trans (Nat.le_mul_of_pos_left _ hD)
    unfold p
    omega
  let B := fun j : ℕ => (1+δ)^6 * (2*(L:ℝ)) * ((p j:ℝ)+D)^2
  have h6 : 1 ≤ (1+δ)^6 := one_le_pow₀ (by linarith)
  have growth (j : ℕ) : (j:ℝ) ≤ B j := by
    have hj : j ≤ (p j+D)^2 :=
      (pge j).trans ((Nat.le_add_right _ _).trans (by rw [sq]; exact Nat.le_mul_self _))
    have hL1 : 1 ≤ 2*(L:ℝ) := by exact_mod_cast (show 1 ≤ 2*L by omega)
    exact le_trans (by exact_mod_cast hj : (j:ℝ) ≤ ((p j:ℝ)+D)^2)
      (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le h6 hL1))
  obtain ⟨J,hJ⟩ := exists_nat_gt (((D:ℝ)+D*L)/δ)
  filter_upwards [bracket_budget B growth (J+2)] with N hN
  obtain ⟨j,hj,fit,next⟩ := hN
  have step : (p (j+1):ℝ)+D ≤ (1+δ)*p j := by
    have hJp : (J:ℝ) ≤ p j := by exact_mod_cast ((show J ≤ j by omega).trans (pge j))
    have h := ((div_lt_iff₀ hd).mp hJ).le.trans (mul_le_mul_of_nonneg_right hJp hd.le)
    have ident : p (j+1) = p j + D*L := by unfold p; ring
    rw [ident,Nat.cast_add,Nat.cast_mul]
    linarith
  have scale : (N:ℝ) ≤ (1+δ)^8 * (2*((L:ℝ)*p j^2)) := by
    calc
      _ ≤ B (j+1) := next.le
      _ ≤ (1+δ)^6 * (2*(L:ℝ)) * ((1+δ)*p j)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) step _) (by positivity)
      _ = _ := by ring
  have hp : 0 < p j := by unfold p; omega
  have aperture : 2 * (L*p j^2) ≤ N := by
    have h : 2 * ((L:ℝ) * p j^2) ≤ (N:ℝ) := by
      calc
        _ = (2*(L:ℝ)) * (p j:ℝ)^2 := by ring
        _ ≤ B j := mul_le_mul (le_mul_of_one_le_left (by positivity) h6)
            (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (by positivity)) _)
            (by positivity) (by positivity)
        _ ≤ _ := fit
    exact_mod_cast h
  have cost2 : (X.card:ℝ)^2 ≤ (1+δ)^6 * (2*(L:ℝ)) := by
    calc
      _ ≤ ((1+δ)^3 * Real.sqrt (2*L))^2 := pow_le_pow_left₀ (by positivity) cost _
      _ = _ := by rw [mul_pow,Real.sq_sqrt (by positivity)]; ring
  have budget : X.card * (p j + D) ≤ Nat.sqrt N := by
    have h : ((X.card:ℝ)*((p j:ℝ)+D))^2 ≤ (N:ℝ) := by
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right cost2 (by positivity)).trans fit
    exact Nat.le_sqrt'.mpr (by exact_mod_cast h)
  have cop : (p j).Coprime L := by
    rw [show p j = 1 + (D*j)*L by unfold p; ring,Nat.coprime_add_mul_right_left]
    exact Nat.coprime_one_left _
  have hh : 1 < L*j := lt_of_lt_of_le (show 1 < j by omega) (Nat.le_mul_of_pos_left _ hL)
  obtain ⟨U,price,cover⟩ := tracks M (L*j) hh
  let : NeZero (p j^2) := ⟨by positivity⟩
  let : NeZero (L*p j^2) := ⟨by positivity⟩
  obtain ⟨A,hA,hY⟩ := enlarge (cop.symm.pow_right 2) X Y χ pairs U price cover
  have counts := hY.trans (readout aperture A (hA.trans budget))
  apply account hd hu (by positivity) (by positivity) scale
  calc
    _ = ((1-δ)^2 * (L:ℝ)) * (p j:ℝ)^2 := by ring
    _ ≤ (Y.card:ℝ) * (p j:ℝ)^2 := mul_le_mul_of_nonneg_right mass (by positivity)
    _ ≤ _ := by exact_mod_cast counts

/-- The endpoint uses every sufficiently large integer N. Padding to
exactly floor(sqrt N) points is provided by `readout` and `pad`. -/
theorem from_seed (seeds : ∀ δ : ℝ, 0 < δ → δ ≤ 1/2 → Seed δ) (tracks : FullTracks) :
    Goal819 := by
  unfold Goal819
  apply tendsto_order.2
  constructor
  · intro b hb
    let δ : ℝ := min (1/2) ((1/2-b)/6)
    have hd : 0 < δ := lt_min (by norm_num) (by linarith)
    have hu : δ ≤ 1/2 := min_le_left _ _
    have hlow : b < 1/2 - 5*δ := by
      have : δ ≤ (1/2-b)/6 := min_le_right _ _
      linarith
    filter_upwards [all_scales hd hu (seeds δ hd hu) tracks, eventually_gt_atTop 0] with N hN hp
    have hn : 0 < (N:ℝ) := by exact_mod_cast hp
    exact (lt_div_iff₀ hn).mpr ((mul_lt_mul_of_pos_right hlow hn).trans_le hN)
  · intro b hb
    have he : 0 < 2*b-1 := by linarith
    obtain ⟨k,hk⟩ := exists_nat_gt (1/(2*b-1))
    filter_upwards [eventually_ge_atTop (k^2),eventually_gt_atTop 0] with N hN hp
    have hn : 0 < (N:ℝ) := by exact_mod_cast hp
    have hs : (k:ℝ) ≤ Nat.sqrt N := by exact_mod_cast Nat.le_sqrt'.mpr hN
    have hs0 : 0 < (Nat.sqrt N:ℝ) := by exact_mod_cast Nat.sqrt_pos.mpr hp
    have hs2 : (Nat.sqrt N:ℝ)^2 ≤ N := by exact_mod_cast Nat.sqrt_le' N
    have low : 1 < (Nat.sqrt N:ℝ) * (2*b-1) := (div_lt_iff₀ he).mp (hk.trans_le hs)
    have small : (Nat.sqrt N:ℝ) < N*(2*b-1) := by
      calc
        _ < (Nat.sqrt N:ℝ) * ((Nat.sqrt N:ℝ) * (2*b-1)) :=
          lt_mul_of_one_lt_right hs0 low
        _ = (Nat.sqrt N:ℝ)^2 * (2*b-1) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hs2 he.le
    have bound : 2 * (f N:ℝ) ≤ (N:ℝ) + Nat.sqrt N := by exact_mod_cast upper N
    exact (div_lt_iff₀ hn).mpr (by linarith)

end E819
