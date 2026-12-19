import Conjectures.JointWordPeriod

/-! The expected number of switch endpoints on old cycles of bounded
length tends to zero. This counts all positions, even unused ones. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

namespace Circuits

variable {I A : Type*} [Fintype I] [Fintype A] {c : Circuits I A}
    {target : A → Bool} {len : I → ℕ} {s : c.Starts} {i : I}
    (ht : ∀ a, target (c.flip a) = !target a)
    (b : {z // target z = true}) {N n : ℕ} [NeZero n]
    (g : {z // target z = true} → Perm (Fin (N+1)))

def shortFlag (D : ℕ) (W : Perm (Fin (N+1))) (x : Fin (N+1)) : ℝ :=
  if cycleLength W x ≤ D then 1 else 0

def shortShare (i : I) (n D N : ℕ) : ℝ :=
  uniformMean fun f : {z // target z = true} → Perm (Fin (N+1)) =>
    uniformMean (shortFlag D (walk ht f i n))

theorem Roots.short_vanish (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    (D : ℕ) : Tendsto (shortShare ht i n D) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro u hu
    refine Eventually.of_forall fun N => hu.trans_le ?_
    unfold shortShare
    apply le_trans (mean_const (X := {z // target z = true} → Perm (Fin (N+1))) 0).ge
    refine mean_mono fun f => (mean_const (X := Fin (N+1)) 0).ge.trans (mean_mono fun x => ?_)
    unfold shortFlag
    split <;> simp
  · intro u hu
    obtain ⟨t,ht',htu⟩ := exists_between (lt_min zero_lt_one hu)
    have hb : t < u := htu.trans_le (min_le_right _ _)
    have he := h.fixed_interior ht hi hn ⟨ht',htu.trans_le (min_le_left _ _)⟩
    have hd : Tendsto (fun N : ℕ => (D : ℝ) / (N+1)) atTop (𝓝 0) := by
      simpa only [mul_one_div,mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D : ℝ)
    filter_upwards [he.eventually (gt_mem_nhds hb),hd.eventually (gt_mem_nhds ht')] with N he' hd'
    rw [← mark_average] at he'
    apply lt_of_le_of_lt _ he'
    refine mean_mono fun f => mean_mono fun x => ?_
    let W := walk ht f i n
    change shortFlag D W x ≤ atMost t (localMass W x)
    by_cases hx : cycleLength W x ≤ D
    · have hm : localMass W x ≤ t := le_trans
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hx) (by positivity : 0 ≤ (N : ℝ)+1)) hd'.le
      simp only [shortFlag,atMost,hx,hm,ite_true,le_refl]
    · rw [shortFlag,ite_eq_right hx,atMost]
      split <;> simp

def hitSum (s : c.Starts) (i : I) (n D : ℕ) (u : Fin (N+1)) :=
  ∑ k : Fin n, shortFlag D (walk ht g i n) (marks ht g b s i u k)

omit [Fintype A] in
theorem hitSum_nonneg (s : c.Starts) (i : I) (n D : ℕ) (u : Fin (N+1)) :
    0 ≤ hitSum ht b g s i n D u := by
  refine sum_nonneg fun _ _ => ?_
  unfold shortFlag
  split <;> simp

omit [Fintype A] [NeZero n] in
theorem avoid_short (D : ℕ) {u : Fin (N+1)} (hh : hitSum ht b g s i n D u < 1)
    (k : Fin n) : D < cycleLength (walk ht g i n) (marks ht g b s i u k) := by
  by_contra! hx
  have he : shortFlag D (walk ht g i n) (marks ht g b s i u k) ≤ hitSum ht b g s i n D u :=
    single_le_sum (f := fun j : Fin n =>
      shortFlag D (walk ht g i n) (marks ht g b s i u j))
      (fun _ _ => by unfold shortFlag; split <;> simp) (mem_univ k)
  rw [shortFlag,ite_eq_left hx] at he
  exact hh.not_ge he

omit [Fintype A] in
theorem hit_mean (s : c.Starts) (i : I) (n D : ℕ) :
    uniformMean (hitSum ht b g s i n D) =
      (n : ℝ) * uniformMean (shortFlag D (walk ht g i n)) := by
  have he (k : Fin n) : uniformMean (fun u =>
      shortFlag D (walk ht g i n) (marks ht g b s i u k)) =
        uniformMean (shortFlag D (walk ht g i n)) := by
    let z := (c.next ^ k.val) i
    exact mean_equiv (walk ht g (s.base z)
      (if c.name z = b.val then offset s z + 1 else offset s z)).symm _
  unfold hitSum
  rw [mean_sum]
  simp only [he,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

def twoHits (s : c.Starts) (i : I) (n D : ℕ) (u v : Fin (N+1)) :=
  hitSum ht b g s i n D u + hitSum ht b g s i n D v

theorem hits_mean (s : c.Starts) (i : I) (n D N : ℕ) :
    uniformMean (fun f : {z // target z = true} → Perm (Fin (N+1)) =>
      uniformMean fun u => uniformMean fun v => twoHits ht b f s i n D u v) =
        (n : ℝ) * shortShare ht i n D N + (n : ℝ) * shortShare ht i n D N := by
  have he (f : {z // target z = true} → Perm (Fin (N+1))) :
      uniformMean (fun u => uniformMean fun v => twoHits ht b f s i n D u v) =
        uniformMean (hitSum ht b f s i n D) + uniformMean (hitSum ht b f s i n D) := by
    simp only [twoHits,mean_add,mean_const]
  simp only [he,hit_mean,mean_add,mean_smul,shortShare]

omit [Fintype A] in
theorem Roots.short_preserved (h : c.Roots len) (hi : s.base i = i) (hn : len i = n)
    {D : ℕ} {u v : Fin (N+1)} (hh : twoHits ht b g s i n D u v < 1)
    (x : Fin (N+1)) (hx : cycleLength (walk ht g i n) x ≤ D) :
    cycleLength (walk ht (change g b u v) i n) x = cycleLength (walk ht g i n) x := by
  rw [h.switched_word ht g b hi hn]
  apply length_untouched _ _ _ _ _ _ _ hx
  · exact avoid_short ht b g D ((le_add_of_nonneg_right
      (hitSum_nonneg ht b g s i n D v)).trans_lt hh)
  · exact avoid_short ht b g D ((le_add_of_nonneg_left
      (hitSum_nonneg ht b g s i n D u)).trans_lt hh)
end Circuits

end
end FerayNonpower.Joint
