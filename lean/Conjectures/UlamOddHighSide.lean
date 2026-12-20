import Conjectures.UlamOddHighSplit
import Conjectures.UlamOddHighIndex
import Conjectures.UlamOddGain

/-! A residual pair always supplies its required share. With few petals, alignment is used with empty labels and the cardinality parameter from the heavy family. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {n m d r j k i h b : ℕ} {A B J : System (Fin n)}
  {S T I U : Finset (Fin n)} {x : Fin n} {t z C N : ℝ}

open Align

def Quota (d n h : ℕ) (t C : ℝ) : Prop :=
  ∀ b j : ℕ, 0 < b → 0 < j → (b = height n t ∨ j ≤ (d*b)^d) →
    ∀ Q R : System (Fin n), Source d C t Q → Stock d j t R → Hit Q R ((h:ℝ)/b)

theorem quota (hd : 2 ≤ d) (align : Lemma d) (limit : 16 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      ∀ {t x : ℝ}, Middle d n t → 0 < x → x ≤ c →
        Quota d n ⌈x*t*log n/denom d n t⌉₊ t C := by
  have pc : 0 < C := by linarith
  obtain ⟨y,py,win⟩ := align (width d) C (by linarith)
  let c := min 1 (y/(1+2*(d:ℝ)^2))
  have pc' : 0 < c := by unfold c; positivity
  have one : c ≤ 1 := min_le_left _ _
  have ls : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,pc',one,?_⟩
  filter_upwards [win,levels hd,ls.eventually (eventually_ge_atTop (2*tariff d C))]
    with n use_align high fee
  intro t x mid _px small b j pb pj alt Q R source stock
  have s := high mid
  have pl := s.pl
  have pt := s.pt
  have bound : ⌈x*t*log n/denom d n t⌉₊ ≤ height n t := by
    apply Nat.ceil_mono
    rw [mul_assoc]
    exact (div_le_self (by positivity) (denom_one _ _ _)).trans
      (mul_le_of_le_one_left (by positivity) (small.trans one))
  by_cases enough : b = height n t ∨ (log n)^(d+2) ≤ b
  · exact (match_pair hd source stock.uniform s.pos s.log.le pt pc s.ph s.upper stock.absolute).mono
      (large_payment s fee pc pb bound enough)
  push Not at enough
  have sz := alt.resolve_left enough.1
  have large : (1:ℝ) ≤ j := by exact_mod_cast pj
  have target : Target d (width d) C t j R (fun _ => ∅) := by
    refine ⟨stock.uniform,stock.relative.trans (by gcongr),?_,?_⟩
    · intro e _
      rw [card_empty,Nat.cast_zero]
      positivity
    intro S i _
    simp only [notMem_empty,and_false,filter_false,card_empty,Nat.cast_zero]
    positivity
  obtain ⟨F,sub,p,maps,_,cnt⟩ := use_align mid large (relative_limit s sz enough.2.le) source target
  have cost : x*(1+2*(d:ℝ)^2) ≤ y :=
    (le_div_iff₀ (by positivity)).mp (small.trans (min_le_right _ _))
  have paid := earn (show 0 < d by omega) pb pj sz (denom_one d n t)
    (show x*t*log n*(1+2*(d:ℝ)^2) ≤ y*t*log n by
      linarith only [mul_le_mul_of_nonneg_right cost (show 0 ≤ t*log n by positivity)]) cnt
  exact ⟨F,sub,p,maps,(div_le_iff₀ (by positivity)).mpr (by exact_mod_cast paid)⟩

end
end Ulam.Odd.High
