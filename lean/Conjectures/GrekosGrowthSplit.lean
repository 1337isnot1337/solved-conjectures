import Conjectures.GrekosGrowthChoices

/-! Take H = 4K. Choose small positive representatives of each prescribed
class, with total plus the extra term below K. Reduce the remaining sum
to the interval [K,5K), then put the extra multiple of the period in two
positions. Each position receives at most 3K above its representative. -/

namespace GrekosOrderGrowth.RowDevice
open Finset
noncomputable section

variable {m R l h c n K : ℕ}

def level (h m R : ℕ) := (2*h*((R+2)*m)+R+1)*m

theorem level_large (hm : 0 < m) : 2*h*((R+2)*m)+R < level h m R :=
  Nat.le_mul_of_pos_right _ hm

theorem period_level (h m R : ℕ) : m ∣ level h m R := dvd_mul_left _ _

private theorem two_parts (hl : 2 ≤ l) {d : ℕ} (hd : d < 5*K) (hm : m ∣ d)
    (hk : m ∣ K) :
    ∃ p : Fin l → ℕ, (∀ j, p j ≤ 3*K ∧ m ∣ p j) ∧ ∑ j, p j = d := by
  let u : Fin l := ⟨0,by omega⟩
  let v : Fin l := ⟨1,hl⟩
  have e : u ≠ v := fun he => by cases congrArg Fin.val he
  let x := min d (3*K)
  have hx : m ∣ x := by
    rcases le_total d (3*K) with le|le
    · rwa [show x = d from min_eq_left le]
    rw [show x = 3*K from min_eq_right le]
    exact dvd_mul_of_dvd_right hk _
  have hy : m ∣ d-x := Nat.dvd_sub hm hx
  refine ⟨fun j => (if j=u then x else 0) + (if j=v then d-x else 0),?_,?_⟩
  · intro j
    by_cases a : j = u
    · simp only [a,e,ite_true,ite_false,add_zero]
      exact ⟨min_le_right _ _,hx⟩
    by_cases b : j = v
    · simp only [ite_eq_right a,ite_eq_left b,zero_add]
      exact ⟨by unfold x; omega,hy⟩
    simp [a,b]
  rw [sum_add_distrib]
  simp only [sum_ite_eq',mem_univ,ite_true]
  exact Nat.add_sub_of_le (min_le_left _ _)

private def base (m R v : ℕ) := (R+1)*m + v%m

private theorem base_bounds (hm : 0 < m) (v : ℕ) :
    R < base m R v ∧ base m R v ≤ (R+2)*m ∧ base m R v ≡ v [MOD m] := by
  have lo := Nat.le_mul_of_pos_right (R+1) hm
  have hi := Nat.mod_lt v hm
  unfold base
  rw [show (R+2)*m = (R+1)*m + m by ring]
  exact ⟨by omega,by omega,by simp [Nat.ModEq]⟩

theorem split (hm : 0 < m) (hk : m ∣ K) (hu : 2*h*((R+2)*m)+R < K)
    (hl : 2 ≤ l) (hl' : l ≤ 2*h) (v : Fin l → ℕ)
    (hn : 4*K ≤ n) (hc : c ≤ R) (eq : (∑ j, v j) + c ≡ n [MOD m]) :
    ∃ Q, ∃ b : Fin l → ℕ, (∀ j, R < b j ∧ b j < 4*K ∧ b j ≡ v j [MOD m]) ∧
      (∑ j, b j) + 4*K*Q + c = n := by
  let B := fun j => base m R (v j)
  let t := ∑ j, B j
  have hb (j) : R < B j ∧ B j ≤ (R+2)*m ∧ B j ≡ v j [MOD m] := base_bounds hm _
  have ht : t ≤ 2*h*((R+2)*m) := by
    refine le_trans ?_ (Nat.mul_le_mul_right ((R+2)*m) hl')
    simpa using sum_le_sum (s:=univ) fun j _ => (hb j).2.1
  have hp : 0 < 4*K := by omega
  let Q := (n-K)/(4*K)
  let S := K + (n-K)%(4*K)
  have hs : K ≤ S ∧ S < 5*K := by
    have := Nat.mod_lt (n-K) hp
    unfold S
    omega
  have ns : S+4*K*Q = n := by
    have := Nat.mod_add_div (n-K) (4*K)
    unfold S Q
    omega
  have e : t+c ≡ n [MOD m] :=
    ((total univ (x:=B) (y:=v) (fun j => (hb j).2.2)).add_right c).trans eq
  have es : n ≡ S [MOD m] := by
    rw [← ns,Nat.add_modEq_left_iff]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hk _) _
  have hd := (e.trans es).dvd'
  obtain ⟨p,hp',ep⟩ := two_parts hl (by omega : S-(t+c) < 5*K) hd hk
  refine ⟨Q,fun j => B j + p j,fun j => ?_,?_⟩
  · dsimp only
    have a : B j ≤ t := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)
    obtain ⟨lo,_,be⟩ := hb j
    obtain ⟨up,pe⟩ := hp' j
    exact ⟨by omega,by omega,(Nat.add_modEq_left_iff.mpr pe).trans be⟩
  rw [sum_add_distrib,ep]
  change t + _ + _ + _ = n
  omega

end
end GrekosOrderGrowth.RowDevice
