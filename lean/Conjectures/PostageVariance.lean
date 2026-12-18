import Conjectures.PostageShort

namespace Postage.Place
open Finset
noncomputable section


variable {K d h n B R U M Y Z W : ℕ}

/-- Summing the centered squares uses the total number of surviving edges.
No estimate at an individual location is needed. -/
theorem aggregate (hk : 0 < K) (hu : U ≤ (n+h+1)*B)
    (hy : W*(n*K*B) ≤ Y + W*((d+3)*K*B))
    (hz : Z ≤ W*((n+1)*K^2*B))
    (hm : M*K^2 + (R*(2*K))*Y ≤ R*(Z + W*(U*K^2))) :
    M ≤ W*((2*d+h+8)*R*B) := by
  have hv : U*K^2 ≤ (n+h+1)*B*K^2 := Nat.mul_le_mul_right _ hu
  let A := R*(2*K)
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hk 2)
  suffices M*K^2 + A*(W*(n*K*B)) ≤ W*((2*d+h+8)*R*B)*K^2 + A*(W*(n*K*B)) from
    Nat.le_of_add_le_add_right this
  calc
    _ ≤ M*K^2 + A*(Y + W*((d+3)*K*B)) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left _ hy) _
    _ = M*K^2 + A*Y + A*(W*((d+3)*K*B)) := by rw [mul_add A,add_assoc]
    _ ≤ R*(Z + W*(U*K^2)) + A*(W*((d+3)*K*B)) := Nat.add_le_add_right hm _
    _ ≤ R*(W*((n+1)*K^2*B) + W*((n+h+1)*B*K^2)) + A*(W*((d+3)*K*B)) :=
      Nat.add_le_add_right
        (Nat.mul_le_mul_left _ (Nat.add_le_add hz (Nat.mul_le_mul_left _ hv))) _
    _ = _ := by dsimp [A];ring

end
end Postage.Place
