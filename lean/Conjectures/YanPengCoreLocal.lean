import Conjectures.YanPengBalanceDefs
import Conjectures.YanPengCoreCount

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

def K (r : ℕ) : ℕ := 16 * 2^r * r.factorial

theorem K_pos (r : ℕ) : 0 < K r := Nat.mul_pos (by positivity) (Nat.factorial_pos r)

end
end YanPengSparsePerfection.Turan
