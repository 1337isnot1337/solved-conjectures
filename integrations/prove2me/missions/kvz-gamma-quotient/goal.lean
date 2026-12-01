import Definitions.Def_Prove2MeGammaQuotientSign

open Prove2MeGammaQuotientSign

open scoped BigOperators

theorem Prove2MeGammaQuotientSign.all_order_signature (d : ℝ) (hd : 0 < d) (r : ℕ) (hr : 0 < r)
    (x y : Fin r → ℝ) (hx : StrictMono x) (hy : StrictMono y)
    (hpositive : ∀ i j, 0 < x i + y j) :
    MatchesSign (kernelMatrix d x y).det (signature r d) := by sorry
