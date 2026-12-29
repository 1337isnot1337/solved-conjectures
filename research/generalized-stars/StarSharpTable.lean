import StarSharpMarch
import Mathlib.Tactic.IntervalCases

/-! # Integer certificate for q from one to eleven

For fixed s and E we test the greatest integer h allowed by a violation
and the heavy column inequality. An estimate independent of h handles s ≥ k.
Each list is a sequence of lower bounds for 1000 times 1+1/x.
-/
namespace Stars.Extras.Sharp

def cell (q j T U s E : ℕ) : Bool :=
  let X := s*(q+j+E)+E
  let H := min (((U-1000)*X-1)/(1000*s)) (s*(q+j+E)/(E+1))
  decide (H < s+j+1 ∨ 1000*s*H+1000*X < T*(X+s^2) ∨
    s = 1 ∧ q*H < (q+j+E)*j+(j+E)*H)

def checkStep (q j k T U : ℕ) : Bool :=
  let A := (j+1)*(q+j)+(k+1)*(q+j-1)
  decide (1000 ≤ U ∧ U*A ≤ T*A+T*k*(j+1)) &&
    (List.range k).all fun s => (List.range (s*(q+j-1)/(j+1))).all (cell q j T U s)

def chainOK (q j k T : ℕ) : List ℕ → Bool
  | [] => decide (j ≤ 2*q ∧ (q+j)*T+3*q*1000 ≤ 3*q*T)
  | U :: rest => checkStep q (j+1) k T U && chainOK q (j+1) k U rest

set_option maxRecDepth 4096 in
theorem table {q : ℕ} (hq : 1 ≤ q) (small : q < 12) :
    ∃ k L, chainOK q 0 k (1000+500/q) L = true := by
  interval_cases q
  · exact ⟨5, [3000], by decide +kernel⟩
  · exact ⟨8, [1888,3000], by decide +kernel⟩
  · exact ⟨6, [1571,2200,3000], by decide +kernel⟩
  · exact ⟨6, [1421,1800,2417], by decide +kernel⟩
  · exact ⟨5, [1333,1600,1947,2444,3000], by decide +kernel⟩
  · exact ⟨5, [1272,1500,1857,2300], by decide +kernel⟩
  · exact ⟨4, [1235,1444,1695,2017,2398], by decide +kernel⟩
  · exact ⟨4, [1200,1384,1619,1888,2216], by decide +kernel⟩
  · exact ⟨4, [1181,1307,1500,1740,1967,2266], by decide +kernel⟩
  · exact ⟨4, [1157,1285,1457,1645,1848,2124,2411], by decide +kernel⟩
  · exact ⟨4, [1148,1266,1428,1600,1800,2053,2333], by decide +kernel⟩

end Stars.Extras.Sharp
