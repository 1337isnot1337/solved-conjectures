import Conjectures.ErdosMinimumOverlapMoments.MixtureCheck
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.FinCases

/-!
# Integer checks for the three published mixtures

The source weights in the three mixture files of Sonny's report 84 are recorded over the common
denominator `10^9`.  For each mixture, one packed product of natural numbers holds an upper bound
for the averaged tent overlap at every native lag.  `PublishedMixtures.lean` proves that the checks
are sound.
-/

set_option autoImplicit false
set_option Elab.async false

namespace ErdosMinimumOverlapMoments

/-! ## Weights and integer checks -/

/-- Weight numerators of `cert_deepest_even_minimax_ceiling.json`. -/
def weightsCeiling : List Nat := [
  500453, 31310640, 249519, 40477800, 7346891, 1180153, 630160, 8928360, 584446, 14457047,
  37356590, 23170325, 625490, 821550, 154737, 8501758, 578049, 6860901, 2465204, 21138046,
  1948944, 14323842, 45469451, 6141511, 3665990, 733376, 1696268, 293029, 9030, 3641257, 6303619,
  43524518, 18735461, 42529814, 42193148, 14840929, 22749435, 221255, 41699953, 15100699, 2519942,
  3108980, 259488, 13757495, 1039937, 5426997, 29707396, 572621, 152546, 725958, 13414473, 951892,
  15934010, 22014127, 24902332, 12340955, 4281588, 25879178, 7542009, 2627782, 1475159, 1343502,
  22180902, 7287773, 45108459, 21710521, 7055092, 45578067, 6481171, 3518518, 19468292, 4682270,
  316270, 6437831, 1573983, 664754, 968344, 1058828, 9061999, 28643, 24717846, 3106736, 5962112,
  4698859, 5137802, 3406190, 9542704, 3412831, 2809504, 2779731, 8105953]

/-- Weight numerators of `cert_even_3d_champion_n192.json`. -/
def weightsThree : List Nat := [
  18144061, 1569534, 46696806, 13195729, 8678175, 42538764, 803319, 37875613, 35752645, 60295437,
  34381527, 3168050, 16855627, 2798356, 7278969, 9670967, 8440157, 49643996, 8605453, 9256095,
  6809979, 10245676, 489165, 26429590, 15369734, 1050668, 7582159, 224791, 63879, 14922463,
  6101270, 83698651, 15822792, 40178, 528995, 5575773, 7830, 46333683, 30750081, 31575877, 537539,
  7228848, 9765654, 28310951, 16040796, 44697, 26767878, 582151, 70042, 11702816, 18014363,
  3868673, 4437212, 28378830, 11596078, 14638094, 742920, 1488739, 257019, 17883461, 1629085,
  847201, 301946, 8228644, 864185, 1008558, 8665773, 8240802, 6097588, 2256767, 7865886, 99766,
  11222, 9501762, 1660024, 4044023, 159783, 2272989, 3837742, 3855558, 2444676, 2170309, 1780330,
  369179, 156927]

/-- Weight numerators of `cert_even_4d_champion_n192.json`. -/
def weightsFour : List Nat := [
  2205668, 72458, 37539978, 5566074, 28843651, 9770478, 3127089, 36311299, 8100764, 3615048,
  11822018, 1484604, 95602, 10360278, 5143555, 928920, 191514, 66248126, 14287005, 11266431,
  22785438, 8373316, 51483752, 21456675, 30713740, 9409624, 28123963, 764411, 29531081, 55375657,
  856193, 25620138, 4815241, 70219033, 468881, 6481821, 1565407, 31978104, 451820, 1816698,
  1209147, 64279829, 8717466, 21569715, 4352056, 457778, 12287468, 2860688, 13734543, 15458181,
  32329994, 2033845, 15250809, 1468365, 18357176, 1688863, 12315145, 10208999, 4175047, 3926654,
  7223535, 38679614, 4227009, 1303151, 259329, 454499, 1682233, 4625441, 1398980, 1141855,
  1729065, 2851893, 8422867, 3329195, 5098541, 2986595, 160900, 102005, 3405766, 1620195, 440936,
  532290, 82784, 491030, 1154591, 642380]

/-- Profiles of `cert_deepest_even_minimax_ceiling.json`. -/
def profilesCeiling : List Atom :=
  [atomsCeiling0, atomsCeiling1, atomsCeiling2, atomsCeiling3, atomsCeiling4].flatten

/-- Profiles of `cert_even_3d_champion_n192.json`. -/
def profilesThree : List Atom :=
  [atomsThree0, atomsThree1, atomsThree2, atomsThree3, atomsThree4].flatten

/-- Profiles of `cert_even_4d_champion_n192.json`. -/
def profilesFour : List Atom :=
  [atomsFour0, atomsFour1, atomsFour2, atomsFour3, atomsFour4].flatten

/-- The three published mixtures, as lists of weight numerators and profiles. -/
def publishedMixture : Fin 3 → List (ℕ × Atom)
  | 0 => weightsCeiling.zip profilesCeiling
  | 1 => weightsThree.zip profilesThree
  | 2 => weightsFour.zip profilesFour

/-- An integer upper bound for `2^236 w / D^2`. -/
def mixScale (w D : ℕ) : ℕ := w * 2 ^ 236 / (D * D) + 1

/-- The scaled sum of the packed products of the profiles. -/
def mixPacked : List (ℕ × Atom) → ℕ
  | [] => 0
  | p :: l => mixScale p.1 p.2.den * packedProduct p.2.den (p.2.spins false) + mixPacked l

/-- The sum of the coefficients packed in `mixPacked`. -/
def mixSize : List (ℕ × Atom) → ℕ
  | [] => 0
  | p :: l => mixScale p.1 p.2.den *
      ((heightsA p.2.den (p.2.spins false)).sum * (heightsB p.2.den (p.2.spins false)).sum) +
        mixSize l

/-- The first `k` digits of `P` are at most `c`. -/
def digitsLe (c : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k + 1, P => decide (P % packBase ≤ c) && digitsLe c k (P / packBase)

/-- The cap `191/500` in the units of the packed sum. -/
def capUnits : ℕ := 191 * 4608000000 * 2 ^ 236

/-- All integer checks for one published mixture. -/
def mixtureCheck (l : List (ℕ × Atom)) : Bool :=
  decide ((l.map Prod.fst).sum = 10 ^ 9) && decide (mixSize l * 6 < packBase) &&
    digitsLe capUnits 385 (mixPacked l * pack packBase [1, 4, 1])

theorem mixtureCeiling_check : mixtureCheck (publishedMixture 0) = true := by decide +kernel

theorem mixtureThree_check : mixtureCheck (publishedMixture 1) = true := by decide +kernel

theorem mixtureFour_check : mixtureCheck (publishedMixture 2) = true := by decide +kernel

theorem publishedMixture_checked : ∀ i, mixtureCheck (publishedMixture i) = true
  | 0 => mixtureCeiling_check
  | 1 => mixtureThree_check
  | 2 => mixtureFour_check

/-- The mixtures have 91, 85 and 86 profiles. -/
theorem publishedMixture_length :
    (publishedMixture 0).length = 91 ∧ (publishedMixture 1).length = 85 ∧
      (publishedMixture 2).length = 86 := by decide +kernel

/-- Together, the profiles of the three mixtures are exactly the 262 listed profiles. -/
theorem publishedMixture_profiles :
    (publishedMixture 0).map Prod.snd ++ (publishedMixture 1).map Prod.snd ++
      (publishedMixture 2).map Prod.snd = atoms := by
  have h0 : (publishedMixture 0).map Prod.snd = profilesCeiling :=
    List.map_snd_zip (by decide +kernel)
  have h1 : (publishedMixture 1).map Prod.snd = profilesThree :=
    List.map_snd_zip (by decide +kernel)
  have h2 : (publishedMixture 2).map Prod.snd = profilesFour :=
    List.map_snd_zip (by decide +kernel)
  rw [h0, h1, h2, profilesCeiling, profilesThree, profilesFour, ← List.flatten_append,
    ← List.flatten_append]
  rfl

lemma publishedMixture_mem (i : Fin 3) {p : ℕ × Atom} (hp : p ∈ publishedMixture i) :
    p.2 ∈ atoms := by
  have h : p.2 ∈ (publishedMixture i).map Prod.snd := List.mem_map_of_mem hp
  rw [← publishedMixture_profiles, List.mem_append, List.mem_append]
  fin_cases i
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr h

end ErdosMinimumOverlapMoments
