import Conjectures.APNInverseDistance.Certificate

/-! # Finite certificate for `n = 7`

Concrete model of `𝔽_{2^7}` modulo `0x83` (constant term in the low bit), with
packed exponential and logarithm tables for the generator `X` and the packed mask of the
criterion `Good`.  All tables and counts are checked by kernel evaluation.
Here every normalized row has at least `18` triples, while one Kloosterman sum has
absolute value `21`, so `ℓ < 18`.
-/

namespace APNInverseDistance

/-- The concrete model of `𝔽_{2^7}`. -/
def data7 : Data where
  n := 7
  m := 131
  ex := 2120554631669334190655558189701300446703750547873574662227758752601028683762553813163900280148940558177636536641860336055841903583808584996252479132321820934452753518485228778756196195950785654670671716782143826019531380478776957959333815682334073330007878554334855425
  lg := 503303598964455612746452337709073893966579758278161096143550713934713639264772211869980381528757591005896241120044067867836616769464179424350257294367796179758793383218588503166040635140982510427880193252580181704818945443102157276410608089680397520114585705893624561664
  gm := 241951044433502263861348522560334731946

set_option maxHeartbeats 0 in
theorem data7_check : data7.gapCheck 18 13 = true := by
  decide +kernel

/-- **Dimension 7**: `d(I, G) ≥ ℓ + 2` for every APN map `G ≠ I` on a field of order `2^7`. -/
theorem ell_add_two_le_dist_7 {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (hcard : Fintype.card F = 2 ^ 7) {G : F → F} (hG : IsAPN G) (hne : G ≠ fun x => x⁻¹) :
    ell F 7 + 2 ≤ (hammingDist G (fun x : F => x⁻¹) : ℤ) :=
  ell_add_two_le_of_gapCheck (D := data7) data7_check hcard (by decide) hG hne

end APNInverseDistance
