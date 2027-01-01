import Conjectures.PartialCubeProfiles.CntLow
import Conjectures.PartialCubeProfiles.Flat
import Conjectures.PartialCubeProfiles.Goal
import Conjectures.PartialCubeProfiles.Orig
import Conjectures.PartialCubeProfiles.Region
import Conjectures.PartialCubeProfiles.Whole

/-!
# Visit profiles of a transient walk and the largest partially covered cube

For simple random walk on `ℤ^d`, `d ≥ 3`, and `R_n = (log n)^(1/(d-2))`, this development determines the joint limits of the occupation measure and
of all finite patterns of visit counts of the path, seen from any lattice point at scale `R_n` in any time interval of length at most `b R_n^d`. It then
determines the largest cube of which a fraction `p` is visited. The main theorems are in the namespace `PartialCubeProfiles`.

* `limit_set`: Theorem 1. The limits are the statistics of the functions `h ≥ 0` with `(1/(2d)) ∫ |∇h|² ≤ 1` and `∫ h² ≤ b`.
* `ilc_laplace`, `patt_lim`, `region_lim`: the local counts have the law of random interlacements at level `h²` in spatial averages.
* `fixed_cube`, `fixed_cube_profile`: the probability that a fraction of one cube is visited, and the profile given this event.
* `fixed_upper_top`, `fixed_lower_top`, `fixed_cube_profile_top`: the same bounds for the whole infinite path.
* `exists_min`, `min_unique`, `Ip_cont`, `euler`, `mini_potential`, `mass_lt_top_iff`: the variational problem for one cube.
* `largest_cubes`, `largest_patterns`: Theorem 2. The radius, the distance of the centres and the unique profile of the largest cubes.
* `largest_own_scale`: the limits around the largest cubes in units of the cube radius.
* `rho_top_iff`, `Hpb_not_flat`: a finite budget attains the unrestricted radius exactly for `d ≥ 5`, and the unrestricted profile is not constant in its cube.
* `centres`: the number of distinct centres at smaller radii.
* `origin_stable`: the largest radius for cubes centred at the origin.
* `moving_cube_limits`: the formalization goal stated with the written result.
-/
