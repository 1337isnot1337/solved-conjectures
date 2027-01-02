import Conjectures.GyarfasNearlyBipartite.LocalSplitsA
import Conjectures.GyarfasNearlyBipartite.LocalSplitsB
import Conjectures.GyarfasNearlyBipartite.LocalSplitsC
import Conjectures.GyarfasNearlyBipartite.LocalSplitsD
import Conjectures.GyarfasNearlyBipartite.LocalSplitsE
import Conjectures.GyarfasNearlyBipartite.LocalSplitsF
import Conjectures.GyarfasNearlyBipartite.LocalSplitsG
import Conjectures.GyarfasNearlyBipartite.LocalSplitsH

/-!
# The disk pairs of the six tests are always linked

The parts of the search are put together.
-/

namespace GyarfasNearlyBipartite

theorem subsetWalk_0 : subsetWalk (localTest 0) (branchSites 0) [] = true :=
  subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_0_rest11
            walk_0_12_rest11)
          walk_0_7_rest12)
        walk_0_6_rest13)
      walk_0_5_rest14)
    (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_0_4_rest12
          walk_0_4_7_rest12)
        walk_0_4_6_rest13)
      walk_0_4_5_rest14)

theorem subsetWalk_1 : subsetWalk (localTest 1) (branchSites 1) [] = true :=
  subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_1_rest11
            walk_1_12_rest11)
          walk_1_3_rest12)
        walk_1_2_rest13)
      walk_1_1_rest14)
    (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_1_0_rest12
          walk_1_0_3_rest12)
        walk_1_0_2_rest13)
      walk_1_0_1_rest14)

theorem subsetWalk_2 : subsetWalk (localTest 2) (branchSites 2) [] = true :=
  subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_2_rest11
            walk_2_16_rest11)
          walk_2_11_rest12)
        walk_2_10_rest13)
      walk_2_9_rest14)
    (subsetWalk_cons (subsetWalk_cons walk_2_8_rest13
        walk_2_8_10_rest13)
      walk_2_8_9_rest14)

theorem subsetWalk_3 : subsetWalk (localTest 3) (branchSites 3) [] = true :=
  subsetWalk_cons (subsetWalk_cons walk_3_rest14
      walk_3_1_rest14)
    (subsetWalk_cons walk_3_0_rest14
      walk_3_0_1_rest14)

theorem subsetWalk_4 : subsetWalk (localTest 4) (branchSites 4) [] = true :=
  subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_4_rest11
            walk_4_12_rest11)
          walk_4_3_rest12)
        walk_4_2_rest13)
      walk_4_1_rest14)
    (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_4_0_rest12
          walk_4_0_3_rest12)
        walk_4_0_2_rest13)
      walk_4_0_1_rest14)

theorem subsetWalk_5 : subsetWalk (localTest 5) (branchSites 5) [] = true :=
  subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons (subsetWalk_cons walk_5_rest11
            walk_5_16_rest11)
          walk_5_15_rest12)
        walk_5_14_rest13)
      walk_5_13_rest14)
    walk_5_12_rest15

/-- For each of the six tests, take any set of sites at its four branch ports in which every two
sites are admissible together. Cut the disk at these sites and attach the pairs of the test at the
copies that serve the specified gates. Then the interval inequalities hold. -/
theorem gatePairs_linked {q : ℕ} (hq : q < 6) (s : List ℕ) (hs : s.Sublist (branchSites q))
    (hp : s.Pairwise fun a b => pairOK (siteOf a) (siteOf b) = true) :
    Linked (s.map siteOf) (copyPairs q (s.map siteOf)) := by
  refine linked_of_subsetWalk hq ?_ s hs hp
  match q, hq with
  | 0, _ => exact subsetWalk_0
  | 1, _ => exact subsetWalk_1
  | 2, _ => exact subsetWalk_2
  | 3, _ => exact subsetWalk_3
  | 4, _ => exact subsetWalk_4
  | 5, _ => exact subsetWalk_5
  | n + 6, h => omega

end GyarfasNearlyBipartite
