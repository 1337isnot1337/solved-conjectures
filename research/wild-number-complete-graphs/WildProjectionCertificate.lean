import WildProjectionPlan
import WildProjectionCasesA
import WildProjectionCasesB
import WildProjectionCasesC

/-!
# Prescriptions for the 99 representative profiles

The first two ordered pairs specify the required incidences. Each
remaining pair gives a permutation of the teams and an optional family
of layouts. An absent family selects the direct price bound.
-/

namespace WildFour.Factorization
set_option maxHeartbeats 0
set_option maxRecDepth 8192

private def profile00 : ProjProfiles := ![⟨0,0,0,3,3,4,1,0,0⟩,⟨3,3,3,0,1,0,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan00 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile00, projPlan_sound (0,1) (2,2)
    [(4,some layoutProof00_00),
      (0,some layoutProof00_01)] (by decide +kernel)⟩

private def profile01 : ProjProfiles := ![⟨0,1,0,2,4,3,1,0,0⟩,⟨3,2,3,1,0,1,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan01 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile01, projPlan_sound (2,2) (0,0)
    [(3,some layoutProof01_00),
      (0,some layoutProof01_01)] (by decide +kernel)⟩

private def profile02 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨2,2,3,2,1,0,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan02 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile02, projPlan_sound (0,1) (2,2)
    [(5,none),
      (5,none)] (by decide +kernel)⟩

private def profile03 : ProjProfiles := ![⟨1,3,2,1,3,0,1,0,0⟩,⟨0,0,0,3,4,3,0,1,0⟩,⟨2,0,1,3,0,4,0,0,1⟩]

private def plan03 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile03, projPlan_sound (0,1) (1,2)
    [(2,none),
      (4,some layoutProof03_01)] (by decide +kernel)⟩

private def profile04 : ProjProfiles := ![⟨2,2,3,2,0,1,1,0,0⟩,⟨0,0,0,3,4,3,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan04 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile04, projPlan_sound (2,1) (0,0)
    [(0,some layoutProof04_00),
      (0,some layoutProof04_01)] (by decide +kernel)⟩

private def profile05 : ProjProfiles := ![⟨0,2,1,2,4,1,1,0,0⟩,⟨3,1,2,1,0,3,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan05 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile05, projPlan_sound (2,2) (0,0)
    [(0,some layoutProof05_00),
      (4,some layoutProof05_01),
      (0,some layoutProof05_02)] (by decide +kernel)⟩

private def profile06 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨2,3,2,0,3,0,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan06 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile06, projPlan_sound (0,2) (2,2)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile07 : ProjProfiles := ![⟨0,0,0,3,3,4,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨2,2,2,2,1,1,0,0,1⟩]

private def plan07 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile07, projPlan_sound (1,1) (1,0)
    [(0,some layoutProof07_00),
      (0,none),
      (0,some layoutProof07_02),
      (0,some layoutProof07_03)] (by decide +kernel)⟩

private def profile08 : ProjProfiles := ![⟨1,2,1,1,3,2,1,0,0⟩,⟨2,1,2,2,1,2,0,1,0⟩,⟨0,0,0,4,3,3,0,0,1⟩]

private def plan08 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile08, projPlan_sound (0,1) (2,2)
    [(0,some layoutProof08_00),
      (0,some layoutProof08_01),
      (0,some layoutProof08_02),
      (0,some layoutProof08_03)] (by decide +kernel)⟩

private def profile09 : ProjProfiles := ![⟨0,2,2,3,3,0,1,0,0⟩,⟨0,0,0,3,4,3,0,1,0⟩,⟨3,1,1,1,0,4,0,0,1⟩]

private def plan09 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile09, projPlan_sound (1,2) (2,1)
    [(4,some layoutProof09_00),
      (4,some layoutProof09_01)] (by decide +kernel)⟩

private def profile10 : ProjProfiles := ![⟨0,0,0,3,3,4,1,0,0⟩,⟨1,2,1,1,4,1,0,1,0⟩,⟨2,1,2,3,0,2,0,0,1⟩]

private def plan10 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile10, projPlan_sound (0,1) (1,2)
    [(1,none),
      (1,none)] (by decide +kernel)⟩

private def profile11 : ProjProfiles := ![⟨1,2,1,1,3,2,1,0,0⟩,⟨0,0,0,3,4,3,0,1,0⟩,⟨2,1,2,3,0,2,0,0,1⟩]

private def plan11 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile11, projPlan_sound (0,1) (2,1)
    [(2,none),
      (0,some layoutProof11_01),
      (2,none)] (by decide +kernel)⟩

private def profile12 : ProjProfiles := ![⟨2,3,2,0,2,1,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨0,0,1,5,2,2,0,0,1⟩]

private def plan12 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile12, projPlan_sound (1,1) (1,0)
    [(0,some layoutProof12_00),
      (3,some layoutProof12_01),
      (3,some layoutProof12_02),
      (0,some layoutProof12_03)] (by decide +kernel)⟩

private def profile13 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨2,1,3,3,0,1,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan13 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile13, projPlan_sound (0,1) (2,1)
    [(0,some layoutProof13_00),
      (0,some layoutProof13_01)] (by decide +kernel)⟩

private def profile14 : ProjProfiles := ![⟨2,1,0,0,2,5,1,0,0⟩,⟨1,1,3,4,1,0,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan14 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile14, projPlan_sound (0,2) (2,1)
    [(3,some layoutProof14_00),
      (5,none)] (by decide +kernel)⟩

private def profile15 : ProjProfiles := ![⟨2,2,3,2,0,1,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan15 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile15, projPlan_sound (1,2) (2,2)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile16 : ProjProfiles := ![⟨1,2,3,3,1,0,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan16 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile16, projPlan_sound (1,1) (1,0)
    [(3,some layoutProof16_00),
      (3,some layoutProof16_01),
      (3,none),
      (0,some layoutProof16_03)] (by decide +kernel)⟩

private def profile17 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨2,2,2,1,2,1,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan17 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile17, projPlan_sound (0,2) (2,2)
    [(4,none),
      (4,none),
      (4,some layoutProof17_02)] (by decide +kernel)⟩

private def profile18 : ProjProfiles := ![⟨0,0,1,4,2,3,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨2,2,1,1,2,2,0,0,1⟩]

private def plan18 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile18, projPlan_sound (1,1) (1,0)
    [(0,some layoutProof18_00),
      (0,none),
      (0,some layoutProof18_02),
      (0,some layoutProof18_03),
      (3,some layoutProof18_04),
      (0,some layoutProof18_05)] (by decide +kernel)⟩

private def profile19 : ProjProfiles := ![⟨1,2,1,1,3,2,1,0,0⟩,⟨2,0,2,3,0,3,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan19 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile19, projPlan_sound (0,1) (2,1)
    [(3,some layoutProof19_00),
      (3,some layoutProof19_01),
      (0,some layoutProof19_02)] (by decide +kernel)⟩

private def profile20 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨1,2,2,2,3,0,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan20 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile20, projPlan_sound (1,1) (2,1)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile21 : ProjProfiles := ![⟨2,1,1,1,1,4,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan21 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile21, projPlan_sound (0,1) (2,1)
    [(3,some layoutProof21_00),
      (3,some layoutProof21_01),
      (3,some layoutProof21_02),
      (5,none)] (by decide +kernel)⟩

private def profile22 : ProjProfiles := ![⟨0,2,1,2,4,1,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨2,1,2,3,0,2,0,0,1⟩]

private def plan22 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile22, projPlan_sound (1,2) (0,0)
    [(0,some layoutProof22_00),
      (4,some layoutProof22_01),
      (0,some layoutProof22_02)] (by decide +kernel)⟩

private def profile23 : ProjProfiles := ![⟨3,1,1,0,0,5,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan23 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile23, projPlan_sound (2,2) (2,1)
    [(5,none),
      (3,some layoutProof23_01)] (by decide +kernel)⟩

private def profile24 : ProjProfiles := ![⟨1,1,3,4,0,1,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan24 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile24, projPlan_sound (1,0) (2,2)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile25 : ProjProfiles := ![⟨0,1,3,5,1,0,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨2,2,0,0,3,3,0,0,1⟩]

private def plan25 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile25, projPlan_sound (1,1) (1,0)
    [(3,none),
      (3,some layoutProof25_01)] (by decide +kernel)⟩

private def profile26 : ProjProfiles := ![⟨2,1,2,2,0,3,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan26 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile26, projPlan_sound (1,1) (1,0)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile27 : ProjProfiles := ![⟨1,1,2,3,1,2,1,0,0⟩,⟨2,1,1,1,2,3,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan27 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile27, projPlan_sound (0,2) (2,2)
    [(4,none),
      (4,none),
      (4,some layoutProof27_02),
      (4,none),
      (4,none),
      (4,none)] (by decide +kernel)⟩

private def profile28 : ProjProfiles := ![⟨0,1,2,4,2,1,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨2,2,1,1,2,2,0,0,1⟩]

private def plan28 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile28, projPlan_sound (1,1) (1,0)
    [(3,none),
      (3,none),
      (3,none),
      (0,some layoutProof28_03),
      (3,some layoutProof28_04),
      (3,some layoutProof28_05),
      (3,some layoutProof28_06)] (by decide +kernel)⟩

private def profile29 : ProjProfiles := ![⟨2,1,2,2,0,3,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan29 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile29, projPlan_sound (1,1) (1,0)
    [(4,none),
      (4,none),
      (4,none),
      (4,none),
      (4,none),
      (0,some layoutProof29_05)] (by decide +kernel)⟩

private def profile30 : ProjProfiles := ![⟨2,2,2,1,1,2,1,0,0⟩,⟨1,0,1,3,2,3,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan30 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile30, projPlan_sound (0,2) (0,2)
    [(4,some layoutProof30_00),
      (4,some layoutProof30_01),
      (4,some layoutProof30_02)] (by decide +kernel)⟩

private def profile31 : ProjProfiles := ![⟨0,1,0,2,4,3,1,0,0⟩,⟨1,0,0,2,3,4,0,1,0⟩,⟨2,2,3,3,0,0,0,0,1⟩]

private def plan31 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile31, projPlan_sound (1,1) (1,0)
    [(0,some layoutProof31_00),
      (3,some layoutProof31_01)] (by decide +kernel)⟩

private def profile32 : ProjProfiles := ![⟨1,1,3,4,0,1,1,0,0⟩,⟨2,1,0,0,3,4,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan32 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile32, projPlan_sound (0,1) (2,2)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile33 : ProjProfiles := ![⟨1,2,3,3,1,0,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨0,1,0,3,4,2,0,0,1⟩]

private def plan33 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile33, projPlan_sound (2,2) (2,2)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile34 : ProjProfiles := ![⟨0,0,2,5,1,2,1,0,0⟩,⟨0,1,0,2,5,2,0,1,0⟩,⟨3,2,1,0,1,3,0,0,1⟩]

private def plan34 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile34, projPlan_sound (0,2) (1,0)
    [(0,none),
      (0,some layoutProof34_01),
      (0,some layoutProof34_02)] (by decide +kernel)⟩

private def profile35 : ProjProfiles := ![⟨0,0,2,5,1,2,1,0,0⟩,⟨0,2,0,1,6,1,0,1,0⟩,⟨3,1,1,1,0,4,0,0,1⟩]

private def plan35 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile35, projPlan_sound (0,2) (1,2)
    [(4,some layoutProof35_00),
      (4,some layoutProof35_01)] (by decide +kernel)⟩

private def profile36 : ProjProfiles := ![⟨0,3,1,1,5,0,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨1,0,2,5,0,2,0,0,1⟩]

private def plan36 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile36, projPlan_sound (1,2) (1,0)
    [(4,some layoutProof36_00),
      (3,none)] (by decide +kernel)⟩

private def profile37 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨2,1,2,2,1,2,0,1,0⟩,⟨0,2,0,2,5,1,0,0,1⟩]

private def plan37 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile37, projPlan_sound (1,1) (1,0)
    [(4,none),
      (4,none),
      (4,none),
      (3,some layoutProof37_03)] (by decide +kernel)⟩

private def profile38 : ProjProfiles := ![⟨0,0,2,5,1,2,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨2,2,0,0,3,3,0,0,1⟩]

private def plan38 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile38, projPlan_sound (0,2) (1,0)
    [(0,none),
      (0,some layoutProof38_01),
      (0,some layoutProof38_02)] (by decide +kernel)⟩

private def profile39 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨0,2,0,2,5,1,0,0,1⟩]

private def plan39 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile39, projPlan_sound (2,1) (1,2)
    [(4,some layoutProof39_00),
      (4,some layoutProof39_01)] (by decide +kernel)⟩

private def profile40 : ProjProfiles := ![⟨0,0,2,5,1,2,1,0,0⟩,⟨1,2,1,1,4,1,0,1,0⟩,⟨2,1,0,1,2,4,0,0,1⟩]

private def plan40 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile40, projPlan_sound (0,2) (1,2)
    [(4,some layoutProof40_00),
      (4,some layoutProof40_01),
      (4,some layoutProof40_02),
      (4,some layoutProof40_03)] (by decide +kernel)⟩

private def profile41 : ProjProfiles := ![⟨0,2,0,1,5,2,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨1,1,3,5,0,0,0,0,1⟩]

private def plan41 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile41, projPlan_sound (1,2) (1,0)
    [(3,some layoutProof41_00),
      (3,none)] (by decide +kernel)⟩

private def profile42 : ProjProfiles := ![⟨1,1,3,4,0,1,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨0,2,0,2,5,1,0,0,1⟩]

private def plan42 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile42, projPlan_sound (1,0) (2,0)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile43 : ProjProfiles := ![⟨0,1,3,5,1,0,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan43 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile43, projPlan_sound (1,2) (1,0)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile44 : ProjProfiles := ![⟨1,1,2,3,1,2,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan44 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile44, projPlan_sound (0,2) (1,0)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile45 : ProjProfiles := ![⟨1,1,2,3,1,2,1,0,0⟩,⟨2,0,1,2,1,4,0,1,0⟩,⟨0,2,0,2,5,1,0,0,1⟩]

private def plan45 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile45, projPlan_sound (1,1) (2,0)
    [(4,none),
      (4,none),
      (4,none),
      (4,none)] (by decide +kernel)⟩

private def profile46 : ProjProfiles := ![⟨0,1,1,3,3,2,1,0,0⟩,⟨2,0,0,1,2,5,0,1,0⟩,⟨1,2,2,3,2,0,0,0,1⟩]

private def plan46 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile46, projPlan_sound (1,2) (1,0)
    [(3,none),
      (3,none),
      (3,some layoutProof46_02)] (by decide +kernel)⟩

private def profile47 : ProjProfiles := ![⟨0,1,3,5,1,0,1,0,0⟩,⟨3,0,0,0,1,6,0,1,0⟩,⟨0,2,0,2,5,1,0,0,1⟩]

private def plan47 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile47, projPlan_sound (0,1) (0,1)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile48 : ProjProfiles := ![⟨2,0,0,1,1,6,1,0,0⟩,⟨1,0,3,5,0,1,0,1,0⟩,⟨0,3,0,1,6,0,0,0,1⟩]

private def plan48 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile48, projPlan_sound (0,2) (1,2)
    [(4,none)] (by decide +kernel)⟩

private def profile49 : ProjProfiles := ![⟨3,0,0,0,0,7,1,0,0⟩,⟨0,0,3,6,1,0,0,1,0⟩,⟨0,3,0,1,6,0,0,0,1⟩]

private def plan49 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile49, projPlan_sound (2,2) (2,1)
    [(4,some layoutProof49_00)] (by decide +kernel)⟩

private def profile50 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨2,0,2,3,0,3,0,1,0⟩,⟨0,3,0,1,6,0,0,0,1⟩]

private def plan50 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile50, projPlan_sound (0,2) (1,2)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile51 : ProjProfiles := ![⟨0,0,3,6,0,1,1,0,0⟩,⟨1,2,0,0,5,2,0,1,0⟩,⟨2,1,0,1,2,4,0,0,1⟩]

private def plan51 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile51, projPlan_sound (1,2) (2,2)
    [(0,none),
      (0,some layoutProof51_01)] (by decide +kernel)⟩

private def profile52 : ProjProfiles := ![⟨1,0,2,4,0,3,1,0,0⟩,⟨2,0,1,2,1,4,0,1,0⟩,⟨0,3,0,1,6,0,0,0,1⟩]

private def plan52 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile52, projPlan_sound (0,1) (0,2)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile53 : ProjProfiles := ![⟨0,0,3,6,0,1,1,0,0⟩,⟨3,0,0,0,1,6,0,1,0⟩,⟨0,3,0,1,6,0,0,0,1⟩]

private def plan53 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile53, projPlan_sound (0,1) (2,1)
    [(4,none)] (by decide +kernel)⟩

private def profile54 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨1,1,3,4,1,0,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan54 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile54, projPlan_sound (0,1) (2,0)
    [(5,none),
      (5,none),
      (0,some layoutProof54_02),
      (0,some layoutProof54_03)] (by decide +kernel)⟩

private def profile55 : ProjProfiles := ![⟨1,2,0,0,4,3,1,0,0⟩,⟨1,0,3,5,0,1,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan55 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile55, projPlan_sound (1,0) (2,0)
    [(5,none),
      (0,some layoutProof55_01)] (by decide +kernel)⟩

private def profile56 : ProjProfiles := ![⟨0,1,1,3,3,2,1,0,0⟩,⟨1,0,1,3,2,3,0,1,0⟩,⟨2,2,1,1,2,2,0,0,1⟩]

private def plan56 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile56, projPlan_sound (2,2) (2,2)
    [(4,some layoutProof56_00),
      (4,some layoutProof56_01),
      (4,some layoutProof56_02),
      (4,some layoutProof56_03),
      (4,some layoutProof56_04),
      (4,some layoutProof56_05)] (by decide +kernel)⟩

private def profile57 : ProjProfiles := ![⟨0,2,2,3,3,0,1,0,0⟩,⟨1,0,1,3,2,3,0,1,0⟩,⟨2,1,0,1,2,4,0,0,1⟩]

private def plan57 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile57, projPlan_sound (2,2) (2,1)
    [(4,some layoutProof57_00),
      (4,some layoutProof57_01),
      (2,none)] (by decide +kernel)⟩

private def profile58 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨1,2,2,2,3,0,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan58 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile58, projPlan_sound (0,2) (2,2)
    [(4,some layoutProof58_00),
      (4,some layoutProof58_01),
      (4,some layoutProof58_02),
      (4,some layoutProof58_03)] (by decide +kernel)⟩

private def profile59 : ProjProfiles := ![⟨1,1,1,2,2,3,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan59 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile59, projPlan_sound (0,1) (0,0)
    [(3,some layoutProof59_00),
      (0,some layoutProof59_01),
      (3,some layoutProof59_02),
      (5,none),
      (3,some layoutProof59_04),
      (5,none),
      (5,none),
      (0,some layoutProof59_07),
      (0,some layoutProof59_08),
      (3,some layoutProof59_09),
      (3,some layoutProof59_10),
      (3,some layoutProof59_11),
      (3,some layoutProof59_12),
      (0,some layoutProof59_13)] (by decide +kernel)⟩

private def profile60 : ProjProfiles := ![⟨0,1,1,3,3,2,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨2,1,0,1,2,4,0,0,1⟩]

private def plan60 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile60, projPlan_sound (2,2) (0,0)
    [(3,some layoutProof60_00),
      (0,some layoutProof60_01),
      (1,none),
      (1,none),
      (4,some layoutProof60_04),
      (1,none),
      (1,none)] (by decide +kernel)⟩

private def profile61 : ProjProfiles := ![⟨2,1,1,1,1,4,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨1,1,0,2,3,3,0,0,1⟩]

private def plan61 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile61, projPlan_sound (0,2) (0,1)
    [(4,some layoutProof61_00),
      (4,some layoutProof61_01)] (by decide +kernel)⟩

private def profile62 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨1,1,3,4,1,0,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan62 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile62, projPlan_sound (0,1) (2,2)
    [(3,some layoutProof62_00),
      (3,some layoutProof62_01),
      (0,some layoutProof62_02),
      (0,some layoutProof62_03)] (by decide +kernel)⟩

private def profile63 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨1,0,3,5,0,1,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan63 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile63, projPlan_sound (1,0) (1,2)
    [(5,none),
      (5,none),
      (5,none),
      (5,none)] (by decide +kernel)⟩

private def profile64 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan64 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile64, projPlan_sound (0,2) (1,2)
    [(4,some layoutProof64_00),
      (4,some layoutProof64_01),
      (4,some layoutProof64_02),
      (4,some layoutProof64_03)] (by decide +kernel)⟩

private def profile65 : ProjProfiles := ![⟨1,1,1,2,2,3,1,0,0⟩,⟨1,0,2,4,1,2,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan65 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile65, projPlan_sound (1,0) (0,0)
    [(3,some layoutProof65_00),
      (3,some layoutProof65_01),
      (0,some layoutProof65_02),
      (5,none),
      (0,some layoutProof65_04),
      (4,some layoutProof65_05),
      (0,some layoutProof65_06),
      (3,some layoutProof65_07)] (by decide +kernel)⟩

private def profile66 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan66 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile66, projPlan_sound (2,2) (2,2)
    [(4,some layoutProof66_00),
      (4,some layoutProof66_01)] (by decide +kernel)⟩

private def profile67 : ProjProfiles := ![⟨0,1,2,4,2,1,1,0,0⟩,⟨2,0,1,2,1,4,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan67 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile67, projPlan_sound (1,1) (1,0)
    [(4,none),
      (4,none),
      (4,none),
      (0,some layoutProof67_03),
      (4,none),
      (4,some layoutProof67_05),
      (3,some layoutProof67_06)] (by decide +kernel)⟩

private def profile68 : ProjProfiles := ![⟨1,0,2,4,0,3,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨1,2,0,1,4,2,0,0,1⟩]

private def plan68 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile68, projPlan_sound (1,1) (1,0)
    [(4,none),
      (4,none),
      (0,some layoutProof68_02)] (by decide +kernel)⟩

private def profile69 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨1,0,3,5,0,1,0,1,0⟩,⟨1,3,0,0,5,1,0,0,1⟩]

private def plan69 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile69, projPlan_sound (0,1) (0,0)
    [(0,some layoutProof69_00),
      (5,none)] (by decide +kernel)⟩

private def profile70 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨2,2,0,0,3,3,0,0,1⟩]

private def plan70 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile70, projPlan_sound (0,2) (2,2)
    [(4,some layoutProof70_00),
      (4,some layoutProof70_01)] (by decide +kernel)⟩

private def profile71 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨0,1,0,2,5,2,0,1,0⟩,⟨2,2,3,3,0,0,0,0,1⟩]

private def plan71 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile71, projPlan_sound (0,1) (1,2)
    [(0,none),
      (1,none)] (by decide +kernel)⟩

private def profile72 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨2,2,2,1,2,1,0,1,0⟩,⟨0,0,1,5,2,2,0,0,1⟩]

private def plan72 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile72, projPlan_sound (0,1) (1,2)
    [(5,none),
      (5,none),
      (5,none)] (by decide +kernel)⟩

private def profile73 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨2,2,1,1,2,2,0,0,1⟩]

private def plan73 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile73, projPlan_sound (0,1) (0,0)
    [(3,some layoutProof73_00),
      (3,some layoutProof73_01),
      (1,none)] (by decide +kernel)⟩

private def profile74 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨0,2,1,2,5,0,0,1,0⟩,⟨2,1,2,3,0,2,0,0,1⟩]

private def plan74 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile74, projPlan_sound (0,0) (0,0)
    [(1,none),
      (1,none)] (by decide +kernel)⟩

private def profile75 : ProjProfiles := ![⟨1,0,0,2,2,5,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨1,2,2,3,2,0,0,0,1⟩]

private def plan75 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile75, projPlan_sound (1,1) (1,0)
    [(3,some layoutProof75_00),
      (3,some layoutProof75_01),
      (0,none),
      (0,none),
      (0,none),
      (0,none)] (by decide +kernel)⟩

private def profile76 : ProjProfiles := ![⟨1,1,2,3,1,2,1,0,0⟩,⟨0,1,0,2,5,2,0,1,0⟩,⟨2,1,1,2,1,3,0,0,1⟩]

private def plan76 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile76, projPlan_sound (0,2) (1,0)
    [(3,none),
      (3,none),
      (0,some layoutProof76_02),
      (3,some layoutProof76_03),
      (4,some layoutProof76_04),
      (0,some layoutProof76_05)] (by decide +kernel)⟩

private def profile77 : ProjProfiles := ![⟨3,1,1,0,0,5,1,0,0⟩,⟨0,1,0,2,5,2,0,1,0⟩,⟨0,1,2,5,2,0,0,0,1⟩]

private def plan77 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile77, projPlan_sound (1,1) (1,1)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile78 : ProjProfiles := ![⟨2,1,1,1,1,4,1,0,0⟩,⟨1,2,1,1,4,1,0,1,0⟩,⟨0,0,1,5,2,2,0,0,1⟩]

private def plan78 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile78, projPlan_sound (0,2) (1,0)
    [(4,none),
      (4,none),
      (4,none),
      (4,none)] (by decide +kernel)⟩

private def profile79 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨0,1,1,3,4,1,0,1,0⟩,⟨2,2,1,1,2,2,0,0,1⟩]

private def plan79 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile79, projPlan_sound (0,2) (1,2)
    [(4,some layoutProof79_00),
      (4,some layoutProof79_01),
      (4,some layoutProof79_02)] (by decide +kernel)⟩

private def profile80 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨0,2,0,1,6,1,0,1,0⟩,⟨2,1,2,3,0,2,0,0,1⟩]

private def plan80 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile80, projPlan_sound (0,1) (1,2)
    [(1,none),
      (0,none)] (by decide +kernel)⟩

private def profile81 : ProjProfiles := ![⟨1,2,1,1,3,2,1,0,0⟩,⟨1,1,0,1,4,3,0,1,0⟩,⟨1,0,2,5,0,2,0,0,1⟩]

private def plan81 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile81, projPlan_sound (2,0) (1,0)
    [(0,some layoutProof81_00),
      (0,some layoutProof81_01),
      (3,some layoutProof81_02)] (by decide +kernel)⟩

private def profile82 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨1,1,0,1,4,3,0,1,0⟩,⟨1,2,2,3,2,0,0,0,1⟩]

private def plan82 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile82, projPlan_sound (0,0) (1,0)
    [(0,none),
      (0,none),
      (0,none)] (by decide +kernel)⟩

private def profile83 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨1,2,1,2,3,1,0,0,1⟩]

private def plan83 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile83, projPlan_sound (1,1) (1,0)
    [(0,some layoutProof83_00),
      (0,none),
      (0,some layoutProof83_02),
      (0,none),
      (0,none),
      (0,some layoutProof83_05),
      (0,none),
      (0,none),
      (0,none),
      (0,none)] (by decide +kernel)⟩

private def profile84 : ProjProfiles := ![⟨2,1,1,1,1,4,1,0,0⟩,⟨1,1,0,1,4,3,0,1,0⟩,⟨0,1,2,5,2,0,0,0,1⟩]

private def plan84 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile84, projPlan_sound (0,2) (1,1)
    [(3,none),
      (3,none)] (by decide +kernel)⟩

private def profile85 : ProjProfiles := ![⟨1,0,1,3,1,4,1,0,0⟩,⟨1,2,1,1,4,1,0,1,0⟩,⟨1,1,1,3,2,2,0,0,1⟩]

private def plan85 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile85, projPlan_sound (0,2) (2,2)
    [(4,some layoutProof85_00),
      (0,none),
      (0,none),
      (4,some layoutProof85_03),
      (0,none),
      (0,none),
      (0,none),
      (4,some layoutProof85_07)] (by decide +kernel)⟩

private def profile86 : ProjProfiles := ![⟨1,1,0,1,3,4,1,0,0⟩,⟨1,1,0,1,4,3,0,1,0⟩,⟨1,1,3,5,0,0,0,0,1⟩]

private def plan86 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile86, projPlan_sound (2,0) (1,0)
    [(3,none),
      (3,some layoutProof86_01)] (by decide +kernel)⟩

private def profile87 : ProjProfiles := ![⟨1,1,2,3,1,2,1,0,0⟩,⟨2,1,0,0,3,4,0,1,0⟩,⟨0,1,1,4,3,1,0,0,1⟩]

private def plan87 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile87, projPlan_sound (0,2) (2,1)
    [(4,none),
      (4,none),
      (4,none)] (by decide +kernel)⟩

private def profile88 : ProjProfiles := ![⟨2,0,0,1,1,6,1,0,0⟩,⟨1,1,2,3,2,1,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan88 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile88, projPlan_sound (0,2) (1,2)
    [(4,some layoutProof88_00),
      (4,some layoutProof88_01)] (by decide +kernel)⟩

private def profile89 : ProjProfiles := ![⟨3,0,0,0,0,7,1,0,0⟩,⟨0,1,2,4,3,0,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan89 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile89, projPlan_sound (2,2) (2,1)
    [(3,some layoutProof89_00),
      (4,none)] (by decide +kernel)⟩

private def profile90 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan90 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile90, projPlan_sound (2,1) (2,0)
    [(4,none),
      (4,none),
      (4,none)] (by decide +kernel)⟩

private def profile91 : ProjProfiles := ![⟨1,0,2,4,0,3,1,0,0⟩,⟨2,1,0,0,3,4,0,1,0⟩,⟨0,2,1,3,4,0,0,0,1⟩]

private def plan91 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile91, projPlan_sound (0,1) (2,0)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile92 : ProjProfiles := ![⟨1,1,1,2,2,3,1,0,0⟩,⟨1,1,1,2,3,2,0,1,0⟩,⟨1,1,1,3,2,2,0,0,1⟩]

private def plan92 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile92, projPlan_sound (0,1) (0,0)
    [(3,some layoutProof92_00),
      (3,some layoutProof92_01),
      (0,some layoutProof92_02),
      (0,some layoutProof92_03),
      (3,some layoutProof92_04),
      (5,none),
      (5,none),
      (0,some layoutProof92_07),
      (5,none),
      (5,none),
      (5,none),
      (5,none),
      (3,some layoutProof92_12),
      (3,some layoutProof92_13),
      (3,some layoutProof92_14),
      (0,some layoutProof92_15),
      (3,some layoutProof92_16),
      (3,some layoutProof92_17),
      (3,some layoutProof92_18),
      (3,some layoutProof92_19),
      (0,some layoutProof92_20),
      (0,some layoutProof92_21),
      (3,some layoutProof92_22),
      (5,none)] (by decide +kernel)⟩

private def profile93 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨0,2,1,2,5,0,0,1,0⟩,⟨1,1,1,3,2,2,0,0,1⟩]

private def plan93 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile93, projPlan_sound (2,2) (2,2)
    [(4,some layoutProof93_00),
      (4,none),
      (5,none)] (by decide +kernel)⟩

private def profile94 : ProjProfiles := ![⟨2,0,0,1,1,6,1,0,0⟩,⟨0,2,0,1,6,1,0,1,0⟩,⟨1,1,3,5,0,0,0,0,1⟩]

private def plan94 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile94, projPlan_sound (0,0) (1,2)
    [(0,none)] (by decide +kernel)⟩

private def profile95 : ProjProfiles := ![⟨2,1,1,1,1,4,1,0,0⟩,⟨0,2,0,1,6,1,0,1,0⟩,⟨1,0,2,5,0,2,0,0,1⟩]

private def plan95 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile95, projPlan_sound (2,1) (1,2)
    [(2,none),
      (3,none)] (by decide +kernel)⟩

private def profile96 : ProjProfiles := ![⟨3,0,0,0,0,7,1,0,0⟩,⟨0,2,1,2,5,0,0,1,0⟩,⟨0,1,2,5,2,0,0,0,1⟩]

private def plan96 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile96, projPlan_sound (2,2) (2,0)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile97 : ProjProfiles := ![⟨2,0,1,2,0,5,1,0,0⟩,⟨1,2,0,0,5,2,0,1,0⟩,⟨0,1,2,5,2,0,0,0,1⟩]

private def plan97 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile97, projPlan_sound (0,1) (2,0)
    [(4,none),
      (4,none)] (by decide +kernel)⟩

private def profile98 : ProjProfiles := ![⟨3,0,0,0,0,7,1,0,0⟩,⟨0,3,0,0,7,0,0,1,0⟩,⟨0,0,3,7,0,0,0,0,1⟩]

private def plan98 : {L : ProjProfiles // ProjPlan L} :=
  ⟨profile98, projPlan_sound (2,1) (2,0)
    [(4,none)] (by decide +kernel)⟩

private def known : List {L : ProjProfiles // ProjPlan L} :=
  [plan00,plan01,plan02,plan03,plan04,plan05,plan06,plan07,plan08,plan09,plan10,plan11,
   plan12,plan13,plan14,plan15,plan16,plan17,plan18,plan19,plan20,plan21,plan22,plan23,
   plan24,plan25,plan26,plan27,plan28,plan29,plan30,plan31,plan32,plan33,plan34,plan35,
   plan36,plan37,plan38,plan39,plan40,plan41,plan42,plan43,plan44,plan45,plan46,plan47,
   plan48,plan49,plan50,plan51,plan52,plan53,plan54,plan55,plan56,plan57,plan58,plan59,
   plan60,plan61,plan62,plan63,plan64,plan65,plan66,plan67,plan68,plan69,plan70,plan71,
   plan72,plan73,plan74,plan75,plan76,plan77,plan78,plan79,plan80,plan81,plan82,plan83,
   plan84,plan85,plan86,plan87,plan88,plan89,plan90,plan91,plan92,plan93,plan94,plan95,
   plan96,plan97,plan98]

/- A representative number and a permutation number for every labelled matrix. -/
private def orders : List (ℕ × ℕ) :=
  [(0,1),(1,3),(1,1),(2,3),(3,4),(12,4),(13,3),(34,0),(14,3),(35,0),(36,4),(48,3),
   (49,2),(15,5),(33,5),(4,5),(16,5),(5,1),(32,5),(54,3),(55,3),(62,3),(63,3),(69,2),
   (51,5),(48,2),(42,5),(47,5),(24,5),(43,5),(9,0),(25,5),(52,2),(50,2),(53,1),(47,1),
   (4,4),(5,3),(15,4),(16,4),(33,4),(6,3),(7,0),(8,3),(9,4),(17,3),(18,0),(19,3),
   (37,3),(38,0),(50,3),(10,0),(11,4),(20,3),(21,3),(22,4),(39,3),(40,0),(51,0),(23,3),
   (41,1),(31,0),(30,5),(28,2),(25,2),(30,4),(56,0),(57,4),(28,0),(57,5),(25,0),(29,5),
   (27,5),(24,2),(58,3),(59,3),(60,0),(64,3),(65,2),(63,2),(26,2),(61,3),(46,1),(66,3),
   (40,5),(36,1),(46,2),(45,5),(43,2),(22,0),(60,3),(67,1),(19,4),(57,0),(44,2),(42,2),
   (68,5),(45,2),(70,3),(38,5),(52,5),(47,2),(55,4),(43,1),(9,2),(24,4),(25,4),(42,4),
   (43,4),(47,4),(11,2),(8,5),(5,5),(26,4),(27,3),(28,4),(44,4),(45,3),(52,3),(10,1),
   (7,1),(4,2),(29,3),(30,3),(46,4),(6,5),(31,1),(22,2),(19,5),(46,0),(60,1),(57,2),
   (45,4),(67,0),(43,0),(23,5),(21,5),(18,1),(16,2),(61,5),(59,5),(56,1),(68,3),(60,5),
   (55,2),(20,5),(17,5),(15,2),(58,5),(30,2),(22,1),(41,0),(40,1),(38,1),(40,3),(65,4),
   (57,3),(38,3),(57,1),(39,5),(37,5),(33,2),(66,5),(64,5),(28,1),(70,5),(19,2),(51,1),
   (50,5),(36,0),(63,4),(25,1),(47,3),(53,0),(3,2),(32,3),(33,3),(42,3),(2,5),(1,5),
   (15,3),(0,0),(55,5),(52,4),(43,3),(47,0),(14,5),(13,5),(54,5),(16,3),(24,3),(12,2),
   (1,0),(4,3),(36,2),(51,3),(63,5),(50,4),(25,3),(35,1),(34,1),(62,5),(5,0),(9,1),
   (49,4),(48,5),(48,4),(69,4),(12,5),(34,2),(2,1),(13,1),(3,5),(71,0),(72,3),(73,0),
   (72,1),(79,0),(70,0),(73,2),(70,2),(74,0),(80,0),(81,4),(88,3),(66,2),(89,2),(6,1),
   (17,1),(37,1),(50,1),(7,2),(18,2),(38,2),(8,1),(19,1),(9,5),(82,2),(87,5),(75,2),
   (83,2),(68,2),(76,0),(64,2),(62,2),(90,2),(88,2),(39,2),(35,5),(26,5),(44,5),(52,1),
   (11,0),(27,1),(45,1),(8,4),(28,5),(5,4),(91,1),(87,1),(44,1),(73,3),(37,2),(34,5),
   (32,1),(42,1),(3,0),(33,1),(62,1),(69,0),(54,1),(63,1),(32,4),(55,1),(75,0),(76,2),
   (62,0),(82,0),(83,0),(64,0),(87,4),(68,0),(77,4),(78,3),(75,1),(84,4),(85,0),(58,0),
   (90,3),(61,2),(77,2),(86,1),(23,2),(58,1),(64,1),(63,0),(29,4),(59,1),(65,0),(27,4),
   (60,2),(24,0),(86,0),(85,1),(83,1),(54,0),(85,3),(92,0),(59,0),(83,3),(59,2),(54,2),
   (84,2),(82,1),(93,3),(85,5),(29,2),(81,1),(21,2),(14,2),(23,4),(61,4),(68,1),(55,0),
   (21,4),(59,4),(60,4),(18,3),(56,3),(16,0),(90,5),(87,2),(32,2),(81,0),(83,5),(27,2),
   (79,3),(18,5),(13,2),(14,4),(54,4),(24,1),(13,4),(16,1),(50,0),(52,0),(73,1),(34,4),
   (87,3),(37,0),(91,0),(44,3),(74,1),(72,5),(12,3),(82,4),(17,0),(26,3),(71,1),(6,0),
   (70,1),(68,4),(38,4),(44,0),(45,0),(42,0),(81,2),(79,1),(13,0),(90,4),(83,4),(18,4),
   (87,0),(27,0),(32,0),(80,1),(72,0),(2,0),(75,4),(7,4),(11,1),(66,4),(70,4),(39,4),
   (64,4),(19,0),(37,4),(28,3),(33,0),(89,4),(88,5),(73,4),(3,3),(88,4),(76,1),(8,0),
   (73,5),(8,2),(3,1),(35,3),(62,4),(9,3),(34,3),(5,2),(35,2),(48,1),(14,1),(36,5),
   (80,2),(88,1),(74,2),(81,5),(66,0),(94,0),(95,4),(95,5),(93,0),(96,2),(20,1),(39,1),
   (51,2),(10,2),(21,1),(40,2),(11,5),(22,5),(77,5),(84,5),(90,1),(78,1),(85,2),(61,0),
   (75,3),(58,2),(97,1),(95,0),(84,1),(80,5),(20,2),(10,3),(29,1),(46,5),(7,3),(30,1),
   (4,0),(74,3),(82,5),(26,1),(72,4),(17,2),(12,1),(2,4),(15,1),(1,4),(48,0),(51,4),
   (88,0),(35,4),(90,0),(39,0),(95,2),(80,4),(97,0),(84,3),(20,0),(94,1),(77,3),(66,1),
   (36,3),(61,1),(40,4),(26,0),(46,3),(93,1),(81,3),(14,0),(84,0),(85,4),(21,0),(82,3),
   (29,0),(96,4),(95,3),(74,4),(95,1),(78,0),(10,4),(74,5),(10,5),(20,4),(58,4),(22,3),
   (17,4),(30,0),(15,0),(80,3),(75,5),(11,3),(72,2),(7,5),(2,2),(12,0),(4,1),(1,2),
   (49,0),(89,0),(96,0),(98,0),(23,1),(41,3),(77,0),(86,3),(23,0),(94,3),(77,1),(6,4),
   (31,3),(71,3),(6,2),(0,2)]

theorem projCertified {L : ProjProfiles} (h : ProjValid L) :
    ∃ p : Equiv.Perm (Fin 3), ProjPlan (projPerm L p) :=
  h.cover (known := known) (indices := orders) (by decide +kernel)

end WildFour.Factorization
