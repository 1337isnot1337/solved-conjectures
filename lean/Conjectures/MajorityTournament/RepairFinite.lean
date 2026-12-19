module

public import Conjectures.MajorityTournament.RepairEnumerate

/-!
# Repair certificates for every canonical layout

A list of singles, then double proposals with the corresponding reply trees,
then branches on the old count. Each check covers all orientations at once.
To bound memory, verify the exhaustive enumeration separately for each
possible first tag.
-/

@[expose] public section

namespace MajorityTournament.Repair
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
set_option Elab.async false

private theorem cert0 : Solved [0,1,8] :=
  ⟨⟨⟨[19],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert1 : Solved [0,1,11] :=
  ⟨⟨⟨[19],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert2 : Solved [0,3,7,8] :=
  ⟨⟨⟨[61,16,59,11,14],[⟨7,0,.leaf 92,.leaf 217⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert3 : Solved [0,4,5] :=
  ⟨⟨⟨[7],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert4 : Solved [0,4,8] :=
  ⟨⟨⟨[19],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert5 : Solved [0,4,8,8] :=
  ⟨⟨⟨[73],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert6 : Solved [0,5,7,8] :=
  ⟨⟨⟨[65,64,17,73,38],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert7 : Solved [0,6,7,7,7,11] :=
  ⟨⟨⟨[605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert8 : Solved [0,6,7,7,8,8] :=
  ⟨⟨⟨[676,658,524,203,200,682,664,527,685,686,694,712,605,443,532,596,208,434,550,578,226,416],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert9 : Solved [0,6,7,7,8,11] :=
  ⟨⟨⟨[524,686,682,658,664,676,685],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert10 : Solved [0,7,7,7,7,11] :=
  ⟨⟨⟨[608],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert11 : Solved [0,7,7,7,8,11] :=
  ⟨⟨⟨[527,689],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert12 : Solved [0,7,7,8,8] :=
  ⟨⟨⟨[226,220,229],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert13 : Solved [0,7,7,8,8,8] :=
  ⟨⟨⟨[712,706,715],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert14 : Solved [0,7,7,8,8,11] :=
  ⟨⟨⟨[712,706,715],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert15 : Solved [0,7,8] :=
  ⟨⟨⟨[19,22],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert16 : Solved [0,7,8,8] :=
  ⟨⟨⟨[73,76],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert17 : Solved [0,7,8,8,8] :=
  ⟨⟨⟨[235,238],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert18 : Solved [0,7,8,8,8,8] :=
  ⟨⟨⟨[721,724],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert19 : Solved [0,7,8,8,8,11] :=
  ⟨⟨⟨[721,724],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert20 : Solved [1,1,8] :=
  ⟨⟨⟨[15,24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert21 : Solved [1,1,11] :=
  ⟨⟨⟨[24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert22 : Solved [1,2] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert23 : Solved [1,2,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert24 : Solved [1,2,11] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert25 : Solved [1,4,8] :=
  ⟨⟨⟨[15,24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert26 : Solved [1,4,8,8] :=
  ⟨⟨⟨[69,51,78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert27 : Solved [1,5] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert28 : Solved [1,5,5] :=
  ⟨⟨⟨[11],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert29 : Solved [1,5,7,8] :=
  ⟨⟨⟨[66,65,42,75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert30 : Solved [1,5,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert31 : Solved [1,5,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert32 : Solved [1,6,6,7,7,11] :=
  ⟨⟨⟨[596],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert33 : Solved [1,6,7,7,7,11] :=
  ⟨⟨⟨[605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert34 : Solved [1,6,7,7,8,11] :=
  ⟨⟨⟨[684,687,686,690,524],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert35 : Solved [1,6,7,8,8] :=
  ⟨⟨⟨[228,225,191,137,200,146,227],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert36 : Solved [1,6,7,8,8,8] :=
  ⟨⟨⟨[714,711,677,623,461,690,636,474,578,723,524,713,416,200,308,146],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert37 : Solved [1,6,7,8,8,11] :=
  ⟨⟨⟨[714,711,677,623,686,632,713],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert38 : Solved [1,7,7,7,7,11] :=
  ⟨⟨⟨[606],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert39 : Solved [1,7,7,7,8,11] :=
  ⟨⟨⟨[687],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert40 : Solved [1,7,7,8,8,8] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert41 : Solved [1,7,7,8,8,11] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert42 : Solved [1,7,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert43 : Solved [1,7,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert44 : Solved [1,7,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert45 : Solved [1,7,8,8,8,11] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert46 : Solved [1,8] :=
  ⟨⟨⟨[6],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert47 : Solved [1,8,8] :=
  ⟨⟨⟨[24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert48 : Solved [1,8,8,8] :=
  ⟨⟨⟨[78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert49 : Solved [1,8,8,8,8] :=
  ⟨⟨⟨[240],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert50 : Solved [1,8,8,8,8,8] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert51 : Solved [1,8,8,8,8,11] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert52 : Solved [2] :=
  ⟨⟨⟨[0],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert53 : Solved [2,2] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert54 : Solved [2,2,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert55 : Solved [2,2,11] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert56 : Solved [2,3,7,8] :=
  ⟨⟨⟨[69,66,75,42],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert57 : Solved [2,4,5] :=
  ⟨⟨⟨[15],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert58 : Solved [2,4,8] :=
  ⟨⟨⟨[19],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert59 : Solved [2,4,8,8] :=
  ⟨⟨⟨[73],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert60 : Solved [2,5] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert61 : Solved [2,5,5] :=
  ⟨⟨⟨[21,15],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert62 : Solved [2,5,7,8] :=
  ⟨⟨⟨[75,66,69,64,51],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert63 : Solved [2,5,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert64 : Solved [2,5,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert65 : Solved [2,6,6,7,7,11] :=
  ⟨⟨⟨[600,612,594],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert66 : Solved [2,6,7,7,7,11] :=
  ⟨⟨⟨[609,603],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert67 : Solved [2,6,7,7,8,8] :=
  ⟨⟨⟨[684,690,676,687,658,532,226,696,208,550,685,714,609,447],
    [⟨460,1,.leaf 1981,.leaf 1981⟩,⟨622,1,.leaf 1657,.leaf 1657⟩,⟨424,1,.leaf 1981,.leaf 1981⟩,
      ⟨586,1,.leaf 1657,.leaf 1657⟩,⟨451,1,.leaf 1981,.leaf 1981⟩,⟨613,1,.leaf 1657,.leaf 1657⟩,
      ⟨469,1,.leaf 1981,.leaf 1981⟩,⟨631,1,.leaf 1657,.leaf 1657⟩,
      ⟨661,1,.ask 5 (.leaf 685) (.leaf 1657),.leaf 685⟩,
      ⟨204,0,.ask 4 (.leaf 2142) (.leaf 2061),.ask 4 (.leaf 2142) (.leaf 2061)⟩,
      ⟨528,0,.ask 5 (.leaf 2142) (.leaf 1899),.ask 5 (.leaf 2142) (.leaf 1899)⟩,
      ⟨661,1,.ask 4 (.leaf 685) (.leaf 1981),.leaf 685⟩,
      ⟨679,1,.ask 5 (.leaf 685) (.leaf 1657),.leaf 685⟩,
      ⟨679,1,.ask 4 (.leaf 685) (.leaf 1981),.leaf 685⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert68 : Solved [2,6,7,7,8,11] :=
  ⟨⟨⟨[690,684,532,550,694,712,685],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert69 : Solved [2,6,7,8] :=
  ⟨⟨⟨[69,63,64,66,55],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert70 : Solved [2,6,7,8,8] :=
  ⟨⟨⟨[225,231,226,228,217],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert71 : Solved [2,6,7,8,8,8] :=
  ⟨⟨⟨[711,712,714,703],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert72 : Solved [2,6,7,8,8,11] :=
  ⟨⟨⟨[711,717,712,714,703],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert73 : Solved [2,7,7,7,7,11] :=
  ⟨⟨⟨[606],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert74 : Solved [2,7,7,7,8,11] :=
  ⟨⟨⟨[687],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert75 : Solved [2,7,7,8,8] :=
  ⟨⟨⟨[228],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert76 : Solved [2,7,7,8,8,8] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert77 : Solved [2,7,7,8,8,11] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert78 : Solved [2,7,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert79 : Solved [2,7,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert80 : Solved [2,7,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert81 : Solved [2,7,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert82 : Solved [2,7,8,8,8,11] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert83 : Solved [2,8] :=
  ⟨⟨⟨[6],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert84 : Solved [2,8,8] :=
  ⟨⟨⟨[24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert85 : Solved [2,8,8,8] :=
  ⟨⟨⟨[78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert86 : Solved [2,8,8,8,8] :=
  ⟨⟨⟨[240],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert87 : Solved [2,8,8,8,8,8] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert88 : Solved [2,8,8,8,8,11] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert89 : Solved [3,3,6,7,7,11] :=
  ⟨⟨⟨[574,520,612,601],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert90 : Solved [3,3,7,7,7,11] :=
  ⟨⟨⟨[605,609],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert91 : Solved [3,3,7,7,8,8] :=
  ⟨⟨⟨[682,524,660,200,678,529,658,204,680,527,676,528,664,662,205,203,694,712,605,443,696,714,609,
      447,532,596,208,434,550,578,226,416,534,600,210,438,552,582,228,420],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert92 : Solved [3,3,7,7,8,11] :=
  ⟨⟨⟨[682,662,524,528,680,664,529],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert93 : Solved [3,3,7,8] :=
  ⟨⟨⟨[61,16,59,11,15],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert94 : Solved [3,3,7,8,8] :=
  ⟨⟨⟨[178,68,217,219,176,70,223],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert95 : Solved [3,3,7,8,8,8] :=
  ⟨⟨⟨[712,714,703,705,664,662,556,554,232,230,709,667,669,308,312,146,150,707,559,561,235,237,578,
      582,524,416,200,528,420,204],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert96 : Solved [3,3,7,8,8,11] :=
  ⟨⟨⟨[664,554,703,705,662,556,709],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert97 : Solved [3,4,4,8] :=
  ⟨⟨⟨[73,61,38,32],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert98 : Solved [3,4,5] :=
  ⟨⟨⟨[7],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert99 : Solved [3,4,5,8] :=
  ⟨⟨⟨[61,65,25,47],[⟨7,0,.leaf 225,.leaf 225⟩,⟨38,1,.leaf 220,.leaf 220⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert100 : Solved [3,4,6,7,7,11] :=
  ⟨⟨⟨[596,601,612,589,528,609,572,679],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert101 : Solved [3,4,6,7,8,8] :=
  ⟨⟨⟨[676,652,684,572,528,686,655,410,204,694,703,520,596,196,434,660,544,612,653,690,228,426,670,
      711,662,220,663,450,552,588],
    [⟨649,0,.leaf 1380,.leaf 1380⟩,⟨685,1,.leaf 687,.leaf 687⟩,⟨649,0,.leaf 1404,.leaf 1404⟩,
      ⟨685,1,.leaf 679,.leaf 679⟩,⟨176,0,.leaf 1404,.leaf 2052⟩,⟨500,0,.leaf 1404,.leaf 1890⟩,
      ⟨412,1,.leaf 1975,.leaf 687⟩,⟨574,1,.leaf 1651,.leaf 687⟩,⟨167,0,.leaf 1248,.leaf 2028⟩,
      ⟨491,0,.leaf 924,.leaf 1866⟩,⟨191,0,.leaf 1272,.leaf 2052⟩,⟨515,0,.leaf 948,.leaf 1890⟩,
      ⟨447,1,.leaf 1983,.leaf 599⟩,⟨609,1,.leaf 1659,.leaf 437⟩,⟨439,1,.leaf 1975,.leaf 615⟩,
      ⟨601,1,.leaf 1651,.leaf 453⟩,⟨116,2,.leaf 714,.ask 3 (.leaf 714) (.leaf 1382)⟩,
      ⟨278,2,.leaf 714,.ask 3 (.leaf 714) (.leaf 1382)⟩,
      ⟨116,2,.leaf 690,.ask 3 (.leaf 690) (.leaf 1398)⟩,
      ⟨278,2,.leaf 690,.ask 3 (.leaf 690) (.leaf 1398)⟩,
      ⟨116,2,.ask 2 (.leaf 1398) (.leaf 690),.leaf 1398⟩,
      ⟨116,2,.ask 2 (.leaf 1382) (.leaf 714),.leaf 1382⟩,
      ⟨278,2,.ask 2 (.leaf 1398) (.leaf 690),.leaf 1398⟩,
      ⟨278,2,.ask 2 (.leaf 1382) (.leaf 714),.leaf 1382⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert102 : Solved [3,4,6,7,8,11] :=
  ⟨⟨⟨[676,686,655,572,528,694,703,660,520,596],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert103 : Solved [3,4,7,7,7,11] :=
  ⟨⟨⟨[605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert104 : Solved [3,4,7,7,8,11] :=
  ⟨⟨⟨[685,686,605,694,712,599,682,664,581],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert105 : Solved [3,4,7,8,8] :=
  ⟨⟨⟨[226,220,200,235,146,223,194,140,227],[⟨217,0,.leaf 468,.leaf 468⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert106 : Solved [3,4,7,8,8,8] :=
  ⟨⟨⟨[712,706,686,632,470,721,709,680,626,464,713],[⟨703,0,.leaf 1440,.leaf 1440⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert107 : Solved [3,4,7,8,8,11] :=
  ⟨⟨⟨[712,706,686,721,632,709,680,626,713,470],[⟨703,0,.leaf 1440,.leaf 1440⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert108 : Solved [3,4,8] :=
  ⟨⟨⟨[19],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert109 : Solved [3,4,8,8] :=
  ⟨⟨⟨[73],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert110 : Solved [3,4,8,8,8] :=
  ⟨⟨⟨[235],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert111 : Solved [3,4,8,8,8,8] :=
  ⟨⟨⟨[721],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert112 : Solved [3,4,8,8,8,11] :=
  ⟨⟨⟨[721],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert113 : Solved [3,5,6,7,7,11] :=
  ⟨⟨⟨[596,612,572,605,518,613,588,534,599,116,132],
    [⟨614,2,.leaf 602,.leaf 602⟩,⟨680,2,.leaf 618,.leaf 1304⟩,⟨626,2,.leaf 618,.leaf 1250⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert114 : Solved [3,5,7,7,7,11] :=
  ⟨⟨⟨[605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert115 : Solved [3,5,7,7,8,8] :=
  ⟨⟨⟨[686,685,530,206,694,712,605,443,527,538,232,203,214,556,287,125],
    [⟨200,0,.leaf 2142,.leaf 2142⟩,⟨524,0,.leaf 2142,.leaf 2142⟩,⟨200,0,.leaf 1662,.leaf 1662⟩,
      ⟨524,0,.leaf 1986,.leaf 1986⟩,⟨200,0,.leaf 1896,.leaf 1896⟩,⟨524,0,.leaf 2058,.leaf 2058⟩,
      ⟨200,0,.leaf 1878,.leaf 1878⟩,⟨524,0,.leaf 2040,.leaf 2040⟩,⟨200,0,.leaf 2136,.leaf 2136⟩,
      ⟨524,0,.leaf 2136,.leaf 2136⟩,⟨200,0,.leaf 2118,.leaf 2118⟩,⟨524,0,.leaf 2118,.leaf 2118⟩,
      ⟨196,0,.leaf 960,.leaf 2136⟩,⟨178,0,.leaf 942,.leaf 2118⟩,⟨520,0,.leaf 1284,.leaf 2136⟩,
      ⟨502,0,.leaf 1266,.leaf 2118⟩,⟨437,1,.leaf 1987,.leaf 1663⟩,⟨599,1,.leaf 1987,.leaf 1987⟩,
      ⟨581,1,.leaf 1987,.leaf 1987⟩,⟨419,1,.leaf 1987,.leaf 1663⟩,
      ⟨524,0,.ask 3 (.leaf 1266) (.leaf 2118),.ask 3 (.leaf 1266) (.leaf 2118)⟩,
      ⟨200,0,.ask 3 (.leaf 942) (.leaf 2118),.ask 3 (.leaf 942) (.leaf 2118)⟩,
      ⟨524,0,.ask 2 (.leaf 1284) (.leaf 2136),.ask 2 (.leaf 1284) (.leaf 2136)⟩,
      ⟨200,0,.ask 2 (.leaf 960) (.leaf 2136),.ask 2 (.leaf 960) (.leaf 2136)⟩,
      ⟨658,0,.leaf 1422,.ask 4 (.leaf 1662) (.leaf 2040)⟩,
      ⟨524,0,.ask 3 (.leaf 1422) (.leaf 2040),.leaf 1662⟩,
      ⟨200,0,.ask 4 (.leaf 2142) (.leaf 2061),.ask 4 (.leaf 2142) (.leaf 2067)⟩,
      ⟨658,0,.leaf 1422,.ask 5 (.leaf 1986) (.leaf 1878)⟩,
      ⟨200,0,.ask 3 (.leaf 1422) (.leaf 1878),.leaf 1986⟩,
      ⟨524,0,.ask 5 (.leaf 2142) (.leaf 1899),.ask 5 (.leaf 2142) (.leaf 1905)⟩,
      ⟨676,0,.leaf 1440,.ask 4 (.leaf 1662) (.leaf 2058)⟩,
      ⟨524,0,.ask 2 (.leaf 1440) (.leaf 2058),.leaf 1662⟩,
      ⟨676,0,.leaf 1440,.ask 5 (.leaf 1986) (.leaf 1896)⟩,
      ⟨200,0,.ask 2 (.leaf 1440) (.leaf 1896),.leaf 1986⟩,
      ⟨676,0,.leaf 1440,.ask 4 (.leaf 1662) (.leaf 2040)⟩,
      ⟨658,0,.leaf 1422,.ask 4 (.leaf 1662) (.leaf 2058)⟩,
      ⟨676,0,.leaf 1440,.ask 5 (.leaf 1986) (.leaf 1878)⟩,
      ⟨658,0,.leaf 1422,.ask 5 (.leaf 1986) (.leaf 1896)⟩]⟩,
    [⟨4,1,⟨[],[⟨524,0,.leaf 2040,.leaf 1662⟩]⟩,⟨[],[⟨200,0,.leaf 2142,.leaf 2142⟩]⟩⟩,
      ⟨3,2,⟨[232],[]⟩,⟨[],[⟨676,0,.leaf 1413,.ask 5 (.leaf 1413) (.leaf 1896)⟩]⟩⟩,
      ⟨2,2,⟨[538],[]⟩,⟨[],[⟨658,0,.leaf 1413,.ask 4 (.leaf 1413) (.leaf 2040)⟩]⟩⟩,
      ⟨4,1,⟨[],[⟨524,0,.leaf 2058,.leaf 1662⟩]⟩,⟨[],[⟨200,0,.leaf 2142,.leaf 2142⟩]⟩⟩,
      ⟨2,2,⟨[214],[]⟩,⟨[],[⟨658,0,.leaf 1413,.ask 5 (.leaf 1413) (.leaf 1878)⟩]⟩⟩,
      ⟨3,2,⟨[556],[]⟩,⟨[],[⟨676,0,.leaf 1413,.ask 4 (.leaf 1413) (.leaf 2058)⟩]⟩⟩,
      ⟨5,1,⟨[],[⟨200,0,.leaf 1896,.leaf 1986⟩]⟩,⟨[],[⟨524,0,.leaf 2142,.leaf 2142⟩]⟩⟩,
      ⟨5,1,⟨[],[⟨200,0,.leaf 1878,.leaf 1986⟩]⟩,⟨[],[⟨524,0,.leaf 2142,.leaf 2142⟩]⟩⟩]⟩, by decide +kernel⟩
private theorem cert116 : Solved [3,5,7,7,8,11] :=
  ⟨⟨⟨[686,530,694,605,712,527,538,556,685],[⟨524,0,.leaf 2142,.leaf 2142⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert117 : Solved [3,5,7,8] :=
  ⟨⟨⟨[65,64,17,73,38],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert118 : Solved [3,5,7,8,8] :=
  ⟨⟨⟨[227,226,235,200,146,187,176,68,79],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert119 : Solved [3,5,7,8,8,8] :=
  ⟨⟨⟨[712,713,721,686,632,470,673,662,554,565,230,241,584,557,530,665,422,233,206,314,152],
    [⟨551,0,.leaf 2142,.leaf 2142⟩,⟨659,0,.leaf 2088,.leaf 2088⟩,⟨227,0,.leaf 2142,.leaf 2142⟩,
      ⟨659,0,.leaf 1926,.leaf 1926⟩,⟨227,0,.leaf 2088,.leaf 2088⟩,⟨551,0,.leaf 1926,.leaf 1926⟩,
      ⟨703,0,.leaf 1440,.ask 4 (.leaf 1440) (.leaf 2088)⟩,
      ⟨703,0,.leaf 1440,.ask 3 (.leaf 1440) (.leaf 2142)⟩,
      ⟨703,0,.leaf 1440,.ask 5 (.leaf 1440) (.leaf 1926)⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert120 : Solved [3,5,7,8,8,11] :=
  ⟨⟨⟨[713,712,721,686,632,673,662,554,565],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert121 : Solved [3,6,7,7,8,8] :=
  ⟨⟨⟨[676,658,687,524,204,678,200,690,660,528,685],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert122 : Solved [3,6,7,7,8,8,8] :=
  ⟨⟨⟨[2134,2116,2145,2136,2118,2143,1982,1662,686,1986,1658,690,2144,1739,1577,1253,1990,2008,1992,
      2010],
    [⟨1496,0,.leaf 6030,.leaf 6030⟩,⟨1496,0,.leaf 6354,.leaf 6354⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert123 : Solved [3,7,7,7,8,8,8] :=
  ⟨⟨⟨[2143,2137,2119,1985,1661,689,2152,1742,2140,1580,2170,1256],
    [⟨2134,0,.leaf 4323,.leaf 4323⟩,⟨2116,0,.leaf 4305,.leaf 4305⟩,⟨2110,0,.leaf 4305,.leaf 4305⟩,
      ⟨2110,0,.leaf 4323,.leaf 4323⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert124 : Solved [3,7,7,8,8] :=
  ⟨⟨⟨[226,220,229],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert125 : Solved [3,7,7,8,8,8] :=
  ⟨⟨⟨[712,706,715],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert126 : Solved [3,7,7,8,8,8,8] :=
  ⟨⟨⟨[2170,2164,2173],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert127 : Solved [3,7,8] :=
  ⟨⟨⟨[19,22],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert128 : Solved [3,7,8,8] :=
  ⟨⟨⟨[73,76],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert129 : Solved [3,7,8,8,8] :=
  ⟨⟨⟨[235,238],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert130 : Solved [3,7,8,8,8,8] :=
  ⟨⟨⟨[721,724],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert131 : Solved [3,7,8,8,8,8,8] :=
  ⟨⟨⟨[2179,2182],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert132 : Solved [4,4,4,8] :=
  ⟨⟨⟨[69,48,73,42,58,66],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert133 : Solved [4,4,5,8] :=
  ⟨⟨⟨[69,65,48,46],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert134 : Solved [4,4,6,7,7,11] :=
  ⟨⟨⟨[609,600,589,679],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert135 : Solved [4,4,6,7,8,8] :=
  ⟨⟨⟨[600,434,687,685,652,596,438,690,662,544,196,670,194,572,412,613,615,622,714,451,453,518,462,
      520,696,694,460,624,661,220,410,574],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert136 : Solved [4,4,6,7,8,11] :=
  ⟨⟨⟨[690,600,686,652,596,687,685,544,670,572,681,599,601],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert137 : Solved [4,4,7,7,7,11] :=
  ⟨⟨⟨[609],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert138 : Solved [4,4,7,7,8,11] :=
  ⟨⟨⟨[609,690,679,661],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert139 : Solved [4,4,7,8,8] :=
  ⟨⟨⟨[228,226],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert140 : Solved [4,4,7,8,8,8] :=
  ⟨⟨⟨[714,712],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert141 : Solved [4,4,7,8,8,11] :=
  ⟨⟨⟨[714,712],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert142 : Solved [4,4,8] :=
  ⟨⟨⟨[15,24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert143 : Solved [4,4,8,8] :=
  ⟨⟨⟨[69,51,78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert144 : Solved [4,4,8,8,8] :=
  ⟨⟨⟨[237,235],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert145 : Solved [4,4,8,8,8,8] :=
  ⟨⟨⟨[723,721],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert146 : Solved [4,4,8,8,8,11] :=
  ⟨⟨⟨[723,721],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert147 : Solved [4,5] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert148 : Solved [4,5,5] :=
  ⟨⟨⟨[11],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert149 : Solved [4,5,5,8] :=
  ⟨⟨⟨[65,51],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert150 : Solved [4,5,6,7,7,11] :=
  ⟨⟨⟨[599,596,605,572,518,631,624,678,685],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert151 : Solved [4,5,6,7,8] :=
  ⟨⟨⟨[194,219,110,132,226,167,32,210,200,88],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert152 : Solved [4,5,6,7,8,8] :=
  ⟨⟨⟨[680,678,596,712,705,618,434,456,652,518,686,696,413,575,206,220,653,278,670,530,116,194,544,
      600,438,703,592,430,556,232],
    [⟨687,1,.leaf 1663,.leaf 679⟩,⟨687,1,.leaf 1987,.leaf 679⟩,⟨461,2,.leaf 1250,.leaf 1250⟩,
      ⟨623,2,.leaf 926,.leaf 926⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert153 : Solved [4,5,6,7,8,11] :=
  ⟨⟨⟨[680,705,596,712,618,518,653,696,686,574],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert154 : Solved [4,5,7,7,7,11] :=
  ⟨⟨⟨[605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert155 : Solved [4,5,7,7,8,8] :=
  ⟨⟨⟨[687,686,530,679,206,661,696,605,714,447,613,631,456,451,618,469,232,556],
    [⟨314,2,.leaf 1415,.leaf 1415⟩,⟨296,2,.leaf 1415,.leaf 1415⟩,⟨463,1,.leaf 2145,.leaf 2145⟩,
      ⟨625,1,.leaf 2145,.leaf 2145⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert156 : Solved [4,5,7,7,8,11] :=
  ⟨⟨⟨[686,687,530,679,661,609,696,712],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert157 : Solved [4,5,7,8] :=
  ⟨⟨⟨[66,65,42,73],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert158 : Solved [4,5,7,8,8] :=
  ⟨⟨⟨[228,227,220,179,71,235,200,150],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert159 : Solved [4,5,7,8,8,8] :=
  ⟨⟨⟨[714,706,713,721,690,636,474,665,557,233,686,632,470,673,565,241],
    [⟨695,2,.leaf 1446,.leaf 1446⟩,⟨479,2,.leaf 1446,.leaf 1446⟩]⟩,[]⟩, by decide +kernel⟩
private theorem cert160 : Solved [4,5,7,8,8,11] :=
  ⟨⟨⟨[714,713,706,665,557,721,686,636],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert161 : Solved [4,5,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert162 : Solved [4,5,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert163 : Solved [4,5,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert164 : Solved [4,5,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert165 : Solved [4,5,8,8,8,11] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert166 : Solved [4,6,7,7,8,8,8] :=
  ⟨⟨⟨[2145,2142,2134,2116,2137,2119,1739,1419,1905,1982,2148,937,1658],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert167 : Solved [4,6,7,8,8] :=
  ⟨⟨⟨[228,225,217,220,92],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert168 : Solved [4,6,7,8,8,8] :=
  ⟨⟨⟨[714,703,711,706,578,227],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert169 : Solved [4,6,7,8,8,8,8] :=
  ⟨⟨⟨[2172,2161,2169,2164,2036,956],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert170 : Solved [4,7,7,8,8,8] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert171 : Solved [4,7,7,8,8,8,8] :=
  ⟨⟨⟨[2172],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert172 : Solved [4,7,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert173 : Solved [4,7,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert174 : Solved [4,7,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert175 : Solved [4,7,8,8,8,8,8] :=
  ⟨⟨⟨[2181],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert176 : Solved [4,8] :=
  ⟨⟨⟨[6],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert177 : Solved [4,8,8] :=
  ⟨⟨⟨[24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert178 : Solved [4,8,8,8] :=
  ⟨⟨⟨[78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert179 : Solved [4,8,8,8,8] :=
  ⟨⟨⟨[240],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert180 : Solved [4,8,8,8,8,8] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert181 : Solved [4,8,8,8,8,8,8] :=
  ⟨⟨⟨[2184],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert182 : Solved [5] :=
  ⟨⟨⟨[0],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert183 : Solved [5,5] :=
  ⟨⟨⟨[3],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert184 : Solved [5,5,5] :=
  ⟨⟨⟨[21,8],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert185 : Solved [5,5,5,8] :=
  ⟨⟨⟨[75,62],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert186 : Solved [5,5,6,7,7,11] :=
  ⟨⟨⟨[624,676,618,614,622,678,615],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert187 : Solved [5,5,6,7,8] :=
  ⟨⟨⟨[210,219,208,137,35,223,221,52,44,169,167,204,200],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert188 : Solved [5,5,6,7,8,8] :=
  ⟨⟨⟨[696,705,676,690,655,686,653,521,197],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert189 : Solved [5,5,6,7,8,11] :=
  ⟨⟨⟨[696,705,694,623,521,709,707,538,530,655,653,690,686],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert190 : Solved [5,5,7,7,7,11] :=
  ⟨⟨⟨[609,605],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert191 : Solved [5,5,7,7,8,8] :=
  ⟨⟨⟨[690,686],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert192 : Solved [5,5,7,7,8,11] :=
  ⟨⟨⟨[690,686],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert193 : Solved [5,5,7,8] :=
  ⟨⟨⟨[75,66,17],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert194 : Solved [5,5,7,8,8] :=
  ⟨⟨⟨[237,228,179,71],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert195 : Solved [5,5,7,8,8,8] :=
  ⟨⟨⟨[723,714,717,713],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert196 : Solved [5,5,7,8,8,11] :=
  ⟨⟨⟨[723,714,665,557],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert197 : Solved [5,5,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert198 : Solved [5,5,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert199 : Solved [5,5,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert200 : Solved [5,5,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert201 : Solved [5,5,8,8,8,11] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert202 : Solved [5,6,6,7,7,8,8] :=
  ⟨⟨⟨[2058,2070,2080,2134,1568,596,1811,1325,1574,2052,614,602,1586,1838,1406,2053,1352,1892,2055,
      2026,2061,1972,2082,2032,2136,2044,1978,2088,2142,1990,1571,599,1577,605,1784,1298,1730,
      1244,1598,1790,626,1304,1652,1736,680,1250,1604,1802,632,1316,1658,1748,686,1262],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert203 : Solved [5,6,7,7,8,8] :=
  ⟨⟨⟨[684,690,524,200,694,712,530,206,685,623,676],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert204 : Solved [5,6,7,7,8,8,8] :=
  ⟨⟨⟨[2142,2148,2134,2145,2116,1982,1658,686,2154,1988,1664,692,2172,2054,1892,1406,2036,1874,1388],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert205 : Solved [5,6,7,8] :=
  ⟨⟨⟨[69,63,64,47,11],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert206 : Solved [5,6,7,8,8] :=
  ⟨⟨⟨[225,231,226,228,217],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert207 : Solved [5,6,7,8,8,8] :=
  ⟨⟨⟨[711,712,714,703],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert208 : Solved [5,6,7,8,8,8,8] :=
  ⟨⟨⟨[2169,2170,2172,2161],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert209 : Solved [5,7,7,7,8,8,8] :=
  ⟨⟨⟨[2145],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert210 : Solved [5,7,7,8,8] :=
  ⟨⟨⟨[228],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert211 : Solved [5,7,7,8,8,8] :=
  ⟨⟨⟨[714],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert212 : Solved [5,7,7,8,8,8,8] :=
  ⟨⟨⟨[2172],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert213 : Solved [5,7,8] :=
  ⟨⟨⟨[21],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert214 : Solved [5,7,8,8] :=
  ⟨⟨⟨[75],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert215 : Solved [5,7,8,8,8] :=
  ⟨⟨⟨[237],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert216 : Solved [5,7,8,8,8,8] :=
  ⟨⟨⟨[723],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert217 : Solved [5,7,8,8,8,8,8] :=
  ⟨⟨⟨[2181],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert218 : Solved [5,8] :=
  ⟨⟨⟨[6],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert219 : Solved [5,8,8] :=
  ⟨⟨⟨[24],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert220 : Solved [5,8,8,8] :=
  ⟨⟨⟨[78],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert221 : Solved [5,8,8,8,8] :=
  ⟨⟨⟨[240],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert222 : Solved [5,8,8,8,8,8] :=
  ⟨⟨⟨[726],[]⟩,[]⟩, by decide +kernel⟩
private theorem cert223 : Solved [5,8,8,8,8,8,8] :=
  ⟨⟨⟨[2184],[]⟩,[]⟩, by decide +kernel⟩

private theorem listed0 : rooted 0 == [
  [0,1,8],
  [0,1,11],
  [0,3,7,8],
  [0,4,5],
  [0,4,8],
  [0,4,8,8],
  [0,5,7,8],
  [0,6,7,7,7,11],
  [0,6,7,7,8,8],
  [0,6,7,7,8,11],
  [0,7,7,7,7,11],
  [0,7,7,7,8,11],
  [0,7,7,8,8],
  [0,7,7,8,8,8],
  [0,7,7,8,8,11],
  [0,7,8],
  [0,7,8,8],
  [0,7,8,8,8],
  [0,7,8,8,8,8],
  [0,7,8,8,8,11]] := by decide +kernel

private theorem solved0 : ∀ ts ∈ rooted 0, Solved ts := by
  rw [eq_of_beq listed0]
  exact
    solved_cons cert0 <|
    solved_cons cert1 <|
    solved_cons cert2 <|
    solved_cons cert3 <|
    solved_cons cert4 <|
    solved_cons cert5 <|
    solved_cons cert6 <|
    solved_cons cert7 <|
    solved_cons cert8 <|
    solved_cons cert9 <|
    solved_cons cert10 <|
    solved_cons cert11 <|
    solved_cons cert12 <|
    solved_cons cert13 <|
    solved_cons cert14 <|
    solved_cons cert15 <|
    solved_cons cert16 <|
    solved_cons cert17 <|
    solved_cons cert18 <|
    solved_cons cert19 <|
    solved_nil

private theorem listed1 : rooted 1 == [
  [1,1,8],
  [1,1,11],
  [1,2],
  [1,2,8],
  [1,2,11],
  [1,4,8],
  [1,4,8,8],
  [1,5],
  [1,5,5],
  [1,5,7,8],
  [1,5,8],
  [1,5,8,8],
  [1,6,6,7,7,11],
  [1,6,7,7,7,11],
  [1,6,7,7,8,11],
  [1,6,7,8,8],
  [1,6,7,8,8,8],
  [1,6,7,8,8,11],
  [1,7,7,7,7,11],
  [1,7,7,7,8,11],
  [1,7,7,8,8,8],
  [1,7,7,8,8,11],
  [1,7,8,8],
  [1,7,8,8,8],
  [1,7,8,8,8,8],
  [1,7,8,8,8,11],
  [1,8],
  [1,8,8],
  [1,8,8,8],
  [1,8,8,8,8],
  [1,8,8,8,8,8],
  [1,8,8,8,8,11]] := by decide +kernel

private theorem solved1 : ∀ ts ∈ rooted 1, Solved ts := by
  rw [eq_of_beq listed1]
  exact
    solved_cons cert20 <|
    solved_cons cert21 <|
    solved_cons cert22 <|
    solved_cons cert23 <|
    solved_cons cert24 <|
    solved_cons cert25 <|
    solved_cons cert26 <|
    solved_cons cert27 <|
    solved_cons cert28 <|
    solved_cons cert29 <|
    solved_cons cert30 <|
    solved_cons cert31 <|
    solved_cons cert32 <|
    solved_cons cert33 <|
    solved_cons cert34 <|
    solved_cons cert35 <|
    solved_cons cert36 <|
    solved_cons cert37 <|
    solved_cons cert38 <|
    solved_cons cert39 <|
    solved_cons cert40 <|
    solved_cons cert41 <|
    solved_cons cert42 <|
    solved_cons cert43 <|
    solved_cons cert44 <|
    solved_cons cert45 <|
    solved_cons cert46 <|
    solved_cons cert47 <|
    solved_cons cert48 <|
    solved_cons cert49 <|
    solved_cons cert50 <|
    solved_cons cert51 <|
    solved_nil

private theorem listed2 : rooted 2 == [
  [2],
  [2,2],
  [2,2,8],
  [2,2,11],
  [2,3,7,8],
  [2,4,5],
  [2,4,8],
  [2,4,8,8],
  [2,5],
  [2,5,5],
  [2,5,7,8],
  [2,5,8],
  [2,5,8,8],
  [2,6,6,7,7,11],
  [2,6,7,7,7,11],
  [2,6,7,7,8,8],
  [2,6,7,7,8,11],
  [2,6,7,8],
  [2,6,7,8,8],
  [2,6,7,8,8,8],
  [2,6,7,8,8,11],
  [2,7,7,7,7,11],
  [2,7,7,7,8,11],
  [2,7,7,8,8],
  [2,7,7,8,8,8],
  [2,7,7,8,8,11],
  [2,7,8],
  [2,7,8,8],
  [2,7,8,8,8],
  [2,7,8,8,8,8],
  [2,7,8,8,8,11],
  [2,8],
  [2,8,8],
  [2,8,8,8],
  [2,8,8,8,8],
  [2,8,8,8,8,8],
  [2,8,8,8,8,11]] := by decide +kernel

private theorem solved2 : ∀ ts ∈ rooted 2, Solved ts := by
  rw [eq_of_beq listed2]
  exact
    solved_cons cert52 <|
    solved_cons cert53 <|
    solved_cons cert54 <|
    solved_cons cert55 <|
    solved_cons cert56 <|
    solved_cons cert57 <|
    solved_cons cert58 <|
    solved_cons cert59 <|
    solved_cons cert60 <|
    solved_cons cert61 <|
    solved_cons cert62 <|
    solved_cons cert63 <|
    solved_cons cert64 <|
    solved_cons cert65 <|
    solved_cons cert66 <|
    solved_cons cert67 <|
    solved_cons cert68 <|
    solved_cons cert69 <|
    solved_cons cert70 <|
    solved_cons cert71 <|
    solved_cons cert72 <|
    solved_cons cert73 <|
    solved_cons cert74 <|
    solved_cons cert75 <|
    solved_cons cert76 <|
    solved_cons cert77 <|
    solved_cons cert78 <|
    solved_cons cert79 <|
    solved_cons cert80 <|
    solved_cons cert81 <|
    solved_cons cert82 <|
    solved_cons cert83 <|
    solved_cons cert84 <|
    solved_cons cert85 <|
    solved_cons cert86 <|
    solved_cons cert87 <|
    solved_cons cert88 <|
    solved_nil

private theorem listed3 : rooted 3 == [
  [3,3,6,7,7,11],
  [3,3,7,7,7,11],
  [3,3,7,7,8,8],
  [3,3,7,7,8,11],
  [3,3,7,8],
  [3,3,7,8,8],
  [3,3,7,8,8,8],
  [3,3,7,8,8,11],
  [3,4,4,8],
  [3,4,5],
  [3,4,5,8],
  [3,4,6,7,7,11],
  [3,4,6,7,8,8],
  [3,4,6,7,8,11],
  [3,4,7,7,7,11],
  [3,4,7,7,8,11],
  [3,4,7,8,8],
  [3,4,7,8,8,8],
  [3,4,7,8,8,11],
  [3,4,8],
  [3,4,8,8],
  [3,4,8,8,8],
  [3,4,8,8,8,8],
  [3,4,8,8,8,11],
  [3,5,6,7,7,11],
  [3,5,7,7,7,11],
  [3,5,7,7,8,8],
  [3,5,7,7,8,11],
  [3,5,7,8],
  [3,5,7,8,8],
  [3,5,7,8,8,8],
  [3,5,7,8,8,11],
  [3,6,7,7,8,8],
  [3,6,7,7,8,8,8],
  [3,7,7,7,8,8,8],
  [3,7,7,8,8],
  [3,7,7,8,8,8],
  [3,7,7,8,8,8,8],
  [3,7,8],
  [3,7,8,8],
  [3,7,8,8,8],
  [3,7,8,8,8,8],
  [3,7,8,8,8,8,8]] := by decide +kernel

private theorem solved3 : ∀ ts ∈ rooted 3, Solved ts := by
  rw [eq_of_beq listed3]
  exact
    solved_cons cert89 <|
    solved_cons cert90 <|
    solved_cons cert91 <|
    solved_cons cert92 <|
    solved_cons cert93 <|
    solved_cons cert94 <|
    solved_cons cert95 <|
    solved_cons cert96 <|
    solved_cons cert97 <|
    solved_cons cert98 <|
    solved_cons cert99 <|
    solved_cons cert100 <|
    solved_cons cert101 <|
    solved_cons cert102 <|
    solved_cons cert103 <|
    solved_cons cert104 <|
    solved_cons cert105 <|
    solved_cons cert106 <|
    solved_cons cert107 <|
    solved_cons cert108 <|
    solved_cons cert109 <|
    solved_cons cert110 <|
    solved_cons cert111 <|
    solved_cons cert112 <|
    solved_cons cert113 <|
    solved_cons cert114 <|
    solved_cons cert115 <|
    solved_cons cert116 <|
    solved_cons cert117 <|
    solved_cons cert118 <|
    solved_cons cert119 <|
    solved_cons cert120 <|
    solved_cons cert121 <|
    solved_cons cert122 <|
    solved_cons cert123 <|
    solved_cons cert124 <|
    solved_cons cert125 <|
    solved_cons cert126 <|
    solved_cons cert127 <|
    solved_cons cert128 <|
    solved_cons cert129 <|
    solved_cons cert130 <|
    solved_cons cert131 <|
    solved_nil

private theorem listed4 : rooted 4 == [
  [4,4,4,8],
  [4,4,5,8],
  [4,4,6,7,7,11],
  [4,4,6,7,8,8],
  [4,4,6,7,8,11],
  [4,4,7,7,7,11],
  [4,4,7,7,8,11],
  [4,4,7,8,8],
  [4,4,7,8,8,8],
  [4,4,7,8,8,11],
  [4,4,8],
  [4,4,8,8],
  [4,4,8,8,8],
  [4,4,8,8,8,8],
  [4,4,8,8,8,11],
  [4,5],
  [4,5,5],
  [4,5,5,8],
  [4,5,6,7,7,11],
  [4,5,6,7,8],
  [4,5,6,7,8,8],
  [4,5,6,7,8,11],
  [4,5,7,7,7,11],
  [4,5,7,7,8,8],
  [4,5,7,7,8,11],
  [4,5,7,8],
  [4,5,7,8,8],
  [4,5,7,8,8,8],
  [4,5,7,8,8,11],
  [4,5,8],
  [4,5,8,8],
  [4,5,8,8,8],
  [4,5,8,8,8,8],
  [4,5,8,8,8,11],
  [4,6,7,7,8,8,8],
  [4,6,7,8,8],
  [4,6,7,8,8,8],
  [4,6,7,8,8,8,8],
  [4,7,7,8,8,8],
  [4,7,7,8,8,8,8],
  [4,7,8,8],
  [4,7,8,8,8],
  [4,7,8,8,8,8],
  [4,7,8,8,8,8,8],
  [4,8],
  [4,8,8],
  [4,8,8,8],
  [4,8,8,8,8],
  [4,8,8,8,8,8],
  [4,8,8,8,8,8,8]] := by decide +kernel

private theorem solved4 : ∀ ts ∈ rooted 4, Solved ts := by
  rw [eq_of_beq listed4]
  exact
    solved_cons cert132 <|
    solved_cons cert133 <|
    solved_cons cert134 <|
    solved_cons cert135 <|
    solved_cons cert136 <|
    solved_cons cert137 <|
    solved_cons cert138 <|
    solved_cons cert139 <|
    solved_cons cert140 <|
    solved_cons cert141 <|
    solved_cons cert142 <|
    solved_cons cert143 <|
    solved_cons cert144 <|
    solved_cons cert145 <|
    solved_cons cert146 <|
    solved_cons cert147 <|
    solved_cons cert148 <|
    solved_cons cert149 <|
    solved_cons cert150 <|
    solved_cons cert151 <|
    solved_cons cert152 <|
    solved_cons cert153 <|
    solved_cons cert154 <|
    solved_cons cert155 <|
    solved_cons cert156 <|
    solved_cons cert157 <|
    solved_cons cert158 <|
    solved_cons cert159 <|
    solved_cons cert160 <|
    solved_cons cert161 <|
    solved_cons cert162 <|
    solved_cons cert163 <|
    solved_cons cert164 <|
    solved_cons cert165 <|
    solved_cons cert166 <|
    solved_cons cert167 <|
    solved_cons cert168 <|
    solved_cons cert169 <|
    solved_cons cert170 <|
    solved_cons cert171 <|
    solved_cons cert172 <|
    solved_cons cert173 <|
    solved_cons cert174 <|
    solved_cons cert175 <|
    solved_cons cert176 <|
    solved_cons cert177 <|
    solved_cons cert178 <|
    solved_cons cert179 <|
    solved_cons cert180 <|
    solved_cons cert181 <|
    solved_nil

private theorem listed5 : rooted 5 == [
  [5],
  [5,5],
  [5,5,5],
  [5,5,5,8],
  [5,5,6,7,7,11],
  [5,5,6,7,8],
  [5,5,6,7,8,8],
  [5,5,6,7,8,11],
  [5,5,7,7,7,11],
  [5,5,7,7,8,8],
  [5,5,7,7,8,11],
  [5,5,7,8],
  [5,5,7,8,8],
  [5,5,7,8,8,8],
  [5,5,7,8,8,11],
  [5,5,8],
  [5,5,8,8],
  [5,5,8,8,8],
  [5,5,8,8,8,8],
  [5,5,8,8,8,11],
  [5,6,6,7,7,8,8],
  [5,6,7,7,8,8],
  [5,6,7,7,8,8,8],
  [5,6,7,8],
  [5,6,7,8,8],
  [5,6,7,8,8,8],
  [5,6,7,8,8,8,8],
  [5,7,7,7,8,8,8],
  [5,7,7,8,8],
  [5,7,7,8,8,8],
  [5,7,7,8,8,8,8],
  [5,7,8],
  [5,7,8,8],
  [5,7,8,8,8],
  [5,7,8,8,8,8],
  [5,7,8,8,8,8,8],
  [5,8],
  [5,8,8],
  [5,8,8,8],
  [5,8,8,8,8],
  [5,8,8,8,8,8],
  [5,8,8,8,8,8,8]] := by decide +kernel

private theorem solved5 : ∀ ts ∈ rooted 5, Solved ts := by
  rw [eq_of_beq listed5]
  exact
    solved_cons cert182 <|
    solved_cons cert183 <|
    solved_cons cert184 <|
    solved_cons cert185 <|
    solved_cons cert186 <|
    solved_cons cert187 <|
    solved_cons cert188 <|
    solved_cons cert189 <|
    solved_cons cert190 <|
    solved_cons cert191 <|
    solved_cons cert192 <|
    solved_cons cert193 <|
    solved_cons cert194 <|
    solved_cons cert195 <|
    solved_cons cert196 <|
    solved_cons cert197 <|
    solved_cons cert198 <|
    solved_cons cert199 <|
    solved_cons cert200 <|
    solved_cons cert201 <|
    solved_cons cert202 <|
    solved_cons cert203 <|
    solved_cons cert204 <|
    solved_cons cert205 <|
    solved_cons cert206 <|
    solved_cons cert207 <|
    solved_cons cert208 <|
    solved_cons cert209 <|
    solved_cons cert210 <|
    solved_cons cert211 <|
    solved_cons cert212 <|
    solved_cons cert213 <|
    solved_cons cert214 <|
    solved_cons cert215 <|
    solved_cons cert216 <|
    solved_cons cert217 <|
    solved_cons cert218 <|
    solved_cons cert219 <|
    solved_cons cert220 <|
    solved_cons cert221 <|
    solved_cons cert222 <|
    solved_cons cert223 <|
    solved_nil

theorem solved_layouts : ∀ ts ∈ layouts, Solved ts := by
  intro ts ht
  obtain ⟨i,hi,h⟩ := List.mem_flatMap.mp ht
  rw [List.mem_range] at hi
  have six : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases six with rfl|rfl|rfl|rfl|rfl|rfl
  · exact solved0 ts h
  · exact solved1 ts h
  · exact solved2 ts h
  · exact solved3 ts h
  · exact solved4 ts h
  exact solved5 ts h

end MajorityTournament.Repair
