"""Compile, audit and kernel-check all local modules in this candidate."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_candidate import verify

REQUIRED = [
    "BermondBollobasAllGirthsPolys.walkPoly_monic_and_degree",
    "BermondBollobasAllGirthsPolys.range_bound_of_sphereCard_le",
    "BermondBollobasAllGirthsPolys.odd_diameter_mass_transport_zero",
    "BermondBollobasAllGirthsPolys.empirical_truncLogKernel_lower_bound",
    "BermondBollobasAllGirthsPolys.diag_mass_eq_zero_of_forall_pos",
    "BukhIndependentDistances.bessel_cost_bound",
    "BukhIndependentDistances.planar_color_bound_algebraic",
    "BukhIndependentDistances.abs_J0_le_one",
    "BukhIndependentDistances.abs_one_sub_J0_le",
    "BukhIndependentDistances.abs_J0_le_three_div_sqrt",
    "BukhIndependentDistances.sum_negPart_J0_le_six",
    "FolkmanDensity.vertexFolkman_lower_bound",
    "FolkmanDensity.densityFolkman_implies_vertexFolkman",
    "FolkmanDensity.densityFolkman_upper_bound_of_uniformHitting",
    "FolkmanDensity.indepNumEq_cliqueBlowup",
    "FolkmanDensity.relay_active_forbidden_ge",
    "GyarfasNearlyBipartite.OddCycle.card_inter_indep_le",
    "GyarfasNearlyBipartite.NearlyBipartite.no_disjoint_odd_cycles",
    "PermutationGroupExpanders.bias_lt_one_generates",
    "PermutationGroupExpanders.hasBias_append_inv",
    "PermutationGroupExpanders.amplification_gap_growth",
    "PermutationGroupExpanders.normal_extension_seven_eighths",
    "PermutationGroupExpanders.skip_identities_pair_mean_bound",
    "PermutationGroupExpanders.finset_union_inv_two_sided_gap",
    "PermutationGroupExpanders.balanced_level_recurrence",
    "PermutationGroupExpanders.elementary_abelian_min_generators",
    "RainbowSevenCycle.card_le_palette_of_rainbow",
    "RainbowSevenCycle.isCompatibleFamily_mono",
    "RainbowSevenCycle.cyclic_nodup_no_cross",
    "RuzsaSlowBases.stage_union_reduction",
    "RuzsaSlowBases.bin_determines_sum_and_carry",
    "RuzsaSlowBases.parabola_solution_card",
    "RuzsaSlowBases.parabola_solution_card_le_two",
    "RuzsaSlowBases.exp_moment_split",
    "YanPengLinearPerfection.linear_card_le",
    "YanPengLinearPerfection.linear_degree_le",
    "YanPengLinearPerfection.lagrangian_le_one",
    "YanPengLinearPerfection.lagrangianDensity_ge_dval",
    "YanPengLinearPerfection.steiner_turan_reduction",
]


if __name__ == "__main__":
    verify(HERE, "Conjectures.DiscreteBounds", REQUIRED)
