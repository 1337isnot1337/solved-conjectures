"""Compile, audit and kernel-check all local modules in this candidate."""

from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from check_candidate import verify

REQUIRED = [
    "TutteGrowth.classes_cover",
    "TutteGrowth.classes_separate",
    "TutteGrowth.classes_size",
    "TutteGrowth.joined_reachable",
    "TutteGrowth.classes_count",
    "TutteGrowth.full_one",
    "TutteGrowth.Z_one",
    "TutteGrowth.fac_uniform",
    "TutteGrowth.fac_deriv",
    "TutteGrowth.full_deriv",
    "TutteGrowth.Z_deriv",
    "TutteGrowth.log_Z_deriv",
    "TutteGrowth.Regime.tree_factor",
    "TutteGrowth.slope_near",
    "TutteGrowth.average_close",
    "TutteGrowth.Regime.pressure_slope",
    "TutteGrowth.abs_log_one_add_mul_pow_sub_le",
    "TutteGrowth.log_ratio_iff_exp",
    "TutteGrowth.fac_pos_of_abs",
    "TutteGrowth.full_pos_of_abs",
    "TutteGrowth.Z_pos_of_abs",
    "TutteGrowth.log_full_close",
    "TutteGrowth.log_Z_close",
    "TutteGrowth.pressure_close",
    "TutteGrowth.cs_split",
    "TutteGrowth.hull",
    "TutteGrowth.Z_pos",
    "TutteGrowth.pP_pos",
    "TutteGrowth.pR_le",
    "TutteGrowth.root_step",
    "TutteGrowth.root_step_bridge",
    "TutteGrowth.root_step_decay",
    "TutteGrowth.rootMap_error",
    "TutteGrowth.response_mono",
    "TutteGrowth.fixed_unique_below",
    "TutteGrowth.fixed_unique",
    "TutteGrowth.leastRoot_spec",
    "TutteGrowth.leastRoot_le",
    "TutteGrowth.tree_squeeze",
    "TutteGrowth.leastRoot_endpoint",
    "TutteGrowth.pressure_factor_pos",
    "TutteGrowth.Geometry.stay",
    "TutteGrowth.Geometry.move",
    "TutteGrowth.Marks.stay",
    "TutteGrowth.Marks.move",
    "TutteGrowth.Marks.star",
    "TutteGrowth.Marks.valid",
    "TutteGrowth.Marks.step_error",
    "TutteGrowth.Regime.stable",
    "TutteGrowth.Regime.iteration",
    "TutteGrowth.Regime.local_limit",
    "TutteGrowth.Regime.ordinary_limit",
    "TutteGrowth.geometry_of_girth",
    "TutteGrowth.Regime.regular_limit",
    "RandomClusterRegular.hasDerivAt_betheF",
    "RandomClusterRegular.reciprocal_fixed_point_iff",
    "RandomClusterRegular.bethe_line_at_one_rewrite",
    "RandomClusterRegular.angular_counterexample_value",
    "RandomClusterRegular.angular_reparametrization_eq_betheF",
    "RandomClusterRegular.tutte_mul_eq_randomCluster",
    "RandomClusterRegular.randomCluster_four_regular_rpow_lt_angular",
    "RandomClusterRegular.tutte_at_x_zero_eq_zero_of_bridge",
    "RandomClusterRegular.tutte_at_origin_eq_zero",
]


if __name__ == "__main__":
    verify(HERE, "Conjectures.TutteGrowth", REQUIRED)
