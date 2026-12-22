-- Discovery Lab with Codex, including GPT Astra's earlier restricted 2-bases library.
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- https://github.com/yukari-C-byte/erdos-problem-819/blob/df4fa1527bdb4d3989f414476bf090aad1dd6de7/Final.lean
-- Adapted to Lean 4.35 and the solved-conjectures module layout.

import Conjectures.Erdos819Seed819
import Conjectures.Erdos819Limit

namespace E819
open Filter
open scoped Topology

/-- Erdős #819 for positive integer summands, with repetition allowed. -/
theorem limit_f : Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (𝓝 (1/2 : ℝ)) :=
  from_seed seed full_tracks

end E819
