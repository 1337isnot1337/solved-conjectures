import Conjectures.MooreRootsBasic

namespace MooreGap.Roots

noncomputable def proportion {k : ℕ} (R : Multiset ℝ) (b : ℝ → Fin k) (i : Fin k) : ℝ :=
  ((R.filter (fun x => b x = i)).card:ℝ) / R.card

end MooreGap.Roots
