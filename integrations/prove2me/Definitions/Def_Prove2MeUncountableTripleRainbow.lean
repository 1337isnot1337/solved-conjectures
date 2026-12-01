import Mathlib

namespace Prove2MeUncountableTripleRainbow

abbrev OmegaOne := Set.Iio (Cardinal.ord (Cardinal.aleph 1))

abbrev Triple := {p : OmegaOne × OmegaOne × OmegaOne // p.1 < p.2.1 ∧ p.2.1 < p.2.2}

end Prove2MeUncountableTripleRainbow
