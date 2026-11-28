# Positive fixed-length Waring dependency

The Lean sources under `D5/` are the import closure of
[`BenfieldLippard.eventual_fixed_length`](https://github.com/the-omega-institute/trureturing/blob/687878cf845802aba2692eeb304cb960d1306431/D5/S3/Arith/Additive/BenfieldLippard/PositiveFixedLength.lean)
from trureturing, revision `687878cf845802aba2692eeb304cb960d1306431`, distributed under
[Apache License 2.0](LICENSE). Its Hilbert–Waring proof adapts the
[Waring formalization authors’ Lean development](https://github.com/yunyougu50-create/waring-lean4/tree/cd0735c253f3b640262fcc74a61306cb41e23765)
at revision `cd0735c253f3b640262fcc74a61306cb41e23765`. The file headers retain the original notices and source links.

This copy prefixes local import paths and adjusts deprecations and linter settings for the repository’s strict build. The dependency supplies the positive fixed-length representation theorem used by the
[Waring symmetry proof](../WaringGapSymmetryUniform.lean).
