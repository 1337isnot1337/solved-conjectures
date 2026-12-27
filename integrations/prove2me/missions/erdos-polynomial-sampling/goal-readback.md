# G1 — Independent reading of the theorem statement

The theorem is named `Prove2MeErdosPolynomialSampling.sharp_sampling_bound`. The names `IsUnitTuple`, `IsSamplingMinimum`, `sharpValue` and `IsRegularDesign` are left uninterpreted.

For every natural number $`n`$ satisfying $`1\le n`$, both of the following assertions hold. In each assertion a tuple is a function from $`\{0,1,\ldots,n\}`$ to the complex numbers.

1. There exists at least one tuple $`w`$ for which both `IsUnitTuple w` and `IsSamplingMinimum w (sharpValue n)` hold.
2. For every tuple $`w`$ satisfying `IsUnitTuple w`, there exists a real number $`a`$ such that all three conditions hold together.
   - `IsSamplingMinimum w a` holds.
   - $`a`$ is less than or equal to `sharpValue n`.
   - $`a`$ equals `sharpValue n` if and only if `IsRegularDesign w` holds.

The first tuple is bound only in the first assertion. In the second assertion, the real witness may depend on both $`n`$ and $`w`$, and the same witness is used in all three conditions, including both directions of the equivalence. There is no uniqueness quantifier. The statement includes $`n=1`$ and imposes no conclusion for $`n=0`$.
