import Conjectures.Erdos404FactorialSums.FixedStart

/-!
# Erdős #404 at a fixed start (`results/erdos-404-factorial-sums/`)

Formalization of the first theorem of the written result (`fixed-start.md`) together with the
lemmas of `hankel.md`:

* `Erdos404FactorialSums.small_run_length` — the short-product (integer Hankel determinant)
  lemma;
* `Erdos404FactorialSums.cover_explicit`, `Erdos404FactorialSums.subset_sums_cover` — the
  subset-sum covering theorem (explicit and asymptotic forms);
* `Erdos404FactorialSums.fixed_start`, `Erdos404FactorialSums.fixed_start_witness` — the main
  lower bound `f(a,p) ≥ exp(c (log p)^2 / log log p)`;
* `Erdos404FactorialSums.f_one_gt_pow` — `f(1,p)` exceeds every fixed power of `p`.

The second theorem of the written result (density `b_p`, `integer-levels.md`,
`tail-estimate.md`) is not formalized here.
-/

