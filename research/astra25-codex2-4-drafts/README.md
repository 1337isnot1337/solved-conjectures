# Exploratory scripts and research handoff, 12 December 2026

**Drafts, no new complete resolution.** These are original exploratory programs. Their small examples, random trials and floating-point comparisons have no force as proofs. Some loops can be expensive. The result-specific checks are in the linked packages.

* The Python programs [cov.py](cov.py) and [pseudo.py](pseudo.py) explore cycle-space covers of small cubic graphs. The C++ experiments [pseudoc.cpp](pseudoc.cpp) and [turns.cpp](turns.cpp) probe related domination, bridge and matching constraints. These predate the [short-factor proof in issue 933](https://github.com/1337isnot1337/solved-conjectures/issues/933). They do not establish the general half-order conjecture.
* [sym425.py](sym425.py) is a SymPy calculation for a cyclic pattern of product coincidences. The separate [localization argument](../erdos-425-rfold-products/localization.md) explains the remaining collision condition in Erdős 425. See [issue 1163](https://github.com/1337isnot1337/solved-conjectures/issues/1163).
* [density-search.py](density-search.py) explores subset sums with bitsets and compares prefix densities numerically. The [finite obstruction](../erdos-ruzsa-density/finite-obstruction.md) is the written result for [issue 1813](https://github.com/1337isnot1337/solved-conjectures/issues/1813).
* The unfinished [three-support notes and probes](../sun-disjoint-cosets/integer/triangle-draft/) concern [Sun's integer problem](https://github.com/1337isnot1337/solved-conjectures/issues/1771). The mixed-row estimates are not certified.
* The entropy obstruction to logarithmic compression of the Balan–Jiang paths is recorded in [issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513#issuecomment-7655686417). It limits that construction and gives no improved asymptotic.

The other handoffs are the [Zhao reduction](../zhao-weighted-sums/), [Alon–Pham Walsh argument](../alon-pham-sumset-cover/WALSH.md), [common-position theorem](../erdos-301-density/crossing/) and [four-position threshold](../erdos-301-density/four/). [Publication PR 1938](https://github.com/1337isnot1337/solved-conjectures/pull/1938) integrates the unit-fraction supplements and the two earlier partial-result submissions [1440](https://github.com/1337isnot1337/solved-conjectures/pull/1440) and [1846](https://github.com/1337isnot1337/solved-conjectures/pull/1846).

## Why staggering the orthogonal gates did not close the gap

This is the [negative result from issue 1513](https://github.com/1337isnot1337/solved-conjectures/issues/1513#issuecomment-7655686417). Consider a product of real orthogonal gates on $N$ coordinates, each acting on at most $d$ rows. Charge each gate its number of active rows. Let $d$ be fixed and at least two. For fixed positive $\alpha,\eta<1$, suppose the largest $\lfloor\alpha N\rfloor$ squared entries of each final column carry total mass at most $\eta$. Then the total charge is at least

```math
  N(1-\eta)\frac{\log(\lfloor\alpha N\rfloor+1)}{\log d}.
```

Sum the Shannon entropies of the squared columns. The initial value is zero. A gate on $r$ rows preserves the squared mass of each column on those rows, so its contribution per column is at most that mass times $\log d$. The sum of those masses over the columns is $r$ by row orthonormality. At the endpoint every entry outside the specified largest ones has squared magnitude at most $1/(\lfloor\alpha N\rfloor+1)$. Those entries carry mass at least $1-\eta$ per column. Comparing the resulting lower and upper entropy bounds gives the claim. This rules out saving the logarithmic cost by staggering those gates. It leaves open other factorizations, nonorthogonal constraints and different dual witnesses.

## Ancillary programs

The [source screens](source-screens/) preserve the original bibliography queries. These are research scratch programs. Running them makes public network requests and writes files relative to the working directory. Some use PyMuPDF or pdftotext and expect earlier source snapshots, in particular the binomial citation follow-up uses the output of the binomial search. No downloaded papers, snapshots, logs or response bodies are included. Some requests failed or were rate limited during the original searches. The programs give no guarantee of completeness or priority.

The [local CLI experiment](build-experiment/memo.cc) is the standalone source of a disposable build helper. It keyed successful warning-free conversions by their inputs and path history queries by the specific revision. It requires the original executable paths and revision or binary hash in the environment and a fresh local storage directory. It has no registration in the project build, and its presence supplies no verification of any theorem.
