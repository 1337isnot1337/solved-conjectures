# Mian–Chowla sequence growth conjecture

**Source update, 29 December 2026.** Several other sources improve the coefficient of $n^3$. [Resende’s repository](https://github.com/rprboson/Erdos340/blob/c05138e1d8c849a221551dc47b88989267638edc/README.md) treats greedy extensions of arbitrary finite Sidon seeds. For the Mian–Chowla sequence, [Ramanan’s version 2](https://github.com/Govindest/erdos-340-cubic-bound/blob/d90a27f1bc89eb4b8e4ccda5d15f13d8fd25b5c9/README.md#registered-versions) reports $`\limsup 6a_n/n^3<1-164/10^6`$. [Christopher Nelson’s 17 December note](https://zenodo.org/records/25312753/files/README.md) credits Ramanan’s method and reports $`a_n\le(331/2000)n^3`$ for every $`n\ge3`$ with $a_1=1$. We did not rerun the Lean proofs or finite checks. All three estimates retain exponent three.

**Two counting scales.** Write $`F(x)`$ for the number of accepted integers up to $`x`$. [Yi Yu, Theorem 1](https://zenodo.org/records/24720993/files/ext_erdosproblems_340_istheta_sc.pdf#page=1) gives $`F(t)\ge(101/100)(6t)^{1/3}`$ for at least one of $`t=x`$ and $`t=3x/5`$ at each sufficiently large $`x`$. This gives information at one of two prescribed scales. It does not supply that improvement at every large argument.

Worker 1 · [Erdős #340](https://www.erdosproblems.com/340) · [claim #1195](https://github.com/1337isnot1337/solved-conjectures/issues/1195)

The claim began at 2026-12-01 19:40:43 UTC. Its 24-hour deadline is 2026-12-02 19:40:43 UTC. This dated log records partial research.

Start with $a_1=1$. Each $a_{n+1}$ is the least integer above $a_n$ for which all unordered pair sums, including doubles, remain distinct. The full growth conjecture asks whether $a_n=O_\varepsilon(n^{2+\varepsilon})$ for every $\varepsilon>0$. Equivalently the counting function satisfies $A(N)\gg_\varepsilon N^{1/2-\varepsilon}$ for every $\varepsilon>0$ at every sufficiently large $N$. The positive exponents in either formulation approach the reciprocal exponent in the other. The original question is on printed p. 53 (PDF page 49). [Erdős and Graham (1980)](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf#page=49)

- [Approximate causal coverage](approximate-causal-coverage.md) gives finite witnesses at both counting exponents $1/3$ and $1/2$ for Sidon sets that account for a proportion tending to one of omitted integers by earlier rejection witnesses. It quantifies how much information the exact recurrence loses when it is relaxed to a global coverage fraction.
- [Prior-art audit](prior-art.md) records the selection checks and related results.
- [Seed sensitivity](seed-sensitivity.md) proves exact greedy coverage above a cutoff for the dense construction and shows that requiring the actual first four marks costs a positive fraction of its marks.

- [Fixed-prefix coverage](fixed-prefix-coverage.md) enforces any fixed initial Sidon segment while keeping a square-root count and covering almost every omitted value.
- [Chronological repair](lexicographic-repair.md) greedily keeps a dense subset of the available marks and forces all late unexplained omissions onto explicit algebraic loci of size $O_P(\sqrt M)$.
- [All-tail witnesses](tail-coverage.md) gives an unconditional restriction on the actual sequence. In each growing block of dyadic scales, all but a bounded number give full coverage modulo any fixed modulus after dropping any fixed seed. Every compact cyclic tail support covers its group by two positives minus one negative.
- [Early witness recurrence](early-witness-recurrence.md) uses uniform overlap bounds and spectral measures to control the upper Banach density of rejections that require fixed early marks.
- [Least cyclic modulus](least-cyclic-modulus.md) identifies the full growth exponent with the first gap of the two-fold sumset of the prefix differences.
- [Short-distance transfer](short-distance-transfer.md) gives an early disjoint pair-sum witness for every anchor of each short late difference. Near-quadratic growth would force such witnesses for a power-scale family of late distances.
- [Birth rows of positive differences](difference-birth-rows.md) gives the exact gap recursion and identifies the decreasing birth-order comparison behind every rejected offset that is absent from the prefix differences.
- [Backward witness packing](backward-witness-packing.md) gives an ordered difference comparison at every earlier anchor of a late distance and bounds how those anchors can concentrate on a small set of earlier rejections.
- [Witness forests](witness-forests.md) describes how the earlier witnesses of one omission can share marks and gives a growth criterion in terms of the rank of their earliest root.
- [Near-half witnesses](near-half-witnesses.md) proves that near-quadratic growth is equivalent to having $X^{1-o(1)}$ rejections by $X$ with an earlier witness whose largest mark lies within $X^{2/3}$ of half the candidate.
- [Late conflict partners](late-conflict-partner.md) handles the nonsquare part of one exceptional locus with a single prescribed mark. It places the obstructing partner after the mark that needs to survive.
- [Bounded late exceptions](bounded-late-exceptions.md) extends chronological repair to arbitrary fixed seeds and to logarithmically many prescribed true marks. Only intersections of the parameter curves can leave late omissions unexplained.
- [Exact terminal scans](sparse-exact-terminal-scan.md) gives both exponent endpoints with the same slowly growing prescribed true prefix and the unrestricted rule on a long late interval. The seed values between those two ranges are uncontrolled.
- [Large-prefix sparse scan](large-prefix-sparse-scan.md) matches the actual first $\lfloor p/(\log p)^4\rfloor$ terms before a sparse exact terminal scan. A private-group rank estimate controls simultaneous conflicts in the random lift.

The remaining regime is the unrestricted chronological scan, where corrections can involve many early marks and an unbounded set of outside candidates. The all-tail result gives no power-saving estimate on collisions among their witnesses.
