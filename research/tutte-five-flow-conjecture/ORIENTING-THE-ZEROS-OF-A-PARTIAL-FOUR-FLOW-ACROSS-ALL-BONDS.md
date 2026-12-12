# Orienting the zeros of a partial four-flow across all bonds

Let a connected bridgeless graph carry an integer circulation with nonzero magnitudes in $`\{1,2,3\}`$. Keep the positive directions of these occupied edges and let $`O`$ be the zero set. We seek an orientation of $`O`$ and positive integer currents from one to four on **all** edges. Success gives a nowhere-zero five-flow on the original graph.

For a bond $`C`$ write $`d=|C|`$, $`z=|C\cap O|`$, and let $`a,b`$ count the occupied edges directed out of and into a bank. Put $`\ell=\lceil d/5\rceil-1`$. A necessary condition for the bond to fail is

```math
            z\ge d-4\ell>d/5.
```

This condition gives deterministic extensions for separated zeros in expanders and a probabilistic extension test in terms of bonds meeting the same zero. In a smallest counterexample, a family of bonds blocking every completion of every canonical starting circulation must have at least twenty-two distinct physical edges carrying the local load specified below.

## Exact bond risks

A complete orientation admits positive integer currents in $`[1,4]`$ exactly when every cut has at least $`d/5`$ edges in each direction. This is Hoffman's circulation criterion with integral capacities. A failed inequality on a disconnected bank fails on one of its components. If the complement of that connected component is disconnected, use the reversed inequality on one of the complementary components. Each other complementary component meets the connected bank, so this gives a bond. [Chandrasekaran, Liu and Ravi, Lemma 8](https://drops.dagstuhl.de/storage/00lipics/lipics-vol334-icalp2025/LIPIcs.ICALP.2025.46/LIPIcs.ICALP.2025.46.pdf#page=9).

Conservation in the starting row gives $`b\le3a`$ and $`a\le3b`$. In particular $`4\min(a,b)\ge d-z`$. If both occupied counts reach $`\lceil d/5\rceil`$, the bond passes under every completion. Otherwise $`4\min(a,b)\le4\ell`$, giving the claimed lower bound on zeros.

Orient each zero independently with equal probabilities. Let $`B_z(j)=2^{-z}\sum_{i=0}^{\min(z,j)}\binom zi`$, taking zero for $`j<0`$. The exact failure probability is

```math
        p_C=B_z(\ell-a)+B_z(\ell-b).
```

Indeed the new outward count is $`a+X`$ for $`X\sim\mathrm{Bin}(z,1/2)`$, and the new inward count is $`b+z-X`$. Both cannot be at most $`\ell`$.

Let $`y>1`$ solve $`y^3=y^2+y+1`$. It satisfies $`(1+y^{-4})/2=y^{-1}`$. Markov's inequality for $`y^{-4X}`$ bounds the first tail by $`y^{4\ell-4a-z}\le y^{4\ell-d}`$. The other tail has the analogous bound with $`b`$. Write

```math
               u_d=2y^{4\ell-d}<2y^{-d/5}.
```

Every family blocking every choice of zero directions for this starting row satisfies $`\sum_C p_C\ge1`$. If all its positive-risk bonds have width at least $`g`$, their number exceeds $`y^{g/5}/2`$. The test allows all five-flow magnitudes on previously missing edges. For prescribed unit currents on those edges, connected banks in the occupied subgraph give a product over interacting groups of zeros. [Restoring prescribed unit currents](RESTORING-INTERACTING-PAIRS-OF-KLEIN-ZEROS.md).

## A local test at the actual zero edges

For any $`\eta>0`$, a sufficient condition for simultaneously passing a family of bonds is

```math
            \sum_{C\ni e} p_C(1+\eta)^{|C\cap O|}
                \le\eta \qquad(e\in O).
```

Discard zero-risk bonds and set $`\mu_C=p_C(1+\eta)^z`$. Event families involving disjoint zero variables are independent. In the dependency graph the closed neighborhood of $`C`$ is covered by one clique per zero wire of $`C`$. The sum over its independent subsets of the products of their weights is at most $`\prod_{e\in C\cap O}(1+\sum_{D\ni e}\mu_D)`$, since each such subset contains at most one event from each clique. This product is at most $`(1+\eta)^z`$, as required by the cluster-expansion Lovász local lemma. Applying this test to all bonds gives an actual nowhere-zero five-flow. [Bissacot, Fernández, Procacci and Scoppola, Theorem 2](https://arxiv.org/abs/0910.1824).

Consequently a blocking family has a **single zero wire** where the sum exceeds $`\eta`$. When every positive-risk bond has width at least $`g\ge9`$, take $`\eta=1/(g-1)`$. Since $`(1+\eta)y^{-1/5}<1`$, each summand is less than $`2(1+\eta)^g y^{-g/5}`$. Some zero therefore belongs to more than

```math
      \frac{(g-1)^{g-1}}{2g^g}\,y^{g/5}
          \ \ge\ \frac{y^{g/5}}{2\exp(1)g}
```

distinct positive-risk bonds. Here $`(9/8)^5<y`$ gives the comparison at $`g=9`$, and $`(1-1/g)^{g-1}\ge\exp(-1)`$ gives the last bound.

## Tree shores, expansion and the factor quotient

Assume the graph is cubic and $`O`$ is a matching. A bond with at most one zero always passes. For $`d\ge5`$ this follows from $`z>d/5`$ being necessary for failure. For $`2\le d\le4`$ there is an occupied crossing, and conservation gives one in each direction.

Suppose the minimum distance between endpoint sets of distinct zero wires is at least $`R`$. In a connected bank with $`z\ge2`$ crossing zeros, their $`z`$ endpoints have disjoint intrinsic balls of radius $`\lfloor(R-1)/2\rfloor`$. Each ball has at least $`\lceil R/2\rceil`$ sites, since a path reaches another endpoint inside the bank. Thus the bank has at least $`z\lceil R/2\rceil`$ sites. A tree bank has exactly $`d-2`$ sites. When $`R\ge9`$, every positive-risk bond therefore separates two cycles. If the graph has edge expansion $`h`$, meaning every bank of size at most half the order has boundary at least $`h`$ times its size, then

```math
               h\lceil R/2\rceil\ge5
```

ensures that **every** orientation of all zero edges admits a nowhere-zero five-flow in the fixed occupied directions. Indeed each bond with two or more zeros has $`d\ge5z`$ by the packing argument on its smaller bank.

In the matching-forest construction the factor edges follow the unit factor circulation $`F`$, and the occupied matching edges have magnitude one. Among the $`k`$ factor edges crossing a cut exactly $`k/2`$ point each way, so positive risk requires $`k\le2\ell`$. On a union of full factor circuits all crossing edges are matching edges and the occupied ones have equal counts in both directions. Positive risk then requires $`z\ge d-2\ell>3d/5`$. With $`t`$ factor circuits there are at most $`t-1`$ zeros in the chosen quotient forest, so every failed bond has width less than $`5(t-1)`$.

## Consequences across all starting circulations

A smallest counterexample has a distribution of these partial four-flows with $`\Pr(e\in O)\le1/21`$ at each edge. For a fixed bond the probability of positive risk is at most $`d/[21(d-4\ell)]<5/21`$, by Markov's inequality on $`z`$. Given **any four prescribed bonds**, of any widths, one starting row therefore passes all four under every completion. More generally one can simultaneously protect prescribed edges and make prescribed bonds safe whenever the number of marked edges plus the sum of $`d/(d-4\ell)`$ over the marked bonds is less than twenty-one. [The distribution from the two matching polyhedra](DIRECTED-TURN-COVERAGE-AND-ODD-CUTS-OF-THE-FACTOR-CIRCUITS.md).

For a single family blocking every completion across all these rows, averaging the union bound gives

```math
       \sum_C \frac{d\,u_d}{21(d-4\ell)}\ge1.
```

If all bonds ever having positive risk have width at least $`g`$, their number exceeds $`21y^{g/5}/10`$. Terms for universally safe bonds can be omitted throughout.

For a common blocking family and any $`\eta>0`$, assign to each physical edge $`e`$ the upper load $`\sum_{C\ni e}u_d(1+\eta)^d`$, summing over bonds with positive risk for some starting row. At least **twenty-two distinct physical edges** must have upper load exceeding $`\eta`$. Otherwise the matching lattice gives a starting row keeping every edge of excessive load nonzero. Every zero of that row then satisfies the local lemma, contradicting blockage. Showing that all obstructing bonds can always be avoided together remains open. [The twenty-one-edge protection theorem](PROTECTING-TWENTY-ONE-EDGES-BY-THE-PERFECT-MATCHING-LATTICE.md).

The verifier compares the exact cut probabilities against positive integral circulation feasibility and checks the exponential estimate in rational arithmetic. [Exact cut and flow checks](verify_zero_orientation_bond_risks.py).
