# Opposite-pair requirements on an eleven-port shore

Take either shore of a cyclic eleven-edge cut in a minimum cubic five-flow counterexample having no cyclic cut of size at most nine. The one-vertex closures of the shore force at least **78 projective boundary types if the shore is leafless**, and at least **71 if it has a leaf**. The lower bound holds on each shore separately. The two supports are disjoint on the same eleven port labels. [Bond, leaf classification, minimality and cap construction](UNCROSSING-THE-TWELVE-EDGE-HALL-CUTS.md#closing-both-shores-gives-incompatible-supports-of-at-least-45-types-each).

A closure joins three ports to a new trivalent vertex and matches the other eight in four pairs. If the shore has a leaf owning two ports, exclude the closures pairing those two directly. Each allowed closure is smaller and bridgeless. Its five-flow thus gives a realizable trace, up to common nonzero scaling in $`\mathbb F_5`$, that is opposite on every pair and sums to zero on the triple.

## Keeping one of the four pairs fixed

Choose the triple $`T`$ and a disjoint pair $`p`$ that is allowed in a closure. Among the remaining six ports, require a family of traces to cover every allowed perfect matching. For a fixed trace accepting $`T,p`$ and at least one such matching, the remaining three opposite pairs determine equal counts of each nonzero residue and its negative. Put one residue from each of the two opposite-value classes on the positive side, with their negatives on the other. This is a balanced bisection of the six ports. Every matching that this trace accepts goes across that bisection.

Covering all fifteen perfect matchings of six labeled points requires at least **four** balanced bisections. Each of the fifteen pairs must be crossed by at least two bisections. Indeed, after fixing that pair, a crossing bisection on the remaining four points accepts only two of their three matchings. One bisection crosses nine pairs in total, hence three bisections supply only twenty-seven of the required thirty incidences.

If both ports of a leaf remain among the six, twelve perfect matchings are allowed. At least **three** bisections are needed. Each bisection accepts six matchings. Two bisections always have at least two matchings in common, since if their positive triples meet in $`j`$ points, they have $`j!(3-j)!`$ common matchings. Thus two bisections cover at most ten. These arguments bound the number of distinct projective traces required for each fixed $`T,p`$.

## Counting demands on the same physical ports

Any trace accepted by some closure has a unique repeated value $`a`$ in its unpaired triple $`(a,a,-2a)`$, across all closures accepting the trace. Indeed the paired entries contribute no imbalance. In the triple the count of $`a`$ exceeds the count of $`-a`$ by two, uniquely specifying $`a`$ for a chosen representative. If there are $`k`$ pairs in the magnitude $`\{a,-a\}`$, the multiplicities of $`(a,-a,-2a,2a)`$ in the full trace are $`(k+2,k,5-k,4-k)`$. There are $`\binom{k+2}{2}(5-k)`$ choices of $`T`$. Once $`T`$ is chosen there are $`k^2+(4-k)^2`$ distinct choices for the fixed opposite pair $`p`$. The products, for $`k=0,1,2,3,4`$, are respectively
```math
                    80,\quad 120,\quad144,\quad200,\quad240 .
```
All these counts survive projective scaling. Restrictions from a leaf can only lower a trace's contribution.

For a leafless shore the total number of required incidences of traces with choices $`(T,p)`$ is at least
```math
       \binom{11}{3}\binom{8}{2}\cdot4=18{,}480=77\cdot240 .
```
If there were just 77 traces they would all have $`k=4`$ and every $`(T,p)`$ would be covered exactly four times. Now fix one physical pair $`p`$ before choosing $`T`$. Its required incidence count would be $`4\binom93=336`$. A trace of type $`k=4`$ accepting this pair contributes exactly ten such incidences: the unique port with value $`-2a`$ must lie in $`T`$, and two of the five remaining $`a`$ ports accompany it. A trace gives zero incidences if the pair is incompatible. The number 336 is not divisible by ten. This proves the bound of 78.

With a leaf, there are 81 triples containing at least one leaf port and 84 containing neither. For each of the former triples there are 28 choices of $`p`$ and all matchings on the remaining six ports are allowed. For each of the latter triples there are twelve pairs touching one leaf port and fifteen using neither. The direct leaf pair is excluded. The twelve pairs require four traces each, the fifteen require three. The total demand is at least
```math
       81\cdot28\cdot4+84(12\cdot4+15\cdot3)=16{,}884 .
```
Since a trace contributes at most 240, there are at least $`\lceil16{,}884/240\rceil=71`$ projective types. The bounds constrain the two disjoint physical supports of a hypothetical counterexample. A proof that they intersect requires another property of these supports.
