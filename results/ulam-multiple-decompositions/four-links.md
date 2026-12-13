# The exceptional three-input configuration

We finish the proof for [three 4-graphs](four.md). In its notation A has a position of singleton weight eight and all pairs in B have weight three. Put $`\epsilon=10^{-5}`$ for the tolerance in (1) there. By (2) of that proof the pairs in A containing the fixed position have weight eight, and all pairs in C have weight zero. All triples in B have weight six, by adjoining a position to a pair and then another to the triple, gaining at least three at each step. All triples in C weigh at most eight, and at most one weighs more than $`9/2`$ since distinct ones intersect in a pair of weight zero.

## Choosing centres

Use as centres the indicated position in A and an arbitrary fixed position in each of B and C. The selected tuples in A have $`O(n^\epsilon)`$ different centres by their lower degree bounds in the partite input. Ordering centres by decreasing selected degree, for some integer $`1\le J\le n^{2\epsilon}`$ the first J centres each carry at least $`c m/J^2`$ selected tuples. This follows by summing the convergent series of inverse squares and choosing c sufficiently small.

Process these J centres in order, stopping if we obtain h common edges. We seek disjoint pieces in the inputs, each piece through its own centre. Excluding $`O(h)`$ vertices used earlier costs at most
$`O(h m n^{-1+\epsilon})=o(m/J^2)`$
tuples at each A centre, by the pair bound. Centres and noncentres are in separate classes. In B and C, excluding $`O(h)`$ vertices costs $`o(m)`$ selected tuples in total by the singleton bounds. Thus at each step we may choose a fresh centre in each of these two inputs carrying $`\gg m/n`$ remaining selected tuples.

Remove the centres temporarily. We have three triple systems on the remaining classes. Write Q for the B link and use P and R for the A and C links. Trim to sizes of orders $`m/n=t^3`$ in Q and R and $`m/J^2`$ in P respectively. Write $`E_i`$ for the size in a link i. If $`\Delta_i(S)`$ is the maximum degree on a subtuple in specified positions S in that link then
```math
 \Delta_i(S)/E_i\le n^{-|S|+d_i(S)/8+6\epsilon}
 \tag{1}
```
for large n. Here the following values are upper bounds, still in units of one eighth.

| Link | Singleton | Pair | Triple |
| --- | --- | --- | --- |
| Q | 3 | 6 | 9 |
| P | 0 | 1 | 1 |
| R | 0 | 8 | 9 |

For Q and R these follow from the corresponding weights on the union with the centre. For P subtract the singleton weight eight, then allow a factor $`O(J^2 n^\epsilon)`$ for the tolerance and the choice of centre. In R choose a row position so that both pairs containing the row have bound $`9/2`$ instead of eight. This is possible by the unique large triple observation about C. Choose any row in P.

## Size required from the links

Write $`W_J=W+2\log J`$. It suffices to obtain $`\gg tL/W_J`$ common edges per step in the links. Restoring the centres lifts a link piece to corresponding 4-graphs, and disjoint pieces from different steps combine into **one** common piece. Either we reach h or we have a constant times $`JtL/W_J\gg tL/W`$ edges. Pieces can be trimmed to $`\lceil h\rceil`$ at any step.

First suppose a positive proportion, say half, of Q's edges have an endpoint of degree at most $`E_Q/h`$. Choose as row in Q one position for which a positive proportion qualify, retaining just those edges. Apply the [matching count](matching.md) with two columns and three inputs. For completeness, when a pair of witnesses agrees on b columns and on the row in input i, the exponent of saving in the normalized second moment, in eighths before tolerance errors, is at least
```math
 8(b+1)-d_i(S\cup\{\text{row}\})-\sum_{\ell\ne i} d_\ell(S).
 \tag{2}
```
Here S is the set of agreeing columns. At b one, the lower bounds in the order Q,P,R are $`10,12,17/2`$. At b two they are $`6,9,8`$. They all exceed five even after allowing the errors in (1) and constant-factor trimming. At b zero the actual row degree ratios are $`O(1/h)`$. Thus (4) of the matching argument holds for these links, giving $`\gg h`$ common edges.

Otherwise a positive proportion of Q lies on $`O(h)`$ points. We give the changes in the [simultaneous switching proof](switches.md) to make the estimates uniform in J.

## Switches in the links

Retain $`\gg t^3`$ edges of Q on this small support with row degrees u between $`c' t^2/L`$ and $`C' t^2`$. As in the switching proof, choose an endpoint of degree at most $`C't^2`$ on most edges, keep one choice of row position occurring often, and discard low rows. The support alone bounds the degrees on b positions by $`O(h^{3-b})`$. In P and R delete rows of degree less than $`c'' E_i/n`$ for a sufficiently small fixed $`c''`$.

Choose independent images for the column vertices of Q in both targets as in the switching argument. For a fixed row of Q and fixed tuple of two target rows, the hit count has mean
```math
 \mu\gg u E_P E_R/n^6
 \gg u m^2/(J^2 n^7)=u t^6/(J^2 n^5).
```
Use $`s=\lceil\eta u L/(t^2 W_J)\rceil`$. For $`s\ge2`$ this gives $`s/\mu\ll J^2 n^5 L/t^8=\exp(W_J-1)`$. Thus the same count of switches, with $`O(sh)=o(u)`$ excluded source edges, proves
$`\mathbb E(H-s+1)_+\ge \mu n^{-\xi}`$
for $`\xi=1/1000`$ and a sufficiently small fixed $`\eta>0`$.

Write M for the sum of the means over all target row tuples. The variance calculation for the sum of positive parts uses the following savings for hit pairs agreeing on b columns, in units of one eighth:
```math
 8b-3b-d_P(S)-d_R(S) \ge
 \begin{cases}
 5 & b=1,
 \\ 1 & b=2.
 \end{cases}
```
Indeed the source factor is $`O(h^{2-b}/u)=n^{-5b/8+o(1)}`$ and the target factors are as in (1). Hence the variance is at most $`M^2 n^{-1/8+12\epsilon+o(1)}`$. When a target row must also agree, use (2) for i equal to P or R. The saving is at least eight in the same units, also at b zero by the singleton bounds. The expected sum of squared target row counts is therefore at most $`M^2 n^{-1+12\epsilon+o(1)}`$.

These bounds give all the slack needed for the final selection. Repeated column images cost $`O(Mh/n)`$ in expectation. With probability tending to one for the fixed source row, the surviving sum of positive parts is at least $`M n^{-\xi}/2`$, and the sum of squared target row counts is at most $`M^2 n^{-5/8-6\xi}`$. Averaging over the map retains source rows of total degree $`\gg t^3`$ with these properties. The contribution of any $`O(h)`$ used target rows is $`o(M n^{-\xi})`$ by Cauchy–Schwarz. Take s hits with a fresh row tuple per retained source row until h hits are reached or the rows run out. The resulting bound $`\gg tL/W_J`$ finishes the proof.
