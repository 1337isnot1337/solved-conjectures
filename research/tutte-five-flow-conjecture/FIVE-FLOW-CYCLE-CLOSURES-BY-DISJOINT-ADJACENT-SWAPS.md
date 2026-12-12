# Five-flow cycle closures by disjoint adjacent swaps

Let a physical graph fragment have $`g\ge3`$ labelled free ports and a nonzero count of nowhere-zero five-flows. Prescribe a cyclic order of its ports. Attach each to a different vertex of a new cubic cycle in that order.

**Some five-flow exists after at most $`\lfloor g/5\rfloor`$ pairwise disjoint adjacent transpositions of the prescribed order.** The exterior flow may change. If one first samples its entire flow uniformly and then keeps it fixed, with probability tending to one it admits a full closure with maximum port displacement $`O(\log g)`$. The logarithmic order for a typical fixed exterior flow is sharp even when the original exterior consists entirely of ordinary wires. Neither statement guarantees the originally prescribed cyclic closure.

## Expanding isolated zero edges

Fix any exterior row. All its outward spoke currents are nonzero and sum to zero in $`\mathbb F_5`$. Around the proposed rim the five conserving assignments are related by adding one constant to every rim current. Choose a translate with at most $`\lfloor g/5\rfloor`$ zero rim edges by averaging. These edges form a matching since each successive pair of rim currents differs by a nonzero spoke. Contract just those zero edges. This gives a genuine nowhere-zero five-flow on a graph with four-valent vertices at the contractions.

Open one four-valent vertex. Its two rim ends and two spokes are outward ports of the remaining graph. That graph's flow count on its conserved nonzero boundary equals the current count before opening. There are two cyclic resolutions, differing by whether the two spokes change places. A specified rim end must be paired with one of the two spokes, and the resulting pair sum must be nonzero. The opposite pair automatically has the opposite nonzero sum. The physical two-option merger bound shows that one choice retains at least $`3/8`$ of the realizations. Repeat with the other contracted vertices. Earlier resolutions remain in the actual exterior used at every step. Thus for $`r`$ contractions some graph in the cube of $`2^r`$ adjacent transpositions retains at least $`(3/8)^r`$ times the count on the contracted graph. [Two-option merger and its four-port count](CONDITIONAL-FIVE-FLOW-BOUNDS-AND-OPEN-PATH-EXTENSIONS.md#choosing-one-of-two-tripod-mergers).

The same proof works on arbitrarily many disjoint proposed rims when one joint nowhere-zero exterior row has total spoke current zero at each rim. One may choose its initial translates separately and then expand all four-valent vertices successively.

## Concentration on arbitrary sets of free ports

On any $`m`$ distinct marked free ports of any physical exterior, let $`N_a`$ count the outward currents equal to a particular $`a\in\mathbb F_5^\times`$ in a uniform nowhere-zero flow. For $`0\le u\le m`$ one has
```math
 \Pr\!\left(\max_{a\ne0}|N_a-m/4|>u\right)
 \le 6\exp\!\left(-\frac{2u^2}{45m}\right).
```
This conclusion allows arbitrary intervening graph connections. The other ports are freely summed. In particular it applies directly to overlapping or widely separated selections of exterior spokes.

Use the unitary Fourier transform between the five current and potential coordinates, restricting currents to the four nonzero frequencies. The corresponding potential vectors sum to zero. The nonnegative counting tensor $`F`$ is fixed by simultaneous permutation of potential colors: by inclusion-exclusion for internal nonzero edges, it is a linear combination of tensors requiring a zero current sum on each block of a partition of the ports. Each block comes from summing one common potential color. Permutations fixing potential color zero fix the all-ones current covector $`\mathbf{1}`$, since its full five-point Fourier transform is constant on the four nonzero potential coordinates. [Fourier representation of physical counts](DETERMINISTIC-FIVE-FLOW-INTERFACES-OF-EQUAL-ARITY-ARE-WIRES.md#the-transposition-and-the-output-gram-matrix).

Use three orthogonal real current vectors $`h_j`$. Their potential coefficients at zero vanish. In the coordinate order $`(1,-1,2,-2)`$ their four remaining coefficients are
```math
 (1,1,-1,-1),\qquad (i,-i,i,-i),\qquad(i,-i,-i,i).
```
Each coefficient list has sum zero, hence gives zero at current zero. Conjugate symmetry makes each $`h_j`$ real. Their squared norms equal four and they span the space orthogonal to the all-ones covector. For each $`j`$ a permutation $`U_j`$ fixing potential zero takes $`h_j`$ to a purely imaginary current vector. For the real coefficient list place opposite real numbers at opposite potential sites. For each imaginary list place equal imaginary numbers at opposite sites. After permutation the potential coefficients satisfy $`c(-b)=-\overline{c(b)}`$.

For $`|t|\le1/4`$, the entrywise exponential on four current coordinates obeys
```math
 e^{th_j}=\mathbf{1}+t h_j+R,\qquad
 \|R\|_2\le8t^2,\qquad
 \|U_j e^{th_j}\|_\infty\le \sqrt{1+4t^2}+8t^2\le e^{10t^2}.
```
Indeed $`|h_j(a)|\le2`$, Taylor's remainder on each entry is at most $`2e^{1/2}t^2`$, and $`U_j`$ preserves Euclidean norm. Insert $`e^{th_j}`$ at each marked port and ones at the others. Invariance permits this same permutation on all covectors in the Hermitian contraction. Positivity of the entries of $`F`$ bounds the normalized absolute contraction by $`e^{10mt^2}`$. Therefore
```math
 \Pr\!\left(\left|\sum_\ell h_j(x_\ell)\right|>v\right)
 \le 2e^{-v^2/(40m)}\qquad(0\le v\le5m),
```
using $`t=v/(20m)`$. The delta function of label $`a`$, minus $`1/4`$, is $`\sum_j h_j(a)h_j/4`$. The sum of the absolute coefficients is at most $`3/4`$ by Cauchy-Schwarz, since $`\sum_j h_j(a)^2=3`$. Taking $`v=4u/3`$ and the union over the three directions proves the bound.

## Keeping the exterior assignment

A balanced multiset of nonzero residues is a concatenation of minimal nonempty zero-sum multisets. Such a minimal multiset has length at most five: its successive partial sums before the last step are distinct in every order. If its length is five, those partial sums exhaust the field in every order. Swapping two adjacent entries changes just one partial sum and must keep the same five distinct states. The entries must be equal. Applying this at every adjacent pair shows that a length-five atom consists of five copies of one residue.

Suppose an interval of $`m`$ spokes has known nonzero starting and ending rim levels $`x,y`$, with its differences oriented from start to end. If $`x\ne y`$, set aside one step $`y-x`$ to take last. Assume its label occurs. The other steps have zero sum. Set aside all opposite pairs and split the remaining multiset into minimal zero-sum multisets. For each pure five copies of $`a`$, use one reserved pair $`2a,-2a`$. The resulting seven steps form two zero-sum atoms of sizes four and three,
```math
 (a,a,a,2a),\qquad (a,a,-2a).
```
After taking opposite pairs, at most one sign of each magnitude remains. Consequently for each of the two magnitudes there are at most $`\lfloor |n_a-n_{-a}|/5\rfloor`$ pure atoms requiring a pair of the other magnitude, where $`n_a`$ are the counts after the direct step was reserved. When both reserves suffice this leaves only zero-sum walks of length at most four.

For each short walk choose a rotation of its steps and an additive translate of its levels so that the walk starts at $`x`$ and never visits zero. Indeed the visited levels form a nonempty proper subset $`B`$ of the field. There exists $`b\in B`$ with $`b-x\notin B`$, since a nonempty proper set is not invariant under translation by $`x\ne0`$. Start at the occurrence of $`b`$ and add $`x-b`$ to all levels. Concatenate the resulting walks and then the reserved direct step if needed. This keeps the two prescribed end levels and all spokes on the same interval.

For a quantitative consequence take $`m_0=\lceil6480\log(6g+2)\rceil`$. For all sufficiently large $`g`$ partition the prescribed cyclic order into intervals of lengths $`m_0`$ through $`2m_0-1`$. The concentration result with $`u=m/12`$ shows with probability at least $`1-6g e^{-m_0/3240}`$ that every label occurs between $`m/6`$ and $`m/3`$ on every such interval. Fix any exterior row satisfying these inequalities. Choose a conserving rim assignment allowing zeros. Move every zero-valued interval boundary forward by one position. Boundaries stay distinct and now all have nonzero levels. At either end of an interval at most one step changes, so each count changes by at most two. After reserving the possible direct step, every $`n_a`$ lies between $`m/6-3`$ and $`m/3+2`$. The smaller bound exceeds one fifth of their largest possible difference for $`m\ge36`$. Thus each needed opposite pair is available. The constructions inside the adjusted intervals give a complete flow on the same exterior row with displacement at most $`2m_0+1`$.

The verifier checks the three Fourier contrasts, the rotation argument for all 128 choices of a short ordered atom and a nonzero starting level, and 10,980 combinations of counts and endpoint levels against independent path search. [Exact verifier](verify_free_spoke_concentration.py).

## A physical lower bound for fixed rows

Take $`g=2m`$ and an exterior of $`m`$ independent wires. Around the rim list one port of every wire first and their other ports second. In a uniform exterior row the first half consists of independent uniform nonzero steps. Let $`r=\lfloor(\log_4 m)/2\rfloor`$. In the disjoint length-$`r`$ blocks of the first half the events that all steps equal one are independent, each of probability $`4^{-r}`$. The probability none occurs is at most $`\exp(-\lfloor m/r\rfloor4^{-r})`$, which tends to zero. A permutation of cyclic displacement at most $`d`$ leaves at least $`r-2d`$ consecutive steps equal to one in the middle of such a run. Four consecutive unit steps visit all five levels, precluding a nonzero rim. Consequently a typical fixed exterior row in this actual wire ensemble needs displacement $`\Omega(\log g)`$, even though a suitably chosen exterior row always suffices with displacement one.
