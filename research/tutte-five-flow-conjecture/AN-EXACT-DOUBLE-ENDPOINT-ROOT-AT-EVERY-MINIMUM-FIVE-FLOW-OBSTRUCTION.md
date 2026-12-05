# An exact double endpoint root at every minimum five-flow obstruction

In a smallest counterexample to Tutte's five-flow conjecture, the Klein branching polynomial $`P_G`$ has a zero of **multiplicity exactly two** at five. Every prescribed three-edge path $`s,u,v,t`$ supports a nowhere-zero current assignment whose only failures of ordinary conservation are at its two named ends. Each end has an outward triple $`(a,a,2a)`$ up to scaling and permutation. Writing $`H_e`$ for the suppression after deleting the middle edge $`e=uv`$, exactly $`F_{H_e}(5)/4`$ distinct assignments have this property on the specified path. Here $`F_{H_e}(5)`$ is the ordinary nowhere-zero five-flow count.

A smallest counterexample is simple, cubic, cyclically six-edge-connected and has girth at least twelve. Deleting any edge leaves a connected bridgeless graph. Suppressing its two degree-two vertices gives a smaller bridgeless cubic multigraph, so there is a modular five-flow whose only zero in the original graph is that specified edge. Call this a private row. Ordinary outward triples are the permutations of $`(a,a,-2a)`$. Allow also the reciprocal triples $`(a,a,2a)`$, with every current nonzero. The smallest attainable number of reciprocal sites among these hybrid rows equals the endpoint multiplicity. [Minimum and girth hypotheses](EVERY-MINIMUM-HAS-A-PUNCTURED-SPACE-OF-MATCHING-DIVERGENCES.md). [Hybrid polynomial and multiplicity identity](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md).

## Prescribing the two reciprocal sites

For the single-path assertion it suffices that $`G`$ be simple and cubic, the four path vertices induce the path, $`F_G(5)=0`$, and the middle edge $`e`$ have a private row. Delete $`u,v`$ and distinguish the two old arms of each root. Measure all four boundary values outward from the remaining graph. The number of extensions of any nonzero conserved boundary word is a real linear combination of indicators for zero sums on the blocks of partitions of the terminals. This follows by inclusion–exclusion on zero internal edges. An unrestricted edge set admits the word exactly when each component's terminal sum is zero, and the size of its circulation space gives the count in that event. Singletons in a partition contribute zero. Thus at four ports the functions are the constant and the three opposite-pair matchings. [Physical boundary expansion](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#restoring-a-whole-reciprocal-bank-across-a-cut).

The four-port count vanishes unless the two original arms of each root are opposite. Otherwise both arm sums are nonzero and reconnecting the original $`u,v,e`$ gives a five-flow. On $`(a,a,a,2a)`$ no pair is opposite, so the constant coefficient vanishes. For either of the other matchings, choose opposite pairs of distinct magnitudes to see that its coefficient vanishes as well. We are left with a positive constant times the original matching indicator, by existence of a private row. Consequently its two old arm values $`x,y`$, one specified at each end of $`e`$, are uniform and independent over the four nonzero residues in a uniformly chosen private row.

Now remove the specified neighbor $`s`$ as well. Label its new ports $`1,2`$, the other arm of $`u`$ by $`3`$, and the two arms of $`v`$ by $`4,5`$. The five-port count has the form $`A+\sum_{i<j}b_{ij}I_{ij}`$, where $`I_{ij}`$ says the two labels are opposite. Indeed the nonsingleton partitions have sizes five or three and two. If both old pair sums $`z_1+z_2`$ and $`z_4+z_5`$ are nonzero, the ordinary fill on the three-site path $`s,u,v`$ is nowhere zero, which is excluded. The all-equal word forces $`A=0`$. Fix a label $`i`$ and any two distinct other labels $`j,k`$, neither the special mate of $`i`$ in $`12`$ or $`45`$. Give $`i`$ value $`2a`$, give $`j,k`$ value $`-2a`$, and assign $`a`$ at the two remaining labels. This conserved word has exactly the two opposite pairs $`ij,ik`$. Thus $`b_{ij}+b_{ik}=0`$. There are at least three available neighbors of every label. Their pair equations over the reals force every nonspecial coefficient to vanish.

On the private rows we have $`I_{45}=1`$ and $`I_{12}=0`$, since the missing arm at $`s`$ is live. The five-port count is therefore the same positive constant on every such word. Conditional on both $`x,y`$, the split into the two children at $`s`$ is uniform among the three ordered pairs with its fixed nonzero sum. These correspond to the three possible locations of the exceptional incidence at $`s`$. In particular its arm towards $`u`$ is repeated with conditional probability $`2/3`$. Removing $`t`$ instead gives the same marginal for its arm toward $`v`$ in the very same distribution. The two marginal statements need no independence assumption.

Read $`x`$ out of $`u`$ toward $`s`$ and $`y`$ out of $`v`$ toward $`t`$. With probability $`1/4`$ we have $`y=-x`$. Conditional on those oriented values, both named arms are repeated at $`s,t`$ with probability at least $`1/3`$, by the union bound. Change only three edges. Put $`-2x`$ on $`u\to s`$ and $`u\to v`$, and $`2x`$ on $`v\to t`$. At $`u`$ the triple becomes $`(-2x,-2x,-x)`$, which is ordinary, and at $`v`$ it is its negative. The triple at $`s`$ is now $`(2x,2x,-x)`$, which is reciprocal, and the triple at $`t`$ is its negative. For this fixed path the new middle current determines $`x`$, hence the construction recovers its private input uniquely. This proves the lower bound for the prescribed path. It also shows that every physical edge belongs to a [bond of width one modulo five](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#moving-nearby-defects-back-to-ordinary-vertices) for such a two-defect row. The accessible bank contains $`s,u`$, while $`v,t`$ are on the other bank. On the three-edge path itself the current $`-2x`$ on its middle edge prevents routing the repair by that path.

The [six-port path-face lemma](GRAPHIC-PATH-FACE.md#the-six-port-face) gives the exact count. Expose six ports on $`s,u,v,t`$, two at each end and one at each interior vertex. The exterior vanishes wherever the ordinary path fills. The cited lemma expresses its tensor as a sum of eight partition columns. In the central-private sector, the first three ports sum to zero and the last three sum to zero. Neither outer pair is opposite, so only the column for this very split survives. Thus all $`12^2`$ ordered pairs of ordinary endpoint triples have the same extension count in private rows. The triples at $`s,t`$ are uniform and independent.

For each private triple at $`s`$ there is exactly one switch to reciprocal keeping the two off-path currents fixed. If both are equal, reverse the exceptional arm. Otherwise the old arm repeats one of the two currents and its new value must repeat the other. The ordinary condition at $`u`$ now forces a nonzero current on $`u\to v`$. If $`f`$ was the arm value outward from $`u`$, the requested value is $`2f`$ for an arm exceptional at $`s`$, or $`-2f`$ for an arm repeated there. It is uniform on all four units by scalar multiplication. The analogous request at $`t`$ is independently uniform. The two agree in physical orientation with probability $`1/4`$.

Conversely, on a row whose only reciprocal sites are $`s,t`$, summing divergences makes their repeated values $`a,-a`$. Add $`a`$ along $`s,u,v,t`$. This makes both ends ordinary. The first and last edges stay nonzero since each has old path value $`a`$ or $`2a`$. The middle edge must now be zero since otherwise the graph has an ordinary five-flow. This recovers a private row and inverts the unique local switches. Consequently $`4N_{\{s,t\}}=F_{H_e}(5)`$ under failure, including when the latter count is zero. Requiring both arms to have been repeated in the private row gives exactly one ninth of all private rows, since the old values must be opposite and the two repeated-role events are independent with probability two thirds each.

Let $`N_2`$ count all two-reciprocal rows and let $`n=|V(G)|`$. A graph of girth at least seven has at most one length-three path between any two specified sites. Thus the four choices of outer arms per edge and the different middle edges count disjoint sets of rows. At a minimum, the hybrid interpolation differentiated twice gives

```math
 128P_G''(5)=2^n N_2
       \ \ge\ 2^n\sum_{e\in E(G)} F_{H_e}(5)>0.
```

Indeed the weight of a reciprocal site is $`(2-\sqrt{t-1})/4`$, whose derivative at five is $`-1/16`$. With $`N_0=N_1=0`$ only terms with exactly two reciprocal sites survive the second derivative. This excludes every higher-order endpoint zero at a minimum. More generally, on any simple cubic graph of girth at least seven, a discrepancy $`4N_{\{s,t\}}\ne F_{H_e}(5)`$ on even one three-edge path proves an ordinary five-flow on the original graph. A strict inequality $`128P_G''(5)<2^n\sum_e F_{H_e}(5)`$ gives another sufficient test, since middle edges lacking a private row contribute zero to the sum. Excluding the double zero itself in general still requires further control of these two-site counts.

## Opening an exceptional branch in a private row

Fix a private zero $`e=uv`$. At $`u`$ the other outward currents are $`x,-x`$, and at $`v`$ they are $`y,-y`$. At each ordinary site mark its unique exceptional edge. All arithmetic on currents is modulo five, and a magnitude is a pair $`\{a,-a\}`$. The arguments below apply to any such private row in a simple cubic graph of girth at least seven, whether or not a smaller counterexample is being considered.

At a neighbor of $`u`$, fix its other two incidences. If the old root-edge value measured at $`u`$ is $`f`$, switching the neighbor from ordinary to reciprocal sends $`f`$ to $`-f`$ when that edge is marked there. It sends $`f`$ to $`-2f`$ when it is unmarked. The two neighbors can be switched independently. Write $`E`$ for a marked root edge and $`R`$ for an unmarked one. The little root calculation uses the following facts.

* Either sign of the magnitude of $`2x`$ can be put on the missing edge at a cost of at most two reciprocal sites. At least one sign costs only one. If an arm $`f`$ is marked, switch it to $`-f`$, giving two equal remaining currents and allowing either singleton sign. If both arms are unmarked, changing $`f`$ to $`-2f`$ permits $`-2f`$ on the missing edge with $`u`$ ordinary, for either choice of arm.
* With any unmarked arm, both signs of the magnitude of $`x`$ can also be put on the missing edge at a cost of at most two reciprocal sites. Switch an unmarked $`f`$ to $`-2f`$, leave the other as $`-f`$, and repeat $`-f`$ on the missing edge. For the other sign, use the other arm instead if unmarked. If marked, switch it from $`-f`$ to $`f`$ as well, and put $`f`$ on the missing edge with $`u`$ ordinary.
* When both arms are marked, these two immediate switches can supply only the magnitude of $`2x`$. The two resulting old arms must be equal to complete a hybrid triple.

Apply the same calculation at $`v`$, reading the missing edge in the opposite direction. For equal old magnitudes choose a sign costing one at one end and at most two at the other. For unequal old magnitudes and an unmarked arm at one end, that end can meet either sign of the cheap magnitude at the other. Thus at most three reciprocal sites suffice unless **all four arms are marked at their neighbors and the two old magnitudes differ**.

In that configuration grow two binary trees from $`u,v`$, using the two nonprivate edges at a root and the two nonparent edges at later sites. Continue down an edge if it is the unique mark at its child. The resulting trees are disjoint. Every continuing vertex points to its unique predecessor and iteration ends at its assigned root. Thus two distinct root paths cannot arrive at the same continuing vertex. The roots have just the two tree neighbors besides $`e`$.

Stop at the smallest distance $`d`$ at which a child does not mark the edge back to its parent, considering both trees. Such an edge exists by finiteness. The two full trees through depth $`d-1`$ require $`2(2^d-1)\le n`$. If $`e`$ lies on a circuit of length $`m`$, then $`d\le\lfloor m/2\rfloor`$. Following the other arc from both ends would otherwise assign the middle vertex to both trees at odd $`m`$, or make the middle edge a continuation into a vertex already assigned its other predecessor at even $`m`$.

Suppose the first escape is on the $`u`$ side, where $`d\ge2`$. Its last vertex is distinct from its own proper ancestors. At levels through $`d-2`$ all three physical edges already belong to the tree or are the private edge. The off-path siblings used below belong to the full trees and are distinct. At the escape, change the unmarked parent current by the multiplier $`-2`$. This makes the escape site reciprocal. Work back up the path. At a site with old child currents $`k,k`$ and parent current $`-2k`$, a changed child $`-2k`$ allows the parent to become $`k`$ with an ordinary site. The parent-edge multiplier leaving this operation is $`2`$. Use this operation at the first ancestor.

For each successive pair of ancestors, start with a changed child $`2k`$. At the first ancestor switch its other child from $`k`$ to $`-k`$ by flipping the marked edge at the off-path sibling. Set the parent to $`-k`$. This ancestor stays ordinary, the sibling costs one reciprocal site, and the parent multiplier is $`-2`$. At the next ancestor use the preceding ordinary operation to restore multiplier $`2`$. If one ancestor is left over, with child $`2k`$, leave its sibling at $`k`$ and assign $`k`$ to the parent. This one site is reciprocal and the multiplier remains $`2`$. Every changed off-path sibling has depth at most $`d-1`$. Only the sibling of the escape site's own parent could have depth $`d-1`$, and identifying it with the escape would give a triangle. All shallower siblings already have their three incidences exhausted in the tree.

At $`u`$ the old arm $`f`$ is now $`2f`$. Put $`-f`$ on $`e`$, giving the ordinary triple $`(2f,-f,-f)`$. The $`u`$ side has used at most $`1+\lceil(d-2)/2\rceil=\lceil d/2\rceil`$ reciprocal sites. At $`v`$ the required magnitude is that of $`2y`$. Flip the one marked neighbor which makes the two arms equal with $`v`$ ordinary. There is no interference with the modified sites on the other side. At $`d\ge3`$ both neighbors of $`v`$ have their three incidences exhausted in its full tree. At $`d=2`$ any such contact would give a four-cycle through $`e`$. This gives at most $`1+\lceil d/2\rceil`$ reciprocal sites.

This version starts with any supplied private row and preserves every current outside the changed path, its selected siblings and the opposite neighboring star. If $`e`$ lies on a circuit of length $`m`$, it uses at most the larger of three and $`1+\lfloor(m+2)/4\rfloor`$ reciprocal sites. The preceding two-site theorem instead selects the private input while prescribing both outer arms in advance.

## Keeping all defects on a prescribed circuit

Now let $`C`$ be **any** simple circuit of length $`m\ge6`$ through the private zero. Fix every current off $`C`$, including chords. Write $`a_i`$ for the nonzero outward current at site $`i`$ on its third incidence. Let $`b,c`$ denote the incoming and outgoing rim currents, respectively, in a cyclic order. The local hybrid condition on $`(a_i,-b,c)`$ is exactly

```math
 b\ne a_i,\qquad c\ne-a_i,\qquad c\ne\phi_i(b),\qquad
 \phi_i(-a_i)=a_i,\quad \phi_i(\pm2a_i)=\pm2a_i .
```

Indeed for each of the three permitted incoming values exactly two outgoing values form an ordinary or reciprocal triple. The forbidden correspondence $`\phi_i`$ is a bijection from the three incoming states to the three outgoing states. The edge after site $`i`$ has list $`S_i=\mathbb F_5^\times\setminus\{-a_i,a_{i+1}\}`$ of size at least two.

Such cyclic constraints have a solution if any list has at least three values. Start just after that list, greedily assigning in cyclic order, and leave the large list for last, where at most two values are forbidden. If all lists have size two and any correspondence fails to match them perfectly, choose a value on its input list whose forbidden partner is absent from the output list. Assign backward around the remaining path. At the last unassigned list at most one choice is excluded, since the distinguished correspondence imposes no restriction there.

It remains to exclude the case of lists of size two matched perfectly at every site. Consecutive spokes then cannot be opposite. Perfect matching of the two lists also forces $`a_{i+1}=\phi_i(-a_{i-1})`$ by comparing the deleted third symbols. A pair of equal consecutive spokes propagates to the entire circuit. If no consecutive spokes are equal, their magnitudes alternate and $`a_{i+1}=-a_{i-1}`$. The spoke word is thus constant or repeats $`(a,b,-a,-b)`$. In the private ordinary row the rim state changes by $`-a_i`$ at each site. Starting at zero, a constant word brings it back to zero after five edges and the other pattern after four. Both contradict uniqueness of the zero for $`m\ge6`$.

This gives an actual nowhere-zero assignment on the original graph with every reciprocal site on $`C`$ and every off-circuit edge unchanged. In a smallest counterexample it must use at least two reciprocal sites. The argument applies separately on every prescribed circuit and every private row through its chosen edge. The number of reciprocal sites for this fixed-rim construction need not satisfy the smaller tree bound above.

## A cut-width test for an individual reciprocal set

For a prescribed set $`U`$ of vertices, let $`N_U`$ count the rows whose reciprocal set is exactly $`U`$. There is a polynomial $`P_U`$ with integer coefficients and $`P_U(5)=2^nN_U`$. To recover this value modulo $`5^k`$, only supports having at most

```math
                         |\delta(U)|+2(k-1)
```

trivalent vertices are needed. At precision five the intervening odd-index circuits must alternate sides at their successive trivalent sites. This places the branching geographically as well as bounding its total number. In particular, choose any $`U`$ contained in a closed vertex neighborhood, or any $`U`$ of cut width at most five. A nonzero residue in this test proves a five-flow on the original graph, by the [physical restorations](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#moving-nearby-defects-back-to-ordinary-vertices).

In the [local character expansion](COUNTING-FIVE-FLOWS-FROM-THE-ZERO-STARS-OF-KLEIN-FLOWS.md#the-local-fourier-calculation), let $`t=1+s^2`$ and multiply the local parameter $`s`$ by $`-1`$ on $`U`$. Use the original $`2^n`$ normalization. At $`s=2`$ the ordinary and reciprocal gates exchange on exactly $`U`$, giving the claimed value. The rest of the argument gives a direct integral polynomial in $`t`$.

Choose the odd-index edges and index-two edges as in that expansion. The former form disjoint circuits, each with an even number $`m`$ of marks where an index-two edge meets it. Give the successive marks signs $`\epsilon_j=1`$ outside $`U`$ and $`\epsilon_j=-1`$ inside. For either starting phase the local numerators are $`-1+is(-1)^j\epsilon_j`$. Writing $`r`$ for the number with positive coefficient of $`is`$, the sum of both starting phases is

```math
 t^{\min(r,m-r)}
 \left((-1+is)^{|2r-m|}+(-1-is)^{|2r-m|}\right).
```

This belongs to $`\mathbb Z[t]`$ by binomial expansion in $`s^2=t-1`$. For $`m=0`$ the circuit contributes two. Multiply these expressions over the odd-index circuits and multiply by $`(-3)^{z}`$, where $`z`$ counts the zero sites. The sum over the index supports gives $`P_U(t)`$.

For $`m>0`$, cyclically indexing the marks gives

```math
 |2r-m|=\left|\sum_j(-1)^j\epsilon_j\right|
 \le \frac12\sum_j|\epsilon_j-\epsilon_{j-1}|.
```

Each change of side uses a different cut edge on the circuit. With $`h`$ trivalent sites overall, the term is therefore divisible by at least $`t^{\max(0,\lceil(h-|\delta(U)|)/2\rceil)}`$. At $`t=5`$ this proves the cutoff. A nonzero term at $`t=0`$ needs $`r=0`$ or $`r=m`$ on each marked circuit, exactly the stated alternation. Its value there is $`2^m`$ for a marked circuit and two for an unmarked one. Thus the first digit for any $`U`$ can be read directly from these surviving supports. With $`U=\varnothing`$ only disjoint circuits survive, recovering the initial scalar test.

There is a sharper cutoff when $`U=\{s,t\}`$ consists of the two outer sites of the chosen three-edge path. In the alternating sign sum on each marked circuit, starting with all $`\epsilon_j=1`$ gives zero. Reversing one marked sign changes the sum by two in absolute value. Hence the sum of $`|2r-m|`$ over the circuits is at most four. Only $`h\le 2k+2`$ is needed on the original graph at precision $`5^k`$. Under five-flow failure the path count proves the exact equality

```math
                  P_{\{s,t\}}(5)=P_{H_e}(5).
```

Indeed $`H_e`$ has $`n-2`$ sites and $`4N_{\{s,t\}}=F_{H_e}(5)`$. Consequently a disagreement between $`P_{\{s,t\}}(0)`$ and the disjoint-circuit sum $`P_{H_e}(0)`$ modulo five certifies a five-flow using at most four trivalent sites. A disagreement modulo five between any two such path tests at the same middle edge suffices as well. At a smallest counterexample $`H_e`$ has no four-flow because [a single allowed four-flow zero can be restored](AN-EDGE-PARITY-TEST-FOR-FIVE-FLOW-WITH-CRAPOS-BETA-INVARIANT.md#passing-from-flow-counts-to-the-polynomial-at-one). Its disjoint-circuit sum is then [zero modulo five](A-POSITIVE-INTERVAL-UP-TO-THE-FIVE-FLOW-ENDPOINT.md#what-endpoint-cancellation-requires). Thus the polarized first digit must vanish at every pair at distance three, although each of the corresponding integer counts is positive.

On the Petersen graph, four consecutive vertices of an outer pentagon induce a three-edge path. Its two-end count is 32 and the smaller suppression has 144 five-flows. Thus $`4\cdot32\not\equiv144`$ modulo five. This path test certifies an ordinary five-flow at the first digit even though the scalar five-flow count, 240, is divisible by five.

The [exact checks](verify_private_zero_hybrid_trees.py) verify the four- and five-port implication by rational rank, replay the prescribed-path, tree and cyclic repairs, and compare the cut-width arithmetic with direct hybrid counts. The [branching-polynomial verifier](verify_klein_zero_star_transform.py) checks the Petersen path and the second derivative against independent counts on six graphs.
