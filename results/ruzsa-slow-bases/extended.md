# Completing the improved range

Use the mask data of [the construction with large auxiliary powers](guards.md) and require the [short interval estimates](sparse.md). We prove that the same graph method works for $`0\lt\alpha\lt1`$ with the smaller choice $`h=z d^{4\eta}`$.

## 1. Nearby sums after cyclic subtraction

Take $`0\le t=j-k\le T`$. Use the order $`W_i,Q,G`$ of [the construction](guards.md), with $`Q`$ absent if trivial. Work on the common digit positions during a modulus change. Any extra digit pair is an isolated marked plane on the longer side. In particular that last pair does not affect any shift index. The row itself is never used in such an index.

Prescribe the integer row sum and the row classes modulo each period $`J_p`$. First solve the ordinary equations on $`W_i`$ for each choice of carries as in [the field estimates](fields.md). The translated-back points are fixed for each solution, so we know the shifts to use at $`Q`$. Subtract their sum cyclically from its target before applying the digit argument, with its own carries. Do the same next at $`G`$. At each step carry boxes concern the digits **after cyclic subtraction**. For fixed solutions and phase classes, every such digit is a constant plus the appropriate rotation in the row variable. In particular we can apply the same simultaneous box estimate to the combined list of digits. There are only boundedly many primes and $`O_\alpha(d)`$ digits. The proof of [Part 4 of the field estimates](fields.md) applies with the new $`T`$, since $`\log T/(d\log d)\to\infty`$, $`\log\log T=O_\alpha(\log d)`$ and all products of periods are polynomial in $`d`$. In the enumeration within any epoch, even the choices of exponent tuples are polynomial in $`d`$.

Here is how to sum the main terms in that estimate when the target of a later prime depends on earlier solutions. For each fixed earlier solution the fractions of the carry boxes at the next prime still sum to one over its possible carries. The group counts of [Part 3 of the field estimates](fields.md) apply at that prime after fixing those carries. On the common parts there is at most one elementary change, and a change of shift status leaves the full field group and matrix fixed. Thus the upper bound for compatible common low pairs is $`O_\alpha(R S_1S_2)`$, with any extra plane's label factor removed. Here and below use the larger row modulus for $`R`$ in a doubling.

For the same-stage lower bound, average the main term over the row classes. Replacing actual class sizes by the row interval length divided by the product of periods costs at most one per class per solution. Because the periods are coprime the classes are now independent. In the order of solution, earlier points and hence the new adjusted target are independent of the new prime's phase. For any fixed carry list there the horizontal target of a given group can vanish for at most two classes at that prime by the powers-of-two translation in [Part 5 of the field estimates](fields.md). All its carry fractions are independent of the new phase. Consequently for each partial solution, the average weighted number of extensions at the next prime is at least $`1-o(1)`$ times its squared label factor. The bound is uniform in the earlier data, so it multiplies by successive summation. This gives $`\gg R S_1^2`$ same-stage low pairs for every target. All discrepancy and rounding errors above sum to $`O_\alpha((1+R/T)D)=o(R)`$ over classes, carries, labels and solutions.

For two given keys the same order of solution works. On an ordinary power the two digit bins determine the outgoing carry from the incoming carry and the target. After solving there the new targets are known for the subsequent powers and one repeats the bin argument. Hence at fixed keys, over the whole common part, the number of possibilities is at most $`C_\alpha 2^{\max(r_1,r_2)}\le C_\alpha d^\eta`$. With only the rows prescribed it is at most $`D`$.

## 2. Nearby graphs and their descriptions

Use the [nearby graphs](near.md), replacing their raw systems by the full digit systems just counted. For unchanged moduli retain the exact equation on the two corrected indices. To cross a change by $`p^2`$, list **all** the compatible common low pairs just counted and every extra plane point allowed by its row. This product list works because no shift uses the new pair. Use the enlarged set of right sides in [Part 3 of the nearby graphs](near.md), without any additional allowance for cyclic solutions. The congruence there is a statement about actual integer residues, valid for these masks as well. For a given vertex on the smaller side there are still at most two possible extra plane points by that congruence, and on the larger side the key specifies the extra point. The row doubling uses the same two lifts as before.

Thus for fixed $`n\in[X,16X]`$ the upper union has expectation $`O_\alpha(g)`$ after deleting loops, since the calculation at each gap gives $`O_\alpha(g 2^{-t/2})`$. On $`[4X,8X]`$ the lower graph uses just stage $`j`$ and has expectation $`\gg_\alpha g`$. In both, loops cost at most $`D=o(g)`$ even before sampling, maximum weight is $`O_\alpha(d^\eta)`$ and degree is at most $`(1+T)D`$.

We give details on description length since listing even one exact target residue in $`G`$ can cost too much. The bound in bits for each entire union, and for the lower graph, is

```math
 O_\alpha(z d^{6\eta})+T^{O_\alpha(1)}=o(g/d^\eta).
 \tag{1}
```

Use [the list count](lists.md) with the following specifications.

- Record the target quotients at the at most two moduli, the row target and any target data for a transfer or correction, at cost $`O_\alpha(h+z)`$. Do not record the cyclic targets of any guard.
- On ordinary powers record the horizontal and effective vertical target on the marks, enlarged to implicated groups on both sides, and on the affected singleton groups of an entry change. This costs $`O_\alpha(z d^{6\eta})`$ as in Part 1 of the list count. These targets are independent of the cyclic shifts. In an ordinary to detached transition the affected prime is unmarked on both sides, with a fixed group. No marked data are needed from a detached or live power.
- For each choice of row sum, phase classes, prescribed carries, labels and solutions on the recorded groups, number the remaining solutions in order of the three systems above. Only their list lengths and patterns are needed. The shifts at every later step are constant on each resulting orbit of row pairs. This holds even when one stage uses a coordinate in the shift index and the other omits it. There are at most $`D`$ orbits per gap up to a bounded factor.
- Record the digit-bin patterns, the reduction patterns and the tests of actual carries along the orbit, as in Part 2 of the list count. The target digits for the last two systems can be unknown because comparison with any fixed unknown threshold has only $`O(R^2)`$ patterns per digit. On restoring cyclic shifts, differences of each side's residues along the orbit are unchanged **modulo that power**. Thus differences modulo $`L`$ are known after combining all digit and row data. The same initial-value cut and low carry bit as in Part 3 there give the ordinary differences of representatives and the carry in their sum. Its argument for the exact correction sum uses only these differences, the target correction data and $`O_\alpha(\log(2R)+T+1)`$ further bits. At a transfer the earlier enlargement obviates this last step, and the extra points can be enumerated from their row.

This proves (1), since the total remaining cost is bounded by $`O_\alpha((1+T)D(d\log(2R)+T+1))`$. The common data with cost involving $`z`$ are used only a bounded number of times, independently of the number of different shift tables.

## 3. All gaps from the nearby window to the distant bound

Use the exact graph of integer pairs for $`T\lt t\le C_0 B_0`$, with the same vertices as before. In the union for each target we claim expectation at most $`2^{-\Omega_\alpha(T)}`$, maximum weight at most $`D`$ and maximum degree at most $`2^{h/4}`$.

For $`t\le10h`$ the common equations give at most $`j^{O(1)}D\sqrt{UV}`$ compatible pairs of full low residues by guessing just the extra horizontal digits, as in [the intermediate estimates](middle.md). Here we first solve the ordinary part including the longer strings, then $`Q`$, then $`G`$. Every extra horizontal digit is marked. Thus for fixed vertices at the two ends only $`D`$ pairs are possible, and each gives at most one integer pair since the corrected indices are given. This proves the weight bound in this range.

For $`T\lt t\lt h/10`$ each compatible low pair permits $`O(H_1/U)`$ lifts since $`\log U\le h/10+h/100+O_\alpha(z)`$. Multiplying by the two probabilities gives expectation at most $`j^{O(1)}D\,2^{-t/2}`$, using $`H_1 V/(H_2 U)=2^{-t}`$. A vertex restricts its integer to an interval of length $`2^{O_\alpha(z)} L_i`$ by the correction bound. The degree is therefore at most $`2^{O_\alpha(z)}\sqrt{UV}\le2^{h/8}`$ eventually.

Now suppose $`h/10\le t\le C_0B_0`$. Subdivide the earlier physical range into intervals of length $`L_1 2^{t/8}`$. By [sparsity](sparse.md) the number of actual integer pairs before sampling is at most

```math
 2^{O_\alpha(z)}(1+H_1 2^{-t/8}).
```

Multiplying by $`\rho_1\rho_2`$ gives $`2^{O_\alpha(z)}(2^{-h}+2^{-t/8})`$. A vertex at the earlier stage restricts its summand to an interval shorter than one of these intervals, so has degree at most $`2^{O_\alpha(z)}`$. For a vertex at the later stage and $`t\le10h`$ one can use the compatible low pairs again. All extra horizontal digits on the later side are fixed, giving degree at most $`2^{O_\alpha(z)}\sqrt V`$ after using the corrected-index interval. This is at most $`2^{h/8}`$ eventually.

When $`t\gt10h`$, the entire earlier range fits in a single interval. Its total pair count bounds both degrees. For the weight, only $`O(d^2)`$ pairs of shift indices are possible there. At given shift indices and given final vertices the ordinary residues in $`W_i`$ are completely determined. Indeed both rows are given, every omitted last horizontal input is marked and the labels then give every vertical digit. There are at most $`D`$ compatible pairs on $`Q,G`$ by the common equations, since the shifts are determined and all these exponents agree. Again the corrected indices determine the integers. This proves the weight bound even when the length differences extend far beyond the marks.

A pair of vertices specifies the gap. Summing the expectations and degrees over at most $`j`$ gaps gives all three assertions, since $`\log j+\log D=o(T)`$ and $`T=o(h)`$.

## 4. One infinite set

We have exactly the hypotheses needed in the [final sampling argument](proof.md). The vertex probabilities are at most $`2^{-0.49h}`$ eventually in all the graphs above. The neighbor and disjoint-path bounds there apply with $`\lceil d\rceil`$ paths, since $`hd/j\to\infty`$ and $`d^2D=o(g)`$. For the nearby union and the lower graph the tail exponents have magnitude $`\gg_\alpha g/d^\eta`$, paying for (1). For the remaining exact graph the matching estimate has exponent of magnitude $`\gg_\alpha T g/D`$, which dominates $`j`$. These failures are summable. Stages farther away contribute fewer than $`\lceil d\rceil=o(g)`$ distinct earlier summands by [the distant estimate](sparse.md), without any Bernoulli test.

The union of the stage sets now has both required bounds for every sufficiently large integer by [Part 4 of the construction](setup.md). Since $`d^\gamma=(\log j)^\alpha`$, this proves the [improved range](guards.md). The proof uses $`\eta\gt0`$ in the entropy, degree, and probability bounds. In particular it cannot substitute the endpoint directly.
