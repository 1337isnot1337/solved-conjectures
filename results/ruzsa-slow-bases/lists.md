# Counting the graphs for an entire nearby window

This proves (1) of [the nearby estimates](near.md). We count graphs with their actual vertex indices and weights. Two targets need not have the same field elements to give the same graph.

There are at most two structural configurations in $`[j-T,j]`$. This includes the partition, matrix entries, marking, row modulus, fields and which auxiliary primes are frozen. The independent shifts of live auxiliary primes can differ at every stage. The high ranges are already fixed by the stages. We will give a description of the graph whose length in bits is at most

```math
 O(z d^{0.80})+\exp(O(d^2)).
 \tag{1}
```

All constants are fixed. This is $`o(j/d^{0.18})`$.

## 1. Data paid for only once

Include the target quotient $`\lfloor n/L\rfloor`$ for either modulus, the row target and all residues of $`n`$ in auxiliary coordinates. For a transfer include also $`\lfloor [n]_L/\ell\rfloor\bmod P`$ of [equation (4)](near.md). This uses $`O(h)`$ bits.

For each pair of structural configurations record the following additional data at every shared prime, using just common digit positions. Write the physical target digit vectors as $`a_x,a_y`$. Let $`B`$ be the common linear matrix, taking the earlier matrix when one entry changes. The horizontal target and the effective vertical target, before known carry and translation corrections, are

```math
 a_x,\qquad a_y-Ba_x .
```

Record these only on groups marked on either side. Enlarge this list to entire groups on **both** sides implicated by such a mark. If an entry of the matrix changes, include both affected singleton groups. In a split or merge, parent and children occupying the same positions together have size $`O(d^{0.80})`$ if any are marked. The schedule therefore bounds the extra cost by $`O(z d^{0.80})`$ bits.

For any specified ordinary carries and row classes the corrections to the two displayed vectors are known. Indeed the raw target in the field equations is obtained by subtracting the incoming carry bits and the sum of translations, and the same linear operator subtracts the common matrix term. If one entry differs, its further linear term involves only one of the two exposed singleton inputs. Thus on the recorded groups the whole solution list can be determined from the recorded data and the labels. In particular we can recover the **exact** horizontal coordinates used in the keys there, without separately recording a large field element for every row pair. This is also why an arbitrary dense matrix is refreshed one entry at a time.

## 2. Moving along the rows

Consider a fixed pair of stages. Fix an ordinary row sum, phase classes, common digit carries, slope labels and one of the solutions before restoring the translations. For counting, take the product of the recorded group solutions and a list of solutions on the other groups. We can record the length of the latter list and number its entries arbitrarily. Indeed there are at most $`D`$ combinations of all the data just fixed, including the solution numbers. Only the ensuing patterns for the unknown entries will be needed.

Along this list of row pairs the translated-back points are constant and the first row $`i`$ determines the second. Call this one orbit. Each physical digit is a fixed constant plus a known linear function of $`i`$, reduced modulo its prime. As its unknown constant varies, the sequence of reductions changes at at most $`O(R)`$ cut points, one per row. In particular its differences from the first digit value in the orbit have just $`O(R)`$ possible patterns. The sequence of bin memberships also has $`O(R)`$ patterns. The same conclusion with $`O(R^2)`$ holds for comparison with an unknown threshold, by first fixing the order and then the cut. Here and in what follows $`R`$ may be taken to be the larger row modulus.

It follows that we can record all bins and which rows give the prescribed actual carries with $`O(d\log(2R))`$ bits per orbit. Take the common raw part only during a transfer. The possible extra digit pairs of the independent added plane can then be enumerated from the row alone. They are not individually recorded. For the enlarged graph of a transfer or a row doubling this completes the description. The extra guesses in the high sum are already specified by the data of Part 1, and a shared marked auxiliary coordinate during the transfer is frozen.

## 3. Low residues and the correction on an unchanged modulus

In the equal-modulus case, on each orbit there are a bounded number of possible auxiliary pairs. Their actual **values** can be unknown for live coordinates. Crucially they are constant on that orbit. Each shift is indexed by the point with the row translation removed, even when the matrix or the shift table changes between the two stages. Record the number of auxiliary pairs, and treat each separately. For marked frozen coordinates their entries in the keys are known from the auxiliary targets, except possibly when one side's mark changes. Such a change takes place with that prime frozen on both sides, so the same list is known then too. Record the bounded correspondence to the known list if necessary.

Conditional on the reduction patterns of Part 2, the differences of full residues from the first in the orbit are known modulo $`L`$, separately for each summand. This follows by linear reconstruction from the physical digits and the row via the Chinese remainder theorem. The auxiliary coordinates are constant. Choosing the ordinary representative of each residue changes the differences by multiples of $`L`$. The full pattern of those multiples has only $`O(R)`$ choices, by varying the initial residue between zero and $`L-1`$. The carry $`e`$ in (2) of the nearby estimates can then be recovered by specifying it once, since differences of both summands are known. Empty orbits can be discarded.

It remains to specify the sum of the two corrections, which need not be individually known. Write these as $`[C(l_i)]_{2^{v_i}}`$ with a common $`C`$ from [the schedule](schedule.md). If both are zero this step is unnecessary. The differences of $`\lfloor l_i/\ell\rfloor`$ along the orbit have $`O(R)`$ possible patterns, by varying the initial remainder modulo $`\ell`$. After multiplication by the inverse and reduction modulo $`P`$, the ordinary differences of the values $`C(l_i)`$ again have only $`O(R)`$ possible patterns. The carry $`f`$ in (4) of the nearby estimates is determined along the orbit by one bit and these difference data, since it is the carry from adding the residues modulo $`\ell`$. Equation (4) now determines $`C(l_1)+C(l_2)`$ at one row up to a bounded number of choices, using only $`\lfloor[n]_L/\ell\rfloor\bmod P`$ and the carry bits. We include this one target residue for each correction run active in the window. There is at most one such run on either modulus. The cost is $`O(z d^{0.60})`$. The known differences determine the ordinary sum at all other rows.

For $`v=\min(v_1,v_2)`$, the sum of both corrections reduced initially to $`v`$ bits is determined by that ordinary sum and a single carry. Recording the patterns of the ordinary differences after reducing both terms to $`v`$ bits again costs $`O(\log(2R))`$ bits and determines the remaining carries from the initial one. For the term with the larger cutoff, record the extra bits at the first row, at cost $`|v_1-v_2|=O(1+T)`$. These bits at all other rows follow from the known ordinary differences and the differences after reduction to $`v`$ bits, by subtracting those differences, dividing by $`2^v`$ and reducing modulo $`2^{|v_1-v_2|}`$. This specifies the **exact** right side of (2). It is unnecessary to guess either corrected quotient separately for each row.

## 4. Total cost

The upper and lower index ranges were chosen independently of the unidentified low residues. We can now write all the edges, with multiplicities, by following the specified patterns. All per-orbit costs above are bounded by $`O(d\log(2R)+T+1)`$ bits and there are at most $`D`$ orbits up to a constant factor per pair of stages. Even after summing over $`1+T`$ gaps this is $`\exp(O(d^2))`$. The data of Part 1 were recorded just once for the bounded number of structural configurations. This proves (1).
