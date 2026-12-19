# How many nearby graphs can occur?

Fix $`j`$, and all data preceding the final sampling. We prove that the nonexceptional upper and lower graphs in [the nearby estimates](near.md), including their actual vertex names and weights, have at most $`\exp(o(j/d^{0.18}))`$ possibilities together as $`n\in[X,4X]`$ varies. We describe both graphs using

```math
 O(z d^{0.80})+(\log j)^{O(1)}
```

bits. We use the [orbit argument from the two-sided estimate](https://github.com/1337isnot1337/solved-conjectures/blob/b761a7693667046d20cca164b7c4ae3227a3a133/research/ruzsa-slow-bases/lists.md) with separate lists of colors for each position and a threshold for lifting a residue.

## 1. Data common to the whole window

By [the schedule](schedule.md), at most two structural configurations occur in $`[j-T,j]`$. These specify the moduli, ordinary masks, markings and which auxiliary primes are frozen. Live shift tables are fixed but may differ at every stage. For either low modulus record $`\lfloor n/L\rfloor`$, all row and auxiliary targets and, for each correction or change with parameters $`\ell,U,P`$ based on $`L`$, the residue

```math
 [\lfloor [n]_L/\ell\rfloor]_P.
```

There are boundedly many such runs. This costs $`O(h)`$ bits.

For each configuration pair and every shared ordinary prime, use the horizontal and vertical target digits $`a_x,a_y`$ in the common positions. Write $`B`$ for the common matrix on these positions, taking side one's matrix if an entry differs. In each position marked on either side and in both positions involved in a changed matrix entry, record the corresponding entries of

```math
 a_x,\qquad a_y-Ba_x.
```

This costs $`O(z d^{0.80})`$ bits. Given the ordinary row sum and the ordinary digit carries, all corrections to these data are known. Indeed subtracting the incoming bits and both translations changes both vectors by known amounts. If one entry changes, its remaining linear term depends only on the input at the exposed column position. We can enumerate all solutions in these exposed positions for any specified row classes, including exact inputs needed in the keys. This works even when the matrix is dense.

In each other position use the [plane equation of the row estimates](rows.md). For every row sum, carry list and **local** class of the first row modulo its own period $`s`$, record the number of roots, and in a fixed numbering of them the colors of the two normalized inputs for each root. This already tells which row pairs are exceptional, by checking the collision criterion also on the exposed positions outside the changed row and column. The classes required for a given row sum correspond to the denominator pairs in that position only. The [color bound](colors.md) with $`q_s=\lceil s^{3/4}\rceil`$ gives cost at most

```math
 2^{O(d)}\sum_{\text{positions}}s\left(1+\frac{\log p}{q_s^2}\right)
 \le (\log j)^{O(1)}+o(z)
```

bits, since $`\log p=O(z)`$ and the least period dominates every $`2^{C d}`$. Specifying the colors anew for every combination of period classes would lose this bound. The solution numbering in each local list is used consistently in all combinations.

## 2. Moving along a progression of rows

For one gap fix a legal integer row sum, a class modulo the product of the common periods, common digit carries, and one choice of the exposed solutions and the numbered roots in the other positions. Discard exceptional rows. Call the remaining rows with this choice an orbit. The number of orbits for one gap is at most $`2^{O(d)}(\log j)^{O(1)}`$ by the period product and the root bounds. The translated-back common digits are constant on the orbit. Enumerate any new plane separately from the row, without recording a list for each of its inputs.

For a common physical digit the sequence along this orbit has the form of a known sequence plus an unknown fixed element, reduced modulo its prime. The sequence of ordinary differences from the first value has $`O(R)`$ possible patterns, with $`R`$ here the larger row modulus. Indeed each reduction has just one cut as the unknown element varies. Bin memberships have $`O(R)`$ patterns for the same reason. Comparisons with an unknown threshold have $`O(R^2)`$ patterns, by fixing the cyclic order cut and then the threshold. Record the differences and bins and which rows pass the carry tests of [Part 2 of the row estimates](rows.md). This costs $`O(d\log(2R))`$ bits per orbit. Restrict to the passing rows and discard empty orbits.

For common auxiliary coordinates the possible pairs of residues are constant along this restricted orbit. The shifts use the point with the row translation removed, and ignore the last digit pair at each ordinary prime. This also ensures constancy over all values of an extra digit pair on the longer side. Even when the live tables differ across the two stages, each side uses only one point here. The number of auxiliary choices is $`O(K_1 K_2)`$ per orbit. Record this number and use a separate list for each choice. A shared coordinate marked on either side is frozen on both, since marking and exchange are separate events. The actual possible pairs for that coordinate are determined from the recorded auxiliary target. Specify the corresponding pair by its number in this known list. The cost of this subdivision is polynomial in $`d`$.

## 3. Recovering the carries and high equations

Use the common modulus $`L`$, the smaller at a change. We need ordinary differences of $`l_1,l_2`$ from their first values on the list. Their differences modulo $`L`$ are known from the row, the physical digit differences and the constancy of the shared auxiliary residues, by the Chinese remainder theorem. In a doubling reduce the larger row modulo the smaller row modulus. To pass to ordinary differences there are $`O(R)`$ patterns for each side, by varying the first low residue in $`[0,L)`$. Record these patterns. Now the bit $`e=(l_1+l_2-[n]_L)/L`$ is determined along the list by its first value and the differences.

For an active correction or lift, use $`C(l)=[U^{-1}\lfloor l/\ell\rfloor]_P`$. The differences of $`\lfloor l_i/\ell\rfloor`$ along a list have $`O(R)`$ possible patterns, by varying the first remainder modulo $`\ell`$. After multiplying by $`U^{-1}`$ and reducing modulo $`P`$, the ordinary differences of $`C(l_i)`$ again have $`O(R)`$ possible patterns. Record these. For the exact sum note that

```math
 C(l_1)+C(l_2)\equiv U^{-1}
 \big(\lfloor [n]_L/\ell\rfloor+eU-f\big)\pmod P,
```

where $`f\in\{0,1\}`$ is the carry from adding the two remainders modulo $`\ell`$. Thus for the first row there are at most four possibilities given the target data and $`e`$. Record the choice. The known ordinary differences give the sum at all rows.

For (1) of the nearby estimates both corrections have the form $`[C(l_i)]_{2^{v_i}}`$ with a common $`C`$, unless both vanish. Let $`v=\min(v_1,v_2)`$. The sum with both cutoffs at $`v`$ is determined at the first row by the full sum and one carry. Record ordinary differences of the two values cut at $`v`$, with $`O(R)`$ possibilities on each side, to get that reduced sum on the whole list. For the longer cutoff record its extra bits at the first row, costing $`|v_1-v_2|=O(1+T)`$. Their values elsewhere follow by subtracting ordinary differences of the reduced values from those of the full values, dividing by $`2^v`$ and reducing modulo $`2^{|v_1-v_2|}`$. This gives (1) exactly.

For (2) use the exact sum and let $`C_0`$ be the value of $`C(l_b)`$ at the first row. Record just $`\lfloor d C_0/P\rfloor`$, costing $`O(\log(2d))`$ bits. Use throughout the list

```math
 \widehat C_b=\frac P d\lfloor d C_0/P\rfloor+C(l_b)-C_0 .
```

The difference on the right is already known as an ordinary integer. The error is at most $`P/d`$, without a modular wrap. For each extra residue we can now make exactly the branch choices specified for the two graphs. For (3) record $`C_0`$ itself, just one bit. The actual row gives $`z'`$ and the ordinary differences give $`C(l_b)`$.

## 4. Total

Every key and right side needed to produce the two graphs is now specified. The index ranges use no further target data. Parallel edges, reversal, loops and deletions are determined by these lists. Apart from Part 1, the cost per subdivided orbit is $`O(d\log(2R)+T+1)`$ bits. There are at most $`(\log j)^{O(1)}`$ such lists, even summing over the gaps. This proves the asserted bound.
