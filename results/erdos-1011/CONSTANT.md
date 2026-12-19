# Six colors give the correction −36

**Computer-assisted theorem.** Let $`M_6(n)`$ be the maximum number of edges of a triangle-free graph of order $`n`$ with chromatic number at least six. Then

```math
M_6(n)=\left\lfloor\frac{n^2}{4}\right\rfloor-6n
\qquad(n\ge372).
```

In the [Erdős threshold convention](https://www.erdosproblems.com/1011), add one. The construction works from order 54. We do not assert a sharp cutoff. The proof uses [the general inequalities](PROOF.md), [the classification of 12-vertex deletions](SIX.md), and finite searches specified below. The programs require no graph files, databases, external solvers or network access.

## 1. An attaining graph

Use $`H=\mu(C_5)`$ with originals $`0,\ldots,4`$ in cyclic order, corresponding shadows $`5,\ldots,9`$ and apex 10. Let $`F`$ be $`H`$ with a new isolated vertex $`z`$. Write $`N(i)`$ for neighborhoods in $`H`$. Attach independent left and right parts with the indicated neighborhoods in $`F`$. Join opposite vertices if and only if their neighborhoods are disjoint.

- Both sides contain the empty type and all eleven types $`\{z\}\cup N(i)`$.
- On the left also include $`N(i)`$ for the nine indices other than 5 and 7.
- On the right also include $`\{5,7\}`$.

All these neighborhoods are independent, so the graph is triangle-free. The part sizes are 21 and 13. [The construction check](construction.py) verifies 46 vertices, 237 edges and chromatic number six. For five colors it recursively assigns a vertex of fewest available colors, trying every allowed previously used color and one representative unused color. It deletes that color from all uncolored neighbors and rejects a state if a vertex has no option. Success would require reaching an empty set of uncolored vertices. The five-color tree has 468,300 calls and no success. Six colors also follow directly by using four colors on $`F`$ and two more for the parts.

The correction to the product is $`237-21\cdot13=-36`$. For $`n\ge54`$, expand the parts to balanced sizes by adding empty types. This gives

```math
T(n-12)-36=T(n)-6n,\qquad T(m)=\lfloor m^2/4\rfloor.
```

## 2. Where the finite check enters

The [six-color coefficient](PROOF.md#5-the-six-color-coefficient) forces a minimum bipartizing deletion of size $`s\ge12`$. For $`s\ge13`$ the induced graph on a minimum deletion needs at least four colors, so its largest independent set has size at most $`s-5`$. Indeed the complement of the independent set still needs three colors and contains an odd cycle.

For $`13\le s\le n/5`$, [vertex stability](PROOF.md#3-sharp-vertex-stability) and monotonicity of the quadratic give

```math
e(G)\le T(n-s)+s^2-25\le T(n-13)+144.
```

This is at most $`T(n-12)-36`$ for $`n\ge372`$, since the two consecutive $`T`$ values differ by $`\lfloor(n-12)/2\rfloor\ge180`$. For $`s\ge n/5`$ the degree-sum bound gives $`e(G)\le n^2/5`$, also sufficient.

It remains to treat $`s=12`$. Use a maximizing graph and the minimizing partition in [the finite formula](PROOF.md#proof-of-the-formula). Its nonempty neighborhoods on either side are distinct, and all allowed cross edges are present. By [the three-case reduction](SIX.md), the deletion is $`F=H+z`$, where $`z`$ is adjacent to $`d=0,1,2`$ consecutive shadows starting at 5. It suffices to prove that the correction $`c`$ to the product of the part sizes is at most $`-36`$ for every such support. In testing colorability one can supply an empty type on either side even if it was absent. This cannot decrease chromatic number, and has no effect on $`c`$.

## 3. Two necessary conditions

Write $`Z_L,Z_R`$ for the two families of neighborhoods containing $`z`$ and $`X,Y`$ for the remaining **nonempty** types. Let $`\mathcal I`$ be the 102 nonempty independent subsets of $`H`$.

**Rainbow condition.** For every proper four-coloring of $`F`$, each side must contain a type meeting all four colors. Otherwise use a missing color on each vertex of the deficient side and a fifth color on the other side. Thus each side must hit a finite list of clauses. A clause lists all independent sets meeting the four color classes of one coloring. Duplicate clauses and supersets of smaller clauses can be dropped.

**Condition away from $`z`$.** Form $`K(X,Y)`$ on $`H`$ and the two parts with types $`X,Y`$ and one empty type each, using the same disjointness rule. Then $`K(X,Y)`$ must need at least five colors. Indeed remove the open neighborhood of $`z`$ in the full graph. What remains, apart from the isolated $`z`$ and possible repeated empty types, is an induced subgraph of $`K(X,Y)`$. This holds even for $`d>0`$, since $`K`$ restores the deleted shadows. A four-coloring of $`K`$ would therefore extend by one color on the independent neighborhood of $`z`$.

Only these two necessary conditions are used. In particular we do not assume that the families passing them give a six-chromatic graph.

## 4. Reducing the rainbow condition

For a family $`A`$ put $`b_A(t)=|\{a\in A:a\cap t\ne\varnothing\}|`$. For families of types containing $`z`$ write $`p(A)=\sum_{a\in A}(11-|a|)`$. The function `bases` in [the upper-bound program](upper.cpp) checks that every family hitting the rainbow clauses contains at least eleven types through $`z`$. It also produces a short list of bases for each side. Here is the reduction and the justification of its stopping rule.

For a side, start from an inclusion-minimal subfamily hitting all clauses. These subfamilies can be enumerated by branching on the first unhit clause, trying each member in order and forbidding earlier alternatives in later branches. Every minimal hit follows the branch choosing its first available member of that clause. At a leaf minimality just requires that each chosen member be the only hit of at least one clause. A leaf with fewer than eleven types through $`z`$ makes the check fail. The only early success rule below already requires eleven such types, and branches with no available hit are impossible.

Choose a comparison family $`D`$ of eleven distinct independent types through $`z`$. For $`d=0`$ use the eleven types of Section 1. The other two lists are given explicitly as masks in `reference` and their validity is checked. Let $`A`$ be the types through $`z`$ selected so far. Once $`|A|\ge11`$, stop this branch if

```math
p(A)-p(D)\ge
\sum_{t\in\mathcal I}\max(0,b_D(t)-b_A(t)).
```

To see why, hold the opposite family fixed. Let $`q\ge11`$ of its types contain $`z`$ and let the others, excluding the empty type, be $`Y`$. The loss in the correction caused by the chosen types $`A`$ is exactly

```math
p(A)+(q-11)|A|+\sum_{t\in Y} b_A(t).
```

This follows by counting all $`q|A|`$ intersections through $`z`$ and subtracting the incident edges into $`F`$. The stopping inequality says that replacing $`A`$ by $`D`$ can only reduce this loss. Additional types through $`z`$ can always be discarded for an upper bound, since each costs at least $`q-|a|\ge0`$. Apply the argument successively on the two sides, always leaving $`X,Y`$ unchanged. Both sides retain at least eleven types through $`z`$. No rainbow property is required after replacement.

Consequently a side can be represented by one of the following bases, with arbitrary further types from $`\mathcal I`$.

- The comparison family, together with the types avoiding $`z`$ forced by singleton clauses.
- An unpruned minimal hit, with its types avoiding $`z`$ retained as required members.

This yields 61, 9 and 1 bases for $`d=0,1,2`$, respectively.

## 5. The remaining finite inequalities

For bases $`A,B`$ including any required types avoiding $`z`$, the starting correction is

```math
c_0=20+d+\sum_{a\in A}|a|+\sum_{b\in B}|b|-\sum_{a\in A} b_B(a).
```

The price of adding $`t`$ on the left is $`b_B(t)-|t|`$ and symmetrically on the right. The program explicitly checks nonnegativity for all pairs. When a type is added, the price of every intersecting type on the opposite side increases by one. These increments account for all interactions exactly once. To beat $`-36`$ requires a total price at most $`c_0+35`$. We check that within this budget every choice gives a four-colorable $`K(X,Y)`$.

The recursive search in `Search` maintains the chosen types avoiding $`z`$ on each side. It uses the following rules.

1. **Disjoint palettes.** For each proper four-coloring of $`H`$ split the colors into two nonempty disjoint palettes. Any extension avoiding all types that see their entire side's palette is four-colorable. Hence a counterexample must choose a type from each such list. Keeping only minimal lists gives 510 clauses.
2. **Price lower bound.** Exclude unavailable and individually unaffordable types. For each still unhit clause charge the minimum unused price of its options, subtracting that amount from every option's unused price. A chosen type can pay for all clauses assigned to it, because the total subtracted from its price never exceeds that price. Thus the sum of charges is a lower bound. A clause without an option, or a bound exceeding the budget, ends a branch.
3. **Explicit coloring.** Once all these clauses are hit, try the 6,240 patterns given by a proper coloring of $`H`$ up to renaming and two distinct home colors for the empty types. For each type try its own home color if possible, otherwise one of the two remaining colors. Check the color against every previously painted opposite vertex with disjoint neighborhood. Upon finding a coloring of the chosen types, greedily enlarge the colored family with affordable types. A counterexample must add at least one omitted affordable type. If none is omitted this node is finished. Failure to exhibit a coloring of the chosen types aborts the verifier. The greedy procedure need not decide colorability.
4. **Branching.** Select an unhit clause or the list of omitted types supplied by step 3. Branch on its first chosen option, excluding earlier options as in Section 4. All prices are monotone along a branch. A counterexample respecting the budget would survive in some child at every step, which is impossible when the search finishes since each step adds a distinct type.

Checking unordered pairs suffices by left-right symmetry. For the comparison pair with $`d=0`$, rotations and reflections of the pentagon and swapping the sides preserve the initial data. For a whole orbit either no type is taken, or one specified representative may be taken after applying a symmetry. The program tries the representative then excludes that orbit before proceeding to the next. The final branch avoids all orbits processed this way. The optional `--no-symmetry` switch skips this orbit reduction.

## 6. Replay

Use Python 3.10 or later and a C++20 compiler. From this directory run

```sh
python3 classify.py
python3 construction.py
c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic upper.cpp -o /tmp/erdos1011-upper
/tmp/erdos1011-upper
/tmp/erdos1011-upper --no-symmetry
```

Integers represent sets by their binary masks with bit $`i`$ for vertex $`i`$, using bit 11 for $`z`$. The upper check regenerates the graphs, independent sets, colorings, clauses and bounds. The largest type array has 204 entries, one per side per nonempty independent set of $`H`$. The comparison arrays are the only case-specific search hints and the inequality in Section 4 validates each replacement. The structural counts are as follows.

| $`d`$ | Minimal rainbow clauses | Retained bases | Unordered pairs with nonnegative budget |
| ---: | ---: | ---: | ---: |
| 0 | 160 | 61 | 116 |
| 1 | 54 | 9 | 9 |
| 2 | 16 | 1 | 1 |

The check must finish with `All corrections above -36 excluded.` Search node counts can depend on the ordering of ties. Together with Sections 1 and 2 this proves the displayed theorem and determines $`C_6=-36`$ in [the general finite formula](PROOF.md#4-an-effective-constant-in-simonovitss-formula).
