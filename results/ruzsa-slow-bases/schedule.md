# A schedule of elementary changes

We specify compatible data for [the stages](setup.md). The upper estimates will distinguish pairs at distance $`j-k\le T`$ from those farther apart. The following details ensure that the intervals used for random estimates overlap the ones covered by the algebraic estimates.

## 1. Prime sizes and lifetimes

Take epochs $`[N,AN)`$ on the index axis, $`A=2^{20}`$, with $`N`$ running through large powers of $`A`$. Use a new prime $`p`$ at each epoch with

```math
 \log p=z_N+O(1),
```

where the subscript means evaluation at the left endpoint. The previous prime is retired during the epoch. Take a new auxiliary prime with $`\log\sigma=z_N d_N^{0.60}+O(1)`$ and replace the previous auxiliary prime in two steps. Bertrand's postulate permits these choices with distinct primes, avoiding the earlier choices by using disjoint successive doubling intervals if necessary. In particular, for large $`N`$, a bounded number of intervals suffices because within each of the two sequences successive logarithms grow geometrically. Use $`s_p=\lceil d_N^{10}\rceil`$ and $`J_p=\lceil d_N^4\rceil`$.

The new auxiliary prime enters at one third of the epoch, with zero shifts and marked, while the previous one stays live. At the midpoint make the new prime live and freeze the old one with zero shifts. Unmark the new one before this exchange and mark the old one afterwards, with separate steps at fractions $`5/12`$ and $`7/12`$ of the epoch. Drop the old one at two thirds. Thus if an auxiliary coordinate is present at just one of two stages at distance at most $`10h`$, it is marked at that stage. At every stage there is one live prime. No live prime is marked.

Take $`R`$ to be the largest power of two at most $`j`$, making the $`O(1)`$ doublings in each epoch at slightly shifted times if necessary to separate them from the preceding events and epoch endpoints. In particular delay each doubling to $`9/8`$ of its nominal index. All reserved times in an epoch are then separated by at least a fixed multiple of $`N`$. Round scheduled times to integer indices.

## 2. The exponent of each ordinary prime

Ignore the small term $`\log R`$ when choosing exponents. At the start of each epoch let the previous prime carry the whole prescribed ordinary log size $`N-h_N`$, rounded down to a multiple of $`2\log p_{\mathrm{prev}}`$. At the end let the new prime do so for $`AN-h_{AN}`$. In between, decrease the previous contribution linearly to zero, rounded to the same lattice. For the new prime take $`j-h_j`$ minus the **unrounded** linear interpolation of the ideal previous contribution $`N-h_N`$ to zero, rounded down to a multiple of $`2\log p`$. This is increasing with derivative between $`1/2`$ and $`2`$ before rounding for large $`N`$. Each individual change adds or drops one digit pair. Before adjustments the two lists of changes separately have spacing at least $`c_A z`$. The total absolute change in any interval of length $`t\le 10h`$ is $`O(t+z)`$, and the **decreases alone** total at most

```math
 \frac{2t}{A-1}+O(z).
```

Here and below an interval that meets an epoch boundary is split there.

Space the ordinary changes also from each other and from the reserved times. We need gaps $`\gg_A z`$ between ordinary changes and gaps $`\gg_A z d^{0.60}`$ about the auxiliary insertions and removals. One implementation removes intervals of radius $`10(1+\log\sigma)`$ around the auxiliary modulus changes and of radius $`z_N`$ around other reserved times. Map the ideal epoch by increasing constant speed onto the remaining length, skipping the removed intervals. This changes times by $`O(z d^{0.60})`$ and the speed on the retained pieces is between $`1/2`$ and one. The two lists still separately have gaps $`\gg_A z`$. Divide the retained pieces into bins of length between $`c z_N`$ and $`2c z_N`$ for a sufficiently small fixed $`c`$. Each bin has at most two events. Put them at the trisection points in their original order. This gives the required gaps and keeps the endpoint prescriptions. To avoid a rounding change right at an endpoint, include any change assigned to the endpoint in the last bin of its own epoch.

Consequently $`\log W=j-h+O(z d^{0.60})`$ and $`\log H=h+O(z d^{0.60})`$. In intervals of length $`t\le10h`$, total absolute changes of log moduli are $`O(t+z d^{0.60})`$, and the sum of decreases is at most

```math
 2t/(A-1)+O(z d^{0.60})\le h/100
```

for all sufficiently large indices. The auxiliary and row changes are included here. All exponents are $`O(d)`$. In particular a pair of stages at distance at most $`10h`$ differs in each ordinary prime's length by $`O(d^{0.70})`$ pairs.

## 3. Keeping the number of groups small

The following large constant is convenient. Set $`M=2^{32768}`$. Use blocks of $`M^b`$ pairs, and also blocks of $`aM^b`$ pairs with $`1\le a\le M`$. Such a block can be split into $`a`$ children of the same size. Identify the parent field with a vector space over a child field, using a basis over the child field and the already chosen child basis. For powers of $`M`$ use this recursively. For multipliers strictly between one and $`M`$ only the corresponding split and its reverse are needed.

A string of $`l`$ units can be represented by at most one block for each nonzero base-$`M`$ digit of $`l`$, largest first. Adding or removing an end unit works by carrying or borrowing. To change $`a`$ equal children to $`a+1`$ in a block, expose them and merge them with the incoming unit of that size. When the digit reaches $`M`$, carry one whole block to the next position. Reverse the operations for subtraction. This needs only $`O(M+\log_M(l+1))`$ simultaneous groups, with coefficient one in front of the logarithm up to an additive constant.

For a prime born at $`N`$ let $`K`$ be the smallest power of $`M`$ at least $`d_N^{0.80}`$. Keep a suffix of between $`K`$ and $`2K-1`$ pairs marked, using the entire string if shorter. The unmarked prefix has length a multiple of $`K`$. Use separate digit decompositions for the prefix in units of $`K`$ and the suffix in units of one. When the suffix reaches $`2K`$ move its first block of size $`K`$ to the prefix, changing its mark by itself. Reverse this when borrowing. Temporarily keep the moved block separate so that a split or merge never crosses a marking boundary. For a change of prime exponent, first expose the last pair if removing one, or start a new singleton if appending one. Use fresh group coefficients when a new group is formed.

For the matrix operations below we also need to expose one or two specified singletons. Split on the path to each specified pair. At each level immediately merge the siblings on either side of the desired child into at most two blocks, using their common child field. Continue in the desired child. Undo these steps after making the change. This adds at most four groups per level for two paths, plus $`O(M)`$ temporarily exposed children. The groups retain their marks.

Even counting both primes, both digit decompositions, these paths, the temporarily separated end blocks and one ongoing carry, the count is below $`100\log_M d+O_M(1)`$. This proves $`2^r\le d^{0.01}`$ eventually. The number of marked pairs stays $`O_M(d^{0.80})`$ and includes the required suffix throughout. Both the choice of $`M`$ and the large minimum stage implicit here concern an existence proof.

## 4. Random linear terms with isolated changes

At each prime refresh the entries of $`B_p`$ one at a time by fresh independent uniform elements of $`\mathbb F_p`$. Expose the row and column coordinates of the entry as singleton groups, as in Part 3, and reverse the splits after the refresh. Throughout the addition or deletion of a last digit pair, its row and column are zero. Set them to zero one entry at a time before deletion and sample them one at a time after insertion. Until this is done there is at most one exceptional row and column at that prime. The other submatrix consists of independent uniform entries. All operation times, shapes and markings are deterministic.

We detail the timing to distinguish the two independence requirements. Space elementary changes of groups, entries, markings, exponents, auxiliary shifts **in status** and row moduli by at least $`\exp(3d^2)`$ stages, using the largest local $`d`$ in a given epoch and its neighbors. A complete pass through the matrix entries and all preparations for one size change take only polynomially many such slots, since the arity bound is constant. Thus they fit in $`o(z)`$ stages. Between reserved events and size changes run repeated complete passes, leaving room for the preparations and a buffer at each end. The gaps between passes can all be kept $`o(z)`$. In particular for comparable stages separated by $`\gg z`$, the random matrix entries used at the two stages are independent. At each individual stage the asserted submatrix law holds. One can take the random draws for all stages before selecting realizations. The scalar nonvanishing conditions in the [field argument](fields.md) do not depend on the matrix values.

Two stages with $`0\le j-k\le T`$ now differ by at most one elementary change. This restriction does not apply to the numeric value of a random live shift, which is independently sampled at each stage. The quotient corrections in the next section have their own schedule.

## 5. Passing between moduli

In a change of low modulus from $`L`$ to $`PL`$, or back, write $`\ell`$ for the full old power of the prime being enlarged in the **smaller** modulus $`L`$, taking $`\ell=1`$ for a new prime. Thus $`P=p^2`$, $`P=\sigma^2`$ or $`P=2`$. Put $`U=L/\ell`$. For $`0\le l<L`$ define

```math
 C(l)=[U^{-1}\lfloor l/\ell\rfloor]_P .
```

Here the inverse is taken modulo $`P`$. On the smaller side use $`c(l)=C(l)`$ close to this change. On the larger side take $`c=0`$. The new digit or digit pair of an integer $`l+L a`$ is

```math
 [\lfloor l/\ell\rfloor+U a]_P=[U(a+C(l))]_P.
```

For a new row bit we may instead leave the correction zero throughout and treat its two possible values at constant cost.

To enter and leave the corrected range with unchanged $`L`$, use $`c(l)=[C(l)]_{2^v}`$ for a succession of integer exponents between zero and $`\lceil\log P\rceil`$. Change $`v`$ by at most a fixed absolute number per stage. Keep a plateau of length at least $`\exp(3d^2)`$ by the modulus change itself, and a zero interval of at least that length between successive runs. The reserved gaps suffice by increasing the fixed speed if necessary. The maximum correction has size $`2^{O(z d^{0.60})}`$ as required. Within distance $`T`$ on the same modulus, the two corrections therefore use the same function $`C`$ and exponents differing by $`O(1+j-k)`$, with zero represented by exponent zero.
