# Above powers with four active parts

The [two-pair formula](PAIRS.md) for [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22), [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659), admits an exact test at $`\alpha=1`$ above powers. It differs from [the two-part endpoint](ENDPOINT.md) in two ways. We can trade a user for several single nonusers, and the choices of pivot contacts can themselves change which parts have room for a single nonuser.

Fix $`3/4\lt\alpha=c\log_2 3\le1`$. Let $`S=n-T_4(n,c)`$ be the maximum number of vertices without twins in a maximal $`K_5`$-free graph of order $`n`$ with at least $`t_4(n)-cn\log_2 n`$ edges. For an integer $`m>1`$ put $`L=\log_3 n`$ and take quotient $`H`$ and remainder $`0\le\rho\le m-2`$ as in [PAIRS.md](PAIRS.md),

```math
 (m-1)H+\rho=\lfloor\alpha nL\rfloor-t_4(n)+t_4(n-4)
                  +14m-6m(m-1)+4\cdot2^m+6 .
```

Assume $`n`$ sufficiently large with

```math
 |\log_3(\alpha n/4)-m|\le\xi,\qquad H\le4\cdot3^m+12.
```

Choose $`\xi\gt0`$ small enough for [the rank-four estimate](RANKFOUR.md), with $`\alpha\xi\lt C/2`$ for $`C=3-\alpha+\alpha\log_3(\alpha/4)`$. Require $`3^\xi\alpha\lt1`$ only when $`\alpha\lt1`$.

## A finite test

Keep the two pairs of [PAIRS.md](PAIRS.md). Each pair has two active labels, those of its pivots, and two numerical labels, the rest. A user is active or numerical according to its label in the pair to which it is assigned. For each pair with pivots $`p,q`$ assign to each of its two numerical parts a subset of

```math
                         \{\{p\},\{q\},\{p,q\}\}.
```

Each chosen set specifies the pivot contacts of one user in that part. Require that $`\{p\}`$ occurs on one side if and only if $`\{q\}`$ occurs on the other, in both directions. There are 16 assignments per pair. Define

```math
 g=\#\{\text{chosen double contacts}\}
     -\#\{\text{intersecting pairs of choices across the sides}\}.
```

Thus $`g\le1`$, since two double contacts already intersect. Taking just the double contact on **each** side gives $`g=1`$. Let $`\delta`$ be the sum of $`1-g`$ over the two pivot pairs and $`u_i`$ the number of choices in part $`i`$ as a numerical part of the opposite pair.

For four nonnegative integer part sizes summing to $`n-4`$ put

```math
                  D=t_4(n-4)-\sum_{i\lt l}n_i n_l .
```

For $`j=0,1,2,3`$, choose any $`j`$ parts to have a single unmarked nonuser each. Impose on those parts the caps

```math
                         n_i\le3^m+2m+1+u_i .
```

Define $`d_j`$ to be the least nonnegative integer $`d`$ such that for some assignments, choice of capped parts and part sizes as above,

```math
        D+\delta\le\rho+d(m-1),\qquad
        H-d\le4\cdot3^m+\sum_i u_i .                              \tag{1}
```

For fixed assignments and capped labels minimize $`D`$ by distributing vertices one at a time into a smallest part still below its cap. This minimizes the sum of squares since adding one vertex to a part of size $`a`$ costs $`2a+1`$. Taking all three contact sets on each side gives $`\delta=12`$, so $`d_0\le1`$ for $`m\ge13`$.

**Theorem.** Under the stated tests,

```math
                  S=4+8m+H+\max_{0\le j\le3}(j-d_j).
```

For $`\alpha\lt1`$ only $`j=0`$ is needed. In fact for either case, writing $`w=H-4\cdot3^m`$, we have

```math
 d_0=\mathbf 1_{\{\rho\lt\max(0,w-4,2w-12)\}}\qquad(m\ge13).
```

Indeed the 16 assignments for one pair give minimum costs $`1-g=0,1,2,4,6`$ for accommodating at least $`2,3,4,5,6`$ numerical users respectively. For instance with $`a,b\in\{0,1\}`$ indicating the two reciprocal singleton choices and $`x,y\in\{0,1\}`$ the double choices, the number accommodated is $`2(a+b)+x+y`$ at cost $`1-x-y+xy+(a+b)(x+y)+2ab`$. Combining the two lists gives the displayed threshold for $`d_0=0`$.

## 1. Construction

In [the two-pair construction](PAIRS.md#1-construction) replace the two numerical users by those specified above. Each such user omits **all** marks of the opposite numerical label in its array. Delete exactly those cross pairs of users of this array's two numerical parts whose contacts intersect. The gain per pair from these users is precisely $`g`$. With $`h`$ total users the edge count becomes

```math
 t_4(n-4)+14m-6m(m-1)+4\cdot2^m+6-(m-1)h-D-\delta.
```

A five-clique through one pivot cannot use a numerical user. In the other numerical part it sees neither a mark of the array nor a user seeing that pivot. Without a numerical user the original clique argument applies. As before, adjacent pivots have no common neighbor. Extend greedily to a maximal graph. The same-part, pivot, nonuser and active-word distinctions from [PAIRS.md](PAIRS.md) persist. For clarity, a vertex of the opposite array still has the usual nonuser witness for every absent pivot edge to this pair, and active users still distinguish all the marks. In one array a numerical user cannot gain a missing pivot contact. By the assignment rule there is an adjacent numerical user on the other side seeing that pivot. These two users together with the pivot and a binary-word user from each active part would form a forbidden clique. Hence all numerical users in a part stay distinct. Each mark still misses an active user of another part, unlike any unmarked part vertex.

Take a minimizing assignment for $`d_0`$, balance all parts and use $`h=H-d_0`$ users. Distribute $`h-\sum_i u_i`$ active words evenly. This fits by (1), as $`H=\alpha n-\Theta(n/L)`$ by [the calculation above powers](RANKFOUR.md#interior-coefficients-above-powers). Every part has many unmarked nonusers. Thus $`S\ge4+8m+H-d_0`$. Losing at most one single leaves the lower comparison in that calculation unchanged up to $`O(1)`$. Hence rigidity, the first-recipient argument and bounded overlap of the arrays all apply, exactly as there.

Only $`j>0`$ with $`d_j\le j`$ can improve on this. Take a minimizer for $`d_j`$ and use $`h=H-d_j`$ users. The budget follows from (1), and all sizes are $`n/4+O(\sqrt m)`$ since $`D=O(m)`$. At $`\alpha\lt1`$ this contradicts any cap, as $`3^m\le3^\xi\alpha n/4`$. Thus $`\alpha=1`$. In each capped part leave one unmarked nonuser, assigning $`n_i-2m-u_i-1\le3^m`$ active words. Divide the remaining active words evenly among the other parts. Each gets $`n/4-\Theta(n/L)`$ words, fitting the parts and the alphabet since one capped size already implies $`3^m\ge n/4-O(m)`$. The prescribed words fit everywhere. This gives the lower bound.

## 2. What pure users can omit

Use the notation of [PAIRS.md](PAIRS.md) in an extremal graph. Call a user pure if all its pivot contacts belong to one pair, and mixed otherwise. For a pure user, adding a missing cross pair or a missing contact within its pivot pair gives a forbidden clique with exactly one pivot. Indeed the two pivots of a pair are nonadjacent.

In an active label of its pair, a pure user has a single word on its own three-letter alphabet determining all its adjacencies. This follows exactly as in [Section 2 of ENDPOINT.md](ENDPOINT.md#2-what-saturation-forces-in-the-active-parts). A user seeing the mate pivot must miss one numerical mark per row. An added edge keeping these omissions cannot give a forbidden clique since a binary-word representative in this part can replace the user. There are at least $`2^{m-3}`$ compatible words when no whole numerical pair occurs in the clique, all but $`O(m^3)`$ represented by [STAR.md](STAR.md), and only a bounded number of representatives are excluded by the other users' components. Thus the user also sees its own pivot and has just those omissions. For a user seeing only its own pivot, ordinary singles give the same replacement unless the whole coordinate clique for its pivot occurs, forcing one omission per row and no others. Its word cannot be wholly numerical by the first replacement.

In a numerical part, a pure user's contacts determine all its cross misses. These are exactly the vertices in the other numerical part seeing at least one of those pivots. To see this, let $`x`$ be such a user and $`y`$ a vertex in that other part seeing the same pivot. If adjacent they would form a five-clique with this pivot, an ordinary single in its active part and a binary representative in the mate part. Indeed at most one mark needs to be seen. For a mark in the array prescribe the opposite letter, and a mark outside the array is automatically seen. Avoid the components of the users. Thus every stated miss is forced. Adding a missing pair at $`x`$ to another part could give a five-clique only if the new edge joined $`x`$ to the vertex in the opposite numerical part seeing the clique pivot. These are exactly the forced misses.

In particular at most $`3^m+3`$ pure single users occur in each part.

## 3. Paying for all departures from the assignments

It suffices to consider $`S\ge4+8m+H`$ since $`d_0\le1`$. Write $`j`$ for the number of single unmarked nonusers in this extremal graph. Let $`\omega=O(1)`$ be the array overlap, $`l`$ the number of nonsingle pivots and marks, and $`v=h-h_{\mathrm s}`$ the nonsingle user count. By the same counting as in [Section 4 of PAIRS.md](PAIRS.md#4-counting-singles), using $`h_{\mathrm s}\ge H+\omega+l-4`$, $`h_{\mathrm s}\le H+\omega`$, $`v=O(1)`$ and $`h=\alpha n-\Theta(n/L)`$. Hence $`0\le j\le3`$ and

```math
 S=4+8m+H+j-d,\qquad h_{\mathrm s}=H+\omega+l-d,
 \qquad 0\le d\le j.
```

Let $`X`$ count mixed single users, $`Y`$ count pivot contacts to marks outside the pivot's array. Retain the imbalance and the following costs in the accounting of [Sections 2–4 of PAIRS.md](PAIRS.md#2-the-saving-from-users). A mixed user misses at least $`2m-\omega`$ marks, so its excess cost above $`m-1`$ is at least $`m-\omega-3`$. Each of the $`Y`$ incidences forces $`m-\omega`$ missing pairs across the exclusive portions of the arrays, counted at most four times. Thus

```math
 \begin{aligned}
 D&+(m-1)(\omega+l)+(m-4)v+(m-\omega-3)X
       +((m-\omega)/4-1)Y
 \\ &\le \rho+d(m-1)+\binom{\omega}{2}.
 \end{aligned}
```

In particular $`X,Y=O(1)`$ and all part sizes are $`n/4+O(\sqrt m)`$.

If any of $`\omega,l,v,X,Y`$ is positive this leaves $`D\le\rho+d(m-1)-\Omega(m)`$. Each of the $`j`$ singleton parts has size at most $`3^m+2m+O(1)`$ by Section 2. Use all three contact sets on each side, giving $`\delta=12`$ and enough total capacity for (1). Moving at most $`O(1)`$ vertices from the singleton parts to an uncapped part meets the caps and raises the imbalance by at most $`O(\sqrt m)`$, by the sum of squares formula. This increase and the constant cost $`12`$ fit in the $`\Omega(m)`$ saving. Thus (1) holds.

Otherwise all users are pure singles and the arrays are disjoint, with no pivot-to-mark contacts outside the respective arrays. The numerical users give one of the permitted assignments. Indeed adding a missing contact at such a user must use a vertex of the other numerical part seeing the new pivot and adjacent to the user. All numerical marks of this array see both pivots and cannot serve, so a numerical user with the opposite singleton contact is required. Section 2 also forces the exact cost of these users. They miss precisely one mark per row, and the missing cross pairs of users are precisely the intersecting pairs in the test. In each array at most $`2\cdot2^m`$ active users can see both pivots. Therefore the upper bound on $`\Pi`$ in [PAIRS.md](PAIRS.md) improves by $`\delta`$, giving $`D+\delta\le\rho+d(m-1)`$. The $`j`$ actual part sizes obey their caps by Section 2. The same word bound summed over all four parts gives $`H-d=h_{\mathrm s}\le4\cdot3^m+\sum_i u_i`$, proving (1).

Thus in both cases $`d\ge d_j`$, proving the upper bound.

## Checks and limits

Run `python3 -I -B check_fourcap.py`. The [script](check_fourcap.py) checks the assignment costs, 1,280 capped part optimizations against direct enumeration and all 16 individual contact patterns in graphs with $`m=2`$. For $`m=4`$ it builds nine examples at $`\alpha=1`$ and two at $`\alpha=7/8`$, using the [integer floor calculation](check_pairs.py) and [clique and twin checker](check_examples.py). All eleven passed the edge and single counts, clique avoidance and a triangle witness for each of 240,270 nonedges, without saturation additions. At $`n=372,\alpha=1`$ the computed values are $`H=316,\rho=0,(d_0,d_1,d_2,d_3)=(0,1,1,1)`$. The construction exchanges one user for three single nonusers. At $`\alpha=7/8`$ the order 491 attains $`H=336=4\cdot3^4+12`$ while the next exceeds it.

These are finite checks of the ingredients. The script computes (1) directly even at small $`m`$ where $`d_0`$ can exceed one. There is no small-order optimality claim. This is a written argument using the same inputs as [PAIRS.md](PAIRS.md), including Cinna Davis's [rigidity lemma](WINDOW.md#1-rigidity-of-the-main-choices). The [Lean verification](DOUBLE.md#verification-and-scope) covers the selection of representatives. Orders beyond the tests remain open.
