# Counting the marks in rank four

This is a written refinement of the [many-part estimate](MULTI.md) for [issue 1659](https://github.com/1337isnot1337/solved-conjectures/issues/1659). We use its notation and the [first recipients and saving estimate](STAR.md). Here $`r=4`$, $`1/2\lt\alpha\le1`$, $`k=\lceil4\alpha\rceil\in\{3,4\}`$, $`B=D_*-t_4(n)+t_4(n-k)`$, and $`\beta=\lfloor k/2\rfloor`$. The number $`S`$ counts vertices without twins in an extremal graph.

**Theorem.** For a sufficiently small constant $`\xi\gt0`$ depending only on $`\alpha`$, as $`n`$ tends to infinity with $`3^{m-\xi}\le\alpha n/k\le 3^m`$,

```math
                 S=\frac{B+k\,2^m}{m-1}+\beta m+O_\alpha(1).
```

Thus the additional term is $`m`$ for three active parts and $`2m`$ for four. With four active parts the first-recipient map in every extremal graph consists of two mutual pairs, for every choice of representatives in [Section 2 of MULTI.md](MULTI.md#2-accounting-in-an-extremal-graph). Their two arrays of marks have only $`O(1)`$ vertices in common. The cases of [three active parts](TRIPLE.md) and [four active parts](PAIRS.md) give separate exact formulas on these intervals of orders in [Tyomkyn and Uzzell's Question 5.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i3p9/pdf#page=22).

## Upper bound

The edge accounting in [MULTI.md](MULTI.md) and the estimate $`\Pi\le k\,2^m+O(m)`$ in [STAR.md](STAR.md) give

```math
       S\le\frac{B+k\,2^m}{m-1}+|M|-\frac{W}{m-1}+O_\alpha(1).
```

Indeed $`Z=O(m)`$, and apart from single users and marks there are at most $`k`$ pivots and four single nonusers.

Form a graph on the active labels with an edge between $`i`$ and its first recipient $`f(i)`$. Each component has at least two labels. If there are $`a`$ components, then $`a\le\beta`$. We claim

```math
                  W\ge (|M|-am)(m-1).                            \tag{1}
```

Fix an edge $`i\to j`$ with $`j=f(i)`$. By the first-recipient property, after pairing the coordinates of these two families, their cliques are

```math
 E_{is}=\{v_{js},x_s,y_s\},\qquad E_{js}=\{v_{is},x_s,y_s\},
```

where $`v_{is},v_{js}`$ bear labels $`i,j`$ and $`x_s,y_s`$ bear the other two labels. This notation is local to the edge. The representatives in part $`j`$ seeing both pivots give all but $`o(2^m)`$ binary words on the common marks. In particular any two letters in distinct positions may be prescribed.

* For $`s\ne t`$ the pair $`x_s,y_t`$ is missing. Otherwise a representative in part $`j`$ omitting $`y_s,x_t`$ sees both. An ordinary core single in part $`i`$ sees the two marks by [rigidity](WINDOW.md#1-rigidity-of-the-main-choices) and also sees the unmarked representative. Together with $`z_i`$ these vertices give a forbidden five-clique.
* For $`s\ne t`$ the mark $`v_{js}`$ misses at least one of $`x_t,y_t`$. Otherwise the three marks form a clique containing no whole $`E_{iu}`$. An ordinary single of part $`i`$ sees it, again giving a five-clique with $`z_i`$. Using part $`j`$ gives the same conclusion for $`v_{is}`$.

Traverse the components one at a time. In each component start with any edge and then take edges along a spanning tree, meeting one new label at a time. When processing an edge, call a mark new if it was absent from all earlier edges, including earlier components.

For the first edge of a component count $`m-1`$ missing pairs from each new mark of the forms $`v_{is},v_{js},x_s`$ using the two rules. Only the $`y_s`$ can go uncounted, at most $`m`$ marks. For each later edge both shared labels have all their marks in the previously visited endpoint's family. Thus every new mark is private to one endpoint of the edge, of the form $`v_{is}`$ or $`v_{js}`$, and again contributes $`m-1`$ pairs. Within an edge the pairs counted from different marks are distinct, since each pair with a private endpoint is counted only there and each remaining pair is counted only from its $`x`$ endpoint. None can have been counted on an earlier edge because it has a new endpoint. All pivot families have now been visited. This proves (1), including when different components share marks, and proves the upper bound.

**Four active parts.** When $`k=4`$, a single component would lose $`m`$ in the upper bound, impossible by the matching construction below. Two components must be two mutual pairs. For a fixed label $`l`$, process first the pair containing $`l`$ and take $`l`$ as the uncharged $`y`$ label in the second pair. If $`o_l`$ marks of that label occur in both arrays, at most $`m-o_l`$ new marks go uncharged for that pair. Thus $`W\ge (|M|-2m+o_l)(m-1)`$. Comparison with the construction gives $`o_l=O(1)`$ for each label, proving the overlap assertion.

## Construction

Label the parts $`1,2,3,4`$. With three active parts take one component on $`1,2,3`$ and set $`f(1)=2`$, $`f(2)=f(3)=1`$. With four take two components $`\{1,2\}`$ and $`\{3,4\}`$, interchanging the two labels in each. In either case there are $`\beta`$ components.

As in [the two-part construction](DOUBLE.md#1-the-construction), we place the missing pairs between different coordinates at one label. Use the balanced parts off the independent pivots as in [MULTI.md](MULTI.md). Give each component its own $`m`$ coordinates, each with a mark of every label, so $`|M|=4\beta m`$. Choose a distinguished label outside that component, for instance $`4`$ for the component containing $`1`$ and $`2`$ for the other component when present. Among marks delete just the cross pairs within a component's array that have different coordinate indices and one endpoint of the distinguished label. Keep all cross pairs between arrays. This costs $`3\beta m(m-1)`$ edges.

The marked neighbors of $`z_i`$ are precisely the marks of its component's array outside part $`i`$. Write $`E_{is}`$ for the three such marks at coordinate $`s`$. Users in active part $`j`$ take distinct words on the other three labels, omitting exactly the indicated mark per coordinate in their own component's array. They see $`z_j`$ and each $`z_i`$ for which $`f(i)=j`$ and the word avoids $`i`$. Include every word required for these extra contacts and all constant words and their one-coordinate changes in each active part. All other cross edges are present. Unmarked nonusers see no pivot.

The number of edges with $`h`$ users is

```math
              t_4(n-k)+3km-3\beta m(m-1)-(m-1)h+k\,2^m.
```

Take $`h=\lfloor(B+3km-3\beta m(m-1)+k\,2^m)/(m-1)\rfloor`$ and divide the users as evenly as possible. As in equation (3) of [MULTI.md](MULTI.md), each active part gets $`\alpha n/k-\Theta(n/\log n)`$ users. This fits both the part sizes and the $`3^m`$ words, includes the required $`O(2^m+m)`$ words and leaves at least two unmarked nonusers in every part.

A five-clique would use one pivot $`z_i`$ and one vertex of each part. Only parts $`i,f(i)`$ can supply users, and part $`i`$ must. Hence the distinguished label must supply a mark. All remaining marks lie in that same coordinate of the same array by the deletions. With just one user, it misses a mark there. With two, the user from $`f(i)`$ avoids $`i`$ and so misses a remaining mark.

Greedily add edges while preserving five-clique avoidance. We check which distinctions persist.

* Same-part pairs are blocked by unmarked nonusers in the other three parts. Every word omission is blocked by the user's own pivot and the two remaining marks of its coordinate outside its part.
* For an unmarked nonuser of part $`i`$, the three marks of $`E_{is}`$ block its missing edge to $`z_i`$. For one in a different part $`j`$, use the two marks of $`E_{is}`$ outside $`j`$ and a constant-$`j`$ user in part $`i`$. Thus unmarked nonusers keep distinguishing parts and separating pivots from part vertices. For distinct active $`i,j`$, the same witness also blocks the missing edge between $`z_i`$ and the constant-$`i`$ user of $`j`$, who sees $`z_j`$. It follows that the pivots remain distinct.
* In each part the users remain distinct by the forced word omissions. Each mark has a nonneighbor among the users of another active part of its array. All unmarked vertices see every user outside their part. Two marks of the same label in one array are distinguished by a one-coordinate change, and two in different arrays by a constant word from just one array. For each such test one may choose an active part of the array different from the label of the mark.

Thus all $`h+4\beta m+k`$ users, marks and pivots are single in a maximal graph within budget. Substitution gives the matching lower bound.

## Checks

Run `python3 -I -B check_rank4.py` from this directory. The [checker](check_rank4.py) reuses [the profile generator](check_multi.py) and [the graph checker](check_examples.py). It tested ten graphs with three or four active parts through order 368, including full and restricted word sets. It checked the edge counts, clique avoidance, the exact single sets before and after greedy saturation, all 4,326 prescribed omissions and maximality. For two components with $`m=2`$ it also tested the disjoint counting in (1) over all 2,401 partial identifications of like labels in the two arrays. These are finite checks of ingredients of the written proof.

## Interior coefficients above powers

The [three-part](TRIPLE.md) and [four-part](PAIRS.md) integer counts both extend slightly above a power. Use the corresponding $`H`$ for $`k=3,4`$. For $`(k-1)/4\lt\alpha\lt k/4`$, each formula holds for sufficiently large $`n`$ under the weaker tests

```math
 \left|\log_3(\alpha n/k)-m\right|\le\xi,\qquad
 H\le k\,3^m+\begin{cases}m&k=3,\\2&k=4.\end{cases}
```

Choose $`\xi`$ as before with $`\alpha\xi\lt C/2`$ and $`3^\xi\alpha\lt k/4`$, for $`C=3k/4-\alpha+\alpha\log_3(\alpha/k)>0`$. As in (3) of [MULTI.md](MULTI.md),

```math
        L(\alpha-H/n)=C+\alpha(m-\log_3(\alpha n/k))+O_\alpha(1/L).
```

Thus $`H=\alpha n-\Theta(n/L)`$ and the tests include, for example, $`n=\lfloor k\,3^m/\alpha\rfloor+1`$ for large $`m`$.

For three parts reserve the $`m`$ users with a double omission. For four reserve the two users from the numerical parts of the opposite pairs. Distribute the remaining users as evenly as possible over active parts. Each part then needs at most $`3^m`$ words with one omission per row, including those with extra contacts. Even after adding the reserved users, the strict bound $`\alpha\lt k/4`$ leaves a positive proportion of unused space. The respective constructions therefore give

```math
                   S\ge\frac{B+k\,2^m}{m-1}+\lfloor k/2\rfloor m-O_\alpha(1).
```

This suffices for all the earlier upper bounds. Indeed it gives $`L(\alpha-S/n)\le C+\alpha\xi+O_\alpha(1/L)`$ for rigidity, then $`\Pi\ge k\,2^m-O(m^2)`$ by (4) of [MULTI.md](MULTI.md). Thus [the first-recipient argument](STAR.md#2-a-first-recipient-for-every-pivot) applies. The displayed lower bound also gives the full comparison needed to force two reciprocal pairs with bounded overlap when $`k=4`$. The remaining integer upper bounds use only these structural facts, the lower count and the size estimates above.

For $`m=3`$ the [three-part checker](check_triple.py) at $`\alpha=3/5`$ gives $`H=83,84,85`$ for $`n=192,193,194`$. The [four-part checker](check_pairs.py) at $`\alpha=7/8`$ gives $`H=109,110,111`$ for $`n=161,162,163`$. The middle order meets the capacity with equality in each case. Both scripts test the graphs at the first two orders, and just the arithmetic at the third. These examples do not assume a numerical value of $`\xi`$.
