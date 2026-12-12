# Constructions for the twin tradeoff

These examples prove the upper estimates on the minimum number of vertices with twins in [three parts](THREE.md) and [four or more parts](HIGH.md). Keep $`r`$ fixed and take $`n`$ sufficiently large.

## The construction rules

Start with a balanced complete $`r`$-partite core on $`n-H`$ vertices. The $`H=O_r(\log n)`$ outside vertices will be used in separate groups, initially with no edges between groups. Use one unit of cost for $`n/r`$ edges of deficit. For a group on $`h`$ vertices, its cost in units is $`(r-1)h`$ minus the sum over the core parts of the average number of neighbors a core vertex has in the group. For the sum $`V`$ of these costs,

```math
                   D\le nV/r+O_r(\log^2 n).               \tag{1}
```

Indeed $`t_r(n)-t_r(n-H)=(r-1)nH/r+O_r(H^2+1)`$ and each core part has order $`n/r+O_r(\log n)`$. All edges among outside vertices only help the bound.

**Triangles for three parts.** A triangle assigned to the ordered pair $`A,B`$ costs two units. The first part $`A`$ chooses any two labels of the triangle, the second part $`B`$ chooses either the first or the second label, and the remaining part takes just the third label. This gives a ternary coordinate in $`A`$ and a binary coordinate in $`B`$. Clique avoidance and blocking every missing edge to the core hold as in [the threshold construction](https://github.com/1337isnot1337/solved-conjectures/blob/f88295be75745c75d8817dff9e40e5f7991a7632/research/tyomkyn-uzzell-twins/CONSTRUCTIONS.md). These are properties of one triangle using all symbols, so the assignments need not rotate.

**An ordinary binary coordinate for three parts.** Take an outside edge. Part $`A`$ chooses one endpoint, $`B`$ sees both, and the remaining part sees neither. The cost is one. Only one part sees the whole edge, and each endpoint occurs in just two parts. For a missed choice in $`A`$, the other endpoint and a vertex of $`B`$ block the missing adjacency. For the part missing both endpoints use adjacent witnesses from $`A`$ and $`B`$.

**Optional coordinates for any $`r\ge3`$.** Write $`d=r-1`$. A group for part $`A`$ has a pivot $`z_A`$ joined to $`m\ge1`$ disjoint cliques of size $`d`$. Label each clique by the other parts.

* A fraction $`a`$ of $`A`$ uses the pivot. Each such vertex sees it and all labels except one in each clique, giving $`m`$ coordinates with $`d`$ choices each.
* The other vertices of $`A`$ omit the pivot and see every label.
* Each other part $`B`$ misses the pivot and sees all labels except $`B`$ in every clique.

This group has cost

```math
          d(1+dm)-\big(a+(d-a)m+d(d-1)m\big)
                 = d-a+am .                              \tag{2}
```

A clique of labels excludes their namesake parts. A clique containing the pivot can meet just $`A`$ in the core and no user sees all labels of a coordinate. Thus there is no forbidden clique. In $`A`$ a missed label is blocked by the pivot and the other labels. A missed pivot there is blocked by a full clique of labels. In part $`B\ne A`$ the missing label $`B`$ has a core neighbor in every other part. For the missing pivot take the other labels of a coordinate and a user in $`A`$ omitting $`B`$ at that coordinate.

## Words, distinctions and completion

Each part will have a designated set of core vertices to be single. If it has optional coordinates, this set is precisely the users. Give these vertices distinct words on the available coordinates, including a base word and all changes to a single coordinate of that word. In each instance with coordinates the designated set has linear size, so these $`O_r(\log n)`$ prescribed words fit. Inactive vertices in a part use the base word on any ordinary coordinates. An entirely inactive part will have no variable coordinates.

The required words ensure all the preceding witnesses. They also distinguish the labels. An outside label in a triangle varies in its first part, an edge endpoint in its choosing part, and a label in an optional group in its user part. Within a coordinate the choices distinguish its labels. To separate labels of different coordinates, change one of them by a one-coordinate change leaving the other fixed. Each pivot is constant on users in every part, so the variations also separate labels from pivots. Distinct pivots have different nonempty supporting parts. Core vertices are full or empty on each core part and full on exactly $`r-1\ge2`$ parts, which distinguishes them from labels and pivots. The words, parts and pivot membership distinguish the designated vertices from all other core vertices.

All missing pairs incident to the core are blocked, including pairs in the same part by vertices of the other parts. Greedily add edges on the outside preserving clique avoidance until no addition is possible. The graph is now saturated and all distinctions above persist. In particular all outside vertices are single.

## Four or more parts

Use the notation $`d,L,\alpha,k,C`$ from [the lower bound](HIGH.md). Take $`k`$ active parts with one optional group each. Put

```math
 m=\lceil\log_d(\alpha n/k)\rceil,\qquad
 b_n=\frac{\alpha L-kd/r-L^{-1/2}}{m-1}.
```

Make $`\lfloor b_n n/k\rfloor`$ vertices users in each active part. Indeed

```math
       \alpha-b_n
        =\frac{C+\alpha(m-\log_d(\alpha n/k))+L^{-1/2}}{m-1}>0 .
```

Since $`C>0`$, this leaves room even when $`\alpha=k/r`$, and $`d^m\ge\alpha n/k`$ guarantees enough words. The user fraction in each active part is $`rb_n/k+O_r(\log n/n)`$. Equations (1) and (2) give

```math
         D/n\le kd/r+(m-1)b_n+O_r(\log^2 n/n)
             \le \alpha L .
```

We have $`s/n\ge b_n-O_r(1/n)`$. It follows that $`J_n\le C+\alpha+o(1)`$. Taking $`n=\lfloor(k/\alpha)d^j\rfloor`$ for increasing integers $`j`$ makes $`m-\log_d(\alpha n/k)\to0`$ and gives $`J_n\le C+o(1)`$ along this subsequence.

## Three parts away from the jumps

Put $`L_2=\log_2 n`$, $`t=t_c`$ and use $`h,\beta,\lambda`$ as in [the lower bound](THREE.md). At $`t=0`$ take the Turán graph. In the cases below $`t`$ is positive, $`F(t)=3c`$ and $`t`$ is not 2 or 3. Use $`\delta=100/L_2`$. Round a prescribed fraction of a part down to an integral number of vertices.

* For $`0<t\le1+\beta`$, fill parts in order with user fractions totaling $`t-\delta`$, up to one per part. In each used part take $`\lceil L_2\rceil`$ optional coordinates. This costs at most $`(t-\delta)L_2+7`$.
* For $`1+\beta<t<1+h`$, take $`m=\lceil L_2/\lambda\rceil`$ triangles assigned to $`A,B`$. Designate all of $`A`$ and a fraction $`t-1-\delta`$ of $`B`$. Use $`\lceil L_2-m\rceil`$ optional coordinates in $`B`$. The capacities are at least $`n`$ in both parts, and the cost is at most

```math
     2m+2+(t-1-\delta)\lceil L_2-m\rceil
             \le F(t)L_2-(1-1/\lambda)\delta L_2+5.
```

* For $`2<t<2+h`$, use $`\lceil\log_6 n\rceil`$ triangles in each direction between $`A`$ and $`B`$. Designate both parts in full. Give the third part $`\lceil L_2\rceil`$ optional coordinates with a fraction $`t-2-\delta`$ of users. This costs at most $`F(t)L_2-\delta L_2+7`$.

In every case there is positive constant slack in units of cost, enough for (1), and $`s\ge(t/3)n-O(n/\log n)`$.

## Three parts at the jumps

Here the rounding must preserve entire parts. Write $`n=6^j w`$ with $`1\le w<6`$. A two-part block uses two triangles, assigned to $`A,B`$ and $`B,A`$, and costs four. A three-part block uses three triangles assigned cyclically and costs six. Each block multiplies word capacity in each of its designated parts by six.

At $`t=2`$ the budget in units is $`4(j+\log_6 w)`$. Designate all of $`A,B`$.

| Range | Two-part blocks | Extra coordinates | Minimum capacity | Cost |
| --- | --- | --- | --- | --- |
| $`1\le w\le3/2`$ | $`j-1`$ | Triangle from A to B and an ordinary binary choice in B | $`3\cdot6^{j-1}`$ | $`4j-1`$ |
| $`3/2<w\le3`$ | $`j`$ | None | $`6^j`$ | $`4j`$ |
| $`3<w<6`$ | $`j`$ | Triangle from A to B | $`2\cdot6^j`$ | $`4j+2`$ |

At $`t=3`$ the budget is $`6(j+\log_6 w)`$. Designate all three parts.

| Range | Three-part blocks | Extra coordinates | Minimum capacity | Cost |
| --- | --- | --- | --- | --- |
| $`1\le w\le3/2`$ | $`j-1`$ | Triangles from A and B to C | $`3\cdot6^{j-1}`$ | $`6j-2`$ |
| $`3/2<w\le3`$ | $`j`$ | None | $`6^j`$ | $`6j`$ |
| $`3<w<6`$ | $`j`$ | Triangle from A to B and an ordinary binary choice in C | $`2\cdot6^j`$ | $`6j+3`$ |

Each capacity is at least $`n/3`$, exceeding the actual part size for large $`n`$. The slack is bounded below by a positive constant in every row. In particular $`\log_6 3>1/2`$ suffices for the last rows. Thus (1) gives the required deficit, including at the exact jump values. In the last table all vertices are single.
