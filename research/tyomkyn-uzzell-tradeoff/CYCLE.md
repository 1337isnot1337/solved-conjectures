# An exact interval in every rank from four onward

Here we use the [rigidity lemma](WINDOW.md) to compute the entire integer value in a range with one active part. Besides the core choices, we have to count missing edges among the cliques that provide the coordinates. A directed cycle attains the minimum cost simultaneously between every pair. It also allows further words when the first alphabet has filled up.

Fix $`r\ge4`$, $`d=r-1`$ and $`0<\alpha=c\log_2 d\le1/r`$. Write $`L=\log_d n`$ and $`D_*=\lfloor\alpha nL\rfloor`$. For an integer $`m`$ define

```math
       H=\left\lfloor
       \frac{D_*-t_r(n)+t_r(n-1)+dm-d\binom m2}{m-1}
       \right\rfloor .
```

**Theorem.** There is $`\xi>0`$ depending on $`r,\alpha`$ such that for all sufficiently large $`n`$ satisfying

```math
         |\log_d(\alpha n)-m|\le\xi,\qquad
                    H\le d^m+\binom{m+d-2}{d-2},                  \tag{1}
```

the minimum number of vertices having twins is exactly

```math
                       T_r(n,c)=n-1-dm-H .                       \tag{2}
```

In particular (1) holds throughout the intervals $`d^{m-\xi}\le\alpha n\le d^m`$ for large $`m`$, after decreasing $`\xi`$ if needed. These are intervals of positive relative width. The second test in (1) also permits some orders above a power.

## 1. The cycle construction

Use one pivot $`z`$ and balance the remaining $`n-1`$ vertices among parts numbered $`0,1,\ldots,d`$. Part $`0`$ is the active part. Mark $`m`$ vertices in each other part, numbered $`1,\ldots,m`$. Write $`e_{sa}`$ for the $`s`$th marked vertex of part $`a`$, so

```math
                E_s=\{e_{sa}:1\le a\le d\}
```

is the $`s`$th coordinate clique. Let $`P=\min(H,d^m)`$, $`Q=H-P`$. Choose $`P`$ ordinary users in part zero and $`Q`$ further users in part $`d`$ outside the marked vertices. Join $`z`$ precisely to the marked vertices and the users.

For the size checks, with $`C=d/r-\alpha+\alpha\log_d\alpha>0`$ we have uniformly near the powers

```math
            L\big(\alpha-(1+dm+H)/n\big)
                 = C+\alpha(m-\log_d(\alpha n))+O(1/L).          \tag{3}
```

This follows by expanding $`H`$ using $`t_r(n)-t_r(n-1)=dn/r+O(1)`$. Choose $`\xi`$ small so the right side is bounded away from zero. It follows that all counts fit, $`H=\alpha n-\Theta(n/L)`$ and the number $`Q`$ is at most polynomial in $`L`$ by (1). Also $`H<d^m`$ whenever $`\alpha n\le d^m`$.

Start with all cross edges between the parts. Delete exactly the following.

* For each $`s<t`$, delete the $`d`$ pairs $`e_{sa}e_{t,a+1}`$, where $`a+1`$ is interpreted cyclically from $`1`$ through $`d`$.
* Assign distinct words of length $`m`$ over $`\{1,\ldots,d\}`$ to ordinary users. Include a base word and all one-coordinate changes. At each $`s`$ delete the edge to the marked vertex of the indicated label in $`E_s`$.
* Assign to the $`Q`$ further users distinct **nonincreasing** words of length $`m`$ over $`\{1,\ldots,d-1\}`$. The multiplicities of their letters determine such words uniquely, giving $`\binom{m+d-2}{d-2}`$ possibilities. Again delete the edge to the indicated label in each $`E_s`$.

The deficit now equals

```math
       t_r(n)-t_r(n-1)-dm+d\binom m2+(m-1)H\le D_* .
```

**Clique avoidance.** A forbidden clique must contain $`z`$ and one vertex of each part, including an ordinary user in part zero. A clique of marked vertices containing all $`d`$ labels lies in one $`E_s`$. Otherwise the labels chosen from the earliest coordinate form a nonempty proper subset, and a cyclic successor leaves it, giving a deleted pair. An ordinary user never sees such a clique in full.

The only remaining possibility uses a further user in part $`d`$, and marked vertices with labels $`1,\ldots,d-1`$. If these form a clique with one another, their coordinate indices satisfy $`s_1\ge s_2\ge\cdots\ge s_{d-1}`$ by the deleted pairs. For the user's word $`w`$ the map $`a\mapsto w_{s_a}`$ is nondecreasing on the finite chain $`\{1,\ldots,d-1\}`$. It has a fixed point, as one sees by iterating from one. Therefore the user misses one of those marked vertices.

**Distinctions and saturation.** Call the unmarked vertices in the parts the core. It is complete between parts. A missed marked vertex in a user's word is blocked for an ordinary user by $`z`$ and the rest of its coordinate. For a further user, use $`z`$, the remaining $`d-2`$ labels in that coordinate different from $`d`$ and an ordinary user omitting label $`d`$ there. A nonuser in part zero has a full marked coordinate to block its missing pivot. A nonuser of label $`a\ne0`$ uses the other labels in a marked coordinate and an ordinary user omitting $`a`$ in that coordinate. For a missing pair in a part incident to the core use a neighbor of both in each other core part. These exist by the prescribed ordinary words and the spare nonusers in part $`d`$.

Thus we may saturate outside the core. All marked vertices have different and partial adjacencies on the ordinary users by the word choices. The pivot sees some but not all of part zero's core, and differs there from every marked vertex because it sees all ordinary users. Core vertices are full or empty on each core part. Users in any one part are distinguished by their words and by pivot adjacency from the nonusers. Thus there are at least $`1+dm+H`$ singles, and these distinctions persist.

## 2. Why fewer missing edges cannot suffice

For a maximizing graph the construction and (3) give $`J_n\le C+\alpha\xi+O(1/L)`$. Decrease $`\xi`$ so the [rigidity lemma](WINDOW.md) applies. Let $`z`$ be its only pivot, rename the active part zero, and use $`E_1,\ldots,E_m`$ for its disjoint cliques. Extend each core part by the vertices outside the core and pivot with that label. By the lemma, $`G-z`$ is now $`r`$-partite. Each part has size $`n/r+o(n/L)`$ by the core estimates.

Call every neighbor of $`z`$ outside the $`dm`$ marked vertices a user and write $`h`$ for the number of these users. Count the missing cross edges in $`G-z`$.

* Between $`E_s`$ and $`E_t`$ for $`s<t`$, each vertex of $`E_s`$ misses at least one vertex of $`E_t`$ of a different label. Otherwise that vertex together with the other labels in $`E_t`$ is a new $`d`$-clique of marked vertices. The ordinary class of the lemma would see it since the only minimal unseen cliques there are the individual $`E_j`$. Together with $`z`$ this would give a forbidden clique. This forces $`d\binom m2`$ missing pairs.
* Each user in part zero misses at least one vertex in each $`E_s`$ to avoid a forbidden clique with $`z`$. Each user in a different part $`a`$ misses at least one member of $`E_s`$ of label other than $`a`$. Indeed it sees every ordinary single in the core of part zero. For a core user this follows from completeness, and for a user outside the core it follows from the lemma since the user is unmarked. Some such ordinary single sees all of $`E_s`$ except its member of label $`a`$. If the user also saw all those $`d-1`$ vertices, they and the two users and pivot would form a forbidden clique. This accounts for $`mh`$ more missing pairs.

Consequently

```math
       e(G)\le t_r(n-1)+dm+h-d\binom m2-mh,
```

giving $`h\le H`$. Any vertex missing the pivot must see every vertex in all other parts. Otherwise a common $`d`$-clique for such a missing pair would need to fit into just $`r-2`$ other parts. In each part there are at least two vertices missing the pivot because its size is $`n/r+o(n/L)`$ and $`dm+h\le\alpha n-\Theta(n/L)`$ by (3). These vertices are twins. Thus $`S\le1+dm+H`$, proving (2).
