# Sun's disjoint congruence classes problem, three supports

**Unfinished research notes, 12 December 2026.** Author calculations only, no independent review or formalization. [Issue 1771](https://github.com/1337isnot1337/solved-conjectures/issues/1771) has the literature screen and [the projection observation](https://github.com/1337isnot1337/solved-conjectures/issues/1771#issuecomment-7657341979). See the [earlier theorem](../README.md) and [three-prime finite reduction](../three-primes.md). No solution is claimed for the triangle case or the unrestricted problem.

For pairwise disjoint integer progressions, is their number at most the largest pairwise gcd $D$ of their moduli? See [O'Bryant, Conjecture 1 and Lemma 6](https://arxiv.org/pdf/math/0604347). The nonabelian counterexample in issue 231 leaves the integer statement open. This attempt allows arbitrary prime powers but restricts each modulus after clipping to at most two primes. This is narrower than allowing all products of powers of three primes. The [squarefree result](../../few-primes.md) does not itself cover unrestricted exponents.

## Reduction used here

The Chinese remainder theorem models each class as fixing a prefix of base-$`p`$ digits on each prime axis. Two prefixes on the same axis that meet are nested. The mass of a prefix fixing $a$ digits is $1/p^a$. Disjointness is preserved by clipping each prime exponent at the second highest in the family. In particular every single prime power present after clipping is at most $D$.

Take a counterexample within the restriction with the fewest classes. Deleting classes and the usual common-prime division preserve the restriction. The size must be $D+1$. There is no common prime, since grouping by that residue and dividing in each group would bound the original count by $D$. Intersecting supports of size at most two with no common prime must be the three edges of a triangle. Write $X,Y,Z$ for the classes supported on $pq,pr,qr$ respectively.

At least three moduli are divisible by $D$. Otherwise deleting one of the two attaining the largest gcd leaves a smaller counterexample. A prime power $D$ is impossible because among three multiples two would have the same second prime. Thus after relabeling we can write

```math
D=PQ,\qquad P=p^a,\quad Q=q^b,\quad a,b\ge 1.
```

Among multiples of $D$ at most one has extra $p$ and at most one extra $q$. Consequently at least one class has modulus exactly $D$. Its row and column in the $P$ by $Q$ grid must be free of the projections of $Y$ and $Z$, respectively. Moreover the $r$ projections of $Y$ and $Z$ are disjoint. Interchange the two axes if necessary so that the mass $\lambda$ of the $r$ projection of $Y$ is at most one half.

## A projection inequality

For a disjoint two-axis family let $A,B$ be the masses of its two projections. Use a budget $D$ on pairwise gcds and also on the individual prime powers. The single-coordinate bound is $k\le DA$ and symmetrically $k\le DB$. Indeed partition the first projection into maximal members of the list of projected prefixes. In a cell of mass $a$, division by the common prefix gives pair budget $Da$. For at least two members the two-axis bound follows by common-prime division recursively, since pairwise intersecting supports within two axes have a common prime. A singleton costs at most $Da$ too.

For $k\ge2$ the stronger estimate useful here is

```math
 k \lt 2DAB .
```

Inside a maximal first cell of mass $a$, partition by maximal second projections as above. All cells of second mass at least $1/(Da)$ together contribute at most $DaB$. There can be at most one class with second power greater than $Da$. If that class adds to the count outside those cells, it occupies positive extra second mass. Thus the count in the first cell is strictly less than $DaB+1$. When $DaB\ge1$ this is strictly below $2DaB$.

If some first cell has $DaB\lt1$, it contains just one class. There is no second such cell. For any other first cell of mass $c\ge a$, its potential exception with second power greater than $Dc$ would share first factor at least $1/c$ and second factor greater than $Dc$ with the singleton. This is impossible. The total is then strictly below $DAB+1$. Finally $DAB\ge1$ by taking any pair, since their gcd is at least $1/(AB)$.

A further bookkeeping observation is that exceptions contributing an excess over the area budget occur at distinct first-cell sizes. If there are $e\ge2$ such sizes and the first prime is $p$, each of the cells costs at least one in area units by the preceding paragraph. Their geometric spacing implies

```math
 1+p+\cdots+p^{e-1}\le DAB.
```

## Grid bookkeeping in progress

By rearranging whole disjoint maximal prefix cells in decreasing size, one expects to place the $Y$ part of the first axis at the left and the $X$ part at the right. The analogous arrangement separates $Z$ from $X$ on the second axis. This uses the fact that different support types sharing just one prime must be disjoint on that prime. Translating the digit subtrees preserves nesting and the conflicts inside each. There is at most one mixed row and at most one mixed column.

Write $u,v$ for the numbers of rows and columns hit by $Y,Z$ respectively and $m=P-u$, $n=Q-v$ for the free counts. All four are positive. The intended budget for classes outside the strips is $mn$. Classes of $X$ can project onto multiple grid cells. To charge them to cells, group those extending in the $p$ direction by row, divide by $P$ and use the single-coordinate bound on the $q$ projections. A $q$ extension cannot overlap a pure $p$ extension in the grid because they would then meet in both axes. There is at most one double extension. The treatment of this class and the interaction between projected cells need a written audit.

Let $H,V$ count classes in the horizontal and vertical strips with an intersection class assigned just once. The remaining target is

```math
  (uQ-H)+(vP-V)\ \ge\ uv.
```

A block of $s$ whole rows occupied by a maximal broad $Y$ prefix has first factor $P/s$. Its count is strictly below $sQ\lambda+1$, and at most $sQ$. Equality in the latter would require a sharp two-prime configuration after division, despite the missing prime $q$. For vertical blocks the corresponding count is strictly below $sP(1-\lambda)+1$. A vertical block exceeding its area allowance must therefore have $sP\lambda>1$ if it also loses at least one unit by integrality. Such exceptional block sizes are distinct. If $j$ occur, the geometric sum through $q^{j-1}$ is smaller than the sum of the corresponding $sP\lambda$.

In a mixed row, divide by $P$. Suppose $x$ classes from $X$ use that row and avoid the $v$ marked columns, and $y$ from $Y$. The single-coordinate bound suggests $x\le n$ and the occupied first-axis share for $Y$ is at most $1-x/Q$. For $y\ge2$ the projection inequality then gives $y\lt 2(Q-x)\lambda$, provided the individual power hypothesis holds after division. Here the latter must be checked, since the second prime powers can exceed the reduced budget. One can handle a single exceptional power separately, or check the area argument directly when its cell is a singleton. The hoped-for mixed-row saving is at least $v-\max(1,2v\lambda)$. A mixed vertical column has a common additional $q$ after division by $Q$, so its count is at most $q\lfloor P/q\rfloor$. The exact allocation of the double extension matters.

**A failed bound.** An earlier model charged only $Q/p$ classes to the entire mixed row because all classes used another $p$ digit. They may choose different labels of that digit. Division supports $Q/p$ per label, giving only $p\lfloor Q/p\rfloor$ in total. The analogous column bound fails for the same reason. Do not use the first two exploratory models in [probes.js](probes.js) as certificates.

## Remaining inequalities and diagnostics

If $Q\lambda\le n$, an ordinary horizontal block of $s$ rows has fewer than $sn+1$ classes and saves at least $sv$. This suggests isolating just one mixed row. There set $a=Q-x$ and $t=a\lambda$. A candidate proof for the one-row case bounds $y\lt t+e$ where $e$ counts exceptional first sizes, or is replaced by one. For $e\ge2$ the sum through $p^{e-1}$ is at most $t$. If the vertical side has $j$ exceptional broad blocks and $b$ mixed columns, with $b$ zero or one, its saving is at least both $j+b$ and $(v-b)P\lambda-j+b$. Comparing these estimates may eliminate the small cases $P=2,3$. This step has not been certified.

In the complementary range put $T=v\lambda$ and $R=T-n(1-\lambda)>0$. For $u\ge2$ one candidate bound on the horizontal excess over $un$ is the smaller of

```math
 uR+n+K_p(u),\qquad
 (u-1)R+K_p(u-1)+\max(1,2T),
```

when a mixed row occurs. Here $K_p(w)$ is the most distinct powers of $p$ with sum at most $w$. Compare with the vertical estimates above and the base-$`q`$ digit sum of $v-b$, a lower bound on the number of full vertical blocks. If $n\lt q$, every horizontal extension avoiding marked columns needs $q$ power at least $Q$, so there is at most one such extension. For small $\lambda$ the $q$-adic decomposition of $v=Q-n$ can force many small full blocks. Another way to sharpen the estimate is to round the available $r$ mass down to the grid of the largest $r$ power within each block budget before adding its possible exception.

The [diagnostic scripts](probes.js) preserve the exploratory formulas, including loosened bounds, ad hoc cutoffs and floating-point sampling. A hit is a parameter tuple surviving a relaxation. An empty sample has no proof value. In particular the late diagnostics still leave small parameter tuples, including ones with $m=n=1$. No exhaustive computation or completed proof was obtained.

For the unrestricted question, other loose leads are to study the complement of the small cylinders as a Boolean function of multiplicative degree at most $D$, or to project a minimal family onto the $D$ residues. Maximizing the number of modulus-$`D`$ classes suggests a Hall-type critical family for the remaining projections. Replacing the complement of a deficient proper subfamily by free residue classes could increase that number. Neither approach supplied the missing uniform bound. The [existing small-uncovered-set argument](../README.md) explains the obstruction to a direct majority expansion with two small primes.
