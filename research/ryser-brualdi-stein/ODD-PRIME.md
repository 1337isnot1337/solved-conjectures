# Near-transversals through odd prime affine blocks

This extends the ternary construction for [issue 2443](https://github.com/1337isnot1337/solved-conjectures/issues/2443). The block coefficients may vary independently. The base square still needs a near-transversal contained in a 2-plex for the bound to be positive. The unrestricted [Ryser–Brualdi–Stein question](https://www.proofatlas.ai/open-problems/#problem-ryser-brualdi-stein-partial-transversal-conjecture) remains open here.

## Theorem

A line is a row, column or symbol class. A 2-plex meets each line in exactly two cells. For a Latin square $L$ of order $m$, let $N(L)$ count the sets of $`m-1`$ cells meeting each line at most once and contained in at least one 2-plex.

Let $p$ be any odd prime. Replace each line label by a fiber indexed by $`\mathbb F_p`$. Over every base cell $v$ put a block whose fiber coordinates satisfy

```math
\sum_{e\ni v} a_{ve} x_e=t_v,
\qquad a_{ve}\in\mathbb F_p^\times,\qquad t_v\in\mathbb F_p.
```

Here $e$ runs over the three lines of $v$. Each block is Latin because any two coordinates determine the third. For the resulting square $L'$ of order $pm$ we have

```math
N(L')\ \ge\ \min(8,2p)\,p^m N(L).
```

This permits any sequence of such extensions. For $p=3$ all Latin blocks are affine and the bound agrees with the ternary result. For larger primes the affine hypothesis uses the same indexing of a fiber in every block incident to it.

## A slope lemma

Let $G$ be a connected cubic graph whose edges split into three perfect matchings. Over a field of characteristic different from two, prescribe an arbitrary nonzero coefficient $a_{ve}$ at each end of each edge. There exist nonzero values $d_{ve}$ such that

```math
\sum_{e\ni v} a_{ve}d_{ve}=0
\quad\text{at every vertex},\qquad
d_{ve}=\pm d_{we}
\quad\text{on every edge }e=vw.
```

**Pair the vertices.** The first two matchings give disjoint cycles. Call the third matching $F$. Place the vertices of each cycle on its own circle in cyclic order. Pair them on that circle by noncrossing chords, which is possible since the cycles are even. Choose the pairings to minimize the number of circuits in their union with $F$, counting coincident edges as separate copies.

This union is a single circuit. Indeed, if not, some circle meets different circuits, by connectedness of $G$. Take consecutive vertices on it in different circuits. Pair these two together and their former partners together. These new chords do not cross any of the other chords. The chord joining the consecutive vertices cuts off no further vertices. A crossing with the chord joining the former partners would have crossed an old chord, since the two consecutive vertices had no vertex between them. This switch joins the two circuits, contrary to minimality.

**Write the equations around a circle.** Designate one chord on each circle, and number its vertices $`0,\ldots,l-1`$ starting at one endpoint of that chord. Let its other endpoint be $j$. Each of the intervals strictly between these endpoints has a noncrossing pairing within itself.

Let $e_i$ enter vertex $i$, let $e_{i+1}$ leave it, and let $f_i$ be its edge in $F$. There are two names $e_0,e_l$ for the closing edge. We use values $x_i$ on the cycle edges with the same value at both ends except for this closing edge, where $`x_l=\pm x_0`$ suffices. At $f_i$ use $`\epsilon_i z_{f_i}`$ where $`\epsilon_i\in\{1,-1\}`$ is chosen independently at each endpoint. The nonzero value $z_f$ is shared by both ends of $f$. The equation at vertex $i$ becomes

```math
x_{i+1}=u_i x_i+\epsilon_i v_i z_{f_i},
\quad u_i=-a_{i e_i}/a_{i e_{i+1}},
\quad v_i=-a_{i f_i}/a_{i e_{i+1}}.
```

Put $U_0=1$, $`U_{i+1}=u_i U_i`$, $`y_i=x_i/U_i`$ and $`b_i=v_i/U_{i+1}`$. We need a walk with no zero value, satisfying

```math
y_{i+1}=y_i+\epsilon_i b_i z_{f_i},
\qquad y_l=\pm U_l^{-1}y_0.
```

**Set the step sizes.** Delete one designated chord from the single circuit of chords and $F$, leaving a path. At every remaining chord with endpoints $i,h$ on the same circle impose $`b_i z_{f_i}=b_h z_{f_h}`$. Starting with any nonzero value on the first matching edge of the path, these equations determine the remaining $z_f$ successively, all nonzero.

On each circle the two intervals cut out by its designated chord now have the following property. Starting at any nonzero value, we can return to that value across the interval without visiting zero. For the first pair, choose the sign of its first step to avoid zero, which is possible in odd characteristic. Process the nested interval by induction, undo the first step at its partner, and then process the remaining interval. Noncrossing ensures that all subintervals used in this argument are paired internally.

**Close the walk.** Only the two designated steps matter. Write their nonzero sizes as $a,b$ and fix the first sign positive. We need nonzero $y$ and $`y+a`$ with

```math
y+a+\epsilon b=\mu y,\qquad
\epsilon\in\{1,-1\},\qquad \mu\in\{U_l^{-1},-U_l^{-1}\}.
```

If $`U_l\notin\{1,-1\}`$, take $`\mu=U_l^{-1}`$. Choose $`\epsilon b`$ different from both $-a$ and $`-\mu a`$. These two forbidden values are not negatives of each other. Then $`y=(a+\epsilon b)/(\mu-1)`$ works. If $`U_l=\pm1`$ and $`b=\pm a`$, cancel the steps, take $\mu=1$ and choose $y$ outside $`\{0,-a\}`$. In the remaining case take $`\mu=-1`$, $`\epsilon=1`$ and $`y=-(a+b)/2`$. In each case the two internally paired intervals can be inserted without changing the required endpoints. This proves the slope lemma.

## Lifting the selection

Fix a near-transversal $T$ counted by $N(L)$ and choose a containing 2-plex $D$. Its graph has one vertex per cell of $D$, with an edge joining the two vertices on each line. Edges of each type form a perfect matching. Call cells in $T$ red and the others blue. In any component on $2r$ vertices there are at most $r$ red vertices. Exactly one component $G$ has a deficit of one, and all others have deficit zero. This follows by summing the red counts and using $`|T|=m-1`$. In $G$ the three perfect matchings each have one blue-blue edge. All remaining edges of the graph are red-blue.

Outside $G$, take an entire local transversal in each red block and no points in the blue blocks. There are at least $`p^{m-r}`$ ways to do this. Indeed each block splits into $p$ parallel affine transversals by fixing a direction with three nonzero coordinates satisfying the homogeneous block equation. Such a direction exists since the three weighted coordinates can be $`1,1,-2`$.

In $G$ choose slopes $d_{ve}$ as in the lemma. The choice will be specified more closely below when the vertex equations have a dependency. Choose centers $x_{ve}$ satisfying the block equations. Each block then contains the local transversal with parameter $`h\in\mathbb F_p`$ and coordinates

```math
x_{ve}+h d_{ve}\qquad(e\ni v).
```

Set $`s=(p-1)/2`$. In $`\mathbb F_p`$ use the centered interval

```math
S=\{0,1,\ldots,s-1\}-(s-1)/2.
```

It has sum zero, $S=-S$, and both shifts $`S\pm s`$ are disjoint from $S$. Use parameters in $S$ at each blue vertex and in its complement at each red vertex. On every red-blue edge require equal centers. This partitions the fiber indices because the slopes agree up to sign. On a blue-blue edge $e$ order its ends $v,w$ and require

```math
x_{we}-x_{ve}=\delta_e\in\{s d_{we},-s d_{we}\}.
```

This leaves precisely one unused index. The selection therefore misses one row, one column and one symbol in the entire square. Completing each participating local transversal and choosing any local transversal in every empty block over $D$ gives a 2-plex containing it.

## Solving for the centers

Use one center per edge as a variable, adding $\delta_e$ at the second end of each exceptional edge. The matrix $A$ of the equations has a column for each edge with the two nonzero entries $a_{ve},a_{we}$. A left null vector satisfies

```math
\lambda_v a_{ve}=-\lambda_w a_{we}.
```

As $G$ is connected, $A$ has rank $2r$ or $`2r-1`$. In the full rank case the slope lemma applies directly. All eight choices of differences work, with $p^r$ centers for each choice.

In the other case fix a nonzero left null vector $\lambda$, whose entries are all nonzero. In the order row, column, symbol, put $`(\theta_1,\theta_2,\theta_3)=(1,1,-2)`$. For a nonzero scale $c$ use the slopes

```math
d_{ve}=\frac{c\theta_i}{\lambda_v a_{ve}}
\quad\text{for an edge of type }i.
```

They satisfy the required zero sums and are opposite on each edge. Write $`\delta_e=\epsilon_i s d_{we}`$ on the exceptional edge of type $i$. Compatibility of the center equations is equivalent to

```math
sc(\epsilon_1+\epsilon_2-2\epsilon_3)=\sum_v\lambda_v t_v.
```

If the right side is zero, choose $c=1$ and use the two constant sign triples. Otherwise choose $c$ so that $2sc$ is the right side, take $`\epsilon_3=-1`$ and use the two choices with $`\epsilon_1=-\epsilon_2`$. Each choice gives $`p^{r+1}`$ solutions.

The centers are recoverable as the means of the selected indices on each incidence of $G$. Both parameter sets have sum zero and their sizes are nonzero in the field. The differences are therefore recoverable as well. The resulting count in $G$ is at least $`\min(8,2p)p^r`$. Finally the blocks with more than $s$ selected points recover exactly $T$. Multiplication by the outside count and summation over the distinct parents prove the theorem.
