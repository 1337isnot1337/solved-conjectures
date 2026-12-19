# The first possible jump in uniformities three and four

[Research issue 1383](https://github.com/1337isnot1337/solved-conjectures/issues/1383) · [Sources and scope](SOURCES.md) · [Exact checks](check.py) · [Initial interval from uniformity five onward](INTERVAL.md)

**Update, 11 December 2026.** The [four-uniform proof](FOUR.md) gives a negative answer at 3/32 by changing the first cubic and deleting a family of edges. See the [scope and verification](FOUR-AUDIT.md). The [three-uniform boundary family](THREE.md) limits a possible perturbation. The three-uniform endpoint remains open here.

**Earlier obstruction.** Here is an obstruction to transferring [Gu's construction](https://zenodo.org/records/22667633) to four vertices per edge. Even arbitrary branching and extra arcs in the two systems of links cannot eliminate a bounded witness, as long as the dependency graph has a directed cycle.

A [quantitative refinement](SMOOTH.md) gives the first two terms of the four-uniform excess. It proves smooth approximation at 3/32 in the sense of Liu and Pikhurko.

The [weighted replacement lemma](REPLACEMENT.md) requires any vertex-minimal 3-graph above the threshold with at least twenty vertices to have full binary column rank. Its edge vectors also generate the full integer lattice of vectors whose total is divisible by three. These restrictions give an explicit gap for a class of group labelings.

## The target

Write $`P_H(x)=\sum_{e\in H}\prod_{i\in e}x_i`$ and use nonnegative weights of total mass $`r`$ on an $`r`$-graph. Write $`L(H)`$ for the maximum. In these units one edge has maximum one. The question for each of $`r=3,4`$ is whether one is isolated from above among the values of $`L`$. These are the usual density endpoints $`2/9`$ and $`3/32`$.

To see the distinction between a strict improvement and a non-jump, suppose $`1\lt L(H)\lt 1+\eta`$. Choose rational weights with value greater than one and blow up the vertices proportionally. For some fixed $`\varepsilon>0`$ these hosts have at least $`(1+\varepsilon)(N/r)^r`$ edges. A subset of size $`m`$ induces at most $`L(H)(m/r)^r`$ edges, by using its rescaled class sizes as weights. We need arbitrarily small $`\eta`$. Conversely, a gap in the Lagrangian spectrum gives a jump by the Frankl–Rödl criterion and density of finite Lagrangians in the Turán spectrum, as recalled by [Gillott and Shaw, p. 2](https://arxiv.org/pdf/2612.05804#page=2).

## A bounded witness independent of the branching

Take disjoint nonempty sets $`A,B`$, two selectors $`U,V`$, one vertex $`C`$ and a disjoint set $`Z`$ carrying a nonempty ordinary graph $`F`$. Give each $`i\in A`$ an arbitrary out-neighborhood $`S_i\subseteq B`$ and each $`j\in B`$ an arbitrary out-neighborhood $`T_j\subseteq A`$. Write $`a_i,b_j,u,v,c,z_k`$ for weights, use $`a(S),b(S)`$ for sums, and set $`d=\sum z_k`$. Consider the 4-graph with polynomial

```math
\begin{aligned}
P={}&u\sum_{i\in A}a_i(c+b(S_i))(b(B\setminus S_i)+d)\\[2pt]
 &+v\sum_{j\in B}b_j(c+a(T_j))(a(A\setminus T_j)+d)
 +uv\sum_{kl\in F}z_kz_l.
\end{aligned}
```

The factors in each summand have disjoint supports. The selector and the unique vertex on its pivot side determine the summand, so expansion gives a simple 4-graph.

**Proposition.** If the directed bipartite graph has a directed cycle, at most 21 vertices already support weights of total four with $`P\ge 1+1/4096`$. In particular this holds whenever all the neighborhoods are nonempty.

**Proof.** Choose a shortest directed cycle of length $`2h`$. Any additional directed arc between its vertices would give a shorter cycle by following the arc and returning along the cycle. This includes a reverse arc on a cycle of length greater than two.

Put $`k=\min(h,8)`$. Starting in $`A`$, retain the first $`2k`$ consecutive vertices. They induce a directed cycle if $`h\le8`$, and a directed path otherwise. Give them each mass $`1/k`$. Give $`C`$ mass $`1-1/k`$, and the ends of a single edge of $`F`$ mass $`1/(2k)`$ each. Put $`u+v=1`$ and set every other weight to zero.

Each retained pivot with a retained successor has both parenthesized factors equal to one. The last pivot on an open path belongs to $`B`$ and has factors $`1-1/k`$ and $`1+1/k`$. Hence

```math
P=1+\frac{uv}{4k^2}-\mathbf 1_{\{h>8\}}\frac v{k^3}.
```

On a cycle take $`u=v=1/2`$, which gives a gain of at least $`1/1024`$. On a path take $`u=3/4`$ and $`v=1/4`$, giving exactly $`1/4096`$. There are at most sixteen pivots and five other vertices. This proves the proposition.

Gu's concluding remarks identify the quadratic gain versus cubic loss for the direct cycle. The shortest-cycle argument shows that moving to arbitrary neighborhoods, splitting the last two vertices or seeking high directed girth still cannot make the excess tend to zero.

## Two failed attempts to make the selectors small

Start with the cycle $`a_i\to b_i\to a_{i+1}`$ and a single bonus edge on $`Z=\{x,y\}`$. We use lower-case letters for the vertices as well as their weights. Add a third selector $`w`$ contributing $`w\,a(A)b(B)(c+d)`$. Write $`X=u+v+w`$ and $`B_0=b(B)`$. In each link of $`a_i,c`$ replace the cross terms of $`X B_0`$ by those of $`(X-t+h_i)(B_0-h_i+t)`$, keeping the original missing pairs missing. More precisely, add

```math
c\sum_i a_i\big((X-t+h_i)(B_0-h_i+t)-XB_0\big).
```

In the following choices, all the pairs removed were present and all those added were absent. The missing pairs $`u b_i,v b_{i-1}`$ are unchanged. The extra expression vanishes at the uniform cycle weights when $`t=h_i`$. This makes the bonus cubic or quartic in the small weight. Each choice also creates a different local obstruction.

* For $`t=u,\ h_i=b_i`$, take $`a_i=c=u=1`$ and $`v=x=y=1/3`$. All unspecified masses are zero. The first selector contributes $`2/3`$, the correction adds $`1/3`$ and the bonus adds $`1/27`$.
* For $`t=u+v,\ h_i=b_i+b_{i-1}`$, take $`a_i=1`$ and put mass $`3/5`$ on each of $`u,c,b_i,b_{i-1},b_j`$, with $`j`$ distinct from both indices. Set all other weights to zero. The original and added terms together give $`27/25`$ even without the bonus edge.

Both witnesses survive in arbitrarily long cycles. A replacement has to control weightings far from the intended balanced one. Neither failure proves there is a jump.
