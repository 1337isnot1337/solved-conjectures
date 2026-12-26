# Circular residue orders and the Fibonacci bound

Place the subset sums of $`q`$ real weights on a circle, with all residues distinct. A directed disjoint pair survives if every common translate by unused coordinates is a directed adjacency. Write $`R(q)`$ for the largest possible number of surviving pairs. The Fibonacci upper bound $`F_{q+2}`$ fails at seven weights. This circular counterexample led to the [eight-weight counterexample to Searles' linear conjecture](../README.md).

For circumference 402 the weights $`(420,35,73,96,143,192)`$ have eighteen surviving classes, seventeen with odd shifts. Appending weight 402 and doubling the circumference to 804 gives 35 classes by the [doubling identity](SEARLES-MORE-EXTRAS.md), exceeding $`F_9=34`$. Direct enumeration of the 128 residues gives the same count.

## A matching lower bound in every dimension

Let $`b=q-1`$, $`N=2^b`$, and $`a=\lfloor N/3\rfloor`$. On the circle of circumference $`N`$ take the binary weights $`1,2,\ldots,2^{b-1}`$ and the remaining weight $`a+1/2`$. The residues are distinct. Start with one extra weight on the unit circle, which has two directed classes of shifts $`a`$ and $`-a-1`$. The [dyadic lifting formula](SEARLES-MORE-EXTRAS.md) gives
```math
r=s(N+a)+s(N+a+1).
```

Starting with $`(s(1),s(2))=(1,1)`$, appending a binary digit to the index prefix takes an adjacent Stern pair $`(u,v)`$ to $`(u,u+v)`$ or $`(u+v,v)`$. The $`b`$ bits of $`a`$ alternate, beginning with zero. This gives consecutive Fibonacci numbers with sum $`F_{b+3}=F_{q+2}`$. In particular, $`R(q)\ge F_{q+2}`$.

## Support restrictions

Every nonempty support $`D`$ has at most one surviving directed pair of each signed-shift parity. Restrict the circle to the subsets of $`D`$. A surviving pair with union $`D`$ remains adjacent there, and complementation within $`D`$ interchanges its endpoints. The reflection $`x\mapsto h_D-x`$ fixes two points of the circle and no vertex. Each fixed point lies in a reflection-invariant gap. An invariant open gap has only one fixed point because the reflection reverses the two endpoints of that gap. Thus there are exactly two invariant gaps, whose endpoints are complementary. If the signed shift of a corresponding oriented pair $`(A,B)`$ is $`d=\lfloor h_B-h_A\rfloor`$, the gap midpoint is $`(h_D-d)/2`$ modulo one. The two midpoints distinguish the two parities. In particular the full support always contributes exactly two classes.

If $`n_j`$ is the number of surviving pairs with exactly $`j`$ unused coordinates, it follows that
```math
n_j\le 2\binom qj,
\qquad
\sum_{j=0}^{q-1}2^j n_j\le 2^q.
```
The second inequality counts adjacencies consumed by the common translates. This is the circular counterpart of the support-counting argument for linear orders in [Chevyrev–Searles–Slinko](https://arxiv.org/abs/1103.3938), Lemma 4.

A deletion proof that budgets $`F_q`$ for the surviving pairs omitting a coordinate and $`F_{q+1}`$ for those using it cannot always find a suitable coordinate. For example, with circumference 65536 and the five weights $`(25272,20049,11658,42495,33429)`$ there are thirteen classes, and the numbers using each coordinate are $`(7,11,11,9,12)`$. The budgets are five and eight, so at a total of thirteen the chosen degree would have to be exactly eight.

## Exact one-coordinate sweeps

The [search](residue_sweep.py) starts from the Fibonacci construction and from random strict orders. Fixing every weight except one, a tie can occur only when the free weight equals a signed sum of fixed weights modulo the circumference. Enumerating the ternary coefficient sums and taking the midpoint of each open interval covers every cyclic order reachable by that coordinate move. The sample points and orbit counts use exact integers.
