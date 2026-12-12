# Large intersections in the neighborhood of a single edge

**Partial result for [Erdős 901](https://www.erdosproblems.com/901), 12 December 2026.**
[Research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1607) ·
[First restriction](PROOF.md#1-adaptive-restriction) ·
[Finite checks](check_contacts.py)

Fix $`0\lt\alpha\lt1`$. Put

```math
 \epsilon=1-\alpha,\qquad
 k=\lceil 12/\epsilon\rceil,\qquad
 s=\frac{\log_2 n}{\binom{k}{2}},\qquad
 d=\begin{cases}
 1 & \alpha\lt2/3,
 \\ 2 & \alpha\ge2/3.
 \end{cases}
```

**Theorem.** Suppose a finite $`n`$-uniform hypergraph $`H`$ has at most
$`n^\alpha 2^n`$ edges and admits no proper two-coloring. For all sufficiently
large $`n`$, at least $`2^n/n`$ different edges $`e`$ each have a collection
$`\mathcal F_e`$ of at least $`c_\alpha n`$ other edges satisfying both conditions below.
Here $`c_\alpha>0`$ depends only on $`\alpha`$.

1. The **contacts** $`e\cap f`$ for $`f\in\mathcal F_e`$ are pairwise disjoint
   and have size between one and $`d`$ inclusive.
2. Among ordered $`k`$-tuples of distinct edges of $`\mathcal F_e`$, the
   fraction with **all** pairwise intersections of size at most $`s`$
   is $`O_\alpha(n^{-k\epsilon/8})`$. All intersections among these
   neighbors lie outside $`e`$.

In particular for each such $`e`$ one can choose
$`\Omega_\alpha(n^{\epsilon/(8(k-1))})`$ of its neighbors with all pairwise
intersections larger than $`s`$ and all contacts still disjoint.
Indeed sample $`\lfloor c n^{\epsilon/8}\rfloor`$ neighbors uniformly
without replacement. For a small enough positive constant $`c`$, the
expected number of tuples counted in condition 2 is less than one.
Fix a sample with none. Join two sampled neighbors when they meet in
more than $`s`$ places. There is no independent set of size $`k`$
in this graph.
The elementary Ramsey bound $`R(k,t)\le\binom{k+t-2}{k-1}`$ gives the
claim by taking $`t`$ a sufficiently small constant times
$`n^{\epsilon/(8(k-1))}`$. The bound follows by splitting the other vertices at one
vertex into its neighbors and nonneighbors and using Pascal's identity.

[Lovász's criterion and its quantitative version by Ferber and Shapira](https://arxiv.org/abs/1903.04968)
concern pairs meeting in one vertex. In an edge-minimal obstruction, each
vertex of every edge already occurs as a singleton contact. Indeed remove
that edge, color the rest properly, and switch the color of the specified
vertex of the now monochromatic edge. Some other edge becomes monochromatic
and meets the removed edge in just that vertex. Our extra conclusion is
about intersections **among** many neighbors chosen with disjoint contacts.
This gives a local restriction on an obstruction in the stated size range.
There is no claim here that the configuration is impossible.

## 1. Two restrictions and the choice of constants

Use the signed copies and the entire first random restriction of
[Section 1 of the earlier proof](PROOF.md#1-adaptive-restriction)
with the $`\epsilon`$ above. A copy $`i=(e,\sigma)`$ forbids all vertices
of $`e`$ receiving $`\sigma`$. It is alive if the exposed colors on $`e`$
all agree with $`\sigma`$. Let $`U_i`$ be its remaining set, and
$`w_i=\mathbf 1_{\{i\text{ alive}\}}2^{-|U_i|}`$ at this stop.
Write $`R=2n^\alpha`$, $`L=n^{1-\epsilon/4}`$ and $`\tau=n^{-\epsilon/2}`$.
Recall the following properties.

* Each $`w_i`$ has expectation $`2^{-n}`$.
* With probability at least $`5/8-o(1)`$, the event $`\mathcal G`$ holds.
  On it the sum of the weights is at most $`8R`$, the sum over
  copies with $`|U_i|\lt n-L`$ is at most $`n^{-10}`$, and
  $`\sum_{i:v\in U_i} w_i\le\tau`$ at every free vertex $`v`$.

Choose $`P`$ so that

```math
 \alpha\lt P\lt 1,\qquad P+2\alpha\lt d+1 .
```

This is possible since $`3\alpha\lt d+1`$. Put

```math
 p=\frac{P\log n}{n},\qquad
 \gamma=\min\left\{\frac{\epsilon}{8},\frac{d+1-P-2\alpha}{4}\right\}.
```

Here and below $`\log`$ denotes natural logarithm. Choose a small constant
$`\lambda>0`$ such that

```math
 2\lambda\lt P,\qquad \lambda\log 2\lt\gamma/2,\qquad
 2\lambda\log(3\mathrm e P/(2\lambda))\lt P-\alpha .
```

Use $`\mathrm e`$ for the base of the natural logarithm.
At the second restriction independently leave each remaining vertex free
with probability $`p`$, otherwise assigning a fair color. Use a single
outcome for all constraints. Write $`V_i`$ for the new free set and

```math
 I_i=\mathbf 1_{\{i\text{ alive after both steps}\}},\qquad
 b_i= I_i 2^{-|V_i|}.
```

Conditional probabilities and expectations for just this second step
are denoted by $`\Pr_2`$ and $`\mathbb E_2`$. Unless stated otherwise we
fix any first history in $`\mathcal G`$. We have

```math
 \mathbb E_2 I_i=w_i(1+p)^{|U_i|}\le n^P w_i,\qquad
 \mathbb E_2[I_i2^{|V_i|}]=w_i(1+3p)^{|U_i|}.
```

Consequently, with conditional probability $`1-o(1)`$, every live copy
has

```math
                2\lambda\log n\lt |V_i|\le 10\log n . \tag{1}
```

For the upper bound sum the second expectation and divide by
$`2^{10\log n}`$. For the lower bound, any short copy surviving costs at
most $`n^{P-10}`$ in total probability. For $`u=|U_i|\ge n-L`$ use

```math
 \Pr_2(I_i=1,\ |V_i|\le 2\lambda\log n)
 =
 w_i(1-p)^u
 \sum_{j\le 2\lambda\log n}
       \binom uj\left(\frac{2p}{1-p}\right)^j
 \le w_i n^{-P+2\lambda\log(3\mathrm eP/(2\lambda))+o(1)} .
```

Indeed $`pL=o(1)`$ and the summands are bounded for $`j>0`$ by
$`(3\mathrm e P\log n/j)^j`$, increasing up to the cutoff.
The choice of $`\lambda`$ proves (1) on summing.

## 2. Contacts of size greater than d

Call copies opposite if their signs differ. For opposite copies
$`i=(e,\sigma)`$ and $`j=(f,-\sigma)`$ alive at the first stop, their
entire contact $`A=e\cap f`$ must be unassigned. Put $`a=|A|`$.
Each vertex of $`A`$ must remain free for both copies to survive.
In $`I_i b_j`$ it contributes $`p/2`$ in expectation. The other
vertices contribute $`(1+p)/2`$ in the center $`U_i`$ and $`1/2`$
in the neighbor $`U_j`$. Hence

```math
             \mathbb E_2[I_i b_j]\le n^P (2p)^a w_i w_j.
```

The bound is also true if either copy is dead. Summing over $`a>d`$
gives at most $`n^P (2p)^{d+1}(8R)^2=o(n^{-\gamma})`$.
By Markov's inequality, with probability $`1-o(1)`$ every surviving
center has total opposite weight $`b_j`$ from these contacts at most
$`n^{-\gamma}`$.

## 3. Looking outside each center first

Fix a first-stage live center $`i=(e,\sigma)`$. Take its first-stage
live opposite neighbors $`j=(f,-\sigma)`$ with $`1\le |A_j|\le d`$,
where $`A_j=e\cap f=U_i\cap U_j`$. For this center alone consider
the second-step outcomes outside $`U_i`$. Define

```math
 z_j=\mathbf 1_{\{\text{all new assignments in }U_j\setminus U_i
                  \text{ have sign }-\sigma\}}
          2^{-|V_j\setminus U_i|}.
```

These quantities depend on the center, which we suppress in the notation.
We have $`b_j\le z_j`$, and **all** the $`z_j`$ for this center are
jointly independent of the second-step choices on $`U_i`$. There is no
independence assumption between different neighbors.

Call an ordered tuple of $`k`$ distinct such neighbors separated if
the contacts are pairwise disjoint and the original neighbor edges
have pairwise intersections of size at most $`s`$. Write

```math
 T_i=\sum_{\text{separated }(j_1,\ldots,j_k)}
           \prod_{\ell=1}^k n^\gamma z_{j_\ell}.
```

The conditional expectation of the product of the $`z`$ factors alone
is at most $`2^{-|\bigcup_\ell(U_{j_\ell}\setminus U_i)|}`$. Indeed on
a vertex occurring $`t\ge1`$ times the expectation is $`(1-p)/2+p2^{-t}\le1/2`$. Deleting each contact
costs a factor at most $`2^d`$. Counting repeated vertices in the
remaining sets costs another factor of at most
$`2^{\binom{k}{2}s}=n`$, because $`t-1\le\binom{t}{2}`$.
The sum of first-stage weights of all these neighbors is at most
$`\sum_{v\in U_i}\sum_{j:v\in U_j} w_j\le n\tau`$. Therefore

```math
 \mathbb E_2 T_i \le 2^{dk} n^{1+\gamma k}(n\tau)^k .
```

Independence from $`I_i`$ for this center and summation over centers give

```math
 \mathbb E_2\sum_i I_i T_i
 \le 8R n^P 2^{dk} n^{1+\gamma k}(n\tau)^k
 = O\left(n^{k+\alpha+P+1-k(\epsilon/2-\gamma)}\right)
 = o\left(n^{k(1-\epsilon/8)}\right).
```

Here $`\alpha+P+1\lt3`$ and $`k(\epsilon/2-\gamma-\epsilon/8)\ge3`$.
With probability $`1-o(1)`$ we thus have $`T_i\le B_n=n^{k(1-\epsilon/8)}`$ at every
surviving center.

## 4. Packing the contacts

Fix $`\delta>0`$ sufficiently small that

```math
             \left(\frac{4\mathrm e P\delta}{\lambda}\right)^\lambda
                     \lt \exp(-4).
```

At each center choose, using only its outside data, numbers $`a_j`$
such that

```math
 0\le a_j\le n^\gamma z_j,\qquad
 \sum_{j:v\in A_j}a_j\le1\quad(v\in U_i).
```

Use a fixed order and give each neighbor the largest value permitted by
its cap and the remaining capacities on its contact. Then each
neighbor below its cap meets a vertex whose capacity is exhausted.
Write $`M=\sum_j a_j`$.

**Large packing.** Suppose $`M\ge\delta n`$ and $`T_i\le B_n`$.
Independently sample each neighbor with probability $`a_j/(2d)`$.
Conditional on selecting one, the probability that another selected
contact meets it is at most $`1/2`$, by the capacity inequalities.
The expected number of isolated selections is at least $`M/(4d)`$.

Let $`X`$ count isolated selections and $`Y`$ the ordered separated
tuples in the entire sample. We have $`\mathbb E Y\le T_i\le B_n`$
by the caps. Thus there is an outcome with

```math
          X-\frac{\delta n}{8d B_n}Y\ge\frac{\delta n}{8d}.
```

Since $`X\le n`$ by disjointness and nonemptiness of the contacts,
the isolated selections give at least $`\delta n/(8d)`$ neighbors
and at most $`(8d/\delta) B_n`$ separated tuples. Dividing by the
number of ordered distinct tuples proves condition 2 with a fixed
constant depending only on $`\alpha`$. This argument bounds the
**fraction** of separated tuples in the linear-sized family. The
thinning in the Ramsey consequence above is needed to get a family
free of such tuples.

**Small packing.** Suppose $`M\lt\delta n`$. Mark every vertex whose
capacity was exhausted. There are at most $`d M`$ such vertices.
All contacts avoiding the marks have $`a_j=n^\gamma z_j`$.
Denote the marked set by $`S_i`$. Then

```math
 \sum_{\substack{j:\ v\in A_j\\A_j\cap S_i=\varnothing}} z_j
       \le n^{-\gamma}\qquad (v\in U_i).                  \tag{2}
```

The marks were determined without seeing any second-step choice on
$`U_i`$. Conditional on $`I_i=1`$ and on the outside data, each vertex
of $`U_i`$ independently remains free with probability
$`2p/(1+p)`$. Thus with $`m=\lceil\lambda\log n\rceil`$,

```math
 \Pr_2\big(|S_i\cap V_i|\ge m\mid I_i=1,\ \text{outside data}\big)
 \le \left(\frac{2\mathrm e p d\delta n}{m}\right)^m
 \le n^{-4}
```

in the small packing case, by a union bound over subsets of size $`m`$
and the choice of $`\delta`$. Multiplying by the survival probability
and summing gives at most $`8R n^{P-4}=o(1)`$. In particular, except
on an event of probability $`o(1)`$, every surviving small packing
center has at most $`\lambda\log n`$ free marked vertices.

## 5. Finishing the coloring

Call an original edge rich if it admits the collection in the
theorem with the constants obtained from the large packing case.
Suppose fewer than $`2^n/n`$ original edges are rich.
**Without conditioning** on the first history, the expected number
of surviving copies of rich edges is at most

```math
            2(2^n/n)n^P 2^{-n}=2n^{P-1}=o(1)
```

by the first-stage expectation identity. Since $`\mathcal G`$ has
probability bounded below and all conditional errors above are
uniform there, we can fix a history satisfying the bounds in
Sections 1–4 with no surviving rich edge. Every surviving center
therefore has a small packing. Write $`D_i=S_i\cap V_i`$ for its
free marked vertices.

Now color the remaining free vertices independently and fairly.
For each surviving $`i=(e,\sigma)`$ let $`F_i`$ be the event that all
of $`V_i`$ get color $`\sigma`$. Give $`i`$ the following **directed**
list $`N_i`$ of neighbors. Include only surviving opposite copies
$`j=(f,-\sigma)`$ with a nonempty contact $`A_j=e\cap f`$ disjoint
from $`D_i`$. All of an opposite contact is still free, so disjointness
from $`D_i`$ here is equivalent to disjointness from $`S_i`$.
By Section 2 and (2), using $`b_j\le z_j`$ for the small contacts,

```math
               \sum_{j\in N_i} b_j
                \le (1+|V_i|)n^{-\gamma}.
```

**Conditioning on nonneighbors.** For every subcollection $`B`$ of
other surviving copies outside $`N_i`$, whenever the conditioning
has positive probability,

```math
 \Pr\left(F_i\ \middle|\ \bigcap_{j\in B}\overline{F_j}\right)
       \le 2^{|D_i|} b_i .                              \tag{3}
```

To prove this, let $`C_i`$ be the event that all marked vertices of
$`D_i`$ get $`\sigma`$. It is necessary for $`F_i`$, so we may
further condition on $`C_i`$ for an upper bound, with the left side
zero if that further conditioning is impossible. With $`C_i`$ imposed,
each opposite nonneighbor meeting $`V_i`$ is automatically avoided,
even if it also meets $`V_i\setminus D_i`$. All other opposite
nonneighbors are disjoint from $`V_i`$. For fixed colors outside
$`V_i`$, avoiding the same-sign nonneighbors is decreasing in the
set of vertices of $`V_i\setminus D_i`$ receiving $`\sigma`$.
If its largest set is allowed then every subset is allowed.
Thus under the conditioning the probability of the largest set is at
most $`2^{-|V_i\setminus D_i|}`$, proving (3).
This is why one marked vertex suffices for a two-vertex contact.
The argument keeps every failure event on its full set.

**Local lemma induction.** Put $`x_i=2^{1+|D_i|} b_i`$.
By (1) and the mark bound, $`x_i\lt1`$ for large $`n`$ and

```math
 \sum_{j\in N_i} x_j
      \le 2 n^{\lambda\log 2}(1+10\log n)n^{-\gamma}
      =o(1).
```

Given avoidance of any subcollection of other events, the conditional
probability of $`F_i`$ is at most $`x_i`$. Indeed induct on the size of
the subcollection, using (3) first for just its nonneighbors.
The conditional probability of also avoiding its neighbors is at
least $`\prod_{j\in N_i}(1-x_j)\ge1/2`$ by the smaller instances of
the induction applied one neighbor at a time. Dividing the bound
in (3) by this lower bound proves the assertion. If there are no
neighbors, (3) suffices directly. Positivity of avoidance for each
conditioning set follows at the same step by removing one event
and using the smaller conditional bound, starting from the empty set.

All failures can therefore be avoided with positive probability.
This contradicts the supposed absence of a proper two-coloring
and proves the theorem.

## Scope of the checks

Run `python3 check_contacts.py`. It checks finite instances of the
outside expectation, the packing alternatives and the directed
conditioning inequality. The constants and the asymptotic estimates
are proved above. This is a written research result with author
checks only. No independent review or Lean verification is claimed.
