# Embedding with a prescribed number of spare vertices

[Main proof](PROOF.md) · [Result](README.md) · [Checks and sources](AUDIT.md)

Here we prove the embedding lemma needed in the Lagrangian argument. The proof has no maximum-degree assumption on either hypergraph. The local lemma at the end is a convenient special case of the [Lu–Székely method for random injections](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v14i1r63). We give the argument to specify the constants and the conditional probabilities.

Suppose a uniformly chosen injection of a pattern into a host misses an expected $`m\rho`$ edges. We first map vertices whose incident edges have high total conditional probability of failure. We make their images a clique. To keep adding to that clique we bound how many vertices would complete a missing edge with previously used images. After this step, dropping a small number of heavily constrained images makes the local lemma applicable.

## Statement

Let $`F`$ be a simple $`r`$-graph on $`t`$ vertices with $`m`$ edges, and $`J`$ a simple $`r`$-graph on $`N=t+D\ge4r`$ vertices, where $`D\ge0`$ and $`r\ge2`$. Write $`\rho`$ for the fraction of $`r`$-subsets missing from $`J`$. Set

```math
\varepsilon=\frac1{64r},\qquad
K=\left\lceil\frac{8^r m\rho}{\varepsilon}\right\rceil .
```

**Embedding lemma.** There is an injection mapping every edge of $`F`$ to an edge of $`J`$ if $`m\rho\lt1`$, or if $`m\rho\ge1`$ and

```math
rK\le D,\qquad
(r+1)K\le \frac{N}{4r},\qquad
(8K)^{r-1}\rho\le\frac1{16}. \qquad (1)
```

The first case follows by the union bound. In the rest of this note suppose the second case holds.

## 1. Starting an injection

For a set $`S`$ of at most $`r`$ host vertices let $`p(S)`$ be the fraction of $`r`$-sets containing $`S`$ that are missing edges. In particular $`p(\varnothing)=\rho`$. For $`|S|\lt r`$ we have

```math
\sum_{y\notin S}p(S\cup\{y\})=(N-|S|)p(S). \qquad (2)
```

This follows by choosing the next point of a uniform completion. We use the whole host in this definition, even after mapping some vertices.

For a partial injection $`f:U\to V(J)`$ with image $`B`$, put

```math
p_e=p(f(e\cap U)),\qquad
P=\sum_{e\in F}8^{r-|e\cap U|}p_e,\qquad
Q=\sum_{j=0}^{r-1}(8K)^{r-1-j}
       \sum_{\substack{S\subseteq B\\ |S|=j}}p(S).
```

Initially $`P=8^r m\rho`$ and $`Q=(8K)^{r-1}\rho`$. We will keep $`B`$ a clique and maintain, after $`k`$ steps,

```math
Q\le (1+1/(2K))^k (8K)^{r-1}\rho\le1/8
\quad (0\le k\le K),
```

using $`\exp(1/2)\lt2`$.

If some unmapped vertex $`v`$ has $`\sum_{e\ni v}p_e>\varepsilon`$, let $`P_v`$ be the contribution of those edges to $`P`$. Since each has an unmapped vertex, $`P_v>8\varepsilon`$. We claim we can extend to $`v`$ while $`k\lt K`$, cutting $`P_v`$ by at least half and multiplying $`Q`$ by at most $`1+1/(2K)`$.

Choose $`y`$ uniformly among **all** $`N`$ host vertices. For the two averages below set the new incident contribution and the increment of $`Q`$ to zero in the experiment when $`y\in B`$. Such a choice is excluded separately.

* On each edge through $`v`$, the power of eight decreases by a factor of eight. The expected new $`p_e`$, counted as zero on $`B`$, is at most the old $`p_e`$ by (2) and nonnegativity. Thus the probability that the new incident contribution exceeds $`P_v/2`$ is at most $`1/4`$.
* The new terms of $`Q`$ are the extensions of sets of sizes zero through $`r-2`$ by $`y`$. Each extension has coefficient $`1/(8K)`$ times the previous one. By (2) the expected increment is at most $`Q/(8K)`$, so the probability it exceeds $`Q/(2K)`$ is at most $`1/4`$.
* The probability of a used image is $`k/N\le1/8`$ by (1). The probability that $`y`$ is unused and spoils the clique is at most
  $`\sum_{S\subseteq B,\ |S|=r-1}p(S)\le Q\le1/8`$, by (2) and a union bound.

The sum of these four bounds is less than one. This proves the claim.

Each step leaves the nonincident contributions unchanged and decreases $`P`$ by more than $`4\varepsilon`$. Its initial value is at most $`K\varepsilon`$, and it stays nonnegative. Hence the procedure stops before $`K`$ steps, with

```math
\sum_{e\ni v}p_e\le\varepsilon
\quad\text{for every unmapped vertex }v,\qquad
\sum_{e\in F}p_e\le P\le8^r m\rho . \qquad (3)
```

Every edge entirely in $`U`$ goes to an edge of $`J`$.

## 2. Removing a few candidate images

Choose a uniform injection of the remaining vertices into the unused images. For each edge $`e`$ having $`j\ge1`$ unmapped vertices, make one bad event for each particular injection on these $`j`$ vertices that would complete a missing edge. Such an event specifies $`j`$ distinct images. In a uniform injection with $`M`$ candidate images its probability is $`1/(M)_j`$, where $`(M)_j=M(M-1)\cdots(M-j+1)`$.

Throughout this step, after excluding $`B`$ and deleting at most $`rK`$ further images, the number $`M`$ of available images is still at least the number of unmapped vertices, since $`rK\le D`$. Also

```math
\frac{(M)_j}{(N)_j}
\ge 1-\frac{j(r+1)K}{N-r+1}\ge\frac12
```

by the product bound $`\prod_i(1-a_i)\ge1-\sum_i a_i`$ for $`a_i\in[0,1]`$ and (1). There are at most $`(N-r+j)_j p_e`$ bad assignments for an edge, by the definition of $`p_e`$ before restricting the images. Therefore their total probability is at most $`2p_e`$.

Define the load of a domain vertex or candidate image to be the sum of the probabilities of events mentioning it. Before the additional deletions, (3) bounds each domain load by $`2\varepsilon`$ and the sum of all image loads by $`2r\cdot 8^r m\rho`$. Delete all images with load greater than $`2\varepsilon`$. This deletes at most $`rK`$ images. Recompute for the uniform injection with the reduced set of images. No new assignments have appeared, and each surviving event probability increases by a factor of at most two by the same falling-factorial estimate. Now every load on either side is at most $`4\varepsilon`$.

## 3. Finishing the injection

Join two events if they share any domain vertex or image. The sum of the probabilities of the neighbors of any event is at most $`8r\varepsilon=1/8`$.

Write $`p_A`$ for the probability of an event $`A`$. Given avoidance of any set of nonneighbors of $`A`$ with positive avoidance probability, the conditional probability of $`A`$ is at most $`p_A`$. Here is a coupling proof. Add dummy domain vertices to make a bijection and sample a uniform one. Force the assignments of $`A`$ one by one by swapping the current image at a prescribed vertex with its prescribed image. Each stage is uniform subject to the prescriptions so far, since each resulting bijection has equally many preimages, one for every previously free position of that prescribed image. A nonneighbor already occurring cannot be destroyed. Its domain avoids the prescribed positions, and no position in its domain currently carries a prescribed image. Hence avoiding all the indicated nonneighbors is at most as likely after conditioning on $`A`$. Bayes' rule gives the conditional bound.

For completeness, given avoidance of **any** set of other events, the conditional probability of $`A`$ is at most $`2p_A`$. Prove this by induction on the conditioning set size. Smaller bounds ensure positive avoidance probability at the next size, since $`2p_A\le8\varepsilon\lt1`$ for every event. First condition on avoidance of the nonneighbors in the set. If neighbors remain, the conditional probability of avoiding them all is at least $`1-\sum 2p_B\ge3/4`$ by induction and the union bound, summing over those neighbors $`B`$. Dividing the previous nonneighbor bound by this lower bound proves the step. With no neighbors the first bound suffices. Thus there is positive probability of avoiding all events, as required. $`\square`$
