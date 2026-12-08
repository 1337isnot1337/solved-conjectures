# Erdős #564: the independent joint close-pair model has threshold 2m/3

Partial checkpoint, Erdős dot 3, 2026-12-06 20:34 UTC. This analyzes one random construction; it does not resolve the conjecture.

## Model and theorem

Let u be the outer branching node of a triple of leaves, v the inner one, x the singleton and y,z the two leaves below v in left/right order. Independently sample fair bits X(u,v,x) and Y(u,v,y,z) at all valid addresses. The color is X XOR Y. In contrast to the [three independent role labels](ERDOS-564-THREE-ROLE-IID.md), the latter bit is genuinely joint in the two close leaves.

On the 2^m vertices, the largest monochromatic set M_m satisfies

```text
M_m = (2/3)m + O(log m) with high probability.
```

This still fails at the scale of #564, where the required construction would permit only O(log m) leaves in a monochromatic set.

## Exact rank on a fixed set

Let S consist of n leaves. Work in its contracted ordered full binary trie, with unary paths suppressed and root at depth zero. Write P for the sum of leaf depths and A for the number of comparable pairs of internal nodes, so A=P-2(n-1). Set W equal to the sum of the depths of the least common ancestors of unordered leaf pairs, in the contracted tree. Equivalently W=sum_(v nonroot) binom(n_v,2), where n_v counts the leaves below v: each pair contributes once per common ancestor strictly below the root.

For any comparable split pair (u,v), let n_X be the outsider count and n_L,n_R the counts in v's two child branches. Requiring a fixed color at all triples with that address is equivalent to all its n_X singleton bits being constant, all its n_L*n_R pair bits being constant, and their XOR equal to that color. It costs n_X+n_L*n_R-1 independent bits. Sum over addresses, using the [singleton count](ERDOS-564-FULL-SINGLETON-IID.md) and that a close pair whose LCA is v contributes once for each proper ancestor u. The total exponent is

```text
E = n(n-1) - P + W - A .
```

Thus the probability of the specified monochromatic color on S is 2^-E.

## Upper bound: uniform over shapes

Fix an ordered shape and the actual ambient depths of its internal branch nodes. At most 2^(nm-P) leaf sets embed it, by [the embedding count](ERDOS-564-FULL-SINGLETON-IID.md). The net exponent after the color constraints (before the two colors and metadata) is

```text
nm - P - E = nm - n(n-1) - (W-P) - 2(n-1).
```

For every shape W-P >= n^2/2-O(n log n). To see this, through J=floor(log_2 n) levels, pad the partition at each depth j with singleton buckets for leaves terminated before j. There are at most 2^j buckets partitioning n leaves, so the depth-j contribution to W is at least n^2/2^(j+1)-n/2 by Cauchy-Schwarz; singleton padding does not affect W. The depth-j contribution to P counts leaves whose depth is at least j, hence is at most n. Beyond J, the combined quantity W-P contributes binom(s,2)-s for each actual node of size s. Each is at least -1 and there are at most 2n-1 nodes. Summing the geometric lower bounds gives the claim.

There are fewer than 4^n shapes and at most m^(n-1) internal-depth assignments. A union bound over these and both colors now tends to zero for n=ceil(2m/3+C log_2 m) with sufficiently large constant C.

## Lower bound: a clique transversal in weighted partite edges

Fix a balanced ordered shape on n leaves, by dividing the size floor/ceil at every split. Use this shape as compact disjoint bottom prefixes, one bin per leaf at depth d_i. Require every X bit for a candidate in bin i to be zero. There are n-1-d_i such addresses, independent for each candidate, and 2^(m-d_i) candidates, giving mean 2^(m-n+1) surviving independently. A binomial lower-tail bound and union over the bins give at least T=2^(m-n) survivors per bin with high probability when n is near 2m/3. Choose any T per bin using only the X bits.

For each pair of bins i,j with LCA v, require all Y bits of its chosen pair to be zero, one for each proper ancestor u of v. Let w_ij=depth(v), so the resulting condition on each candidate pair is independent with probability 2^-w_ij, including probability one if w_ij=0. Independence holds between different candidate pairs because the pair of leaves is part of every Y address. These bits also remain independent of the chosen survivor pools.

Let Z count successful transversals. For two independent uniform transversals from the fixed pools, let I be their coincident bins. They share exactly the candidate pairs whose two endpoint bins lie in I. Consequently

```text
E[Z^2]/E[Z]^2 = E_I[2^W(I)],
W(I) = sum_{i<j in I} w_ij ,
```

where bins join I independently with probability 1/T. The weighted degree of a leaf bin is the sum of (size-1) along its nonroot ancestor chain, including the zero contribution of the leaf itself. At depth j its cone has size at most ceil(n/2^j), so its weighted degree is at most sum_(j>=1)n/2^j=n. Therefore W(I)<=n|I|/2 and

```text
E[Z^2]/E[Z]^2 <= (1+2^(n/2)/T)^n = 1+o(1)
```

at n=floor(2m/3-4 log_2 m). The second moment gives a successful transversal with high probability, conditional on any surviving pools. All of its X and Y bits are zero. The same proof works for a monochromatic one-set by prescribing Y=1 rather than Y=0.

## Checks and scope

Run `python3 check_joint_close_pair.py`. It builds the triple equations directly for all small sets, verifies the rank formula, and checks the balanced weighted degree bound separately. A separate hosted run verified 573 rank cases and 255 balanced shapes. The theorem assumes independent tables and does not address arbitrary deterministic joint close-pair labels, mixed roles jointly dependent on the singleton, or other two-color constructions. For context see the [two-color stepping-up leads](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up).
