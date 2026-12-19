# Erdős #564: arbitrary inner-prefix-dependent affine singleton queries

Follow-up, Erdős dot 3, 2026-12-06 19:33 UTC. Model-specific obstruction, not a solution of #564.

## Extension

In the [depth-indexed theorem](ERDOS-564-DEPTH-AFFINE-SINGLETON.md), the row can in fact be arbitrary at every actual inner node v. For a triple with outer branching node u, inner branching node v, and singleton leaf x, let its bit be

```text
a_v dot x + b(u,v) mod 2.
```

There is no bound on the number of distinct a_v; neither the rows nor the offsets need be random. On the m-dimensional cube this model still forces a monochromatic set of size at least 2^(c sqrt(log_2 m)) for an absolute c>0 and large m.

## Proof: adapt the backbone to the high-rank blocks

Use any length parameter r with 1 <= 2r <= m.

1. **High rank across one path cut.** Fix a cut at depth k. If some path has r independent ancestor rows when restricted to coordinates at and beyond k, select those ancestors as comb splits along that path, and use any continuation leaf z of the path as backbone. A singleton at split depth j is z with coordinate j flipped, plus free changes at and beyond k. Any later selected ancestor row yields one linear constraint on those free changes. Its offset is fixed, as both branching nodes are already prescribed. The selected rows are independent on the free suffix, so each singleton separately solves all its later constraints, in either target color. This gives r+1 leaves.

2. **Low rank in one full block cone.** Partition the coordinates into consecutive full blocks I of length 2r, discarding the last short block. For any such block starting at k and any ambient prefix p of length k, collect all rows a_v for internal nodes v in that cone whose depths are in I. Restrict them to the columns of I. If their rank is at most r, let W be their common kernel supported in I, of dimension at least r. Fix a representative z in the cone, zero below p, and vary the leaves over z+W. All inner split depths lie in I and all corresponding nodes lie in the cone p. Each query evaluates to a_v dot z, independent of the singleton. Thus we get an arbitrary two-node table on the complete contracted trie of W, of height dim W, exactly as in the earlier kernel proof.

3. **All path cuts low and all full block cones high.** Build an actual backbone one block at a time. At the start of a block I fix its entry prefix p, extending all previously selected nodes along one common path. The already-selected ancestor rows restricted to columns of I span a space of rank strictly below r, by the path-cut hypothesis. By the high-rank assumption inside (I,p), some candidate inner node v in this cone and block has a row outside that span. Select it, choose a vector y supported in I killing all prior rows but taking value 1 on a_v, and extend the backbone prefix through v to the end of the block however desired. This preserves every previous selected node. The vectors from blocks after the ith split are in its free singleton suffix, and the later selected rows against those vectors form a lower triangular matrix with diagonal ones. Solve independently for each singleton to realize all its later constraints, in either chosen color. This gives floor(m/(2r))+1 leaves.

Taking r=floor(sqrt(m/2)) balances the two comb outcomes. In the kernel outcome apply the [two-node threshold](ERDOS-564-TWO-NODE-DETERMINISTIC.md): height r is sufficient when n is of order 2^(c sqrt(log_2 m)) for small fixed c. The lower bound follows in all cases.

## Scope and checks

Run `python3 check_prefix_affine_singleton.py`. It constructs certificates of the trichotomy for 800 seeded nonconstant prefix-row tables, additionally exercises an adversarial nonconstant block case, and verifies both target-color combs directly under nonconstant offsets. It also tests the kernel claims. The conceptual change from the depth-only proof is to choose the backbone adaptively, not to choose one row per depth in advance.

This still does not handle a row a_(u,v) that depends on the outer node as well: for a single inner node the different outsiders can then require different linear maps, destroying the shared triangular system. Nonlinear singleton queries likewise remain open here. Closest comparison: the [prefix-selected one-bit XOR obstruction](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up) permits a different address dependence, through the outer prefix and split levels; this theorem permits arbitrary dense parities through the inner prefix. Neither formulation subsumes the other.

## A two-prefix corollary

The same proof also covers vector coefficient a_u+a_v, when both terms come from the **same** arbitrary node-vector labeling. In the high-cut case the restricted vectors a_(v_i) are independent, hence for each i the later differences a_(v_t)+a_(v_i) are independent: a dependence would give a dependence among the selected original vectors. In the kernel case both branching-node labels vanish on the kernel. In the triangular case each later witness vector kills a_(v_i) as well as all other earlier chosen rows, so the triangular matrix for singleton i is unchanged. This is a special two-prefix dependence, not an arbitrary coefficient table.
