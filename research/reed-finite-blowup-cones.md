# Reed’s conjecture: finite certificates for all clique substitutions of a fixed quotient

14 December 2026. A structural all-weights reduction, not finite-order verification of the general conjecture. The quotient is arbitrary but fixed; substitution weights are unbounded. Direct written self-audit; no independent review, formal certification, or priority claim.

For a finite Q and a vector k of nonnegative integer clique sizes, let J(k) denote its clique substitution, omitting zero modules. Let χ_k(Q)=χ(J(k)). Equivalently one assigns to each quotient vertex k_i distinct colors and adjacent vertices have disjoint palettes. Taking disjoint palettes for two solutions proves

```
χ_(k+l)(Q) ≤ χ_k(Q)+χ_l(Q).
```

**Theorem.** For each fixed finite Q there is a computable finite set of weighted multicoloring tests equivalent to ordinary Reed's bound holding for every clique substitution of every induced subgraph of Q. There is an analogous finite certificate for the local bound. No bound on the sizes of the clique substitutions being certified is assumed.

**Proof for the ordinary bound.** Work first on a fixed nonempty support S. For positive weights on S, the usual Reed numerator is
```
max_{i∈S} sum_{j∈N_S[i]} k_j
+ max_{K a clique of Q[S]} sum_{j∈K} k_j .
```
Here the first term is Δ(J(k))+1. Select a maximizing vertex and a maximizing clique; each pair cuts out a closed rational cone of nonnegative weights where their displayed sum L(k) is a linear form. Enumerate all such cones for all nonempty S. On a boundary where some weights vanish, keep using the same selected linear form: it may overestimate the actual numerator, since the original maximum-degree term then considers extra zero modules, but it never underestimates it. All clique sums remain correct under deletion of zero-weight vertices.

For one cone C, take a Hilbert basis B of its nonnegative integer points, by Gordan’s lemma. Test χ_h(Q)≤ceil(L(h)/2) for each generator h in B. Also test χ_(h+h')(Q)≤ceil(L(h+h')/2) for every pair of generators whose L values are both odd, allowing h=h'. All these tests are finite graph multicoloring problems. For any integer k in C express k as a sum of generators with multiplicity. Pair its odd-L summands, leaving at most one unpaired. Every resulting block has even L except possibly that one; the linearity on C then makes the sum of their rounded budgets exactly ceil(L(k)/2), not a separate round-up for each odd summand. Color the blocks using disjoint palettes; the tests and subadditivity prove the bound for k. For any actual weight vector use S equal to its exact support, so the resulting L is the true Reed numerator. For necessity, if all the actual clique substitutions satisfy Reed, they satisfy the test budget also on a boundary, where L was only larger. The empty weight vector is itself trivial.

**Budget-cone alternative and the local variant.** There is an even simpler equivalent certificate in one higher dimension: for each C take the Hilbert basis of the cone of pairs (k,t) with k in C, t≥0, and 2t≥L(k). Test only χ_k(Q)≤t on each such generator. Addition inherits both the size and palette inequalities. This formulation needs no separate parity argument. For the local case use instead the single maximum over pairs (i,K), where K is a clique containing i, of
```
sum_{j∈N_S[i]} k_j + sum_{j∈K} k_j .
```
On a positive support this is max_v(deg_J(v)+1+ω_J(v)); on boundary it again only overestimates the true value. Both arguments therefore apply unchanged.

**An explicit search bound in the quotient order.** If Q has q vertices, it is sufficient to test all nonnegative clique-weight vectors with each coordinate at most
```
2 q ceil((2 sqrt(q))^(q−1)).
```
For the ordinary bound one may replace 2 sqrt(q) inside the power by sqrt(q). To prove this, in a support of size s the chamber inequalities have integral coefficients of absolute value at most two (at most one when the ordinary degree and clique maximizers are chosen separately). An extreme ray is the null direction of s−1 independent active rows. Its primitive integer coordinates are at most the maximum absolute cofactor, bounded by Hadamard by (2 sqrt(s))^(s−1), or (sqrt(s))^(s−1) in the ordinary case. This remains valid for a lower-dimensional chamber because a one-dimensional face has active constraints of rank s−1. The s=1 case uses the empty determinant 1. By conic Carathéodory, any chamber point is a nonnegative combination of at most s primitive extreme rays. For an integer point subtract their integer coefficient parts; the remaining vector is integral, remains in the cone, and each coordinate is at most s times the ray bound. Thus the integral vectors inside that box generate every integer point of the cone. The parity argument above needs at most two such generators per test, yielding the displayed quotient-order bound. Tests against the actual Reed numerator imply the possibly weaker chamber tests on their boundaries. This bound is a structural guarantee for each fixed quotient and not a practical complexity claim.

**Simple uniform-ray certificate.** If a fixed Q has r₀=(Δ(Q)+1+ω(Q))/2 and ε=r₀−χ_f(Q)>0, the [compressed rounding bound](https://github.com/1337isnot1337/solved-conjectures/blob/85dc414fc545c7f79146964333dd071ef9f80e42/research/reed-fractional-surplus-rounding.md) proves the ordinary bound for all uniform clique sizes k with kε≥q−1. Thus finitely many smaller sizes suffice for that fixed template. If ε=0, take a common denominator D of an optimal fractional coloring. Exactly D r₀ colors suffice for D-fold coloring, and this number is integral. If the bound is checked for each residue size between 0 and D−1, subadditivity with the D-fold coloring proves it for every size, including the reductions when D=1. The cone proof does not need uniformity or nonzero fractional slack.

**Connection and limits.** A verified local cone certificate for Q supplies the proxy hypothesis in the [module-surplus transfer](https://github.com/1337isnot1337/solved-conjectures/pull/2309). In ordinary uniform substitutions, if Q is connected and noncomplete, proving the bound for all equal clique sizes already implies the bound after replacing each vertex by an identical arbitrary module. These are finite tests for parametric families with a fixed quotient, not a uniform finite reduction of the whole conjecture over quotients of unbounded size. No claim is made that computing the tests is efficient or that they automatically succeed.

**Sources and audit.** The original target is [Reed’s 1998 paper](https://onlinelibrary.wiley.com/doi/10.1002/%28SICI%291097-0118%28199804%2927%3A4%3C177%3A%3AAID-JGT1%3E3.0.CO%3B2-K); local Reed is introduced by King and is discussed in [Chudnovsky–King–Plumettaz–Seymour](https://web.math.princeton.edu/~pds/papers/quasireed/paper.pdf). Gordan’s lemma and effective Hilbert-basis methods are standard, e.g. [Bruns–Ichim](https://www.sciencedirect.com/science/article/pii/S0021869310000979). The new point of the note is the supportwise exact reduction and the treatment of integer rounding, not the Hilbert basis theorem or the subadditivity of weighted coloring. The boundary directions and the possibility of two identical odd generators were checked explicitly. No computation is a theorem premise.
