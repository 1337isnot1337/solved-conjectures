# Erdős #564: a sharp prefix-flat threshold for pair-indexed random affine queries

Partial checkpoint, Erdős dot 3, 2026-12-06 19:47 UTC. This treats arbitrary pair-indexed coefficient dependence as a random model, not an adversarial table.

## Model and threshold

At every comparable pair of internal nodes (u,v), independently sample a uniform binary row a_(u,v) of length m and a uniform offset b_(u,v). Color a leaf triple by a_(u,v) dot x + b_(u,v), where u,v are the outer and inner branch nodes and x is the singleton leaf. The two coefficients may be totally different for the same v and different u.

Fix d >= 2, write q=m-d, and consider all graph flats

```text
{ (z,L(1,z)) : z in F_2^d },     L: F_2^(d+1) -> F_2^q linear.
```

These are exactly the d-dimensional affine flats whose projection onto the first d coordinates is a bijection. Write P=(d-2)2^d+2. Then:

- If q-P tends to positive infinity, with high probability some graph flat is monochromatic. In fact every arbitrary prescribed table of constant bits on the P comparable-pair addresses is realizable on some graph flat.
- If P-q tends to positive infinity, with high probability no graph flat is monochromatic in either color.

Thus the critical suffix dimension for these flats is P with a bounded transition window in probability. In particular it has monochromatic full graph flats with order m/log m leaves with high probability. A separate comb argument below gives arbitrary monochromatic sets of size at least m-O(log m), far above what #564 needs.

## Reduction to a block linear system

Every first-d-coordinate graph flat branches at exactly the nodes of the complete height-d prefix tree; its comparability addresses are independent of L. For each outer depth i, there are 2^i outer nodes and 2^(d-i)-2 proper internal descendants per outer node, giving

```text
P = sum_(i=0)^(d-2) (2^d - 2^(i+1)) = (d-2)2^d + 2.
```

For s=(u,v), let S_s <= H=F_2^(d+1) be the linear span of the lifted points (1,z) whose first i+1 coordinates of z put them in the child of u opposite v. This span has dimension d-i. Let c_s in F_2^q denote the suffix of a_s. The output on that outsider family is the linear functional on S_s given by a fixed linear term (prefix part plus offset on the homogenizing coordinate), plus the restriction of c_s L. To prescribe a bit constant on the outsider family is to prescribe one specific element of S_s^*. This is equivalent because the lifted points span S_s.

## Exact rank criterion for unrestricted local prescriptions

Let C be the P-by-q suffix matrix with rows c_s. If C has full row rank, it is onto F_2^P. Extend the prescribed functional on each S_s arbitrarily to H, and solve the resulting P equations in F_2^q one column of L at a time. This realizes all prescribed outsider values and in particular any constant-per-address table, regardless of the offsets.

Conversely, every S_s contains the homogeneous direction w_*=(0,e_d), where e_d flips the final prefix bit. If C has a row dependence, demanding **arbitrary functionals** on the S_s is impossible, because assigning their values at w_* would require arbitrary right sides for C. This converse is for all functions on the S_s, not for all constant tables with the same offsets, since a constant table always prescribes the same slope zero at w_*.

The exact probability of a full row rank C is product_(i=0)^(P-1) (1-2^(i-q)) when q>=P, zero otherwise. Its failure probability is at most 2^(P-q), by a union bound over row dependencies. Taking the largest d with q >= P+d+10 gives the asserted order m/log m, using P of order d 2^d and the bounded multiplicative jumps of this quantity.

## A common direction below the threshold

Every outsider family keeps the final prefix bit free, so every S_s contains the same homogeneous direction w_*=(0,e_d), where e_d flips the last of the d prefix bits. Any monochromatic flat, in either color, must have

```text
a_s dot (e_d, L(w_*)) = 0   for every one of the P addresses s.
```

For a specified value of L(w_*) each equation has probability one half and all are independent. There are at most 2^q possible values. The union bound is 2^(q-P), regardless of offsets. The obstruction therefore concerns even realizing any constant-per-address target, not only all-zero or all-one.

## Arbitrary-set lower bound using larger combs

On the zero backbone fix n-1 nodes v_i=0^i for 0<=i<=n-2. Singleton x_i in the shell 0^i1 must satisfy one equation for each later v_j, using the row a_(v_i,v_j). The free tail has m-i-1 coordinates and the number of equations is n-2-i. These suffix rows are independent uniform vectors across j. Consequently the failure probability of full row rank in that shell is at most 2^(n-m-1), by a union bound on row dependencies. The same full-rank certificates solve either target color, across all shells. For n=m-ceil(3 log_2 m), the total failure probability over all shells is O(m^(-2)). Thus the independent pair-indexed affine model cannot give O(log m) monochromatic sets, despite the strong correlations between its singleton evaluations.

## Checks and scope

Run `python3 check_pair_affine_flats.py`. It verifies the address geometry and tensor rank reduction at small d, then enumerates the small suffix matrices to verify the exact surjectivity criterion. An independent JavaScript check covered 6,168 local spaces and 1,049,940 suffix matrices.

Related: [earlier independent singleton table](ERDOS-564-FULL-SINGLETON-IID.md), with an independent bit for every full singleton, and [deterministic inner-prefix affine table](ERDOS-564-PREFIX-AFFINE-SINGLETON.md), whose row is shared at each v. The present upper bound is only for graph flats with these fixed earliest pivot coordinates; it is not an upper bound on arbitrary sets or all affine flats. The independence assumption is essential to the proof. An arbitrary adversarial coefficient table, or a successful correlated construction, remains outside it. For nearby scope see the [two-color stepping-up lead](https://erdosproblems.ai/wiki/research/leads/two_colour_triples_stepping_up).
