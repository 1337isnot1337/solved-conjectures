# Several marked elements in a strict truncation

Partial result for [Stanley's conjecture, issue 336](https://github.com/1337isnot1337/solved-conjectures/issues/336), worker 33 algebra thread. This extends the [one-mark construction](TRUNCATIONS.md). The extra rank and spanning assumptions matter. The general conjecture remains open.

Let $M$ be the rank $r$ truncation of a matroid $N$ of rank $r+k$, where $k\ge1$. Mark a set $S$, put $U=E\setminus S$, and suppose

```math
r_N(U)\ge r,\qquad r_M(S)\le k+1.
```

There is a pure monomial order ideal of degree $r$ realizing $H_M$ with variables $z_j$ indexed by the marks and $`|U|-r`$ unmarked variables $X$. For each $T\subseteq S$ take the monomials whose support among the marks is exactly $T$, and divide them by $z_T=\prod_{j\in T}z_j$. The resulting enumerator is zero for dependent $T$ and otherwise is

```math
H_{(M/T)|U}(t).
```

In particular this works for any two marks whose simultaneous deletion leaves full rank. The statement allows dependent sets of marks. It does not assert purity of every slice.

## Construction

Use only independent $T$. Write $`q=|T|`$, $`m=|U|`$, $N_T=(N/T)|U$ and $d_T=r_N(U\cup T)-q$. Thus $d_T\ge r-q$. Take the Stanley–Reisner ideals of all these independence complexes on the same $m$ variables, including loops, over the rationals. Take reverse lexicographic generic initial ideals $J_T$ under one simultaneous generic coordinate change, possible by finite intersection of nonempty open sets. If $T'\subset T$, independence after contracting $T$ implies independence after contracting $T'$, so $J_{T'}\subseteq J_T$.

By Cohen–Macaulayness of matroid complexes and the reverse lexicographic regular sequence property used in the [one-mark argument](TRUNCATIONS.md#a-pair-of-generic-initial-ideals), the minimal generators of $J_T$ use only the first $m-d_T$ variables. Label the first $m-r$ variables by $X$ in a fixed order. Since $d_T\ge r+k-q$, all generators lie in $X$ when $q\le k$. The only other possibility is $q=k+1$. In that case label the next variable by any one $z_j$ with $j\in T$. The choice can depend on $T$ because all proper subsets use only $X$ for their generators.

In the ring on $X$ and all $z_j$ for $j\in T$, take all standard monomials for these generators through degree $r-q$. Multiply them by $z_T$ and unite the resulting strata. Before multiplying and cutting off, the series in this ring is

```math
\frac{H_{N_T}(t)}{(1-t)^{d_T-r+q}}.
```

Indeed the first $m-d_T$ variables give an Artinian reduction and all remaining variables in this ring are free. Truncating the series through degree $r-q$ gives exactly the claimed enumerator. In the independent-set expansion each set of size $i$ contributes $t^i(1-t)^{r-q-i}$, so larger sets contribute nothing through the cutoff. Restriction after contraction in $M$ gives the rank $r-q$ truncation of $N_T$. Partitioning the independent sets of $M$ by intersection with $S$ now gives the total series $H_M$.

## Divisors and purity

Removing a single factor within one stratum preserves standardness. If the last copy of $z_j$ disappears, the divided monomial uses no $z_j$. It is standard for $`T\setminus\{j\}`$ by inclusion of the initial ideals, since that smaller ideal has all generators in $X$. Its degree cutoff increases by one. This proves closure under divisors.

If $r_N(U\cup T)>r$, at least one variable in the stratum is free. Any monomial below degree $r$ can grow by this variable. Otherwise choose $j\in S\setminus T$ raising the rank of $U\cup T$, possible because $k>0$. Then $`T\cup\{j\}`$ is independent in $M$ whenever $q<r$, and contraction of this additional element leaves the same matroid on $U$. Indeed it increases the rank of every subset of $U\cup T$ by one upon adjunction. Thus the two initial ideals coincide, and the smaller stratum uses only $X$ for its generators. Multiplication by $z_j$ moves any monomial below degree $r$ into the larger stratum. This proves purity, including the case where deleting all marks creates coloops.

The construction uses the standard generic initial ideal facts in [Constantinescu, Kahle and Varbaro](https://arxiv.org/abs/1212.3426). The new step is that a generator outside the common alphabet can occur only in a maximal stratum. This argument gives no compatible labeling in general beyond the stated rank bound. Priority is provisional. This is a written argument without independent review or formal verification.
