# Certificates for the light counts and for capacity

[Step lemma](STEP.md) · [Weighted local lemma](WITNESSES.md) · [Deletion](CLEANUP.md)

The estimates on this page use the independent uniform distribution on the original $`D`$ choices at each of the $`s`$ slots per position. They are counting estimates. The primary choices themselves need not be independent.

A certificate is a prescribed assignment of options to distinct slots, with a positive weight. Its **mass** is its weight times $`D^{-1}`$ for each prescribed slot. When some values are specified in advance, we count only consistent certificates and omit the factors $`D^{-1}`$ for those slots. We keep separate copies for ordered witnesses. A test fails only if its satisfied certificates have total weight at least one.

We distinguish ordinary tests on the completed slots, including the replacements, and capacity tests on primary slots only.

## 1. Light counts on completed slots

On an ordinary block let $`p^0_e`$ denote the probabilities for light tuples in the [step lemma](STEP.md). Write $`Y_e(T)`$ for the corresponding fraction using the actual slots, conditional on the choices in specified slots at different positions $`T`$ of $`e`$. Thus each still free position contributes a factor $`1/s`$ when counting completions. Write $`Y_e(a)`$ if a single slot $`a`$ has been specified. Set

```math
h=\lceil s^{1/2}\rceil,\qquad d=s^{-1/16},
\qquad B=100\cdot 4^r(K+1).
```

**Block test.** For $`2\le j=|T|\le k`$ require $`Y_e(T)\le d`$ for each choice of positions and slots. The full-tuple case in this range is void, since a forbidden tuple on a block of size $`k`$ is itself marked. Put $`l=|e|-j\ge1`$. Use all ordered sequences of $`h`$ light completions using mutually disjoint slots outside $`T`$. Give the certificate specifying their values, including those on $`T`$, weight $`(2/(ds^l))^h`$. On failure the proportion of completions still available at each selection exceeds $`d-hl/s\ge d/2`$, proving the covering property.

**Sum test.** For each slot $`a`$ at position $`v`$ require $`\sum_{e\ni v} Y_e(a)\le B`$. Use ordered sequences of $`h`$ light completions through this slot, disjoint in slots off the root, allowing the same block more than once. Prescribe their values, including the root. The weight for blocks $`e_1,\ldots,e_h`$ is

```math
(2/B)^h \prod_{i=1}^h s^{1-|e_i|}.
```

Each used slot off the root costs at most $`1/s`$ of the sum of fractions since the position and root determine the block. Thus on failure each selection has available total at least $`B-hr/s\ge B/2`$, proving coverage.

**Other tests.** Forbid every repeat within a position, and every exceptional conflict on any choice of slots. Use a certificate of weight one for each actual violation. Each such test may be indexed by its slots and forbidden values. These tests impose no restrictions on marks.

## 2. Bounds for these certificates

For the ordinary tests in Section 1 even multiply each certificate weight by $`2^m`$, where $`m`$ is **its own** support size, allowing every possible division between old and new slots. For large $`s`$ the following masses are at most $`\exp(-s^{1/3})`$.

* The mass of each test.
* The total mass through any one slot.
* Given any $`1\le j\le k-1`$ fixed slot values, the conditional mass of all certificates containing all these requirements and at least one **further** slot.

For the other tests these estimates follow from $`1/D`$ for a repeat with one slot fixed and the strict-extension bounds on exceptional conflicts, allowing polynomial factors in $`s`$. For unconditional incidence, condition on the value at the specified slot and average.

Here are details for the light tests. In the block test, conditional on the values on $`T`$, a free completion contributes $`p^0_e(T)\le s^{-1/4}`$ when summed with the factor $`s^{-l}`$. This uses distinct slots, so all the values are independent outside $`T`$. Fixed requirements can touch at most $`k-1`$ of the $`h`$ completions outside $`T`$. For those completions use the bound one. To sum over blocks through a fixed slot, reserve one more free factor for summation. When the fixed slot is on $`T`$ this uses the ordinary first bound, averaging the other free root slots. When two distinct positions are fixed the block is determined and one can always bound this factor by one. If the only fixed position is outside $`T`$, use the factor from a completion containing a fixed slot instead: average the values on $`T`$ and the remaining values in that completion, obtaining the probability through the fixed assignment. Fixed slots on that same position in other completions cost at most one each. Thus in all cases, up to a polynomial in $`s`$ and a factor $`K+1`$, the mass is bounded by

```math
(2/d)^h(s^{-1/4})^{h-k-1}.
```

The polynomial allows for choosing the root slots, block size and which completions contain the bounded number of fixed slots. For free completions we sum over at most $`s^l`$ slot choices per completion, already paid for by the normalization.

For the sum test, conditional on the root choice, each completely free completion, including its block choice and normalization, contributes at most $`K`$. At most $`k-1`$ completions have other fixed slots. At a fixed root position any one of those slots determines its block, so their factors can be bounded by one. If the root position is unspecified, sum first with one fixed slot off the root. The sum over possible incident blocks of the corresponding completion probability through that slot is at most $`K`$, allowing a factor $`rs`$ for root choices. To justify this also when that completion has several fixed slots, if two positions in it are fixed then the block is already determined, so just bound the probability by one. Otherwise its only fixed slot is the one used for summation and we average the root and other free values in that completion. All other free factors have the uniform bound $`K`$ for every root value. The resulting bound is a polynomial times $`(2/B)^h(K+1)^{h+1}`$. Both estimates still suffice after the extra factor, at most $`2^{r(h+1)}`$, by the choice of $`B`$. This proves the assertions.

## 3. Capacity on primary slots

For a color $`x`$ put $`l=\lceil\rho s\rceil`$. We use

```math
R_0=\lfloor(1-\sigma+6\rho)s\rfloor
```

as a threshold for the surviving primary occurrences. Through any $`l`$ distinct eligible slots give the simultaneous choice of $`x`$ weight $`1/\binom{R_0}l`$. If there are at least $`R_0`$ occurrences, the sum is at least one. There are at most $`M=(1-\sigma)sD`$ eligible slots (we may round down). The total mass per color is at most

```math
\frac{(M/D)^l}{(R_0-l)^l}\le (1-c_\sigma)^l
```

for some $`c_\sigma>0`$. With $`j\le k-1`$ fixed eligible occurrences of a color, sum over at most $`M^{l-j}/(l-j)!`$ choices and omit $`j`$ factors $`D^{-1}`$. This gives the same bound up to a polynomial in $`s`$ by replacing $`M`$ by the stated common upper bound. For a single slot without a value fixed, average the conditional bound over its possible colors. The three conclusions of Section 2 therefore hold here as well. These certificates are used only with **all** their slots primary, so will never incur a factor from dividing them between old and new choices.
