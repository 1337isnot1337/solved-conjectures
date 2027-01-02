# Erdős 124 on sums of distinct powers

For a finite set $D$ of integer bases at least two, put
$`\sigma(D)=\sum_{d\in D}1/(d-1)`$. Fix a positive integer $s$.
Write $P(D)$ for all finite subset sums of the labelled powers $d^j$
with $d\in D$ and $j\ge s$, including the empty sum. Distinct labels
may have the same value.

[Burr, Erdős, Graham and Li, page 133](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7722.pdf#page=1)
conjectured that $P(D)$ contains every sufficiently large integer
exactly when $\gcd(D)=1$ and $\sigma(D)\ge1$. We prove the following
two partial results for the [positive-cutoff question](https://www.erdosproblems.com/124).

* **Uniform density one.** Under precisely those hypotheses the proportion
  of omissions in any interval of consecutive nonnegative integers goes
  to zero as its length goes to infinity, uniformly in the starting point.
  This includes $\sigma(D)=1$, for example $`D=\{3,4,7\}`$, with
  arbitrary fixed $s$. [Proof](density-one.md).
* **Cofiniteness and a count of the splits.** Suppose in addition that
  $D$ is the disjoint union of two parts $A,B$, each of reciprocal sum
  at least one. Every sufficiently large $z$ has
  $`(\alpha_A\alpha_B+o(1))z`$ ordered pairs of summand values
  $u\in P(A)$ and $v\in P(B)$ with $u+v=z$. Here $\alpha_A,\alpha_B$
  are their positive natural densities. The gcd condition applies only
  to the union. This removes the need for a separate coprime part
  in [Fan's Theorem 1.6](https://arxiv.org/html/2607.14071v7).
  [Proof](two-parts.md).

**Scope of these proofs.** The density theorem allows an infinite, sparse
set of exceptions. The second theorem does not apply to a family of
reciprocal sum below two. We do not claim the conjecture in full.

**A uniform threshold for some families.** [Yi Yu, Theorem 1](https://zenodo.org/records/24752937/files/ext_erdosproblems_124_ne_zero_sc_ext2.pdf#page=1) fixes an integer $`k\ge1`$ and $`C>e`$. For integers $`M\ge M_0(k,C)`$, suppose $`D\subseteq [M,CM]\cap\mathbb Z`$ has $`\sigma(D)\ge1`$ and contains a block of $`H`$ consecutive integers. Every integer at least $`KM^k`$ is then representable with exponents at least $`k`$, where $`H,K`$ depend only on $`k,C`$. This improves both the block length and the representability threshold of the [earlier theorem](https://zenodo.org/records/24718216/files/ext_erdosproblems_124_ne_zero_sc.pdf#page=1). Our density result has no block or ratio condition.

**Later result.** [Erdős Ledger](https://erdosledger.com/problems/124) reports approval of [Elias’s proof](https://conjectures.io/results/1d135701-6935-4607-853d-8f4d1301e859) of cofiniteness at every fixed positive cutoff for finite families of bases $`d_i\ge3`$ with gcd one and $`\sum_i 1/(d_i-1)\ge1`$. The denominator uses the base indexed by the summation variable. The split count above and the general sequence problem below are separate questions.

[Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer, Theorem 1](https://github.com/Ghuffy1/erdos-124/blob/aed32fe1e1c16954c178fa384f08855624f92984/paper/Powers.tex#L55-L85), dated 12 December 2026, also give cofiniteness after deleting any finite set of labels, under the same hypotheses with all bases at least three. This includes equality in the reciprocal sum. One may choose the cutoff above all deleted exponents. Conversely a fixed cutoff deletes only finitely many labels. [Plasma AI’s account](https://erdosproblems.ai/wiki/problems/diophantine_problems/E0124/claims/2026_12_12_howe_huffman_kohlmeyer_kruer) records the manuscript’s AI assistance and explains why the available times do not settle priority between the two reports. Neither cofiniteness statement alone gives the split count above.

**When two is a base.** The gcd condition gives an odd base as well. Infinitely many of its allowed powers have the same odd residue modulo $`2^s`$. Taking up to $`2^s-1`$ distinct powers from that class gives a fixed representative sum for every residue. Above the largest such sum, subtract the representative of the required residue and use the binary expansion of the remainder. Every binary exponent used is at least $`s`$.

## Density for general sequences

In 1989 Erdős asked whether bounded gaps alone imply that the subset sums
of an increasing sequence have a natural density. The
[quadratic criterion](quadratic-growth.md) gives a positive answer if the
square of each new term is eventually at most three times the sum of the
earlier squares plus a fixed constant. This includes Ruzsa’s doubling
theorem and allows unbounded jumps. Under the separate bounded-gap
assumption, a [product estimate](product.md) permits the coefficient
to increase by $`O(1/\log n)`$. [Sources and checks](quadratic-checks.md).

The [window theorem](window.md) proves natural density when each
new label is at most a constant times the previous sum divided by
its logarithm. It also allows the quadratic bound to take over at
other steps. For a given shift, different initial sums may use
different representations of that shift. This leads to a restriction
on any counterexample to the [general question](https://github.com/1337isnot1337/solved-conjectures/issues/1813),
which remains open. [Scope and checks](window-audit.md).

## How the argument works

In a finite prefix, the word indicating the missing sums is made from
two translated copies of the preceding word. On their overlap both
parents must be missing for the child to be missing. A
[prefix density theorem](prefix-density.md) controls averages, and a
[descent estimate](overlap.md) bounds the total normalized number of
times that the parents disagree.

Near coincidences among large powers can make the overlap too short to
carry a given translation directly. The [translation proof](translations.md)
compares an additional copy beginning at a later power. A path through
the smaller word then handles all the crossing pairs with bounded reuse
of its edges. Introducing the translations at different prefix lengths
gives the Fourier comparison used in both theorems.

[Sources, earlier results and proof checks](density-audit.md) ·
[Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1427).
Written proofs with author checks. No independent mathematical review or
external refereeing.

**Lean status:** partial. The [Lean formalization](FORMALIZATION.md) proves the prefix lemma, the existence and positivity of the densities, bounded gaps and the window restriction without hypotheses. Uniform density one, the two-part count and the general-sequence criteria are stated but not proved.
