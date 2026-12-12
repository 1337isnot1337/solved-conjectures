# Scope and checks for the quadratic criterion

[The theorem and proof](quadratic-growth.md) build on the
[finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/commit/65bc9f936245bc3b3ac916b211db8c8aed1cf657)
for Erdős 124. The source of the present question is
[Ruzsa, p. 169](https://doi.org/10.4064/aa-58-2-169-172), who attributes
condition (2) to P. Erdős at DIMACS in 1989. The statement in
[Hegyvári, Hennecart and Pach, Section 3(ii)](https://ajc.maths.uq.edu.au/pdf/74/ajc_v74_p001.pdf#page=5)
also uses a strictly increasing sequence. Repeated labelled values
in our theorem give an extension of that convention.

The [bounded literature search](https://github.com/1337isnot1337/solved-conjectures/issues/1813)
was supplemented on 12 December 2026 by queries combining Ruzsa, Zannier,
the paper title, subset-sum density, squares, variance and quadratic growth.
No earlier resolution of the question or of this sufficient condition was
located. [Hegyvári (1995)](https://matwbn.icm.edu.pl/ksiazki/aa/aa69/aa6923.pdf)
concerns arbitrary lower and upper densities without the overshoot bound.
[Hegyvári, Pham and Xue](https://arxiv.org/abs/2609.14630) work in
locally finite abelian groups. The [Erdős 124 work](https://github.com/1337isnot1337/solved-conjectures/issues/1427)
uses a bounded ratio of the total mass to the last summand in passing
to the infinite set of sums. The present argument allows that ratio
and the next jump ratio to be simultaneously unbounded.

Checks by the author, 12 December 2026. No independent review under the
temporary owner exception. No Lean verification or external refereeing.

Cinna Davis and GPT-6.3 Astra, 12 December 2026. The [research theorem](https://github.com/1337isnot1337/solved-conjectures/commit/cf5fc740f54d7f51154016cd011131b3f0be2895) and the [product argument](https://github.com/1337isnot1337/solved-conjectures/commit/b2fe587fcae43adde7ec8a0b7cce57ab4b9d9e04) are separate from the two power theorems above. In the product argument the bound on overshoot is assumed throughout. It controls the stopping index where the mass first doubles. The initial intervals are counted before discarding translates starting beyond the future mass.

* Taking $n$ last with $`a_n\lt x`$ preserves the entire initial segment,
  including in the presence of repeated labels. In particular no label
  in the future tail occurs in any of the chosen witnesses.
* The union bound uses the sum of the **values** of a witness. Independent
  reservations give the second moment estimate for the available shifts.
  Independence of the survival events for different witnesses is never used.
* Each shift adds two disjoint sets of labels. The surviving witness is
  disjoint from both. Only shifts with starting point below the total
  mass of the future tail are needed in the packing.
* A failed density limit would require simultaneous smallness of
  $`x/S_n`$ and $`Q_n/(xS_n)`$. For example, a necessary condition along
  a sequence of cutoffs with fixed positive surplus is
  $`\sum_{cx\le a_i\lt Kx}a_i=o(S_n)`$ for every fixed $`0\lt c\lt 1\lt K`$.
  For labels below $x$ use $`Q_n/(cx)`$ as an upper bound. If instead
  the labels in $`[x,Kx)`$ have total mass at least $`\eta S_n`$ along
  a subsequence, the tail criterion applies there with $`G(n,m)\le Kx`$.

## Why an arbitrary earlier set is a problem

Here is a finite obstruction to an approach which estimates unions of
translates by using only symmetry of the earlier set. It does not
supply an integer sequence answering the original question negatively.

Consider the group of $N$ coordinates modulo $q$, with $`q\to\infty`$
and $`N/q^2\to\infty`$. For $y$ in the group, let $f(y)$ be the sum
of its coordinate representatives in $`[0,q)`$. Set
```math
 \mu=N(q-1)/2,\qquad
 B=\{y:|f(y)-\mu|\ge 9N/10\}.
```
This set is invariant under coordinatewise reflection $`u\mapsto q-1-u`$.
Write $`e_T`$ for the indicator vector of a subset $T$ of the coordinates.
We have
```math
 \frac{1}{q^N}\left|\bigcup_{|T|\le 2N/q}(B+e_T)\right|\to 1,
 \qquad
 \frac{1}{q^N}\left|\bigcup_{N/4\le |T|\le 3N/4}(B+e_T)\right|\to 0 .
```

Indeed for uniform $y$, with probability tending to one we have
$`f(y)=\mu+o(N)`$ and the number $Z$ of zeros is
$`(1+o(1))N/q`$, by the variance bounds $`Nq^2`$ and $`N/q`$
respectively. Subtracting the indicator of all zero positions increases
the sum by $`(q-1)Z=(1+o(1))N`$. In contrast, for every middle choice the
change lies between $`-3N/4`$ and $`qZ-N/4`$, so neither tail can be reached.

To apply such an obstruction to the original problem one would need
to realize the earlier support by genuine subset sums and to pass to
a single increasing sequence with bounded overshoot. Neither follows
from the group example.
