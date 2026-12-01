# Saturation and shared fine spectra in the four-cloud matching template

**Erdős #217, issue #1188. Partial obstruction.** The [diagonal-matching relaxation](four-cloud-medium-atoms.md) survived the previous numerical test. At asymptotic balance its isosceles budget is tight, even with outliers. With diffuse medium projections this forces essentially all long edges to have their exact length on an opposite cloud pair, and synchronizes the four short-distance distributions.

Consider a sequence of crescents partitioned into four clouds of sizes $s_i=n/4+o(n)$, and put $m=n/4$. Allow $o(n)$ outliers and only retain edges between non-outliers. Retained short edges lie within clouds; medium edges lie on the two opposite pairs $01,23$; long edges lie on one diagonal matching $02,13$ or on the other $03,12$, with distinct bands for those two matchings. The three scales are separated. Allow any one of these pairs to have lengths absent from its opposite pair. A rank is always the original multiplicity, not the retained one.

The following proof works whenever one can delete another $o(n^2)$ edges to leave **degree at most one on one endpoint cloud of each medium pair**, for each medium distance separately. In particular this holds if one cloud in each pair has an atomless internally normalized projection along that pair's axis, as in [the degree-one reduction](four-cloud-medium-atoms.md). All conclusions about the retained edge counts then transfer to original good edges up to $o(n^2)$.

## Tightness of the pinned budget

For rank $j$, let $d_j(x)$ be the retained degree at vertex $x$, $I_j$ the number of retained pinned isosceles triples, $L_j$ the number of removed edges, and $Z_j,T_j$ the number of vertices of degree zero and of degree three. Then
~~~math
I_j=2(j-L_j)-n+Z_j+T_j.
~~~
Indeed, for $0\le d\le3$, the difference between $\binom d2$ and $d-1$ is one for $d=0,3$ and zero otherwise. The matching condition ensures every retained base is internal to a cloud. Using the two-apex bound per base gives $\sum I_j\le\sum s_i(s_i-1)=4m^2+o(n^2)$. The ranks $j>n/2$ already account for baseline $\sum_{j>n/2}(2j-n)=4m^2+O(n)$, and $\sum_j L_j=o(n^2)$. Hence
~~~math
\sum_{j\le n/2} I_j+\sum_{j>n/2}(Z_j+T_j)=o(n^2).
~~~
This first conclusion does not use the medium degree restriction. It says almost all high-rank vertex incidences have degree one or two, and the low ranks contribute only a subquadratic number of pinned triples.

## The medium band fills the low ranks

The per-pair degree-one caps give at most $2m+o(n)$ retained edges of any medium rank. Ranks in the interval $(2m,2m+\eta n]$ contribute at most $O(\eta n^2)$ edges for every fixed $\eta>0$. Any higher rank with a remaining medium edge lost at least $\eta n-o(n)$ edges and hence there are only $o(n)$ such ranks. Letting $\eta$ decrease to zero, the total number of retained medium edges of high rank is $o(n^2)$. The medium band has $2m^2+o(n^2)$ edges overall, while the total original mass of low ranks is $2m^2+O(n)$. Thus the total retained short and long edge mass on low ranks is $o(n^2)$.

Now if a high long rank appears on just one pair in its matching, both clouds of the missing pair contribute $\Omega(n)$ degree-zero vertices. The saturation identity allows only $o(n)$ such ranks. Therefore all but $o(n^2)$ long edges have their exact length repeated on the opposite pair of their diagonal matching. In the fine-profile setting this forces both diagonals to coincide at quadratic order, not only one. For example, with ordered transverse coordinates $(a,a+h)$ and $(b,b+h)$ on the two coarse sides, the double-diagonal equality in the [quadratic profile formula](second-order-strip-profiles.md) requires both longitudinal profile increments to be $-(b-a)h$.

## Common short spectra

Let $E_i(S)$ count retained edges inside cloud $i$ with lengths in any chosen subset $S$ of the short palette. Uniformly over all such subsets and ordered cloud pairs $i,k$,
~~~math
E_i(S)\le 2 E_k(S)+o(n^2).
~~~
For a high short rank $j$, write $b_i(j)$ for degree-zero or degree-three vertices in cloud $i$. Its edge count there satisfies
~~~math
s_i-b_i(j)\le 2 E_i(\{j\})\le 2s_i+b_i(j),
~~~
where the singleton denotes the length of rank $j$. All its retained edges are internal. Summing the upper bound for $i$ against twice the lower bound for $k$ gives the desired inequality, since the size differences are $o(n)$, and the sum of all bad degrees over the high ranks is $o(n^2)$. Low short ranks and removed edges contribute only $o(n^2)$ more.

Divide by the individual cloud pair counts, which are all asymptotic to $m^2/2$. For any common normalization of the short distances admitting simultaneous weak limits of the four pair-distance probability measures, each measure is bounded above by twice each other measure. The finite uniform bound passes to continuous nonnegative test functions by integrating their level sets (uniform errors are harmless), hence to the limiting measures. In particular the limiting supports coincide. One cloud cannot have its pair-distance measure collapse to zero at a scale where another cloud has positive limiting mass at nonzero distance. This is a constraint on the dispersion at the next scale, not a proof that there is no common spectrum.

The fully shared diagonal and common short-spectrum case, and the unrestricted [Erdős #217](https://www.erdosproblems.com/217), remain open.
