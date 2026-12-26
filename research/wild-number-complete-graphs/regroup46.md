# Completion with four unbalanced doubles

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In a one-factorization of $`K_{16}`$ fix a root $`z`$ and six ordinary points. Suppose no colour occurs three times among the seven points. If a legal split of the six has **at least four ordinary doubles meeting its sides three to one**, some legal split of these same six points completes to ten wild edges for the prescribed deletion. **There is no score condition.**

In particular, if the fifteen ordinary edges use just **eight colours**, the no-triple hypothesis alone suffices. We prove this implication below. The [example](#a-failed-minimum-at-46) has minimum legal score 46 and a failing split at this minimum.

This extends the [score-44 theorem](regroup44.md) for the [order-15 reduction](README.md). The [guaranteed starts](structure.md) give a score bound. They need not have four unbalanced doubles. This leaves open order 15 of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6).

## Why a prescribed root still needs other tests

In the [binary example](avoid.md), colour each edge of $`\mathbb F_2^4`$ by the sum of its ends. Each pair of equally coloured edges spans an affine plane of four points. Two distinct such planes in the six ordinary points would share at least two points, hence a line. The edge on this line and the opposite edge in each plane would have the same colour, contrary to the no-triple hypothesis. Thus every ordinary double comes from a single plane, which supplies only three colours. No root meets the four-double criterion here, although [other tests](avoid.md) cover every root.

## The case of eight ordinary colours

A double is a colour used twice on the seven points. For an ordinary double neither edge meets the root. With eight ordinary colours there are seven ordinary doubles and one remaining edge $`uv`$. A split into triples $`A,B`$ is legal if no matching closes either $`zA`$ or $`zB`$, where juxtaposition denotes union. The only possible root double uses $`uv`$, so at most one split is illegal, and every split separating $`u,v`$ is legal.

As in [the cut argument](start-cuts.md), draw the pair **omitted** by each ordinary double, with multiplicity. Its pair crosses the split exactly when the double meets the sides twice each. Let $`j`$ count these crossing pairs. The graph has degrees 3 at $`u,v`$ and 2 at the four other points. Thus $`j`$ is odd on the six splits separating $`u,v`$ and even on the other four. No split can have $`j=0`$. The side containing $`u,v`$ would then contain four omitted pairs, so the four corresponding doubles would each need a distinct edge in the opposite triple.

Each pair crosses six splits, giving $`\sum j=42`$. If every legal split had $`j\ge4`$, this sum would be at least $`6\cdot5+3\cdot4+2=44`$. Hence some legal split has $`j\le3`$, leaving at least four unbalanced doubles.

## The remaining scores

On a legal split write $`h`$ for the number of root doubles and $`k`$ for the number of unbalanced ordinary doubles. The ordinary edges give

```math
h+2(j+k)\le15,\qquad s=36+h+3j.
```

By [regroup44.md](regroup44.md) assume $`s\ge45`$. Then $`k\ge4`$ forces $`k=4`$ and $`(h,j)\in\{(0,3),(3,2),(1,3)\}`$. We use [the matching types](profile.md#matching-types-and-prices). Write $`x`$ for the absent colours, $`y`$ for the root doubles whose ordinary edge lies in a side, and $`J`$ for the ordinary doubles with one edge in each side.

| Score | $`(h,j,x,y,J)`$ | Exterior root partners | Profiles | Passing leaves |
| ---: | --- | --- | ---: | ---: |
| 45 | $`(0,3,1,0,1)`$ | `CDDDDDDJO` | 1 | 169 |
| 45 | $`(3,2,3,0,1)`$ | `DDDDDJOOO` | 2 | 162 |
| 45 | $`(3,2,3,2,0)`$ | `DDDDDDOOO` | 3 | 118 |
| 46 | $`(1,3,2,0,1)`$ | `DDDDDDJOO` | 1 | 578 |

The [profile enumeration](profile_prices.py) counts edge types subject to the five side totals, identifying a split with its reverse. The remaining colours in each row are $`6-h`$ of type G, $`h-y`$ of type F and $`y`$ of type H.

## Targets of a failed split

On the nine exterior points $`W`$ mark a triple $`T`$ for each colour closing one of $`zT,AT,BT,W\setminus T`$. This gives $`s`$ marks with multiplicity. By [Boruszewski's closed-pair reduction](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame/README.md), a partition into three unmarked triples works. The five triples give two tree edges each. In the case of failure the distinct marks contain a minimal blocker of partitions of $`W`$.

Use [the blocker search](completion.md#proof) up to size 46. Only the size limit changes. The maximum-degree pivot and the matching bound on the residual vertex cover apply unchanged. The search visits 3,131,046 nodes and gives 327,704 leaves, including 150,855 of size 46. For each profile discard leaves larger than $`s`$ and apply the [thirteen prices](profile.md#checking-a-price). Every price is nonnegative on triples, so the maximum price of a contained leaf over all relabellings cannot exceed the corresponding budget. The last column above counts leaves passing all the prices.

The [Python checker](regroup46.py) verifies a contained target for every survivor. Two in the last row contain all 35 triples on seven exterior points. For the others, take a five-set on which the largest number of leaf triples have odd intersection. Move it to $`S=01234`$. List `T45` or `T46` describes the targets by toggling the displayed triples in the family of forty odd triples. The checker tries permutations preserving $`S`$ to find a contained target. This only requires finding one witness per leaf. There are 13 targets for 45 and 25 for 46 in these lists.

### Excluding the triples on seven exterior points

Suppose the last row marks every triple on $`Q\subset W`$ with $`|Q|=7`$. At most 11 marks meet the excluded pair $`P=W\setminus Q`$. Each O loses at least one such mark because its three marks partition $`W`$. Each D marks its centre joined to each of four disjoint pairs on the remaining points, three exterior edges and the pair of exterior mates. Thus it loses at least one mark, with equality only if $`P`$ is one of these pairs.

For J, let $`R`$ consist of the centre and the two exterior mates. Its ten marks are $`R`$ and the nine triples adjoining a point of $`R`$ to one of the three matching edges on $`W\setminus R`$. It loses at least three marks, with equality only if $`P`$ is one of these edges. Indeed, one excluded point in $`R`$ already costs four marks.

These losses total at least $`2+6+3=11`$. Consequently there are no repeated marks on $`Q`$, J uses the edge $`P`$, and each D has $`P`$ as its two exterior mates. Write $`X,Y`$ for the other two J edges. Each of their four endpoints is the centre of a D colour, since the six D centres and the J centre are distinct in $`Q`$. For a centre in $`X`$, its D matching on the six remaining points of $`Q`$ must pair the other endpoint of $`X`$ into $`Y`$. Pairing into $`R`$ would repeat a J mark. Thus this D needs an edge inside $`R`$. The same holds for centres in $`Y`$. Four distinct edges in the triple $`R`$ are impossible.

## Completing the other targets

Apply [the grouped assignment search](regroup44.md#assigning-the-exterior-matchings) to each target and partner row of the corresponding score. There are three adjustments.

1. **Price budget.** With multiplicity let $`u,v,e`$ count marks inside $`S`$, meeting $`S`$ once, and meeting it evenly. The [per-colour minima](regroup42.md#the-tight-parity-count) for $`u+2e`$ sum to $`s-28+y`$ in each row. Let $`a,b`$ count the target triples inside $`S`$ and meeting $`S`$ once. Since $`u+v+e=s`$,

   ```math
   \big(u+2e-(s-28+y)\big)+(u-a)+2(v-b)=s+28-y-a-2b.
   ```

   All three terms are nonnegative. Track the first by summing colour excesses. Charge repetitions of required odd triples one or two as appropriate. These charges bound the last two terms from below, so no prefix can exceed the right side. Independently, misses and repetitions of target triples together cannot exceed $`s`$ minus the target size. Even before checking repetitions one can reserve the minimum number of misses for each remaining colour.
2. **Symmetry.** Use permutations inside consecutive cells preserving $`S`$ and the target. Each adjacent swap used is checked against the target. Sort the partner types in each cell and use the [lexicographic test](regroup44.md#assigning-the-exterior-matchings) with permutations preserving those types and cells. For two H colours the lower-indexed one is placed first and their target masks are sorted. Sorting them again after a relabelling can only decrease the resulting sequence.
3. **Spare colours.** Once each missing target triple has been supplied by a different F or G, several colours may remain. Enumerate their matchings of unused exterior edges, taking all F first with three edges each, then G with two each. Ignore their marks. The final matching is forced. As before, an actual assignment supplies a branch by designating one of its suppliers for each missing target triple.

Use the [cut price](regroup42.md#counting-across-all-ten-splits) of every complete assignment. A partition of $`W`$ costs ten per closure of $`zT`$ or $`W\setminus T`$ and one per closure of $`XT`$ for an ordinary triple $`X`$, summed over its three triples $`T`$ and all colours. A price below $`10-h`$ guarantees a legal successful split, since at most $`h`$ splits are illegal and each $`X`$ belongs to one split.

| Partners | Before F and G | Complete | No price below $`10-h`$ |
| --- | ---: | ---: | ---: |
| `CDDDDDDJO` | 2,974,834 | 10,161,817 | 0 |
| `DDDDDJOOO` | 25,076,379 | 11,469,704 | 0 |
| `DDDDDDOOO` | 24,073,972 | 1,076,089 | 0 |
| `DDDDDDJOO` | 21,896,915 | 113,926,929 | 0 |

These are path counts, allowing multiple representations of a single assignment. Every complete assignment passes the cut-price test. This proves the claim for the two remaining scores.

## A failed minimum at 46

Use `exampleRows` in [WildRegroup46.lean](WildRegroup46.lean) with root 0, ordinary points 1 through 6 and $`S=\{7,8,9,10,11\}`$. The seven ordinary doubles and one root double leave nine legal splits. Each has $`j\ge3`$. The split $`123,456`$ has $`j=3`$ and marks 46 distinct triples including all forty odd triples. Every exterior partition contains an odd triple, so this minimum fails. A successful layout on changing the split is

```math
\{1,3,4\},\quad\{2,5,6\},\quad\{7,9,11\},\quad\{8,10,12\},\quad\{13,14,15\}.
```

## Replay and scope

From the repository root, with Python 3.10 or later, C++20 and the [pinned Lean toolchain](extensions.md#verification-and-scope), run

```sh
dir=research/wild-number-complete-graphs
python3 -B "$dir/regroup46.py"
work=$(mktemp -d)
cp "$dir/WildProfile.lean" "$dir/WildTraps.lean" "$work/"
cp "$dir/WildRegroup42.lean" "$dir/WildRegroup43.lean" "$dir/WildRegroup46.lean" "$work/"
cp lean/lean-toolchain "$work/"
cd "$work"
for m in WildProfile WildTraps WildRegroup42 WildRegroup43 WildRegroup46; do
    LEAN_PATH=. lean -j1 -M1750 -DwarningAsError=true -o "$m.olean" "$m.lean"
done
```

The Python replay compiles [completion.cpp](completion.cpp) in `WILD_PROFILE_46` mode, checks the profiles and targets and runs [regroup44.cpp](regroup44.cpp) with `--higher` on all 64 combinations. The assignment search takes several minutes on one core locally. Lean checks the arithmetic restriction on $`(h,j,k)`$, the price identity, the local loss bounds for O, D and J, and the example including its failed minimum and one successful layout. The searches and the general implication for graphs use finite computations and written arguments.
