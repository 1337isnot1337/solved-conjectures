# Six winning deletions in every one-factorization of order 16

**Partial theorem for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Every one-factorization of $`K_{16}`$ has at least **six distinct vertices** whose deletion gives a colouring of $`K_{15}`$ admitting ten wild edges. The wild edges may depend on the deleted vertex. This strengthens the [four-deletion bound](four.md). Whether every prescribed vertex works, as needed for the [order-15 problem](README.md), remains open.

Krystian Boruszewski’s [order-16 result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/rainbow-six/exact.md) gives at least one winning deletion. His [prescribed-candidate result](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six) gives at least four within a rainbow six-set. This proof requires no rainbow six-set. The local tests build on his closed-pair method and the [earlier work on the prescribed-root problem](README.md).

Call an unordered pair of edges of the same colour a collision. Write $`W(S)`$ for the number of collisions on $`S`$. A colour on three edges contributes three collisions. We prove two statements.

1. Any eleven vertices contain seven with at most seven collisions. The [proof by counting and a triangle argument](seven11.md) uses no computer search.
2. Any seven vertices with at most seven collisions contain a winning deletion. The proof below uses the indicated finite searches.

Together these give a winning deletion within every eleven vertices, proving the theorem. If there were at most five winning deletions, one could choose eleven vertices avoiding them all.

## Locating a winner within the seven-set

Let $`B`$ have seven vertices and $`W(B)\le7`$. Suppose none of these vertices is a winning deletion. Each of its six-subsets has weight at least two. Otherwise it uses fourteen or fifteen colours, contradicting the [fourteen-colour theorem](rootcount.md) or [Krystian Boruszewski's prescribed-candidate rainbow search](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/rooted-search/README.md#prescribing-candidate-singletons-in-a-rainbow-six).

If $`a`$ colours are used twice and $`b`$ three times on $`B`$, the number of colours used is $`21-a-2b\le15`$. Since $`W(B)=a+3b\le7`$, the only possibilities for $`(a,b)`$ are $`(6,0),(7,0),(4,1)`$.

A six-subset of weight two is a core, with two doubled colours and all other edges in distinct colours. If $`B`$ contains a core, the [ordinary seven-set theorem](ordinary.md) excludes the first two possibilities, and the [tripled-colour theorem](triple.md) excludes the third.

Otherwise every six-subset has weight at least three. Each collision occupies four vertices and survives three single-vertex deletions. Thus the sum of the seven weights is $`3W(B)\le21`$. Every six-subset must have weight exactly three. This contradicts the [uniform-weight theorem](uniform.md). Hence $`B`$ contains a winning deletion.

## Verification and scope

The [eleven-vertex lemma](WildElevenBound.lean) is unconditional for a one-factorization of order sixteen. The [ten-vertex example](WildSixTen.lean) verifies that the threshold for a seven-set with at most seven collisions is sharp. This sharpness concerns the collision criterion only.

[`WildSix.lean`](WildSix.lean) defines a win by ten unordered pairs avoiding the deleted vertex and a cut condition. For each colour, its surviving matching together with those pairs must cross every nontrivial cut. This is equivalent to connectivity. The reduction to six winning deletions has four external inputs. `RichSix` gives a winner in a six-set using at least fourteen colours. `SevenTests` specifies the ordinary, tripled-colour and uniform-weight conclusions above. The arguments for those inputs use the indicated searches. Lean does not verify the C++ exclusions.

The [Lean script](verify_six.sh) compiles eight earlier and ten new modules, checks three explicit statements, audits all 78 public theorems of the new modules and runs kernel replay. From the repository root with the pinned dependencies available, run

```sh
cd lean
lake env bash ../research/wild-number-complete-graphs/verify_six.sh
```

Each linked case gives its own replay commands. All programs require assertions enabled.

| Case | Representatives | Last obstruction |
| --- | ---: | --- |
| [Six doubles](ordinary.md) | 42 | No selection reached the required weight. |
| [Seven doubles with a core](ordinary.md) | 3,680 | Two selections reached the required weight. Neither admits the required additional star. |
| [One tripled colour with a core](triple.md) | 4,620 | Of 9,875 initial selections, 45 had enough individually compatible stars. None had enough pairwise compatible stars. |
| [All six-subsets of weight three](uniform.md) | 292 | Among 73 tested bases there were 25 selections. None passed the remaining tests. |
