# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3696) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/TournamentDominationDichromatic.lean) proves every numbered statement of the written proof: Lemma 2, Lemma 3 and all three parts of Theorem 1. It also proves that both conjectures are false, the consequences for bounds of the form $`a\,\vec\chi_f(T)+b`$, and the two explicit examples of Section 3. No published theorem is assumed. All names below are in the namespace `TournamentDominationDichromatic`.

## Definitions

- Digraphs are Mathlib's `Digraph`. `IsSemicomplete` excludes loops and requires at least one arc between two distinct vertices. `IsTournament` requires exactly one.
- `IsAcyclicSet D S` says that the digraph induced on the finite set `S` has no closed directed walk of positive length. For tournaments, `IsTournament.isAcyclicSet_iff` shows that these are the transitive sets.
- `fracDichromatic D` is the infimum of the total weight over all nonnegative real weightings of the acyclic sets in which every vertex lies in sets of total weight at least 1. `exists_cover_eq` shows that the infimum is attained for digraphs without loops, which covers all digraphs used here. For example, the value for the directed triangle is $`\frac32`$ (`C₃_fracDichromatic`).
- `domNum D` is the least size of a dominating set, $`\gamma^+(D)`$. `magicNum D` is the least size of a set such that no vertex has arcs to all of its vertices, $`\gamma^\star(D)`$. `isMagicSet_iff` shows that, without loops, the sets in the second definition are the magic dominating sets of Colinot and Newman. `IsTournament.magicNum_eq` shows that they agree for tournaments.

## Theorems

| Lean name | Statement |
| --- | --- |
| `lemma_2` | For every finite semicomplete digraph $`D`$ there is a tournament $`T`$ with $`\gamma^+(T)=\gamma^\star(D)`$ and $`\vec\chi_f(T)\le\vec\chi_f(D)`$. |
| `lemma_3` | For finitely many tournaments $`A_i`$ there is a tournament $`T`$ with $`\gamma^+(T)=\sum_i\gamma^+(A_i)`$ and $`\vec\chi_f(T)\le\sum_i\vec\chi_f(A_i)`$. |
| `theorem_1_part_1` | There is a tournament with $`\gamma^+=4`$ and $`\vec\chi_f\le3`$. |
| `theorem_1_part_2` | There is a tournament with $`\gamma^+=5`$ and $`\vec\chi_f\le\frac{23}6`$. |
| `theorem_1_part_3` | For all integers $`t\ge1`$ and $`m\ge3`$ there is a tournament with $`\gamma^+=3t`$ and $`\vec\chi_f\le t\left(2+\frac1m\right)`$. |
| `conjecture_4_false` | The bound $`\gamma^+(T)\le\lfloor\vec\chi_f(T)\rfloor+1`$ does not hold for all finite nonempty tournaments. |
| `conjecture_5_false` | The bound $`\gamma^+(T)\le\lceil\vec\chi_f(T)\rceil`$ does not hold for all finite nonempty tournaments. |
| `difference_unbounded` | For every real $`c`$ some tournament has $`\gamma^+-\vec\chi_f\gt c`$. |
| `no_additive_constant` | For every integer $`c`$ some tournament has $`\gamma^+\gt\lfloor\vec\chi_f\rfloor+c`$. |
| `three_halves_le` | If $`\gamma^+(T)\le a\,\vec\chi_f(T)+b`$ for all finite nonempty tournaments, with real $`a`$ and $`b`$, then $`a\ge\frac32`$. |
| `residueJoin_spec` | The general construction of Section 3, for a prime $`q\equiv3\pmod4`$ with property $`(\ast)`$ for $`k=\gamma^+(A)+\gamma^+(B)-1`$. |
| `propertyStar_19`, `propertyStar_67` | Property $`(\ast)`$ holds for $`q=19`$, $`k=3`$ and for $`q=67`$, $`k=4`$. |
| `explicit_114` | The tournament of Section 3 on 114 vertices has $`\gamma^+=4`$ and $`\vec\chi_f\le3`$. |
| `explicit_670` | The tournament of Section 3 on 670 vertices has $`\gamma^+=5`$ and $`\vec\chi_f\le\frac{23}6`$. |

The statement of the disproof of Conjecture 4 reads as follows.

**Lean excerpt**

```lean
theorem conjecture_4_false : ¬ ∀ (V : Type) [Fintype V] [Nonempty V] (T : Digraph V),
    IsTournament T → (domNum T : ℤ) ≤ ⌊fracDichromatic T⌋ + 1
```

## Differences from the written proof

- **Lemma 2 without random choices.** The written proof orients the arcs between copies at random and uses a union bound. The Lean proof uses an explicit rule (`exists_copies`). Let $`k=\gamma^\star(D)`$. A copy of a vertex is a pair $`(p,Q)`$ of a point $`p\in\{0,\dots,k^2\}`$ and a set $`Q`$ of at most $`k`$ such points. Order the vertices of $`D`$. If $`u`$ comes before $`v`$ and they are joined in both directions, then $`(u,p,Q)\to(v,p',Q')`$ if $`p\notin Q'`$, and the arc is reversed otherwise. Given at most $`k`$ copies $`(p_j,Q_j)`$, choose $`p`$ outside all $`Q_j`$ and let $`Q`$ be the set of all $`p_j`$. For every vertex $`u`$ joined in both directions to the vertices of these copies, $`(u,p,Q)`$ beats all of them.
- **Lemma 3** is proved for two tournaments and then by induction, instead of joining all of them at once.
- **Property** $`(\ast)`$. Multiplication by a nonzero square and translation reduce the check to sets that contain 0 and 1. The remaining 19 and $`67^2`$ cases are evaluated by the Lean kernel, without `native_decide`.

## Scope

The upper bounds for $`\vec\chi_f`$ are not claimed to be exact, as in the written proof. The theorem of Colinot and Newman, the bounds of Kim and Oum and the open questions of Section 4 are not formalized. The Lean proof does not use the program `check.py`.
