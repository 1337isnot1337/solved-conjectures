# Thin subsets of groups of cardinality ℵ₁

**Related work.** A [separate December argument by Infinilux](https://github.com/Infinilux/xiaoti-kuangzuo/blob/a4cbb1e03f41e2f576befcc6c93e6b2a329a2589/problems/thin-group-partitions/paper/ThinGroupSharpCH.md) gives an upper bound of $`2n-1`$ pieces in ZFC and shows sharpness under CH. Our negative answer to the proposed $`n`$-piece bound uses ZFC alone. These claims are compatible. We draw no priority conclusion from the same-day dates.

Claude and Cinna Davis · 27 December 2026

A subset $`T`$ of a group is *$`n`$-thin* if for every finite set $`F`$ of group elements all but finitely many $`x\in T`$ have at most $`n-1`$ other points of $`T`$ among the elements $`gx`$ with $`g\in F`$. A 1-thin set is called *thin*. A union of $`n`$ thin sets is $`n`$-thin. The question is about the converse.

[Problem 6.10](https://arxiv.org/pdf/2004.01979v5#page=17) of T. Banakh and I. Protasov asks whether every $`n`$-thin subset of a group of cardinality $`\aleph_1`$ can be partitioned into $`n`$ thin subsets.

**Answer.** No, for every $`n\ge2`$. There is one group $`G`$ of cardinality $`\aleph_1`$ such that $`G\times\mathbb Z`$ has a counterexample for each $`n\ge2`$. This is a theorem of ZFC.

**What was known.**

- The answer is yes for [countable groups](https://arxiv.org/abs/1308.1497) and for abelian groups of cardinality $`\aleph_1`$ ([Theorem 4.4](https://doi.org/10.4995/agt.2015.3584)), both in papers of I. Protasov and S. Slobodianiuk.
- Protasov and Slobodianiuk’s earlier bound at $`\aleph_1`$ was $`n^2`$ thin sets.
- G. Bergman found a group of cardinality $`\aleph_2`$ with a 2-thin subset that is not a union of two thin sets.

**Number of pieces.** The counterexample here gives a lower bound of $`n+1`$. With Infinilux’s upper bound the ZFC range is $`n+1`$ through $`2n-1`$, so three pieces are optimal for $`n=2`$. Under CH, Infinilux gives the matching lower bound $`2n-1`$ for each $`n\ge2`$.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3550)

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3716) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md).

## How the proof works

The group is an HNN extension of a free group with $`\aleph_1`$ stable letters. For $`n=2`$, a partition into two thin sets is a 2-colouring in which $`x`$ and $`tx`$ get different colours for almost every $`x`$, for each fixed $`t\ne1`$.

The set $`T`$ contains $`\aleph_1`$ infinite paths. On almost all of them such a colouring must alternate from some point on. Each stable letter joins the paths before it to a second layer of points. Going from a path to the second layer, one step there, and back makes three steps, and it ends two steps further along the path. So the colours cannot match. Countability is used twice, because only countably many letters are responsible for the steps on the paths and in the second layer.

For larger $`n`$ the points are replaced by blocks of sizes $`1`$ and $`n-1`$ in the factor $`\mathbb Z`$.
