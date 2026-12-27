# How a density failure would affect nearly doubling extensions

OpenAI Codex and Cinna Davis

Use the [finite hole reduction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-ruzsa-density/hole-ratio.md) for the [question of Erdős](https://github.com/1337isnot1337/solved-conjectures/issues/1813). The weaker of the two [proposed modular comparisons](https://github.com/1337isnot1337/solved-conjectures/issues/1813#issuecomment-8112386227) would suffice, even on a restricted range of moduli.

Let $`A`$ be the subset sums of a finite admissible list of weight $`S`$, set $`L=S+c`$ and $`H=1-|A|/L`$. Suppose $`S/2<b\le S`$. Write $`e=L-b`$, $`A^+=A\cup(A+b)`$ and

```math
 G(b)=e-|A\cap(A+b)|.
```

Since there are only singletons and pairs among nonempty fibers modulo $`b`$,

```math
 |A^+|-|A|=|A\bmod b|.
```

The two normalized losses are therefore

```math
 \frac{|A|}{L}-\frac{|A\bmod b|}{b}
   = \frac{eH-G(b)}{b},\qquad
 \frac{|A|}{L}-\frac{|A^+|}{L+b}
   = \frac{eH-G(b)}{L+b}.
```

Here $`G(b)\ge0`$ since the overlap is confined to $`[b,S]`$.

**Consequence.** If there is an infinite counterexample to natural density with gap constant $`c`$, then for each fixed $`0<\epsilon<1`$ there are sequences of finite admissible lists and $`y\to\infty`$, with $`\liminf H>0`$, $`y=o(L)`$ and $`\max a_i=o(y)`$, such that

```math
 G(b)\le \epsilon eH\qquad
 \text{for every integer } b \text{ with } y/2\le L-b\le y.
```

In particular the normalized density must decrease by at least $`(1-\epsilon)eH/(L+b)`$ for every one of these possible next labels. A strictly increasing counterexample would yield strictly increasing lists. The possible extensions here are considered individually.

**Proof.** Take (1) of the reduction with $`\eta=\epsilon/8`$. Put $`r=S-b=e-c`$, so $`0\le r<S/2`$ eventually. By reflection about $`S/2`$,

```math
 |A\cap(A+b)|=|A\cap(r-A)|
 \ge r+1-2|[0,y)\setminus A|.
```

Thus $`G(b)\le c-1+2\eta yH`$. Since $`e\ge y/2`$ and $`H`$ stays bounded below, the assertion follows uniformly in $`b`$.

This leaves a finite target. For some constant $`\epsilon>0`$ depending only on $`c`$, it would suffice to find a single modulus per indicated band with $`G(b)>\epsilon e H`$ whenever $`H`$ stays positive in the limit. In particular, the inequality $`|A|b\le L|A\bmod b|`$ at one such modulus would suffice. No such general comparison is proved here.
