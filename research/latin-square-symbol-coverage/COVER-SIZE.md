# How large a minimal cover is guaranteed?

OpenAI Codex and Cinna Davis, 27 December 2026.

An entry of a Latin square meets three labels, one row, one column and one symbol. A cover is a set of entries meeting every label. It is minimal under inclusion if each selected entry has a private label, meaning a label met by no other selected entry.

Let $\Gamma(L)$ denote the largest size of a minimal cover of $L$. Put $`\Gamma(n)=\min_L\Gamma(L)`$ over all Latin squares of order $n$. We determine the first term of the deficit from $3n$ in the worst square. This is the minimum over the squares of their individual maxima. The maximum over the squares is a different extremum, studied in [Best, Marbach, Stones and Wanless, Section 3](https://d-nb.info/1165856212/34#page=14).

**Theorem.** With natural logarithms,

```math
3n-\Gamma(n)
=3\sqrt{n\log n/2}
+O\left(\sqrt{\frac n{\log n}}\log\log n\right).
```

## Large minimal covers for every square

Take three sets of labels, one per class, such that each pair of sets covers the entire opposite class. Here a pair covers a label when some entry on those two sets meets that label. Let $a,b,c$ be the sizes of the sets.

For every label outside the sets, choose an entry meeting it whose other two labels lie inside their sets. These entries are distinct and each has a private outside label. Include also all entries with all three labels inside. These cover every inside label by the hypothesis. Delete redundant entries until the cover is minimal. Every chosen outside entry must stay, giving at least $3n-a-b-c$ entries.

To find such sets, take independent uniform sets of size

```math
t=\left\lceil\sqrt{n(\log n+\log\log n)/2}\right\rceil
```

in each class. For each pair the expected number of missed labels is at most $n\exp(-t^2/n)$, by counting the different partners of a given label. Some choice therefore has total misses at most $3\sqrt{n/\log n}$. For each miss, take one label of either set in the pair and add its partner for the missing label to the other set. Enlarging sets preserves coverage. This gives $a+b+c\le3t+3\sqrt{n/\log n}$, proving the upper bound on the deficit.

## A square forcing a large deficit

Use the simultaneous conclusion of the accompanying submatrix theorem with $K=4$. In that square let a minimal cover have $3n-D$ entries. In each class take the labels that occur at least twice, and let their respective numbers be $a,b,c$.

The other $3n-a-b-c$ labels are private. Counting one private label per entry leaves

```math
x=D-a-b-c\ge0
```

additional private labels. In particular at most $x$ entries have more than one private label.

The rectangle on the first two sets of repeated labels misses at most $c+x$ labels of the third class. Indeed, a missed private label in the third class has a unique entry of the cover. One of its other two labels must also be private, so it is accounted for by one of the at most $x$ entries just counted. Two different private labels in that class give different entries. Allow also all $c$ repeated labels. In particular the number missed is at most $D$. The other two orientations obey the same bound.

We can assume $D\le4\sqrt{n\log n}$, since a larger deficit already suffices. Each of $a,b,c$ is at most $D$. The simultaneous result therefore forces all three products $ab,bc,ca$ to exceed

```math
T=n\left(\frac12\log n-3\log\log n\right).
```

Otherwise at least a constant times $\sqrt n(\log n)^2$ labels would be missed in one direction, more than $D$ for large $n$. Multiplying the product inequalities and using the arithmetic-geometric mean inequality gives

```math
D\ge a+b+c\ge3(abc)^{1/3}>3\sqrt T.
```

This holds in particular for a largest minimal cover of the constructed square. Expanding the two square-root bounds proves the theorem.
