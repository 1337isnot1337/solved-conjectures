# Which ternary scales admit a quinary completion?

Let $S_p$ be the set of nonnegative integers with all base-$`p`$ digits at most $(p-1)/2$. The following decides exactly which ternary leading positions occur in $S_3\cap S_5$. It identifies a gap in the strategy of replacing one good base by two inside the two-base proof of Erdős, Graham, Ruzsa and Straus. [Two-base proof, pp. 84–85](https://doi.org/10.1090/S0025-5718-1975-0369288-3)

Put $P=3^a$ for $a\ge0$, and take $Q$ to be the largest power of 5 at most $P$. There exists an integer in $S_3\cap S_5$ with leading ternary position $a$ if and only if

```math
P/Q\notin(5/2,10/3).
```

To see this, the entire ternary shell has integer hull $[P,(3P-1)/2]$ and digit set $P+A_3(a)$ in the notation of [the interval lemma](two-base-windows.md). The quinary head has coefficient 1 or 2. A quinary power below $Q$ cannot reach $P$, and a power larger than $5Q$ is already above the shell. The relevant quinary cylinder hulls therefore start at $Q,2Q,5Q$. The head $10Q$ lies above the shell. Write $t=P/Q\in[1,5)$. The three respective hull overlaps are equivalent to

```math
t\lt3/2,\qquad 4/3\lt t\lt5/2,\qquad 10/3\lt t\lt5.
```

At an endpoint where one real bound would agree exactly, an odd power would have to equal an even integer or twice an odd integer would have to equal an odd integer. The separate endpoint $t=1$ is covered by the first hull. For each overlapping pair the tail powers $P$ and $Q'$ (either $Q$ or $5Q$) obey $P/3\le Q'$ and $Q'/5\le P$. Hence overlap of the integer hulls suffices by the exact difference formula. The union gives the assertion.

Uniform distribution of $a\log_5 3$ modulo 1 now gives the exact natural density of occupied ternary shells,

```math
1-\log_5(4/3).
```

The irrationality used here follows from unique factorization. This counts shells, with arbitrarily many solutions in a shell counted just once. Yu previously gave a positive proportion of occupied shells for any two odd primes. [Yu, Theorem 2.4 and its proof](https://doi.org/10.1017/etds.2022.2)

Whenever the shell at $P$ is empty, every smaller ternary-good integer is at most $(P-1)/2$ and every larger one is at least $3P$. There are infinitely many such empty shells. Both smaller and larger simultaneous two-base solutions exist for all sufficiently large $P$ by the occupied-shell formula. Consequently infinitely many consecutive positive members $u<v$ of $S_3\cap S_5$ obey $v/u>6$. These pairs are distinct infinitely often since their enclosing scales tend to infinity. In particular the factor-two interval property for one half-digit set used in the 1975 correction step cannot hold for the simultaneous ternary and quinary set. A proof for the third base needs information about the actual correction intervals or a different source of choices.
