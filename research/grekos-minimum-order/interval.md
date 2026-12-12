# Ordinary intervals with a prescribed prefix and a protected omission

**Theorem.** There is an absolute $`\delta\gt0`$ with the following property. Given any finite Sidon set $`F\subset\mathbb N_0`$, any $`b\in F`$ and any fixed integer $`H\ge\max F`$, there are arbitrarily large $`N`$ and finite Sidon sets $`A\subset[0,N]`$ with

```math
A\cap[0,H]=F,\qquad
[N^{1-\delta},N]\cap\mathbb Z\subseteq 3A,\qquad
N\in 4A\setminus4(A\setminus\{b\}).
```

One may take $`\delta=1/10000000`$. In fact $`N=M+4b`$ for every sufficiently large $`M=q^4+q^3+q^2+q+1`$ with $`q=t^2`$ and $`t`$ a prime power of characteristic at least seven. The constructed set has size $`\Theta(M^{3/8})`$. Sidon means pair sums are unique up to order, including doubles. All sumsets allow repetitions.

**Infinite consequence.** Any such prefix extends to an infinite Sidon set $`A`$ with $`3A`$ of upper asymptotic density one. For every $`b\in A`$ there are arbitrarily large $`N`$ satisfying the two sumset conclusions above for that $`b`$. In particular, at each of the two orders three and four, removing any one element loses infinitely many represented integers. This falls short of the [question of Erdős and Nathanson](https://www.theoryofnumbers.com/melnathanson/pdfs/nath1980-42.pdf#page=2), which requires a cofinite threefold sumset.

## The old elements and their complements

Center at $`b`$, writing $`E=F-b`$, a Sidon set containing zero. Fix an integer $`R\gt H+b+1`$. We need the target $`M`$ to be lost after deleting zero, but we must cover $`M-e`$ by three terms for each old nonzero $`e`$. Thus a pair summing to $`M-e`$ is needed even if an old pair already sums to $`-e`$. We work with **ordinary** Sidon uniqueness for this part.

Construct a set $`L`$ of integers, each a fixed integer or $`M`$ plus a fixed integer, as follows.

1. Start with $`E`$. For each $`d\in[-R,R]\cap\mathbb Z`$ with $`-d\notin E`$ add three terms
   $`p_d,q_d,M+d-p_d-q_d`$.
2. For each nonzero $`e`$ of $`E`$ and each of the positive variables $`p_d,q_d`$, add
   $`u_e,M-e-u_e`$.

All new variables are distinct successive positive powers of $`100(R+1)`$. Choose $`M`$ sufficiently large after all these powers are fixed. Every added element is in $`(R,M)`$, and every element of the form $`M+v`$ has $`v\lt-R`$. Write $`K`$ for the fixed integers obtained by dropping $`M`$ from such terms and leaving the others unchanged. Congruence between members is equality as members of $`K`$, and they are distinct. In the comparisons below, equalities force agreement of coefficients of $`M`$ and then of all the powers. Indeed each bounded constant term has magnitude at most $`5R`$ and all variable coefficients have magnitude at most five, so successive reductions modulo the base work.

We check that $`L`$ is Sidon and $`M\notin4(L\setminus\{0\})`$. These assertions hold initially. On adding a triple in step 1, balance of both new variables requires the same net multiplicity on all three new terms. In a pair equality this forces cancellation of the new terms. In a four-term sum equal to $`M`$ using the new terms it forces one of each and a remaining term $`-d`$. No such old term exists.

On adding a pair in step 2, a new pair collision would require $`M-e`$ to be a previous pair sum, by balance of $`u_e`$. A previous pair using a complement variable $`u_f`$ must consist of the two corresponding members, with sum $`M-f`$ for $`f\ne e`$. Otherwise it must include a term $`M+d-p_d-q_d`$ from step 1. Balancing both variables would require $`e`$ to be one of $`p_d,q_d`$ and the other pair member to be the other one, forcing $`d=0`$. This was excluded. In a four-term sum at $`M`$, using both new members once would need a previous pair of nonzero terms representing $`e`$, impossible by Sidon uniqueness at $`e+0`$. Using both twice would need $`M=2e`$. This proves the assertions.

We have now covered each $`M+d`$ with $`0\lt |d|\le R`$ in $`3L`$, using zero for padding. Moreover every fixed positive member $`e`$ of $`L`$ has $`M-e\in3L`$. This includes $`u_e`$ itself since its two complements are the indexed element and the other new member. Consequently, for all sufficiently large $`M`$, every integer in $`[\tau M,M+R]`$ congruent to a nonzero member of $`K`$ or its negative is in $`3L`$. Here $`\tau`$ is from the [path lemma](routes.md). Indeed a fixed nonzero residue offset of magnitude greater than $`R`$ matters only as $`M`$ minus its magnitude. This is either a complement just supplied or a member of $`L`$ of the form $`M+v`$.

## Adding the graph differences

Apply the [selection lemma](blocks.md) with

```math
D=(K\cup(-K))\setminus\{0\}.
```

In its further list include all nonzero signed sums of at most four members of $`K`$ and the integers 1 through $`R`$. Thus $`U`$ has no member at most $`R`$. All four-cycles have odd forward parity and every triangle follows its circular order.

As in the [cyclic extension](extension.md), $`U\cup\{0\}`$ is Sidon even modulo $`M`$, and $`0\notin4U`$ modulo $`M`$. Here is the argument. A signed zero sum of at most four edges, reversing negatively signed edges, balances the two endpoint lists by [projective uniqueness](labels.md). It decomposes into directed cycles. A two-cycle only cancels identical edges of opposite signs. A triangle has all its signs equal since it is cyclically oriented. A four-cycle cannot have zero, two or four reversed edges. This rules out a nontrivial equality of two pairs, allowing zero padding, and rules out an all-positive sum of four edges at zero. The distinct edge values also give the stated size.

In $`L\cup U`$, a mixed pair equality or a mixed four-term sum of nonzero members equal to $`M`$ is impossible. If the old contribution is nonzero modulo $`M`$, the list exclusions apply for one or two graph terms and $`D`$ applies for three. If the old contribution vanishes modulo $`M`$, there cannot be three graph terms in a four-term sum avoiding zero. One or two positive graph terms cannot sum to zero modulo $`M`$. In a pair equality a single old zero just gives the graph Sidon test. Two graph terms on opposite sides with equal residue are the identical term and cancel. Together with the old checks this proves ordinary Sidon uniqueness and the required omission.

The selection lemma covers every remaining integer from $`\tau M`$ through $`M+R`$, including $`M`$ by a triangle. For the integers strictly above $`M`$ the further list ensures the nonshort condition. Finally take $`A=b+(L\cup U)`$. The interval of triple sums extends through $`M+R+3b\ge N`$, and starts no higher than $`N^{1-\delta}`$ for large $`M`$, since $`\tau\le q^{-1/2000000}`$ and $`M\sim q^4`$. The triangle and the old zero give $`N\in4A`$, and no representation avoids $`b`$. All additions exceed $`H`$.

## Iteration and scope

At the next stage keep the whole set obtained so far, fixing the prefix through at least the last $`N`$. Choose the marked element each time by cycling through the first one, then the first two, then the first three, and so on in increasing order, choosing each stage large enough for the next choice. Later positive additions larger than $`N`$ cannot affect the protected sum. The union is Sidon, and the intervals ending at the witnesses give upper asymptotic density one for $`3A`$. For any fixed $`b`$ and any other fixed $`a\in A`$, take its large witnesses $`N`$. Then $`N-a\in3A`$ and every representation uses $`b`$, since otherwise adjoining $`a`$ would defeat the omission. This gives the deletion assertion for order three too.

The argument lets the next modulus depend on the entire previous prefix. It gives no coverage guarantee between the previous endpoint and the next interval. This is exactly where the remaining asymptotic-basis question enters.

The [prefix check](check_lifts.py) tests all 35 Sidon subsets of $`[-4,4]`$ containing zero at $`R=5`$. It checks ordinary uniqueness, the protected omission and the required exceptional lifts. The [coordinate check](check_routes.py) tests 1,006 middle triangles over 22 prime fields. Neither finite check is used to infer the general result.
